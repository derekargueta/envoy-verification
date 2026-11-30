"""Compare Envoy's warm starts against exact periodic reference sequences."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

REVISION = "70a60076aaa1fb8eb9444c45ee3ad5e5fb740193"
HEADERS = ("source/common/upstream/edf_scheduler.h", "envoy/upstream/scheduler.h")
HARNESS = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <list>
#include <memory>
#include <numeric>
#include <vector>
#define PURE = 0
#include "source/common/upstream/edf_scheduler.h"

// In one unit of virtual time a host of weight w has events at j/w.
// All tested weights divide twelve, so each reference deadline is integral.
bool checkWeighted(const std::array<unsigned, 3>& weights,
                   const std::vector<uint32_t>& counts) {
  std::vector<std::pair<unsigned, unsigned>> period;
  std::vector<std::shared_ptr<unsigned>> hosts;
  for (unsigned h = 0; h < weights.size(); ++h) {
    hosts.push_back(std::make_shared<unsigned>(h));
    for (unsigned j = 1; j <= weights[h]; ++j) {
      period.emplace_back(12 * j / weights[h], h);
    }
  }
  std::sort(period.begin(), period.end());
  auto weight = [&](unsigned h) { return static_cast<double>(weights[h]); };
  for (auto p : counts) {
    auto scheduler = Envoy::Upstream::EdfScheduler<unsigned>::createWithPicks(hosts, weight, p);
    uint64_t previous = 0;
    std::array<bool, 3> seen{};
    for (unsigned i = 0; i < 2 * period.size() + 1; ++i) {
      uint64_t rank = uint64_t{p % 429496729} + i;
      auto tick = period[rank % period.size()].first;
      uint64_t deadline = 12 * (rank / period.size()) + tick;
      if (deadline != previous) {
        seen.fill(false);
        previous = deadline;
      }
      auto host = scheduler.pickAndAdd(weight);
      if (!host || *host >= weights.size() || seen[*host] ||
          (tick * weights[*host]) % 12 != 0) {
        std::cerr << "weighted reference differs at weights=" << weights[0] << ","
                  << weights[1] << "," << weights[2] << " picks=" << p << " later=" << i << '\n';
        return false;
      }
      seen[*host] = true;
    }
  }
  return true;
}

int main() {
  using Scheduler = Envoy::Upstream::EdfScheduler<unsigned>;
  constexpr uint32_t modulus = 429496729;
  std::vector<uint32_t> counts(81);
  std::iota(counts.begin(), counts.end(), 0);
  counts.insert(counts.end(), {modulus - 1, modulus, modulus + 1, UINT32_MAX});
  size_t cases = 0;
  for (unsigned n = 1; n <= 10; ++n) {
    std::vector<std::shared_ptr<unsigned>> hosts;
    for (unsigned i = 0; i < n; ++i) {
      hosts.push_back(std::make_shared<unsigned>(i));
    }
    for (double weight : {0.5, 1.0, 3.0, 25.0, 128.0}) {
      auto get_weight = [weight](unsigned) { return weight; };
      for (uint32_t count : counts) {
        auto scheduler = Scheduler::createWithPicks(hosts, get_weight, count);
        for (unsigned later = 0; later < 2 * n + 1; ++later) {
          auto actual = scheduler.pickAndAdd(get_weight);
          auto expected = ((count % modulus) + later) % n;
          if (!actual || *actual != expected) {
            std::cerr << "cycle differs at n=" << n << " weight=" << weight
                      << " count=" << count << " later=" << later << '\n';
            return 1;
          }
        }
        ++cases;
      }
    }
  }
  std::cout << cases << " equal-weight warm starts matched the reference cycle.\n";
  size_t weightedCases = 0;
  for (unsigned a = 1; a <= 4; ++a) {
    for (unsigned b = 1; b <= 4; ++b) {
      for (unsigned c = 1; c <= 4; ++c) {
        if (a == b && b == c) continue;
        if (!checkWeighted({a, b, c}, counts)) return 1;
        weightedCases += counts.size();
      }
    }
  }
  std::cout << weightedCases << " unequal-weight warm starts matched the reference deadlines.\n";
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("envoy_checkout", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for header in HEADERS:
            dest = root / header
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(subprocess.check_output(
                ["git", "-C", args.envoy_checkout, "show", f"{REVISION}:{header}"]
            ))
        # The algorithm only needs Envoy's assertion macro from this header.
        dest = root / "source/common/common/assert.h"
        dest.parent.mkdir(parents=True)
        dest.write_text("#define ASSERT(expr) assert(expr)\n")
        source = root / "check.cc"
        source.write_text(HARNESS)
        program = root / "check"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-I", root,
                        source, "-o", program], check=True)
        subprocess.run([program], check=True)


if __name__ == "__main__":
    main()
