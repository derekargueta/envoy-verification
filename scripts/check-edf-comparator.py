"""Exercise the pinned Envoy EDF entry comparator with the platform C++ heap."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap

REVISION = "70a60076aaa1fb8eb9444c45ee3ad5e5fb740193"
HEADER = "source/common/upstream/edf_scheduler.h"
INCLUDES = """
#include <algorithm>
#include <array>
#include <cstdint>
#include <memory>
#include <queue>
#include <utility>
using C = int;
"""
HARNESS = """
int main() {
  using Key = std::pair<double, uint64_t>;
  std::array<Key, 6> entries{{
    {0.25, 0}, {0.25, UINT64_MAX}, {0.5, 1}, {0.5, UINT64_MAX - 1},
    {1.0, 2}, {1.0, uint64_t{1} << 63}
  }};
  const auto expected = entries; // Ascending (deadline, insertion order).
  do {
    std::priority_queue<EdfEntry> queue;
    for (const auto& [deadline, order] : entries) {
      queue.push({deadline, order, {}});
    }
    for (const auto& key : expected) {
      if (Key{queue.top().deadline_, queue.top().order_offset_} != key) {
        return 1;
      }
      queue.pop();
    }
  } while (std::next_permutation(entries.begin(), entries.end()));
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("envoy_checkout", type=Path)
    args = parser.parse_args()
    header = subprocess.check_output(
        ["git", "-C", args.envoy_checkout, "show", f"{REVISION}:{HEADER}"], text=True
    )
    start = header.index("  struct EdfEntry {")
    end = header.index("\n  };", start) + len("\n  };")
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "ordering.cc"
        program = Path(directory) / "ordering"
        source.write_text(INCLUDES + textwrap.dedent(header[start:end]) + "\n" + HARNESS)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", source, "-o", program],
                       check=True)
        subprocess.run([program], check=True)
    print("Pinned EDF comparator passed all 720 insertion orders.")


if __name__ == "__main__":
    main()
