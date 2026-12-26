"""Compile the Envoy exponential backoff class and exercise the odd-cap boundary."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    common = args.checkout / "source/common/common"
    header = (common / "backoff_strategy.h").read_text()
    source = (common / "backoff_strategy.cc").read_text()
    declaration = header[header.index("class JitteredExponentialBackOffStrategy"):
                         header.index("using JitteredExponentialBackOffStrategyPtr")]
    implementation = source[source.index("JitteredExponentialBackOffStrategy::"):
                            source.index("JitteredLowerBoundBackOffStrategy::")]
    prefix = r"""
#include <cassert>
#include <cstdint>
#include <iostream>
#define ASSERT assert
namespace Envoy {
class BackOffStrategy {
public:
  virtual ~BackOffStrategy() = default;
  virtual uint64_t nextBackOffMs() = 0;
  virtual void reset() = 0;
  virtual bool isOverTimeLimit(uint64_t) const = 0;
};
namespace Random {
struct RandomGenerator { uint64_t random() { return 4; } };
}
"""
    driver = r"""
} // namespace Envoy
int main() {
  Envoy::Random::RandomGenerator random;
  Envoy::JitteredExponentialBackOffStrategy backoff(2, 5, random);
  auto first = backoff.nextBackOffMs();
  auto second = backoff.nextBackOffMs();
  auto third = backoff.nextBackOffMs();
  std::cout << first << ", " << second << ", " << third << '\n';
  return first == 0 && second == 0 && third == 4 ? 0 : 1;
}
"""
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        test = root / "check.cc"
        test.write_text(prefix + declaration + implementation + driver)
        exe = root / "check"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", test, "-o", exe],
                       check=True)
        return subprocess.run([exe], check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main())
