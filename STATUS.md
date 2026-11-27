# Verification status

The complete project built on an arm64 Mac with Lean 4.33.1. A second build compiled all 55 project modules in a separate checkout with an initially empty project build directory. It reused ten pinned dependency checkouts and their local build caches.

The audit type-checked the canonical lower bound, the bound with floor(√k) colors, the general fixed-depth bound and the eight-color specialization. Each of the seven audited declarations depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The entry point is `Erdos190Lower.lean`, with explicit theorem types in `Audit.lean`.

All 55 modules passed a further kernel replay with the Lean `leanchecker` executable. Source hashes matched the working project after replay. Logs and the source manifest are in `verification/`.
