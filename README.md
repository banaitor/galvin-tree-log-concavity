# Log-concavity failures in Galvin trees

[![Verify Lean](https://github.com/banaitor/galvin-tree-log-concavity/actions/workflows/verify.yml/badge.svg)](https://github.com/banaitor/galvin-tree-log-concavity/actions/workflows/verify.yml)

Lean 4 formalization accompanying *Arbitrarily long runs of log-concavity failures in Galvin trees and all their one-edge closures* by David Benito-Toresano.

For each positive integer N there is a tree and a **single interval of N consecutive indices** where the independence coefficients satisfy
$a_k^2 < a_{k-1}a_{k+1}$, both in the tree and after adding any one missing edge.

## Main results

- [MainTheorem.lean](MainTheorem.lean) contains `GalvinRuns.galvin_consecutive`, expressed directly in cardinalities.
- [PaperAudit.lean](PaperAudit.lean) contains `GalvinRuns.paper_window`. For $t \ge 2^{40}$, $m=\lceil\sqrt{2^{t+1}t}\rceil$ and $16^L\le t$, it gives a common interval of length $2L+1$ centred at $mt-p$ with $t<p\le4t$. It includes interiority and positivity of the central coefficient.
- [Graph.lean](Graph.lean) defines the graph family. The root has m children and each child carries t paths of length two.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.11 or later. Run these commands from the repository root with network access for the initial dependency download.

```sh
lake exe cache get
lake build
python3 check_axioms.py
python3 -B certificar_rachas.py
```

Lean 4.24.0 is selected by lean-toolchain. The Mathlib revision is pinned in lakefile.toml. The axiom check expects only propext, Classical.choice and Quot.sound. The separate Python calculation uses integer interval arithmetic and the estimates in Section 2 of the manuscript. It checks lengths 11 and 44 for t = 128 and 512 respectively. These examples are independent of the Lean proof.

To generate and check a single combined file after installing dependencies, run `python3 bundle.py` and `lake env lean standalone/GalvinAudited.lean`.

GitHub Actions runs the build, axiom checks and finite examples on pushes, pull requests and manual dispatches. Generative AI assisted with the mathematical development, writing, programming and formalization.

## License and citation

The original code and documentation in this repository are available under the [MIT License](LICENSE).
See [CITATION.cff](CITATION.cff) for the software citation.
