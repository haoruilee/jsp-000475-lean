# Third-Party Notices and Attribution

This repository contains an original, clean-room Lean 4 formalization of **JSP-000475** (Schinzel's Conjecture / Erdős Problem #586).

## Upstream Lean Libraries

1. **`leanprover-community/mathlib4`** (pinned via Lake in `lakefile.toml` and `lake-manifest.json`)
   - URL: https://github.com/leanprover-community/mathlib4
   - Commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover/lean4:v4.36.0`)
   - License: Apache License 2.0
   - Note: Pure 9-package `mathlib` dependency graph (no `FormalPapers`, `TauCeti`, or `cslib` dependencies).

## Statement Alignment Reference

- **`google-deepmind/formal-conjectures`**
  - `FormalConjectures/ErdosProblems/586.lean` (`Erdos586.erdos_586`)
  - `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` (`CoveringSystem`, `StrictCoveringSystem`)
  - URL: https://github.com/google-deepmind/formal-conjectures
  - License: Apache License 2.0

## Mathematical Sources

- P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, *On the Erdős covering problem: the density of the uncovered set*, Invent. Math. 228 (2022), 377–414 (`arXiv:1811.03547`), Sections 2–3 and Section 9 (Schinzel's conjecture, Lemmas 9.2–9.4).
- A. Schinzel (1967), question on covering systems with pairwise non-dividing moduli, tracked as Erdős Problem #586 (`https://www.erdosproblems.com/586`).
