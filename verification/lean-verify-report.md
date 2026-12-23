# Pre-Submission `lean-verify` Report — JSP-000475 (Erdős Problem #586 / Schinzel's Conjecture)

## Verdict

**Verification passed.**

At immutable proof commit **`f20014c088ec9c31235263b7ff6b1ba1bf4174b5`** (`https://github.com/haoruilee/jsp-000475-lean`, PR #1 server-signed merge `970098e9e2d42a80fd803d44dd55069d484322a1`, identical git tree, born-immutable release tag `v1.0.0-proof`), the pure-Mathlib Lean 4 (`v4.36.0`) formalization completely and unconditionally proves **Schinzel's conjecture / Erdős Problem #586** (`JSP-000475`, resolved negatively by Balister, Bollobás, Morris, Sahasrabudhe, and Tiba, *Invent. Math.* 228 (2022), 377–414, `arXiv:1811.03547`):

1. **Exact `FormalConjectures` main theorem (`FormalConjectures/ErdosProblems/586.lean`)**:
   - `Erdos586.erdos_586 : ¬ ∃ c : CoveringSystem ℤ, Pairwise fun i j ↦ ¬ c.moduli j ≤ c.moduli i`
2. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000475Audit.ambient_erdos_586_pure_mathlib`: unfolds `CoveringSystem ℤ` and ideal containment directly to pure Mathlib integers and divisibility (zero `JSP000475`, `Erdos586`, `CoveringSystem`, or `FormalConjectures` identifiers in its signature).
3. **Palomar Verification Target (`Challenge.lean` / `Solution.lean`)**:
   - `JSP000475Palomar.ambient_erdos_586_pure_mathlib`: matches `Challenge.lean` verbatim (41 lines / 1,451 bytes) with zero `sorry` in `Solution.lean`, delegating directly to `JSP000475Audit.ambient_erdos_586_pure_mathlib`.

All targets build cleanly (`lake build JSP000475 verification.SemanticBridge Challenge Solution`, 7,188 jobs; zero errors, zero warnings outside the intended `Challenge.lean:36:8: declaration uses sorry`), pass `lake env lean --trust=0 -DwarningAsError=true` across all 8 non-Challenge `.lean` files, pass independent `leanchecker` replay across all 7 non-Challenge leaf modules (`JSP000475.PrimeCert`, `JSP000475.Antichains`, `JSP000475.PrimeLower`, `JSP000475.Sieve`, `JSP000475.Main`, `verification.SemanticBridge`, `Solution`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 3 declarations), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

*(Note: commits on `main` after `970098e9e2d42a80fd803d44dd55069d484322a1` add only documentation, verification reports, and the CI workflow; every proof, library, bridge, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, toolchain, and manifest file remains bit-for-bit identical to immutable Proof Commit A `f20014c088ec9c31235263b7ff6b1ba1bf4174b5`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000475` (`problems/catalog-0401-0500.md`) records Erdős Problem #586 (*"Can finitely many residue classes cover all integers with no modulus dividing another?"*, proposed no later than 1980, resolved negatively by `[BBMST22]`).
   - `JSP000475/Main.lean` reproduces `CoveringSystem`, `StrictCoveringSystem`, `CoveringSystem.coset`, `CoveringSystem.iUnion_cosets`, and `Erdos586.erdos_586` verbatim from `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` and `FormalConjectures/ErdosProblems/586.lean`.
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, frozen in Commit A) machine-checks the pure-Mathlib unfolded theorem with zero custom identifiers in its type.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof tree: Commit A `f20014c088ec9c31235263b7ff6b1ba1bf4174b5` and server-signed PR #1 merge `970098e9e2d42a80fd803d44dd55069d484322a1` (`git diff --stat` empty).
   - `lake build JSP000475 verification.SemanticBridge Challenge Solution` (7,188 jobs) succeeded with 0 errors and only the intended `Challenge.lean` `sorry` warning (no `manifest out of date` warnings).
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 8 non-Challenge `.lean` files.
   - `leanchecker` exited with code 0 on all 7 non-Challenge leaf modules (`PrimeCert` `2.72s`, `Antichains` `3.03s`, `PrimeLower` `2.71s`, `Sieve` `2.62s`, `Main` `2.32s`, `verification.SemanticBridge` `2.03s`, `Solution` `2.09s`; umbrella `JSP000475.lean` declares zero constants and only re-exports `JSP000475.Main`).
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: 5494ece57ba679642741d43efcca7d0db86c85ce2e3d0e9325763ebdf3de866b`) passed (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) for all 3 declarations.
   - Independent 3-kernel replay (`con-ron --verified --jobs=8` and `nanoda_bin 0.4.17`) also passed; see [`multi-kernel-report.md`](multi-kernel-report.md).
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere outside `Challenge.lean`.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000475` (`problems/catalog-0401-0500.md`), `[BBMST22]` (`arXiv:1811.03547`), `FormalConjectures/ErdosProblems/586.lean`, and `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 8 non-Challenge `.lean` files, `leanchecker` passed on all 7 leaf modules, and both `con-ron` and `nanoda_bin` accepted the exported environment.
- **Cache provenance**: Pure 9-package `mathlib4` dependency (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries) used standard upstream Mathlib `.olean` artifacts; all `JSP000475.*`, `verification.*`, `Challenge`, and `Solution` modules were compiled locally from clean source.

## Target & File Hashes (Commit `f20014c088ec9c31235263b7ff6b1ba1bf4174b5`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `7ace97aeb39fc959aaeb752cc52c0cbba7fbbe20e7870d62839b835fe88ba492`
- `lake-manifest.json`: `b1acbebb0456dd196d74a8ec9bdd95a1ff0241923a00c4ca7961361f9bfef223`
- `JSP000475.lean`: `169a2584c97935d150600f4efa3c40be86a3a1f62b6d97d640350d9d9b2ff14e`
- `JSP000475/PrimeCert.lean`: `678df698fb292b494bc47610bd43ee431546ac5facd248475681bf05291c23e6`
- `JSP000475/Antichains.lean`: `cabaf5141ab5255a64f6c38e341e13a177678bbfaf6342dc49d443cd31f5c0ff`
- `JSP000475/PrimeLower.lean`: `29586db7c90bbc4e2d52ae87a63cb68a454d8c41a9f96927a30c61e618e2b37b`
- `JSP000475/Sieve.lean`: `301cb4f7c456cb0f212abb4198f560c9f6e615439cf32a17f8a39bbf44013cee`
- `JSP000475/Main.lean`: `3ad0f7b885d9ab0fd78b59c2ea03c27d356ed8b6ef03173b86d2e7a7a2e9e516`
- `verification/SemanticBridge.lean`: `46923ce4cdab2f0153e7fda0195004bd722377e868a931f5160f85d3e520c8f5`
- `Challenge.lean`: `ff6eed3813951a499adaf42d5564bc75086fa818b8cb3dd0f423f47ff8e1d15`
- `Solution.lean`: `c31d0b797c228e8c778b9b037d4a27ea60cbc3aae796b9849170bdf95f6dba89`
- `comparator.json`: `dc1710061b9242fc7544aed8674c5d181f2a8c5d1f41bc8a709933eba0e389c5`
- `formalization.yaml`: `27a7840b34fb1967d05751dbc7fabf864e63f25e5a9e11f4db4253a80e11833b`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos586.erdos_586` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000475Audit.ambient_erdos_586_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000475Palomar.ambient_erdos_586_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
