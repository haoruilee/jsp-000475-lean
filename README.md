# JSP-000475 — Formal Proof of Schinzel's Conjecture (Erdős Problem #586)

A complete, clean-room, zero-`sorry` Lean 4 formalization of **Schinzel's conjecture / Erdős Problem #586** (`JSP-000475`):

> Does there exist a finite covering system of the integers $\mathbb{Z}$ such that no two moduli divide each other?

The answer is **no**, as proved by Balister, Bollobás, Morris, Sahasrabudhe, and Tiba ([BBMST22], *Invent. Math.* 228 (2022), 377–414, Section 9). This formalization proves the result unconditionally using **pure Mathlib4** (`leanprover/lean4:v4.36.0`, `mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero vendored third-party proof libraries, zero `native_decide`).

## Main Theorems

In [`JSP000475/Main.lean`](JSP000475/Main.lean) (re-exported by [`JSP000475.lean`](JSP000475.lean)), matching `FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` and `FormalConjectures/ErdosProblems/586.lean` verbatim:

```lean
theorem Erdos586.erdos_586 :
    ¬ ∃ c : CoveringSystem ℤ, Pairwise fun i j ↦ ¬ c.moduli j ≤ c.moduli i
```

In [`verification/SemanticBridge.lean`](verification/SemanticBridge.lean) and [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) verbatim):

```lean
theorem ambient_erdos_586_pure_mathlib :
    ¬ ∃ (k : ℕ) (a m : Fin k → ℤ),
      (∀ i, 2 ≤ m i) ∧ Pairwise (fun i j => ¬ m i ∣ m j) ∧ ∀ z : ℤ, ∃ i, m i ∣ z - a i
```

## Proof Architecture

| Module | Lines | Role |
|---|---:|---|
| `JSP000475/PrimeCert.lean` | 402 | Kernel-checked certificate (`decide`, zero `native_decide`) for the first 420 primes ($p_0 = 2, \dots, p_{419} = 2903$), the recurrence bound $f_{420} \le 2800$, and $5^n \operatorname{lcm}(1, \dots, n) \le 16^n$ for $n \le 250$. |
| `JSP000475/Antichains.lean` | 1,549 | BBMST22 Lemmas 9.2 ($\sum 1/d \le 1/3$ for prime-power-free 5-smooth antichains), 9.3 ($\sum 1/\operatorname{lcm}(a,b) \le 31/36$ for 3-smooth antichains), and 9.4 ($\sum 1/\operatorname{lcm}(a,b) \le 17/10$ for 5-smooth antichains), plus geometric-series bounds. |
| `JSP000475/PrimeLower.lean` | 991 | Chebyshev 30-trick bound $\psi(n) \le \frac{20}{17} n$, explicit lower bound $p_{i+1} \ge \frac{17}{20}(i+1)(\log(i+1)-1)$, certificate transfer up to $i = 420$, and tail induction step for all $i \ge 420$. |
| `JSP000475/Sieve.lean` | 1,816 | BBMST22 distortion sieve with $\delta_0 = \delta_1 = \delta_2 = 0$ and $\delta_i = 1/4$ for $p_i \ge 7$ ($i \ge 3$), fiber/AP probability bounds, $\mu_3 \ge 2/3$, and second-moment bound `M2_schinzel_le`. |
| `JSP000475/Main.lean` | 622 | Minimal covering reduction eliminating prime-power moduli, global recurrence invariant, verbatim `CoveringSystem`/`StrictCoveringSystem`, and `Erdos586.erdos_586`. |
| `verification/SemanticBridge.lean` | 64 | Pure-Mathlib unfolded theorem `JSP000475Audit.ambient_erdos_586_pure_mathlib` plus `#guard_msgs in #print axioms`. |
| `Challenge.lean` / `Solution.lean` | 41 / 38 | Palomar comparator pair (`comparator.json`, `enable_nanoda: true`) targeting `JSP000475Palomar.ambient_erdos_586_pure_mathlib`. |

## Build & Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: pure 9-package `mathlib4` pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Immutable Proof Commit A**: `f20014c088ec9c31235263b7ff6b1ba1bf4174b5` (PR #1 server-signed merge `970098e9e2d42a80fd803d44dd55069d484322a1`, born-immutable release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000475-lean/releases/tag/v1.0.0-proof))
- **Reports**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) and [`verification/multi-kernel-report.md`](verification/multi-kernel-report.md)

```bash
lake build JSP000475 verification.SemanticBridge Challenge Solution
lake env lean --trust=0 -DwarningAsError=true JSP000475.lean verification/SemanticBridge.lean Solution.lean
```

All three target/bridge declarations depend strictly on `[propext, Classical.choice, Quot.sound]` and passed `leanchecker` (7/7 leaf modules), `audit.py` (`standard_axioms_only`), `con-ron --verified --jobs=8` (`43,165` declarations, `11.26s`), and `nanoda_bin 0.4.17` (exit `0`, `14.21s`).

## Attribution

- **Mathematical proof**: P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, and M. Tiba, *On the Erdős covering problem: the density of the uncovered set*, Invent. Math. 228 (2022), 377–414 (`arXiv:1811.03547`), Sections 2–3 and Section 9.
- **Problem origin**: A. Schinzel (1967), Erdős Problem #586 (`https://www.erdosproblems.com/586`).
- **Lean 4 formalization**: `@haoruilee` (clean-room pure-Mathlib formalization).
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
