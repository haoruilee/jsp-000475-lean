/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Pairwise

/-!
# Palomar Challenge Specification for JSP-000475 (Erdős Problem #586)

Pure-`Mathlib` statement only (zero imports from `JSP000475` or `verification`). Matches
`JSP000475Audit.ambient_erdos_586_pure_mathlib` verbatim.
-/

@[expose] public section

namespace JSP000475Palomar

/-- Pure-`Mathlib` unfolded statement of Schinzel's conjecture / Erdős Problem #586 (JSP-000475):
there do not exist finitely many arithmetic progressions `a_i + m_i ℤ` with moduli `m_i ≥ 2`
covering all integers `ℤ` such that no modulus divides another. -/
theorem ambient_erdos_586_pure_mathlib :
    ¬ ∃ (k : ℕ) (a m : Fin k → ℤ),
      (∀ i, 2 ≤ m i) ∧ Pairwise (fun i j => ¬ m i ∣ m j) ∧ ∀ z : ℤ, ∃ i, m i ∣ z - a i := by
  sorry

end JSP000475Palomar
