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

public import JSP000475

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000475 (Erdős Problem #586)

Translates `Erdos586.erdos_586` into a completely unfolded pure-`Mathlib` statement whose
signature references zero `JSP000475`, `Erdos586`, `CoveringSystem`, or `FormalConjectures`
definitions.
-/

@[expose] public section

namespace JSP000475Audit

/-- Pure-`Mathlib` unfolded statement of Schinzel's conjecture / Erdős Problem #586 (JSP-000475):
there do not exist finitely many arithmetic progressions `a_i + m_i ℤ` with moduli `m_i ≥ 2`
covering all integers `ℤ` such that no modulus divides another. -/
theorem ambient_erdos_586_pure_mathlib :
    ¬ ∃ (k : ℕ) (a m : Fin k → ℤ),
      (∀ i, 2 ≤ m i) ∧ Pairwise (fun i j => ¬ m i ∣ m j) ∧ ∀ z : ℤ, ∃ i, m i ∣ z - a i := by
  rintro ⟨k, a, m, hm2, hpw, hcov⟩
  apply Erdos586.erdos_586
  refine ⟨{
    ι := Fin k
    fintypeIndex := inferInstance
    residue := a
    moduli := fun i => Ideal.span {m i}
    unionCovers := Set.eq_univ_iff_forall.mpr fun z => by
      obtain ⟨i, hi⟩ := hcov z
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_add.mpr ?_⟩
      exact ⟨a i, Set.mem_singleton _, z - a i, Ideal.mem_span_singleton.mpr hi, by ring⟩
    ne_bot := fun i hbot => by
      have hm0 : m i = 0 := Ideal.span_singleton_eq_bot.mp hbot
      have := hm2 i; omega
    ne_top := fun i htop => by
      have hu : IsUnit (m i) := Ideal.span_singleton_eq_top.mp htop
      have h1 : (m i).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
      have := hm2 i; omega
  }, fun i j hne hle => hpw hne (Ideal.span_singleton_le_span_singleton.mp hle)⟩

/-- info: 'Erdos586.erdos_586' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos586.erdos_586

/-- info: 'JSP000475Audit.ambient_erdos_586_pure_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ambient_erdos_586_pure_mathlib

end JSP000475Audit
