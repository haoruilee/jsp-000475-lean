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

public import JSP000475.Antichains
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# BBMST22 Distortion Sieve on Finite Product Groups `ZMod (Q_i)`

Self-contained Lean 4 formalization of the prime-by-prime distortion sieve of
Balister–Bollobás–Morris–Sahasrabudhe–Tiba (*On the Erdős covering problem: the density of the
uncovered set*, Invent. Math. 2022, `arXiv:1811.03547`, Sections 2–3), specialized to prove
Schinzel's conjecture (`Erdos586.erdos_586`):

- `δ_0 = δ_1 = δ_2 = 0` for the first three primes `2, 3, 5` (uniform measure on `Q_3`),
- `δ_i = 1 / 4` for all primes `p_i ≥ 7` (`i ≥ 3`),
- `M_i^{(2)} ≤ (17 / 10) / (p_i - 1)^2 * ∏_{3 ≤ j < i} (1 + (4/3) * (3 p_j - 1) / (p_j - 1)^2)`
  via `sum_inv_lcm_five_smooth_le` (Lemma 9.4).
-/

@[expose] public section

open Finset BigOperators

namespace JSP000475

/-- Context for the prime-by-prime BBMST22 distortion sieve over the first `n` primes `p 0, ..., p (n-1)`
with exponents `γ 0, ..., γ (n-1)` and residue classes `res d` for moduli `d ∈ D`. -/
structure SieveCtx where
  n : ℕ
  hn : 3 ≤ n
  p : Fin n → ℕ
  hp : ∀ i, (p i).Prime
  hinj : Function.Injective p
  hp0 : p ⟨0, by omega⟩ = 2
  hp1 : p ⟨1, by omega⟩ = 3
  hp2 : p ⟨2, by omega⟩ = 5
  hp_ge7 : ∀ i : Fin n, 3 ≤ i.1 → 7 ≤ p i
  γ : Fin n → ℕ
  D : Finset ℕ
  hD_pos : ∀ d ∈ D, 0 < d
  hD_ant : IsDivAntichain D
  hD_nopp : ∀ d ∈ D, ∀ q k : ℕ, q.Prime → d ≠ q ^ k
  hD_dvd : ∀ d ∈ D, d ∣ ∏ i : Fin n, p i ^ γ i
  res : ℕ → ℤ
  δ : ℕ → ℚ
  hδ_zero : ∀ i : ℕ, i < 3 → δ i = 0
  hδ_val : ∀ i : ℕ, 3 ≤ i → δ i = 1 / 4

namespace SieveCtx

variable (C : SieveCtx)

/-- Prefix modulus `Q i = ∏_{j < i} p_j^{γ_j}`. -/
def Q (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin C.n => j.1 < i), C.p j ^ C.γ j

lemma Q_zero : C.Q 0 = 1 := by
  unfold Q; simp

lemma Q_succ {i : ℕ} (hi : i < C.n) :
    C.Q (i + 1) = C.Q i * C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩ := by
  unfold Q
  have hset : Finset.univ.filter (fun j : Fin C.n => j.1 < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin C.n => j.1 < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

lemma Q_pos (i : ℕ) : 0 < C.Q i :=
  Finset.prod_pos fun j _ => pow_pos (C.hp j).pos _

instance instNeZeroQ (i : ℕ) : NeZero (C.Q i) := ⟨(C.Q_pos i).ne'⟩

lemma Q_dvd_succ (i : ℕ) : C.Q i ∣ C.Q (i + 1) := by
  by_cases hi : i < C.n
  · rw [C.Q_succ hi]; exact dvd_mul_right _ _
  · have : Finset.univ.filter (fun j : Fin C.n => j.1 < i + 1) =
        Finset.univ.filter (fun j : Fin C.n => j.1 < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    unfold Q; rw [this]

lemma Q_dvd_of_le {i j : ℕ} (hij : i ≤ j) : C.Q i ∣ C.Q j := by
  unfold Q
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega

lemma Q_n_eq : C.Q C.n = ∏ i : Fin C.n, C.p i ^ C.γ i := by
  unfold Q
  congr 1; ext j; simp

lemma coprime_p_Q {i : ℕ} (hi : i < C.n) : Nat.Coprime (C.p ⟨i, hi⟩) (C.Q i) := by
  unfold Q
  refine Nat.Coprime.prod_right fun j hj => ?_
  have hlt : j.1 < i := (Finset.mem_filter.mp hj).2
  have hne : C.p ⟨i, hi⟩ ≠ C.p j := fun h => by
    have := congrArg Fin.val (C.hinj h); dsimp at this; omega
  exact ((Nat.coprime_primes (C.hp ⟨i, hi⟩) (C.hp j)).mpr hne).pow_right _

lemma coprime_p_pow_Q {i : ℕ} (hi : i < C.n) (k : ℕ) :
    Nat.Coprime (C.p ⟨i, hi⟩ ^ k) (C.Q i) :=
  (C.coprime_p_Q hi).pow_left k

lemma Q_le_mono {i j : ℕ} (hij : i ≤ j) : C.Q i ≤ C.Q j :=
  Nat.le_of_dvd (C.Q_pos j) (C.Q_dvd_of_le hij)

/-- `D_i = {d ∈ D | d ∣ Q i}`. -/
def D_at (i : ℕ) : Finset ℕ :=
  C.D.filter (fun d => d ∣ C.Q i)

/-- `N_i = D_{i+1} \ D_i`: moduli first exposed at prime `p i`. -/
def N_at (i : ℕ) : Finset ℕ :=
  C.D_at (i + 1) \ C.D_at i

/-- `B_i` as a subset of `ZMod (Q (i + 1))`. -/
noncomputable def B_at (i : ℕ) : Finset (ZMod (C.Q (i + 1))) := by
  classical
  exact (Finset.univ : Finset (ZMod (C.Q (i + 1)))).filter fun z =>
    ∃ d ∈ C.N_at i, (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)]

/-- Check divisibility of `z : ZMod M` congruent to `r` mod `d` when `d ∣ M`. -/
lemma zmod_congr_iff {M d : ℕ} (hdM : d ∣ M) (hM : 0 < M) (z : ZMod M) (r : ℤ) :
    (z.val : ℤ) ≡ r [ZMOD (d : ℤ)] ↔ ∀ m : ℤ, (m : ZMod M) = z → m ≡ r [ZMOD (d : ℤ)] := by
  have : NeZero M := ⟨hM.ne'⟩
  constructor
  · intro h m hm
    have hmod : (m : ℤ) ≡ (z.val : ℤ) [ZMOD (M : ℤ)] := by
      have h1 : ((m : ℤ) : ZMod M) = ((z.val : ℤ) : ZMod M) := by
        simpa [ZMod.natCast_zmod_val] using hm
      exact (ZMod.intCast_eq_intCast_iff m z.val M).mp h1
    exact (hmod.of_dvd (Int.natCast_dvd_natCast.mpr hdM)).trans h
  · intro h; exact h (z.val : ℤ) (by simp)

/-- Cast map from `ZMod (Q (i + 1))` to `ZMod (Q i)`. -/
def castPrev (i : ℕ) : ZMod (C.Q (i + 1)) →+* ZMod (C.Q i) :=
  ZMod.castHom (C.Q_dvd_succ i) (ZMod (C.Q i))

/-- Cast map from `ZMod (Q j)` to `ZMod (Q i)` for `i ≤ j`. -/
def castLe {i j : ℕ} (hij : i ≤ j) : ZMod (C.Q j) →+* ZMod (C.Q i) :=
  ZMod.castHom (C.Q_dvd_of_le hij) (ZMod (C.Q i))

/-- Fiber of `x : ZMod (Q i)` inside `ZMod (Q (i + 1))`. -/
noncomputable def fiber (i : ℕ) (x : ZMod (C.Q i)) : Finset (ZMod (C.Q (i + 1))) := by
  classical
  exact (Finset.univ : Finset (ZMod (C.Q (i + 1)))).filter fun z => C.castPrev i z = x

/-- Cardinality of each fiber is `p_i^{γ_i}`. -/
lemma card_fiber {i : ℕ} (hi : i < C.n) (x : ZMod (C.Q i)) :
    (C.fiber i x).card = C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩ := by
  have : NeZero (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) := ⟨(pow_pos (C.hp ⟨i, hi⟩).pos _).ne'⟩
  let e : ZMod (C.Q (i + 1)) ≃+* ZMod (C.Q i) × ZMod (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) :=
    (ZMod.ringEquivCongr (C.Q_succ hi)).trans
      (ZMod.chineseRemainder (C.coprime_p_pow_Q hi (C.γ ⟨i, hi⟩)).symm)
  have hcast : ∀ z : ZMod (C.Q (i + 1)), C.castPrev i z = (e z).1 := by
    intro z
    have hz : z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) := (ZMod.natCast_zmod_val z).symm
    have h1 : C.castPrev i ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i)) :=
      map_natCast _ _
    have h2 : e ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i) × ZMod (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩)) :=
      map_natCast _ _
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    rw [h1, h2]; rfl
  refine (Finset.card_bij (fun z _ => (e z).2) ?_ ?_ ?_).trans (Finset.card_univ.trans (ZMod.card _))
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ h2
    have h1 : (e z₁).1 = (e z₂).1 := by
      rw [← hcast, ← hcast, (Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2]
    exact e.injective (Prod.ext h1 h2)
  · intro y _
    refine ⟨e.symm (x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcast, e.apply_symm_apply]⟩,
      by rw [e.apply_symm_apply]⟩

/-- Fiber factor size `q_step i = p_i^{γ_i}` (or `1` if `i ≥ n`). -/
def qStep (i : ℕ) : ℕ :=
  if hi : i < C.n then C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩ else 1

lemma qStep_pos (i : ℕ) : 0 < C.qStep i := by
  unfold qStep; split_ifs with hi
  · exact pow_pos (C.hp ⟨i, hi⟩).pos _
  · norm_num

lemma Q_succ_eq_mul_qStep (i : ℕ) : C.Q (i + 1) = C.Q i * C.qStep i := by
  unfold qStep; split_ifs with hi
  · exact C.Q_succ hi
  · rw [mul_one]; unfold Q
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

lemma card_fiber_eq_qStep (i : ℕ) (x : ZMod (C.Q i)) :
    (C.fiber i x).card = C.qStep i := by
  unfold qStep; split_ifs with hi
  · exact C.card_fiber hi x
  · have hQeq : C.Q (i + 1) = C.Q i := by
      have := C.Q_succ_eq_mul_qStep i; unfold qStep at this; rw [dite_eq_right hi, mul_one] at this; exact this
    refine Finset.card_eq_one.mpr ⟨((x.val : ℕ) : ZMod (C.Q (i + 1))), ?_⟩
    ext z; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      have h1 : ((z.val : ℕ) : ZMod (C.Q i)) = x := by
        have hcp : C.castPrev i ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i)) :=
          map_natCast _ _
        rw [show z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) from (ZMod.natCast_zmod_val z).symm, hcp] at hz
        exact hz
      have hzlt : z.val < C.Q i := hQeq ▸ ZMod.val_lt z
      have hval : z.val = x.val := by
        have := congrArg ZMod.val h1
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hzlt] at this
      rw [← ZMod.natCast_zmod_val z, hval]
    · intro hz; subst hz
      have hcp : C.castPrev i ((x.val : ℕ) : ZMod (C.Q (i + 1))) = ((x.val : ℕ) : ZMod (C.Q i)) :=
        map_natCast _ _
      rw [hcp, ZMod.natCast_zmod_val]

/-- Local removed proportion `α i x` on the fiber above `x : ZMod (Q i)`. -/
noncomputable def α (i : ℕ) (x : ZMod (C.Q i)) : ℚ :=
  (((C.fiber i x).filter (fun z => z ∈ C.B_at i)).card : ℚ) / (C.qStep i : ℚ)

lemma α_nonneg (i : ℕ) (x : ZMod (C.Q i)) : 0 ≤ C.α i x := by
  unfold α; positivity

lemma α_le_one (i : ℕ) (x : ZMod (C.Q i)) : C.α i x ≤ 1 := by
  unfold α
  rw [div_le_one (by exact_mod_cast C.qStep_pos i)]
  have hle := Finset.card_le_card (Finset.filter_subset (fun z => z ∈ C.B_at i) (C.fiber i x))
  rw [C.card_fiber_eq_qStep] at hle
  exact_mod_cast hle

lemma δ_nonneg (i : ℕ) : 0 ≤ C.δ i := by
  by_cases hi : i < 3
  · rw [C.hδ_zero i hi]
  · rw [C.hδ_val i (by omega)]; norm_num

lemma δ_le_half (i : ℕ) : C.δ i ≤ 1 / 2 := by
  by_cases hi : i < 3
  · rw [C.hδ_zero i hi]; norm_num
  · rw [C.hδ_val i (by omega)]; norm_num

/-- Distorted probability measure `Pr i : ZMod (Q i) → ℚ`, defined recursively. -/
noncomputable def Pr : (i : ℕ) → ZMod (C.Q i) → ℚ
  | 0, _ => 1
  | i + 1, z =>
      let x := C.castPrev i z
      let a := C.α i x
      let d := C.δ i
      let base := Pr i x / (C.qStep i : ℚ)
      if z ∈ C.B_at i then
        if a ≤ d then 0 else ((a - d) / (a * (1 - d))) * base
      else
        if a ≤ d then (1 / (1 - a)) * base else (1 / (1 - d)) * base

lemma Pr_nonneg : ∀ i (z : ZMod (C.Q i)), 0 ≤ C.Pr i z
  | 0, _ => by simp [Pr]
  | i + 1, z => by
    simp only [Pr]
    have hbase : 0 ≤ C.Pr i (C.castPrev i z) / (C.qStep i : ℚ) :=
      div_nonneg (Pr_nonneg i _) (by exact_mod_cast (C.qStep_pos i).le)
    have hd1 : 0 < 1 - C.δ i := by linarith [C.δ_le_half i]
    by_cases hB : z ∈ C.B_at i
    · rw [ite_eq_left hB]
      by_cases had : C.α i (C.castPrev i z) ≤ C.δ i
      · rw [ite_eq_left had]
      · rw [ite_eq_right had]
        have ha_pos : 0 < C.α i (C.castPrev i z) := lt_of_le_of_lt (C.δ_nonneg i) (lt_of_not_ge had)
        exact mul_nonneg (div_nonneg (by linarith) (mul_pos ha_pos hd1).le) hbase
    · rw [ite_eq_right hB]
      by_cases had : C.α i (C.castPrev i z) ≤ C.δ i
      · rw [ite_eq_left had]
        have ha_lt1 : C.α i (C.castPrev i z) < 1 := by linarith [had, C.δ_le_half i]
        exact mul_nonneg (div_nonneg zero_le_one (by linarith)) hbase
      · rw [ite_eq_right had]
        exact mul_nonneg (div_nonneg zero_le_one hd1.le) hbase

/-- `obs:Qmeas` on each fiber: `∑_{z ∈ fiber i x} Pr (i + 1) z = Pr i x`. -/
lemma sum_fiber_Pr (i : ℕ) (x : ZMod (C.Q i)) :
    ∑ z ∈ C.fiber i x, C.Pr (i + 1) z = C.Pr i x := by
  classical
  let S := (C.fiber i x).filter (fun z => z ∈ C.B_at i)
  let T := (C.fiber i x).filter (fun z => z ∉ C.B_at i)
  have hpart : C.fiber i x = S ∪ T := by
    ext z; simp only [S, T, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hScard : (S.card : ℚ) = C.α i x * (C.qStep i : ℚ) := by
    have hq : (C.qStep i : ℚ) ≠ 0 := by exact_mod_cast (C.qStep_pos i).ne'
    have : C.α i x = (S.card : ℚ) / (C.qStep i : ℚ) := rfl
    rw [this, div_mul_cancel₀ _ hq]
  have hTcard : (T.card : ℚ) = (1 - C.α i x) * (C.qStep i : ℚ) := by
    have hsum : S.card + T.card = (C.fiber i x).card := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    have hsumq : (S.card : ℚ) + (T.card : ℚ) = (C.qStep i : ℚ) := by
      rw [C.card_fiber_eq_qStep] at hsum; exact_mod_cast hsum
    linarith [hScard]
  rw [hpart, Finset.sum_union hdisj]
  have hq_ne : (C.qStep i : ℚ) ≠ 0 := by exact_mod_cast (C.qStep_pos i).ne'
  have hd_ne : 1 - C.δ i ≠ 0 := by linarith [C.δ_le_half i]
  by_cases had : C.α i x ≤ C.δ i
  · have hSsum : ∑ z ∈ S, C.Pr (i + 1) z = 0 :=
      Finset.sum_eq_zero fun z hz => by
        have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
        have hcx : C.castPrev i z = x := (Finset.mem_filter.mp hfx).2
        simp [Pr, hcx, hB, had]
    have hTsum : ∑ z ∈ T, C.Pr (i + 1) z =
        (T.card : ℚ) * ((1 / (1 - C.α i x)) * (C.Pr i x / (C.qStep i : ℚ))) := by
      rw [show ∑ z ∈ T, C.Pr (i + 1) z =
          ∑ _z ∈ T, ((1 / (1 - C.α i x)) * (C.Pr i x / (C.qStep i : ℚ))) from
        Finset.sum_congr rfl fun z hz => by
          have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
          have hcx : C.castPrev i z = x := (Finset.mem_filter.mp hfx).2
          simp [Pr, hcx, hB, had],
        Finset.sum_const, nsmul_eq_mul]
    have ha_ne : 1 - C.α i x ≠ 0 := by linarith [had, C.δ_le_half i]
    rw [hSsum, zero_add, hTsum, hTcard]
    field_simp [hq_ne, ha_ne]
  · have ha_pos : C.α i x ≠ 0 := by
      have : 0 < C.α i x := lt_of_le_of_lt (C.δ_nonneg i) (lt_of_not_ge had)
      linarith
    have hSsum : ∑ z ∈ S, C.Pr (i + 1) z =
        (S.card : ℚ) * (((C.α i x - C.δ i) / (C.α i x * (1 - C.δ i))) * (C.Pr i x / (C.qStep i : ℚ))) := by
      rw [show ∑ z ∈ S, C.Pr (i + 1) z =
          ∑ _z ∈ S, (((C.α i x - C.δ i) / (C.α i x * (1 - C.δ i))) * (C.Pr i x / (C.qStep i : ℚ))) from
        Finset.sum_congr rfl fun z hz => by
          have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
          have hcx : C.castPrev i z = x := (Finset.mem_filter.mp hfx).2
          simp [Pr, hcx, hB, had],
        Finset.sum_const, nsmul_eq_mul]
    have hTsum : ∑ z ∈ T, C.Pr (i + 1) z =
        (T.card : ℚ) * ((1 / (1 - C.δ i)) * (C.Pr i x / (C.qStep i : ℚ))) := by
      rw [show ∑ z ∈ T, C.Pr (i + 1) z =
          ∑ _z ∈ T, ((1 / (1 - C.δ i)) * (C.Pr i x / (C.qStep i : ℚ))) from
        Finset.sum_congr rfl fun z hz => by
          have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
          have hcx : C.castPrev i z = x := (Finset.mem_filter.mp hfx).2
          simp [Pr, hcx, hB, had],
        Finset.sum_const, nsmul_eq_mul]
    rw [hSsum, hTsum, hScard, hTcard]
    field_simp [hq_ne, ha_pos, hd_ne]; ring

/-- Total mass of `Pr i` is `1`. -/
lemma sum_Pr_one : ∀ i, ∑ z : ZMod (C.Q i), C.Pr i z = 1
  | 0 => by
    have : Unique (ZMod (C.Q 0)) := by rw [C.Q_zero]; infer_instance
    simp [Pr]
  | i + 1 => by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod (C.Q (i + 1)))))
      (t := (Finset.univ : Finset (ZMod (C.Q i)))) (g := C.castPrev i) (f := C.Pr (i + 1))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    have heq : ∑ x : ZMod (C.Q i), ∑ z ∈ Finset.univ.filter (fun z => C.castPrev i z = x),
        C.Pr (i + 1) z = ∑ x : ZMod (C.Q i), C.Pr i x :=
      Finset.sum_congr rfl fun x _ => C.sum_fiber_Pr i x
    rw [heq]; exact sum_Pr_one i

/-- Sum over preimage of a `Q_i`-measurable set is preserved under `Pr_j` for all `j ≥ i`. -/
lemma sum_preimage_Pr_eq {i j : ℕ} (hij : i ≤ j) (S : Finset (ZMod (C.Q i))) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod (C.Q j) => C.castLe hij z ∈ S), C.Pr j z =
      ∑ x ∈ S, C.Pr i x := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    have hid : ∀ z : ZMod (C.Q 0), C.castLe le_rfl z = z := fun z => by
      rw [show z = ((z.val : ℕ) : ZMod (C.Q 0)) from (ZMod.natCast_zmod_val z).symm]; simp [castLe]
    simp [hid]
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq
      have hid : ∀ z : ZMod (C.Q (j + 1)), C.castLe le_rfl z = z := fun z => by
        rw [show z = ((z.val : ℕ) : ZMod (C.Q (j + 1))) from (ZMod.natCast_zmod_val z).symm]; simp [castLe]
      simp [hid]
    · have hij' : i ≤ j := by omega
      let S' : Finset (ZMod (C.Q j)) := Finset.univ.filter fun y => C.castLe hij' y ∈ S
      have hcomp : ∀ z : ZMod (C.Q (j + 1)), C.castLe hij z = C.castLe hij' (C.castPrev j z) := by
        intro z
        have hz : z = ((z.val : ℕ) : ZMod (C.Q (j + 1))) := (ZMod.natCast_zmod_val z).symm
        conv_lhs => rw [hz]
        conv_rhs => rw [hz]
        rw [show C.castLe hij ((z.val : ℕ) : ZMod (C.Q (j + 1))) = ((z.val : ℕ) : ZMod (C.Q i)) from map_natCast _ _,
          show C.castPrev j ((z.val : ℕ) : ZMod (C.Q (j + 1))) = ((z.val : ℕ) : ZMod (C.Q j)) from map_natCast _ _,
          show C.castLe hij' ((z.val : ℕ) : ZMod (C.Q j)) = ((z.val : ℕ) : ZMod (C.Q i)) from map_natCast _ _]
      have hfilt : Finset.univ.filter (fun z : ZMod (C.Q (j + 1)) => C.castLe hij z ∈ S) =
          Finset.univ.filter (fun z : ZMod (C.Q (j + 1)) => C.castPrev j z ∈ S') := by
        ext z; simp [S', hcomp]
      rw [hfilt]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z : ZMod (C.Q (j + 1)) => C.castPrev j z ∈ S'))
        (t := S') (g := C.castPrev j) (f := C.Pr (j + 1))
        (fun _ hz => (Finset.mem_filter.mp hz).2)
      rw [← hfib]
      have hstep : ∑ y ∈ S', ∑ z ∈ (Finset.univ.filter fun z => C.castPrev j z ∈ S').filter
            (fun z => C.castPrev j z = y), C.Pr (j + 1) z = ∑ y ∈ S', C.Pr j y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hfeq : (Finset.univ.filter fun z => C.castPrev j z ∈ S').filter
            (fun z => C.castPrev j z = y) = C.fiber j y := by
          ext z; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hy, h⟩⟩
        rw [hfeq]; exact C.sum_fiber_Pr j y
      rw [hstep]; exact ih hij'

/-- Pointwise dominance (`obs:probs`): `Pr (i + 1) z ≤ Pr i (castPrev z) / ((1 - δ i) * qStep i)`. -/
lemma Pr_succ_le_div (i : ℕ) (z : ZMod (C.Q (i + 1))) :
    C.Pr (i + 1) z ≤ (1 / (1 - C.δ i)) * (C.Pr i (C.castPrev i z) / (C.qStep i : ℚ)) := by
  simp only [Pr]
  have hbase : 0 ≤ C.Pr i (C.castPrev i z) / (C.qStep i : ℚ) :=
    div_nonneg (C.Pr_nonneg i _) (by exact_mod_cast (C.qStep_pos i).le)
  have hd1 : 0 < 1 - C.δ i := by linarith [C.δ_le_half i]
  by_cases hB : z ∈ C.B_at i
  · rw [ite_eq_left hB]
    by_cases had : C.α i (C.castPrev i z) ≤ C.δ i
    · rw [ite_eq_left had]; exact mul_nonneg (div_nonneg zero_le_one hd1.le) hbase
    · rw [ite_eq_right had]
      have ha_pos : 0 < C.α i (C.castPrev i z) := lt_of_le_of_lt (C.δ_nonneg i) (lt_of_not_ge had)
      have hcoeff : (C.α i (C.castPrev i z) - C.δ i) / (C.α i (C.castPrev i z) * (1 - C.δ i)) ≤
          1 / (1 - C.δ i) := by
        rw [div_le_div_iff₀ (mul_pos ha_pos hd1) hd1]
        nlinarith [C.δ_nonneg i]
      exact mul_le_mul_of_nonneg_right hcoeff hbase
  · rw [ite_eq_right hB]
    by_cases had : C.α i (C.castPrev i z) ≤ C.δ i
    · rw [ite_eq_left had]
      have hcoeff : 1 / (1 - C.α i (C.castPrev i z)) ≤ 1 / (1 - C.δ i) :=
        one_div_le_one_div_of_le hd1 (by linarith)
      exact mul_le_mul_of_nonneg_right hcoeff hbase
    · rw [ite_eq_right had]

/-- Dominance on `B_i` (`obs:probs`): `Pr (i + 1) z ≤ Pr i (castPrev z) / qStep i` for `z ∈ B_i`. -/
lemma Pr_succ_le_of_mem_B {i : ℕ} {z : ZMod (C.Q (i + 1))} (hz : z ∈ C.B_at i) :
    C.Pr (i + 1) z ≤ C.Pr i (C.castPrev i z) / (C.qStep i : ℚ) := by
  simp only [Pr, hz, ↓reduceIte]
  have hbase : 0 ≤ C.Pr i (C.castPrev i z) / (C.qStep i : ℚ) :=
    div_nonneg (C.Pr_nonneg i _) (by exact_mod_cast (C.qStep_pos i).le)
  have hd1 : 0 < 1 - C.δ i := by linarith [C.δ_le_half i]
  by_cases had : C.α i (C.castPrev i z) ≤ C.δ i
  · rw [ite_eq_left had]; exact hbase
  · rw [ite_eq_right had]
    have ha_pos : 0 < C.α i (C.castPrev i z) := lt_of_le_of_lt (C.δ_nonneg i) (lt_of_not_ge had)
    have ha_le1 : C.α i (C.castPrev i z) ≤ 1 := C.α_le_one i _
    have hcoeff : (C.α i (C.castPrev i z) - C.δ i) / (C.α i (C.castPrev i z) * (1 - C.δ i)) ≤ 1 := by
      rw [div_le_one (mul_pos ha_pos hd1)]
      nlinarith [C.δ_nonneg i]
    exact (mul_le_mul_of_nonneg_right hcoeff hbase).trans_eq (one_mul _)

/-- Weight function `ν(d) = ∏_{j < n, p_j ∣ d} 1 / (1 - δ_j)`. -/
def ν (d : ℕ) : ℚ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin C.n => C.p j ∣ d), (1 / (1 - C.δ j.1))

lemma ν_pos (d : ℕ) : 0 < C.ν d :=
  Finset.prod_pos fun j _ => div_pos zero_lt_one (by linarith [C.δ_le_half j.1])

lemma ν_one : C.ν 1 = 1 := by
  unfold ν
  have : Finset.univ.filter (fun j : Fin C.n => C.p j ∣ 1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ h => (C.hp j).not_dvd_one h
  rw [this, Finset.prod_empty]

lemma ν_gcd_Q_zero (d : ℕ) : C.ν (Nat.gcd d (C.Q 0)) = 1 := by
  rw [C.Q_zero, Nat.gcd_one_right, C.ν_one]

lemma ν_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) : C.ν (a * b) = C.ν a * C.ν b := by
  unfold ν
  have hunion : Finset.univ.filter (fun j : Fin C.n => C.p j ∣ a * b) =
      Finset.univ.filter (fun j : Fin C.n => C.p j ∣ a) ∪
      Finset.univ.filter (fun j : Fin C.n => C.p j ∣ b) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact (C.hp j).dvd_mul
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin C.n => C.p j ∣ a))
      (Finset.univ.filter (fun j : Fin C.n => C.p j ∣ b)) :=
    Finset.disjoint_left.mpr fun j ha hb =>
      (C.hp j).not_dvd_one (hab ▸ Nat.dvd_gcd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  rw [hunion, Finset.prod_union hdisj]

lemma ν_gcd_Q_succ {i d : ℕ} (hi : i < C.n) (hdQ : d ∣ C.Q C.n) :
    C.ν (Nat.gcd d (C.Q (i + 1))) =
      if C.p ⟨i, hi⟩ ∣ d then (1 / (1 - C.δ i)) * C.ν (Nat.gcd d (C.Q i))
      else C.ν (Nat.gcd d (C.Q i)) := by
  have hcop : Nat.Coprime (C.Q i) (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) := (C.coprime_p_pow_Q hi _).symm
  have hgd : Nat.gcd d (C.Q i * C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) =
      Nat.gcd d (C.Q i) * Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) :=
    Nat.Coprime.gcd_mul d hcop
  have hgc : Nat.Coprime (Nat.gcd d (C.Q i)) (Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩)) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
  rw [C.Q_succ hi, hgd, C.ν_mul_of_coprime hgc]
  by_cases hp : C.p ⟨i, hi⟩ ∣ d
  · rw [ite_eq_left hp]
    have hγpos : 1 ≤ C.γ ⟨i, hi⟩ := by
      by_contra h0; push Not at h0
      have hγ0 : C.γ ⟨i, hi⟩ = 0 := by omega
      have hnot : ¬ C.p ⟨i, hi⟩ ∣ C.Q C.n := by
        rw [C.Q_n_eq]
        intro hdvd
        have hfin_dvd : ∀ s : Finset (Fin C.n), C.p ⟨i, hi⟩ ∣ ∏ k ∈ s, C.p k ^ C.γ k →
            ∃ j ∈ s, C.p ⟨i, hi⟩ ∣ C.p j ^ C.γ j := fun s => by
          induction s using Finset.induction_on with
          | empty => intro h; exact absurd h (C.hp ⟨i, hi⟩).not_dvd_one
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            intro h
            rcases (C.hp ⟨i, hi⟩).dvd_mul.mp h with h1 | h2
            · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
            · obtain ⟨j, hj, hjd⟩ := ih h2
              exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
        obtain ⟨j, _, hj⟩ := hfin_dvd Finset.univ hdvd
        have heq := (Nat.prime_dvd_prime_iff_eq (C.hp ⟨i, hi⟩) (C.hp j)).mp
          ((C.hp ⟨i, hi⟩).dvd_of_dvd_pow hj)
        have hji : j = ⟨i, hi⟩ := C.hinj heq.symm
        subst hji; rw [hγ0, pow_zero] at hj
        exact (C.hp _).not_dvd_one hj
      exact hnot (dvd_trans hp hdQ)
    have hpd : C.p ⟨i, hi⟩ ∣ Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) :=
      Nat.dvd_gcd hp (dvd_pow_self _ (by omega))
    have hνp : C.ν (Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩)) = 1 / (1 - C.δ i) := by
      unfold ν
      have hset : Finset.univ.filter (fun j : Fin C.n =>
          C.p j ∣ Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩)) = {⟨i, hi⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hj
          have hdvd : C.p j ∣ C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩ := dvd_trans hj (Nat.gcd_dvd_right _ _)
          have heq := (Nat.prime_dvd_prime_iff_eq (C.hp j) (C.hp ⟨i, hi⟩)).mp
            ((C.hp j).dvd_of_dvd_pow hdvd)
          exact C.hinj heq
        · intro hj; subst hj; exact hpd
      rw [hset, Finset.prod_singleton]
    rw [hνp, mul_comm]
  · rw [ite_eq_right hp]
    have hgcd1 : Nat.gcd d (C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩) = 1 :=
      ((C.hp ⟨i, hi⟩).coprime_iff_not_dvd.mpr hp).symm.pow_right _
    rw [hgcd1, C.ν_one, mul_one]

/-- `lem:AP` (`BBMST22`): For every `i ≤ n`, `d ∣ Q n`, and residue `b : ℤ`,
`Pr_i ({z | z ≡ b [MOD gcd(d, Q i)]}) ≤ ν(gcd(d, Q i)) / gcd(d, Q i)`. -/
lemma Pr_AP_le : ∀ (i : ℕ), i ≤ C.n → ∀ (d : ℕ), d ∣ C.Q C.n → ∀ (b : ℤ),
    let m := Nat.gcd d (C.Q i)
    (∑ z ∈ (Finset.univ : Finset (ZMod (C.Q i))).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (m : ℤ)]),
      C.Pr i z) ≤ C.ν m / (m : ℚ)
  | 0, _, d, _, b => by
    have : Unique (ZMod (C.Q 0)) := by rw [C.Q_zero]; infer_instance
    simp only [C.Q_zero, Nat.gcd_one_right, C.ν_one, Nat.cast_one, div_one]
    exact (Finset.sum_le_univ_sum_of_nonneg (C.Pr_nonneg 0)).trans_eq (C.sum_Pr_one 0)
  | i + 1, hi, d, hdQ, b => by
    have hi_lt : i < C.n := by omega
    let m₀ := Nat.gcd d (C.Q i)
    let m₁ := Nat.gcd d (C.Q (i + 1))
    let q := C.p ⟨i, hi_lt⟩ ^ C.γ ⟨i, hi_lt⟩
    let s := Nat.gcd d q
    have hcop_ms : Nat.Coprime m₀ s :=
      ((C.coprime_p_pow_Q hi_lt _).symm).coprime_dvd_left (Nat.gcd_dvd_right _ _)
        |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hm₁_eq : m₁ = m₀ * s := by
      show Nat.gcd d (C.Q (i + 1)) = Nat.gcd d (C.Q i) * Nat.gcd d q
      rw [C.Q_succ hi_lt]
      exact Nat.Coprime.gcd_mul d (C.coprime_p_pow_Q hi_lt _).symm
    have hs_dvd_q : s ∣ q := Nat.gcd_dvd_right _ _
    have hm₀_dvd_Q : m₀ ∣ C.Q i := Nat.gcd_dvd_right _ _
    have hfib_card : ∀ x : ZMod (C.Q i),
        ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)])).card = q / s := by
      intro x
      have : NeZero q := ⟨(pow_pos (C.hp ⟨i, hi_lt⟩).pos _).ne'⟩
      have : NeZero s := ⟨(Nat.gcd_pos_of_pos_right d (pow_pos (C.hp ⟨i, hi_lt⟩).pos _)).ne'⟩
      let e : ZMod (C.Q (i + 1)) ≃+* ZMod (C.Q i) × ZMod q :=
        (ZMod.ringEquivCongr (C.Q_succ hi_lt)).trans
          (ZMod.chineseRemainder (C.coprime_p_pow_Q hi_lt _).symm)
      have hcast1 : ∀ z, C.castPrev i z = (e z).1 := fun z => by
        have hz : z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) := (ZMod.natCast_zmod_val z).symm
        conv_lhs => rw [hz]
        conv_rhs => rw [hz]
        rw [show C.castPrev i ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i)) from map_natCast _ _,
          show e ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i) × ZMod q) from map_natCast _ _]; rfl
      have hmod2 : ∀ z : ZMod (C.Q (i + 1)),
          (z.val : ℤ) ≡ b [ZMOD (s : ℤ)] ↔ (((e z).2).val : ℤ) ≡ b [ZMOD (s : ℤ)] := by
        intro z
        have h1 : (((e z).2).val : ℤ) ≡ (z.val : ℤ) [ZMOD (q : ℤ)] := by
          have hz : z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) := (ZMod.natCast_zmod_val z).symm
          have h2 : (e z).2 = ((z.val : ℕ) : ZMod q) := by
            conv_lhs => rw [hz]
            rw [show e ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i) × ZMod q) from map_natCast _ _]; rfl
          rw [← ZMod.natCast_zmod_val (e z).2] at h2
          exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ q).mp h2)
        have h2 := h1.of_dvd (Int.natCast_dvd_natCast.mpr hs_dvd_q)
        exact ⟨fun hz => h2.trans hz, fun he => h2.symm.trans he⟩
      let T : Finset (ZMod q) := Finset.univ.filter fun y => (y.val : ℤ) ≡ b [ZMOD (s : ℤ)]
      have hbij : ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)])).card = T.card := by
        refine Finset.card_bij (fun z _ => (e z).2) ?_ ?_ ?_
        · intro z hz
          have ⟨_, hmod⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmod2 z).mp hmod⟩
        · intro z₁ hz₁ z₂ hz₂ h2
          have h1 : (e z₁).1 = (e z₂).1 := by
            rw [← hcast1, ← hcast1, (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2]
          exact e.injective (Prod.ext h1 h2)
        · intro y hy
          refine ⟨e.symm (x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hcast1, e.apply_symm_apply]⟩,
            (hmod2 _).mpr (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)⟩,
            by rw [e.apply_symm_apply]⟩
      rw [hbij]
      -- |{y ∈ ZMod q | y ≡ b [MOD s]}| = q / s since s ∣ q
      let r₀ : ℕ := (b % (s : ℤ)).toNat
      have hs_pos : 0 < s := Nat.gcd_pos_of_pos_right d (pow_pos (C.hp ⟨i, hi_lt⟩).pos _)
      have hr₀_lt : r₀ < s := by
        have h1 := Int.emod_lt_of_pos b (by exact_mod_cast hs_pos : (0 : ℤ) < s)
        have h2 := Int.emod_nonneg b (by exact_mod_cast hs_pos.ne' : (s : ℤ) ≠ 0)
        omega
      have hr₀_eq : (r₀ : ℤ) = b % (s : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by exact_mod_cast hs_pos.ne'))
      refine (Finset.card_bij (fun (t : Fin (q / s)) _ => ((r₀ + t.1 * s : ℕ) : ZMod q))
        ?_ ?_ ?_).symm.trans (Finset.card_univ.trans (Fintype.card_fin _))
      · intro t _
        have hlt : r₀ + t.1 * s < q := by
          have ht : (t.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t.2
          rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        change ((r₀ + t.1 * s : ℕ) : ℤ) % (s : ℤ) = b % (s : ℤ)
        push_cast; rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg r₀)
          (by exact_mod_cast hr₀_lt), hr₀_eq]
      · intro t₁ _ t₂ _ h
        have hlt1 : r₀ + t₁.1 * s < q := by
          have ht : (t₁.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t₁.2
          rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
        have hlt2 : r₀ + t₂.1 * s < q := by
          have ht : (t₂.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t₂.2
          rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
        have hval := congrArg ZMod.val h
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hval
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos (by omega))
      · intro y hy
        have hmod := (Finset.mem_filter.mp hy).2
        have hy_mod : y.val % s = r₀ := by
          have : (y.val : ℤ) % (s : ℤ) = b % (s : ℤ) := hmod
          rw [← hr₀_eq] at this
          have hnat := congrArg Int.toNat this
          have h1 : ((y.val : ℤ) % (s : ℤ)).toNat = y.val % s := by
            rw [← Int.natCast_emod, Int.toNat_natCast]
          rw [h1] at hnat; exact hnat
        have hdiv_lt : y.val / s < q / s := by
          have hylt : y.val < q := ZMod.val_lt y
          have heq := Nat.div_add_mod y.val s
          have hqs := Nat.div_mul_cancel hs_dvd_q
          nlinarith
        refine ⟨⟨y.val / s, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
        have heq : r₀ + (y.val / s) * s = y.val := by
          have := Nat.div_add_mod y.val s; rw [hy_mod] at this; linarith
        rw [heq, ZMod.natCast_zmod_val]
    have hsplit_set : (Finset.univ : Finset (ZMod (C.Q (i + 1)))).filter
          (fun z => (z.val : ℤ) ≡ b [ZMOD (m₁ : ℤ)]) =
        ((Finset.univ : Finset (ZMod (C.Q i))).filter
          (fun x => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)])).biUnion
          (fun x => (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)])) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
      constructor
      · intro hz
        refine ⟨C.castPrev i z, ?_, rfl, hz.of_dvd (Int.natCast_dvd_natCast.mpr (hm₁_eq ▸ dvd_mul_left _ _))⟩
        have hcz : ((C.castPrev i z).val : ℤ) ≡ (z.val : ℤ) [ZMOD (C.Q i : ℤ)] := by
          have hcp : C.castPrev i z = ((z.val : ℕ) : ZMod (C.Q i)) := by
            conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) from (ZMod.natCast_zmod_val z).symm]
            exact map_natCast _ _
          rw [← ZMod.natCast_zmod_val (C.castPrev i z)] at hcp
          exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcp)
        exact (hcz.of_dvd (Int.natCast_dvd_natCast.mpr hm₀_dvd_Q)).trans
          (hz.of_dvd (Int.natCast_dvd_natCast.mpr (hm₁_eq ▸ dvd_mul_right _ _)))
      · rintro ⟨x, hx, hcx, hs⟩
        have hcz : ((x.val : ℤ)) ≡ (z.val : ℤ) [ZMOD (C.Q i : ℤ)] := by
          have hcp : x = ((z.val : ℕ) : ZMod (C.Q i)) := by
            rw [← hcx]
            conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) from (ZMod.natCast_zmod_val z).symm]
            exact map_natCast _ _
          rw [← ZMod.natCast_zmod_val x] at hcp
          exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcp)
        have hm0 : (z.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)] :=
          (hcz.symm.of_dvd (Int.natCast_dvd_natCast.mpr hm₀_dvd_Q)).trans hx
        rw [hm₁_eq]
        exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop_ms)).mp ⟨hm0, hs⟩
    have hdisj : Set.PairwiseDisjoint
        (((Finset.univ : Finset (ZMod (C.Q i))).filter fun x => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)]) : Set (ZMod (C.Q i)))
        (fun x => (C.fiber i x).filter fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)]) := by
      intro x₁ _ x₂ _ hne
      exact Finset.disjoint_left.mpr fun z h1 h2 =>
        hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
             (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
    dsimp only
    rw [show Nat.gcd d (C.Q (i + 1)) = m₁ from rfl, hsplit_set, Finset.sum_biUnion hdisj]
    have hih := Pr_AP_le i (by omega) d hdQ b
    have hq_eq : C.qStep i = q := by unfold qStep; exact dite_eq_left hi_lt
    have hs_pos : (0 : ℚ) < (s : ℚ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right d (pow_pos (C.hp ⟨i, hi_lt⟩).pos _)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast pow_pos (C.hp ⟨i, hi_lt⟩).pos _
    have hm₀_pos : (0 : ℚ) < (m₀ : ℚ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right d (C.Q_pos i)
    have hqdiv : ((q / s : ℕ) : ℚ) / (q : ℚ) = 1 / (s : ℚ) := by
      have : ((q / s : ℕ) : ℚ) * (s : ℚ) = (q : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hs_dvd_q
      field_simp [hs_pos.ne', hq_pos.ne']; linarith
    have hstep_sum : (∑ x ∈ Finset.univ.filter (fun x : ZMod (C.Q i) => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)]),
        ∑ z ∈ (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)]), C.Pr (i + 1) z) ≤
        (1 / (1 - C.δ i)) * ((1 / (s : ℚ)) * (C.ν m₀ / (m₀ : ℚ))) := by
      calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : ZMod (C.Q i) => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)]),
              ∑ _z ∈ (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ b [ZMOD (s : ℤ)]),
                ((1 / (1 - C.δ i)) * (C.Pr i x / (q : ℚ))) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z hz => by
              have hcx := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
              simpa [hcx, hq_eq] using C.Pr_succ_le_div i z
        _ = (1 / (1 - C.δ i)) * ((1 / (s : ℚ)) *
              ∑ x ∈ Finset.univ.filter (fun x : ZMod (C.Q i) => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)]),
                C.Pr i x) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, hfib_card x]
            rw [show ((q / s : ℕ) : ℚ) * ((1 / (1 - C.δ i)) * (C.Pr i x / (q : ℚ))) =
                (1 / (1 - C.δ i)) * ((((q / s : ℕ) : ℚ) / (q : ℚ)) * C.Pr i x) by ring, hqdiv]
        _ ≤ (1 / (1 - C.δ i)) * ((1 / (s : ℚ)) * (C.ν m₀ / (m₀ : ℚ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih (by positivity))
              (div_nonneg zero_le_one (by linarith [C.δ_le_half i]))
    have hν_eq : C.ν m₁ = (if C.p ⟨i, hi_lt⟩ ∣ d then (1 / (1 - C.δ i)) else 1) * C.ν m₀ := by
      have := C.ν_gcd_Q_succ hi_lt hdQ; split_ifs at this ⊢ <;> linarith
    by_cases hp : C.p ⟨i, hi_lt⟩ ∣ d
    · rw [hν_eq, ite_eq_left hp]
      refine hstep_sum.trans_eq ?_
      rw [hm₁_eq]; push_cast; ring
    · have hs1 : s = 1 := ((C.hp ⟨i, hi_lt⟩).coprime_iff_not_dvd.mpr hp).symm.pow_right _
      have hm_eq : m₁ = m₀ := by rw [hm₁_eq, hs1, mul_one]
      have hfilt_eq : Finset.univ.filter (fun z : ZMod (C.Q (i + 1)) => (z.val : ℤ) ≡ b [ZMOD (m₁ : ℤ)]) =
          Finset.univ.filter (fun z : ZMod (C.Q (i + 1)) =>
            C.castPrev i z ∈ Finset.univ.filter (fun x : ZMod (C.Q i) => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)])) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm_eq]
        have hcz : ((C.castPrev i z).val : ℤ) ≡ (z.val : ℤ) [ZMOD (C.Q i : ℤ)] := by
          have hcp : C.castPrev i z = ((z.val : ℕ) : ZMod (C.Q i)) := by
            conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) from (ZMod.natCast_zmod_val z).symm]
            exact map_natCast _ _
          rw [← ZMod.natCast_zmod_val (C.castPrev i z)] at hcp
          exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcp)
        have h0 := hcz.of_dvd (Int.natCast_dvd_natCast.mpr hm₀_dvd_Q)
        exact ⟨fun h => h0.trans h, fun h => h0.symm.trans h⟩
      rw [← Finset.sum_biUnion hdisj, ← hsplit_set, hfilt_eq]
      have hpres := C.sum_preimage_Pr_eq (show i ≤ i + 1 by omega)
        (Finset.univ.filter (fun x : ZMod (C.Q i) => (x.val : ℤ) ≡ b [ZMOD (m₀ : ℤ)]))
      have hce : ∀ z : ZMod (C.Q (i + 1)), C.castLe (show i ≤ i + 1 by omega) z = C.castPrev i z := fun _ => rfl
      simp_rw [← hce]
      rw [hpres]
      simpa [hm_eq] using hih

/-- `lem:B_i` (`BBMST22`): First and second moment bounds on `Pr_{i+1}(B_i)`. -/
lemma Pr_B_le_first_moment (i : ℕ) :
    ∑ z ∈ C.B_at i, C.Pr (i + 1) z ≤ ∑ x : ZMod (C.Q i), C.α i x * C.Pr i x := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := C.B_at i)
    (t := (Finset.univ : Finset (ZMod (C.Q i)))) (g := C.castPrev i) (f := C.Pr (i + 1))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfeq : (C.B_at i).filter (fun z => C.castPrev i z = x) =
      (C.fiber i x).filter (fun z => z ∈ C.B_at i) := by
    ext z; simp [fiber, and_comm]
  rw [hfeq]
  calc ∑ z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i), C.Pr (i + 1) z
      ≤ ∑ _z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i), (C.Pr i x / (C.qStep i : ℚ)) :=
        Finset.sum_le_sum fun z hz => by
          have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
          have hcx := (Finset.mem_filter.mp hfx).2
          simpa [hcx] using C.Pr_succ_le_of_mem_B hB
    _ = C.α i x * C.Pr i x := by
        rw [Finset.sum_const, nsmul_eq_mul]; unfold α; ring

lemma Pr_B_le_second_moment {i : ℕ} (hi : 3 ≤ i) :
    ∑ z ∈ C.B_at i, C.Pr (i + 1) z ≤
      (4 / 3 : ℚ) * ∑ x : ZMod (C.Q i), (C.α i x) ^ 2 * C.Pr i x := by
  have hd : C.δ i = 1 / 4 := C.hδ_val i hi
  have hfib := Finset.sum_fiberwise_of_maps_to (s := C.B_at i)
    (t := (Finset.univ : Finset (ZMod (C.Q i)))) (g := C.castPrev i) (f := C.Pr (i + 1))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfeq : (C.B_at i).filter (fun z => C.castPrev i z = x) =
      (C.fiber i x).filter (fun z => z ∈ C.B_at i) := by
    ext z; simp [fiber, and_comm]
  rw [hfeq]
  have hq_pos : (0 : ℚ) < (C.qStep i : ℚ) := by exact_mod_cast C.qStep_pos i
  by_cases had : C.α i x ≤ 1 / 4
  · have h0 : ∑ z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i), C.Pr (i + 1) z = 0 :=
      Finset.sum_eq_zero fun z hz => by
        have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
        have hcx := (Finset.mem_filter.mp hfx).2
        simp only [Pr, hcx, hB, hd, ↓reduceIte, had]
    rw [h0]; exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (C.Pr_nonneg i x))
  · have ha_pos : 0 < C.α i x := by linarith
    have hval : ∑ z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i), C.Pr (i + 1) z =
        (4 / 3 : ℚ) * (C.α i x - 1 / 4) * C.Pr i x := by
      have hcon : ∑ z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i), C.Pr (i + 1) z =
          ∑ _z ∈ (C.fiber i x).filter (fun z => z ∈ C.B_at i),
            (((C.α i x - 1 / 4) / (C.α i x * (3 / 4))) * (C.Pr i x / (C.qStep i : ℚ))) :=
        Finset.sum_congr rfl fun z hz => by
          have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
          have hcx := (Finset.mem_filter.mp hfx).2
          simp only [Pr, hcx, hB, hd, ↓reduceIte, had]; norm_num
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      have hcard : (((C.fiber i x).filter (fun z => z ∈ C.B_at i)).card : ℚ) =
          C.α i x * (C.qStep i : ℚ) := by unfold α; field_simp [hq_pos.ne']
      rw [hcard]; field_simp [ha_pos.ne', hq_pos.ne']
    rw [hval]
    have hquad : C.α i x - 1 / 4 ≤ (C.α i x) ^ 2 := by nlinarith [sq_nonneg (C.α i x - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by norm_num : (0 : ℚ) ≤ 4 / 3))
      (C.Pr_nonneg i x)
    linarith

/-- Pointwise bound on `α i x` via union bound over `d = m * p_i^j ∈ N_i`. -/
lemma α_le_sum_N_at {i : ℕ} (hi : i < C.n) (x : ZMod (C.Q i)) :
    C.α i x ≤ ∑ d ∈ C.N_at i,
      if (x.val : ℤ) ≡ C.res d [ZMOD (Nat.gcd d (C.Q i) : ℤ)]
      then (1 : ℚ) / (d / Nat.gcd d (C.Q i) : ℕ)
      else 0 := by
  let q := C.p ⟨i, hi⟩ ^ C.γ ⟨i, hi⟩
  have hq_eq : C.qStep i = q := by unfold qStep; exact dite_eq_left hi
  have hq_pos : 0 < q := pow_pos (C.hp ⟨i, hi⟩).pos _
  have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
  have hcard_le : ((C.fiber i x).filter (fun z => z ∈ C.B_at i)).card ≤
      ∑ d ∈ C.N_at i, ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card := by
    have hsub : (C.fiber i x).filter (fun z => z ∈ C.B_at i) ⊆
        (C.N_at i).biUnion (fun d => (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])) := by
      intro z hz
      have ⟨hfx, hB⟩ := Finset.mem_filter.mp hz
      obtain ⟨d, hd, hmod⟩ := (by simpa only [B_at, Finset.mem_filter, Finset.mem_univ, true_and] using hB)
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hfx, hmod⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm : ∀ d ∈ C.N_at i,
      (((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card : ℚ) / (q : ℚ) ≤
      if (x.val : ℤ) ≡ C.res d [ZMOD (Nat.gcd d (C.Q i) : ℤ)]
      then (1 : ℚ) / (d / Nat.gcd d (C.Q i) : ℕ)
      else 0 := by
    intro d hd
    have hdQ1 : d ∣ C.Q (i + 1) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
    let m := Nat.gcd d (C.Q i)
    let s := Nat.gcd d q
    have hcop_ms : Nat.Coprime m s :=
      ((C.coprime_p_pow_Q hi _).symm).coprime_dvd_left (Nat.gcd_dvd_right _ _)
        |>.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hd_eq : d = m * s := by
      have h1 : Nat.gcd d (C.Q (i + 1)) = d := Nat.gcd_eq_left hdQ1
      rw [C.Q_succ hi] at h1
      rw [← h1]; exact Nat.Coprime.gcd_mul d (C.coprime_p_pow_Q hi _).symm
    have hs_eq : s = d / m := by
      rw [hd_eq, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_right d (C.Q_pos i))]
    have hs_dvd_q : s ∣ q := Nat.gcd_dvd_right _ _
    have hs_pos : 0 < s := Nat.gcd_pos_of_pos_right d hq_pos
    by_cases hxm : (x.val : ℤ) ≡ C.res d [ZMOD (m : ℤ)]
    · rw [ite_eq_left hxm, ← hs_eq]
      have hsd : s ∣ d := hd_eq ▸ dvd_mul_left s m
      have hsub_s : (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)]) ⊆
          (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (s : ℤ)]) :=
        fun z hz => by
          have ⟨h1, h2⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨h1, h2.of_dvd (Int.natCast_dvd_natCast.mpr hsd)⟩
      have hcs : ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (s : ℤ)])).card = q / s := by
        have : NeZero q := ⟨hq_pos.ne'⟩
        have : NeZero s := ⟨hs_pos.ne'⟩
        let e : ZMod (C.Q (i + 1)) ≃+* ZMod (C.Q i) × ZMod q :=
          (ZMod.ringEquivCongr (C.Q_succ hi)).trans
            (ZMod.chineseRemainder (C.coprime_p_pow_Q hi _).symm)
        have hcast1 : ∀ z, C.castPrev i z = (e z).1 := fun z => by
          have hz : z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) := (ZMod.natCast_zmod_val z).symm
          conv_lhs => rw [hz]
          conv_rhs => rw [hz]
          rw [show C.castPrev i ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i)) from map_natCast _ _,
            show e ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i) × ZMod q) from map_natCast _ _]; rfl
        have hmod2 : ∀ z : ZMod (C.Q (i + 1)),
            (z.val : ℤ) ≡ C.res d [ZMOD (s : ℤ)] ↔ (((e z).2).val : ℤ) ≡ C.res d [ZMOD (s : ℤ)] := by
          intro z
          have h1 : (((e z).2).val : ℤ) ≡ (z.val : ℤ) [ZMOD (q : ℤ)] := by
            have hz : z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) := (ZMod.natCast_zmod_val z).symm
            have h2 : (e z).2 = ((z.val : ℕ) : ZMod q) := by
              conv_lhs => rw [hz]
              rw [show e ((z.val : ℕ) : ZMod (C.Q (i + 1))) = ((z.val : ℕ) : ZMod (C.Q i) × ZMod q) from map_natCast _ _]; rfl
            rw [← ZMod.natCast_zmod_val (e z).2] at h2
            exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ q).mp h2)
          have h2 := h1.of_dvd (Int.natCast_dvd_natCast.mpr hs_dvd_q)
          exact ⟨fun hz => h2.trans hz, fun he => h2.symm.trans he⟩
        let T : Finset (ZMod q) := Finset.univ.filter fun y => (y.val : ℤ) ≡ C.res d [ZMOD (s : ℤ)]
        have hbij : ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (s : ℤ)])).card = T.card := by
          refine Finset.card_bij (fun z _ => (e z).2) ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmod2 z).mp (Finset.mem_filter.mp hz).2⟩
          · intro z₁ hz₁ z₂ hz₂ h2
            have h1 : (e z₁).1 = (e z₂).1 := by
              rw [← hcast1, ← hcast1, (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2]
            exact e.injective (Prod.ext h1 h2)
          · intro y hy
            refine ⟨e.symm (x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hcast1, e.apply_symm_apply]⟩,
              (hmod2 _).mpr (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)⟩,
              by rw [e.apply_symm_apply]⟩
        rw [hbij]
        let r₀ : ℕ := (C.res d % (s : ℤ)).toNat
        have hr₀_lt : r₀ < s := by
          have h1 := Int.emod_lt_of_pos (C.res d) (by exact_mod_cast hs_pos : (0 : ℤ) < s)
          have h2 := Int.emod_nonneg (C.res d) (by exact_mod_cast hs_pos.ne' : (s : ℤ) ≠ 0)
          omega
        have hr₀_eq : (r₀ : ℤ) = C.res d % (s : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (C.res d) (by exact_mod_cast hs_pos.ne'))
        refine (Finset.card_bij (fun (t : Fin (q / s)) _ => ((r₀ + t.1 * s : ℕ) : ZMod q))
          ?_ ?_ ?_).symm.trans (Finset.card_univ.trans (Fintype.card_fin _))
        · intro t _
          have hlt : r₀ + t.1 * s < q := by
            have ht : (t.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t.2
            rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          change ((r₀ + t.1 * s : ℕ) : ℤ) % (s : ℤ) = C.res d % (s : ℤ)
          push_cast; rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg r₀)
            (by exact_mod_cast hr₀_lt), hr₀_eq]
        · intro t₁ _ t₂ _ h
          have hlt1 : r₀ + t₁.1 * s < q := by
            have ht : (t₁.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t₁.2
            rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
          have hlt2 : r₀ + t₂.1 * s < q := by
            have ht : (t₂.1 + 1) * s ≤ (q / s) * s := Nat.mul_le_mul_right s t₂.2
            rw [Nat.div_mul_cancel hs_dvd_q, Nat.add_mul, one_mul] at ht; omega
          have hval := congrArg ZMod.val h
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hval
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos (by omega))
        · intro y hy
          have hmod := (Finset.mem_filter.mp hy).2
          have hy_mod : y.val % s = r₀ := by
            have : (y.val : ℤ) % (s : ℤ) = C.res d % (s : ℤ) := hmod
            rw [← hr₀_eq] at this
            have hnat := congrArg Int.toNat this
            have h1 : ((y.val : ℤ) % (s : ℤ)).toNat = y.val % s := by
              rw [← Int.natCast_emod, Int.toNat_natCast]
            rw [h1] at hnat; exact hnat
          have hdiv_lt : y.val / s < q / s := by
            have hylt : y.val < q := ZMod.val_lt y
            have heq := Nat.div_add_mod y.val s
            have hqs := Nat.div_mul_cancel hs_dvd_q
            nlinarith
          refine ⟨⟨y.val / s, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
          have heq : r₀ + (y.val / s) * s = y.val := by
            have := Nat.div_add_mod y.val s; rw [hy_mod] at this; linarith
          rw [heq, ZMod.natCast_zmod_val]
      have hle : (((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card : ℚ) ≤
          ((q / s : ℕ) : ℚ) := by
        exact_mod_cast (Finset.card_le_card hsub_s).trans_eq hcs
      have hdiv_eq : ((q / s : ℕ) : ℚ) / (q : ℚ) = 1 / (s : ℚ) := by
        have : ((q / s : ℕ) : ℚ) * (s : ℚ) = (q : ℚ) := by exact_mod_cast Nat.div_mul_cancel hs_dvd_q
        field_simp [hq_pos_q.ne', (by exact_mod_cast hs_pos.ne' : (s : ℚ) ≠ 0)]; linarith
      exact (div_le_div_of_nonneg_right hle hq_pos_q.le).trans_eq hdiv_eq
    · rw [ite_eq_right hxm]
      have hemp : (C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)]) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun z hz hmod => hxm ?_
        have hcx := (Finset.mem_filter.mp hz).2
        have hcz : ((x.val : ℤ)) ≡ (z.val : ℤ) [ZMOD (C.Q i : ℤ)] := by
          have : (x : ZMod (C.Q i)) = ((z.val : ℤ) : ZMod (C.Q i)) := by
            rw [← hcx]
            conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q (i + 1))) from (ZMod.natCast_zmod_val z).symm]
            simp [castPrev]
          rw [← ZMod.natCast_zmod_val x] at this
          have hcast_eq : (((x.val : ℕ) : ℤ) : ZMod (C.Q i)) = ((z.val : ℤ) : ZMod (C.Q i)) := by
            simpa using this
          exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast_eq
        exact (hcz.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))).trans
          (hmod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)))
      rw [hemp]; simp
  unfold α; rw [hq_eq]
  calc (((C.fiber i x).filter (fun z => z ∈ C.B_at i)).card : ℚ) / (q : ℚ)
      ≤ ((∑ d ∈ C.N_at i, ((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card : ℕ) : ℚ) / (q : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hq_pos_q.le
    _ = ∑ d ∈ C.N_at i, (((C.fiber i x).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card : ℚ) / (q : ℚ) := by
        push_cast; rw [Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Expectation of intersection of two congruences mod `m₁, m₂ ∣ Q i` is bounded by
`ν(lcm m₁ m₂) / lcm m₁ m₂`. -/
lemma Pr_inter_two_AP_le {i m₁ m₂ : ℕ} (hi : i ≤ C.n)
    (hm₁ : m₁ ∣ C.Q i) (hm₂ : m₂ ∣ C.Q i) (b₁ b₂ : ℤ) :
    (∑ z ∈ (Finset.univ : Finset (ZMod (C.Q i))).filter
        (fun z => (z.val : ℤ) ≡ b₁ [ZMOD (m₁ : ℤ)] ∧ (z.val : ℤ) ≡ b₂ [ZMOD (m₂ : ℤ)]),
      C.Pr i z) ≤ C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ) := by
  let S := (Finset.univ : Finset (ZMod (C.Q i))).filter
    (fun z => (z.val : ℤ) ≡ b₁ [ZMOD (m₁ : ℤ)] ∧ (z.val : ℤ) ≡ b₂ [ZMOD (m₂ : ℤ)])
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hz₀).2
    have hlcm_dvd : Nat.lcm m₁ m₂ ∣ C.Q i := Nat.lcm_dvd hm₁ hm₂
    have hsub : S ⊆ Finset.univ.filter (fun z : ZMod (C.Q i) =>
        (z.val : ℤ) ≡ (z₀.val : ℤ) [ZMOD (Nat.lcm m₁ m₂ : ℤ)]) := by
      intro z hz
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hd1 : (m₁ : ℤ) ∣ (z.val : ℤ) - (z₀.val : ℤ) := (Int.modEq_iff_dvd.mp (h1.trans hz1.symm)).neg_right |> fun h => by
        simpa using h
      have hd2 : (m₂ : ℤ) ∣ (z.val : ℤ) - (z₀.val : ℤ) := (Int.modEq_iff_dvd.mp (h2.trans hz2.symm)).neg_right |> fun h => by
        simpa using h
      have hdl : (Nat.lcm m₁ m₂ : ℤ) ∣ (z.val : ℤ) - (z₀.val : ℤ) :=
        Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2))
      exact (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg, add_comm] using hdl.neg_right))
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := C.Pr i) hsub fun _ _ _ => C.Pr_nonneg i _
    have hap := C.Pr_AP_le i hi (Nat.lcm m₁ m₂) (dvd_trans hlcm_dvd (C.Q_dvd_of_le hi)) (z₀.val : ℤ)
    rw [Nat.gcd_eq_left hlcm_dvd] at hap
    exact hle.trans hap
  · change ∑ z ∈ S, C.Pr i z ≤ C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (C.ν_pos _).le (Nat.cast_nonneg _)

/-- Smoothness factor bound: `∑_{m₁, m₂ ∣ R} ν(lcm m₁ m₂) / lcm m₁ m₂ ≤ ∏_{j ∈ J} (1 + (4/3)*(3*p_j - 1)/(p_j - 1)^2)`. -/
lemma sum_lcm_divisors_le (J : Finset (Fin C.n)) (hJ : ∀ j ∈ J, 3 ≤ j.1) :
    let R := ∏ j ∈ J, C.p j ^ C.γ j
    ∑ m₁ ∈ R.divisors, ∑ m₂ ∈ R.divisors, C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ) ≤
      ∏ j ∈ J, (1 + (4 / 3 : ℚ) * (3 * (C.p j : ℚ) - 1) / ((C.p j : ℚ) - 1) ^ 2) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [C.ν_one]
  | @insert j₀ J' hnot ih =>
    have hj₀ : 3 ≤ j₀.1 := hJ j₀ (Finset.mem_insert_self _ _)
    have hJ' : ∀ j ∈ J', 3 ≤ j.1 := fun j hj => hJ j (Finset.mem_insert_of_mem hj)
    have hih := ih hJ'
    let R' := ∏ j ∈ J', C.p j ^ C.γ j
    let p₀ := C.p j₀
    let g₀ := C.γ j₀
    have hcop : Nat.Coprime (p₀ ^ g₀) R' :=
      Nat.Coprime.prod_right fun j hj =>
        ((Nat.coprime_primes (C.hp j₀) (C.hp j)).mpr fun h =>
          hnot (C.hinj h ▸ hj)).pow _ _
    have hR_eq : ∏ j ∈ insert j₀ J', C.p j ^ C.γ j = p₀ ^ g₀ * R' := Finset.prod_insert hnot
    have hR'_pos : 0 < R' := Finset.prod_pos fun j _ => pow_pos (C.hp j).pos _
    have hp₀_pos : 0 < p₀ ^ g₀ := pow_pos (C.hp j₀).pos _
    -- Decompose divisors of p₀^g₀ * R' as a * b with a ∣ p₀^g₀, b ∣ R'
    have hdiv_eq : (p₀ ^ g₀ * R').divisors =
        ((p₀ ^ g₀).divisors ×ˢ R'.divisors).image (fun ab => ab.1 * ab.2) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨hd, _⟩
        refine ⟨(Nat.gcd d (p₀ ^ g₀), Nat.gcd d R'), ⟨⟨Nat.gcd_dvd_right _ _, hp₀_pos.ne'⟩,
          ⟨Nat.gcd_dvd_right _ _, hR'_pos.ne'⟩⟩, ?_⟩
        rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd]
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, (mul_pos hp₀_pos hR'_pos).ne'⟩
    have hinj_div : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2)
        (((p₀ ^ g₀).divisors ×ˢ R'.divisors) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      have h1' := Set.mem_prod.mp h₁
      have h2' := Set.mem_prod.mp h₂
      have ha₁d : a₁ ∣ p₀ ^ g₀ := (Nat.mem_divisors.mp (Finset.mem_coe.mp h1'.1)).1
      have hb₁d : b₁ ∣ R' := (Nat.mem_divisors.mp (Finset.mem_coe.mp h1'.2)).1
      have ha₂d : a₂ ∣ p₀ ^ g₀ := (Nat.mem_divisors.mp (Finset.mem_coe.mp h2'.1)).1
      have hb₂d : b₂ ∣ R' := (Nat.mem_divisors.mp (Finset.mem_coe.mp h2'.2)).1
      have hcop1 := hcop.coprime_dvd_left ha₁d |>.coprime_dvd_right hb₂d
      have hcop2 := hcop.coprime_dvd_left ha₂d |>.coprime_dvd_right hb₁d
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
        (hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
      have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos ha₁d hp₀_pos) (ha_eq ▸ heq)
      exact Prod.ext ha_eq hb_eq
    have hlcm_split : ∀ a₁ a₂ b₁ b₂, a₁ ∣ p₀ ^ g₀ → a₂ ∣ p₀ ^ g₀ → b₁ ∣ R' → b₂ ∣ R' →
        Nat.lcm (a₁ * b₁) (a₂ * b₂) = Nat.lcm a₁ a₂ * Nat.lcm b₁ b₂ := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
      have hcl : Nat.Coprime (Nat.lcm a₁ a₂) (Nat.lcm b₁ b₂) :=
        hcop.coprime_dvd_left (Nat.lcm_dvd ha₁ ha₂) |>.coprime_dvd_right (Nat.lcm_dvd hb₁ hb₂)
      apply Nat.dvd_antisymm
      · exact Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
          (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
      · refine hcl.mul_dvd_of_dvd_of_dvd ?_ ?_
        · exact Nat.lcm_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _))
            (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _))
        · exact Nat.lcm_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _))
            (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _))
    have hinj_div' : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2)
        (((p₀ ^ g₀).divisors ×ˢ R'.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      simpa only [Finset.coe_product] using hinj_div
    rw [hR_eq]; dsimp only
    rw [hdiv_eq, Finset.sum_image hinj_div', Finset.prod_insert hnot]
    have hfactor : ∑ ab₁ ∈ (p₀ ^ g₀).divisors ×ˢ R'.divisors,
        ∑ m₂ ∈ ((p₀ ^ g₀).divisors ×ˢ R'.divisors).image (fun ab => ab.1 * ab.2),
          C.ν (Nat.lcm (ab₁.1 * ab₁.2) m₂) / (Nat.lcm (ab₁.1 * ab₁.2) m₂ : ℚ) =
        (∑ a₁ ∈ (p₀ ^ g₀).divisors, ∑ a₂ ∈ (p₀ ^ g₀).divisors,
          C.ν (Nat.lcm a₁ a₂) / (Nat.lcm a₁ a₂ : ℚ)) *
        (∑ b₁ ∈ R'.divisors, ∑ b₂ ∈ R'.divisors,
          C.ν (Nat.lcm b₁ b₂) / (Nat.lcm b₁ b₂ : ℚ)) := by
      have hin : ∀ ab₁ ∈ (p₀ ^ g₀).divisors ×ˢ R'.divisors,
          ∑ m₂ ∈ ((p₀ ^ g₀).divisors ×ˢ R'.divisors).image (fun ab => ab.1 * ab.2),
            C.ν (Nat.lcm (ab₁.1 * ab₁.2) m₂) / (Nat.lcm (ab₁.1 * ab₁.2) m₂ : ℚ) =
          ∑ ab₂ ∈ (p₀ ^ g₀).divisors ×ˢ R'.divisors,
            (C.ν (Nat.lcm ab₁.1 ab₂.1) / (Nat.lcm ab₁.1 ab₂.1 : ℚ)) *
            (C.ν (Nat.lcm ab₁.2 ab₂.2) / (Nat.lcm ab₁.2 ab₂.2 : ℚ)) := by
        intro ⟨a₁, b₁⟩ h1
        rw [Finset.sum_image hinj_div']
        refine Finset.sum_congr rfl fun ⟨a₂, b₂⟩ h2 => ?_
        have ⟨ha₁, hb₁⟩ := Finset.mem_product.mp h1
        have ⟨ha₂, hb₂⟩ := Finset.mem_product.mp h2
        have ha₁d := (Nat.mem_divisors.mp ha₁).1; have hb₁d := (Nat.mem_divisors.mp hb₁).1
        have ha₂d := (Nat.mem_divisors.mp ha₂).1; have hb₂d := (Nat.mem_divisors.mp hb₂).1
        have hcl : Nat.Coprime (Nat.lcm a₁ a₂) (Nat.lcm b₁ b₂) :=
          hcop.coprime_dvd_left (Nat.lcm_dvd ha₁d ha₂d) |>.coprime_dvd_right (Nat.lcm_dvd hb₁d hb₂d)
        rw [hlcm_split a₁ a₂ b₁ b₂ ha₁d ha₂d hb₁d hb₂d, C.ν_mul_of_coprime hcl]
        push_cast; ring
      rw [Finset.sum_congr rfl hin]
      simp only [Finset.sum_product]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
    rw [hfactor]
    -- Bound the single-prime factor ∑_{t₁, t₂ ≤ g₀} ν(p₀^(max t₁ t₂)) / p₀^(max t₁ t₂)
    have hprime_fac : ∑ a₁ ∈ (p₀ ^ g₀).divisors, ∑ a₂ ∈ (p₀ ^ g₀).divisors,
        C.ν (Nat.lcm a₁ a₂) / (Nat.lcm a₁ a₂ : ℚ) ≤
        1 + (4 / 3 : ℚ) * (3 * (p₀ : ℚ) - 1) / ((p₀ : ℚ) - 1) ^ 2 := by
      have hpd := Nat.divisors_prime_pow (C.hp j₀) g₀
      rw [hpd, Finset.sum_map, Finset.sum_congr rfl fun t₁ _ => Finset.sum_map _ _ _]
      simp only [Function.Embedding.coeFn_mk]
      have hlcm_pow : ∀ t₁ t₂ : ℕ, Nat.lcm (p₀ ^ t₁) (p₀ ^ t₂) = p₀ ^ max t₁ t₂ := fun t₁ t₂ => by
        rcases le_total t₁ t₂ with h | h
        · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow p₀ h)]
        · rw [max_eq_left h, Nat.lcm_eq_left (Nat.pow_dvd_pow p₀ h)]
      have hν_pow : ∀ t : ℕ, C.ν (p₀ ^ t) = if t = 0 then 1 else 4 / 3 := fun t => by
        split_ifs with ht
        · subst ht; rw [pow_zero, C.ν_one]
        · unfold ν
          have hset : Finset.univ.filter (fun j : Fin C.n => C.p j ∣ p₀ ^ t) = {j₀} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hj
              exact C.hinj ((Nat.prime_dvd_prime_iff_eq (C.hp j) (C.hp j₀)).mp
                ((C.hp j).dvd_of_dvd_pow hj))
            · intro hj; subst hj; exact dvd_pow_self _ ht
          rw [hset, Finset.prod_singleton, C.hδ_val j₀.1 hj₀]; norm_num
      have hcount : ∀ m : ℕ,
          ((Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = m)).card =
            if m ≤ g₀ then 2 * m + 1 else 0 := by
        intro m; split_ifs with hm
        · have heq : (Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = m) =
              ((Finset.range (m + 1)).image (fun i => (i, m))) ∪
              ((Finset.range m).image (fun j => (m, j))) := by
            ext ⟨i, j⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
              Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨_, _⟩, hmx⟩
              by_cases hjm : j = m
              · exact Or.inl ⟨i, by omega, rfl, hjm.symm⟩
              · exact Or.inr ⟨j, by omega, by omega, rfl⟩
            · rintro (⟨i', hi', rfl, rfl⟩ | ⟨j', hj', rfl, rfl⟩)
              · exact ⟨⟨by omega, by omega⟩, by omega⟩
              · exact ⟨⟨by omega, by omega⟩, by omega⟩
          have hdisj : Disjoint ((Finset.range (m + 1)).image (fun i => (i, m)))
              ((Finset.range m).image (fun j => (m, j))) :=
            Finset.disjoint_left.mpr fun q h1 h2 => by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨j, hj, heq'⟩ := Finset.mem_image.mp h2
              have := congrArg Prod.snd heq'; rw [Finset.mem_range] at hj; omega
          rw [heq, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
            Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
            Finset.card_range, Finset.card_range]; omega
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨i, j⟩ hp hmx
          have ⟨hi, hj⟩ := Finset.mem_product.mp hp; rw [Finset.mem_range] at hi hj; omega
      have hre : ∑ t₁ ∈ Finset.range (g₀ + 1), ∑ t₂ ∈ Finset.range (g₀ + 1),
            C.ν (Nat.lcm (p₀ ^ t₁) (p₀ ^ t₂)) / (Nat.lcm (p₀ ^ t₁) (p₀ ^ t₂) : ℚ) =
          1 + (4 / 3 : ℚ) * ∑ m ∈ Finset.Icc 1 g₀, (2 * (m : ℚ) + 1) / (p₀ : ℚ) ^ m := by
        simp_rw [hlcm_pow]; rw [← Finset.sum_product']
        have := Finset.sum_fiberwise_of_maps_to
          (s := Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1))
          (t := Finset.range (g₀ + 1)) (g := fun t => max t.1 t.2)
          (f := fun t => C.ν (p₀ ^ max t.1 t.2) / ((p₀ ^ max t.1 t.2 : ℕ) : ℚ))
          (fun ⟨i, j⟩ hp => by
            have ⟨hi, hj⟩ := Finset.mem_product.mp hp; rw [Finset.mem_range] at hi hj ⊢; omega)
        rw [← this]
        have hsplit : Finset.range (g₀ + 1) = insert 0 (Finset.Icc 1 g₀) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        conv_lhs => arg 1; rw [hsplit]
        rw [Finset.sum_insert (by simp)]
        congr 1
        · have hcon : ∑ t ∈ (Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = 0),
              C.ν (p₀ ^ max t.1 t.2) / ((p₀ ^ max t.1 t.2 : ℕ) : ℚ) =
              ∑ _t ∈ (Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = 0), (1 : ℚ) :=
            Finset.sum_congr rfl fun _ ht => by rw [(Finset.mem_filter.mp ht).2, hν_pow 0]; simp
          rw [hcon, Finset.sum_const, nsmul_eq_mul, hcount 0, ite_eq_left (Nat.zero_le _)]; norm_num
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have ⟨hm1, hmg⟩ := Finset.mem_Icc.mp hm
          have hcon : ∑ t ∈ (Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = m),
              C.ν (p₀ ^ max t.1 t.2) / ((p₀ ^ max t.1 t.2 : ℕ) : ℚ) =
              ∑ _t ∈ (Finset.range (g₀ + 1) ×ˢ Finset.range (g₀ + 1)).filter (fun t => max t.1 t.2 = m),
                ((4 / 3 : ℚ) / (p₀ : ℚ) ^ m) :=
            Finset.sum_congr rfl fun _ ht => by
              rw [(Finset.mem_filter.mp ht).2, hν_pow m, ite_eq_right (by omega)]; push_cast; rfl
          rw [hcon, Finset.sum_const, nsmul_eq_mul, hcount m, ite_eq_left hmg]; push_cast; ring
      rw [hre]
      have hbd := sum_odd_div_pow_le p₀ g₀ (C.hp j₀).two_le
      have hmul := mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℚ) ≤ 4 / 3)
      rw [← mul_div_assoc] at hmul
      linarith
    exact mul_le_mul hprime_fac hih
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        div_nonneg (C.ν_pos _).le (Nat.cast_nonneg _))
      (by
        have hp2 : (2 : ℚ) ≤ (p₀ : ℚ) := by exact_mod_cast (C.hp j₀).two_le
        have : 0 ≤ (4 / 3 : ℚ) * (3 * (p₀ : ℚ) - 1) / ((p₀ : ℚ) - 1) ^ 2 :=
          div_nonneg (by nlinarith) (sq_nonneg _)
        linarith)

/-- Core BBMST22 second-moment bound for Schinzel's conjecture (`i ≥ 3`). -/
theorem M2_schinzel_le {i : ℕ} (hi3 : 3 ≤ i) (hi : i < C.n) :
    ∑ x : ZMod (C.Q i), (C.α i x) ^ 2 * C.Pr i x ≤
      (17 / 10 : ℚ) / ((C.p ⟨i, hi⟩ : ℚ) - 1) ^ 2 *
        ∏ j ∈ Finset.univ.filter (fun j : Fin C.n => 3 ≤ j.1 ∧ j.1 < i),
          (1 + (4 / 3 : ℚ) * (3 * (C.p j : ℚ) - 1) / ((C.p j : ℚ) - 1) ^ 2) := by
  have : NeZero (C.Q i) := ⟨(C.Q_pos i).ne'⟩
  let pi := C.p ⟨i, hi⟩
  have hpi_pr : pi.Prime := C.hp ⟨i, hi⟩
  -- Step 1: Expand E[α_i^2] ≤ ∑_{d₁, d₂ ∈ N_i} (1/s₁s₂) * ν(lcm(m₁, m₂)) / lcm(m₁, m₂)
  have hexp : ∑ x : ZMod (C.Q i), (C.α i x) ^ 2 * C.Pr i x ≤
      ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
        ((1 : ℚ) / ((d₁ / Nat.gcd d₁ (C.Q i) : ℕ) * (d₂ / Nat.gcd d₂ (C.Q i) : ℕ) : ℚ)) *
        (C.ν (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i))) /
          (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i)) : ℚ)) := by
    let g (d : ℕ) (x : ZMod (C.Q i)) : ℚ :=
      if (x.val : ℤ) ≡ C.res d [ZMOD (Nat.gcd d (C.Q i) : ℤ)]
      then (1 : ℚ) / (d / Nat.gcd d (C.Q i) : ℕ) else 0
    have h1 : ∑ x : ZMod (C.Q i), (C.α i x) ^ 2 * C.Pr i x ≤
        ∑ x : ZMod (C.Q i), (∑ d ∈ C.N_at i, g d x) ^ 2 * C.Pr i x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (C.α_nonneg i x) (C.α_le_sum_N_at hi x) 2) (C.Pr_nonneg i x)
    have h2 : ∑ x : ZMod (C.Q i), (∑ d ∈ C.N_at i, g d x) ^ 2 * C.Pr i x =
        ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
          ∑ x : ZMod (C.Q i), g d₁ x * g d₂ x * C.Pr i x := by
      have hsq : ∀ x : ZMod (C.Q i), (∑ d ∈ C.N_at i, g d x) ^ 2 * C.Pr i x =
          ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i, g d₁ x * g d₂ x * C.Pr i x := fun x => by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h3 : ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
          ∑ x : ZMod (C.Q i), g d₁ x * g d₂ x * C.Pr i x ≤
        ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
          ((1 : ℚ) / ((d₁ / Nat.gcd d₁ (C.Q i) : ℕ) * (d₂ / Nat.gcd d₂ (C.Q i) : ℕ) : ℚ)) *
          (C.ν (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i))) /
            (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i)) : ℚ)) := by
      refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
      let m₁ := Nat.gcd d₁ (C.Q i); let m₂ := Nat.gcd d₂ (C.Q i)
      have hsum_eq : ∑ x : ZMod (C.Q i), g d₁ x * g d₂ x * C.Pr i x =
          ((1 : ℚ) / ((d₁ / m₁ : ℕ) * (d₂ / m₂ : ℕ) : ℚ)) *
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (C.Q i) =>
            (x.val : ℤ) ≡ C.res d₁ [ZMOD (m₁ : ℤ)] ∧ (x.val : ℤ) ≡ C.res d₂ [ZMOD (m₂ : ℤ)]),
            C.Pr i x := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [g, m₁, m₂]
        split_ifs with h1 h2 h3 h4 <;> first | (exfalso; tauto) | ((try simp only [one_div]); ring)
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left
        (C.Pr_inter_two_AP_le hi.le (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) _ _)
        (by positivity)
    exact (h1.trans_eq h2).trans h3
  -- Step 2: Factor each d ∈ N_i uniquely as (a, m, j) with a 5-smooth, m ∣ R, 1 ≤ j ≤ γ_i
  let J : Finset (Fin C.n) := Finset.univ.filter (fun j : Fin C.n => 3 ≤ j.1 ∧ j.1 < i)
  let R : ℕ := ∏ j ∈ J, C.p j ^ C.γ j
  let Q3 : ℕ := C.p ⟨0, by omega⟩ ^ C.γ ⟨0, by omega⟩ *
      C.p ⟨1, by omega⟩ ^ C.γ ⟨1, by omega⟩ * C.p ⟨2, by omega⟩ ^ C.γ ⟨2, by omega⟩
  have hQi_eq : C.Q i = Q3 * R := by
    unfold Q
    have hpart : Finset.univ.filter (fun j : Fin C.n => j.1 < i) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin C.n)) ∪ J := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, J]; omega
    have hdisj : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin C.n)) J :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1
        have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hpart, Finset.prod_union hdisj,
      Finset.prod_insert (by simp [Fin.ext_iff]),
      Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
    simp only [Q3, R]; ring
  have hcop_Q3R : Nat.Coprime Q3 R := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    have hj3 : 3 ≤ j.1 := (Finset.mem_filter.mp hj).2.1
    have hcp : ∀ k : Fin C.n, k.1 < 3 → Nat.Coprime (C.p k ^ C.γ k) (C.p j ^ C.γ j) :=
      fun k hk => ((Nat.coprime_primes (C.hp k) (C.hp j)).mpr fun h => by
        have := congrArg Fin.val (C.hinj h); omega).pow _ _
    exact ((hcp ⟨0, by omega⟩ (by show (0 : ℕ) < 3; omega)).mul_left
      (hcp ⟨1, by omega⟩ (by show (1 : ℕ) < 3; omega))).mul_left
      (hcp ⟨2, by omega⟩ (by show (2 : ℕ) < 3; omega))
  have hν_Q3' : ∀ a : ℕ, a ∣ Q3 → C.ν a = 1 := fun a ha => by
    unfold ν
    refine Finset.prod_eq_one fun j hj => ?_
    have hjQ3 : C.p j ∣ Q3 := dvd_trans (Finset.mem_filter.mp hj).2 ha
    have hlt3 : j.1 < 3 := by
      by_contra hge; push Not at hge
      have hc : ∀ k : Fin C.n, k.1 < 3 → Nat.Coprime (C.p j) (C.p k ^ C.γ k) :=
        fun k hk => ((Nat.coprime_primes (C.hp j) (C.hp k)).mpr fun h => by
          have := congrArg Fin.val (C.hinj h); omega).pow_right _
      have hcop_j := ((hc ⟨0, by omega⟩ (by show (0 : ℕ) < 3; omega)).mul_right
        (hc ⟨1, by omega⟩ (by show (1 : ℕ) < 3; omega))).mul_right
        (hc ⟨2, by omega⟩ (by show (2 : ℕ) < 3; omega))
      exact (C.hp j).not_dvd_one (hcop_j ▸ Nat.dvd_gcd dvd_rfl hjQ3)
    rw [C.hδ_zero j.1 hlt3]; norm_num
  have hsmooth5_of_dvd_Q3 : ∀ a : ℕ, a ∣ Q3 → IsSmooth 5 a := fun a ha => by
    have hQ3_pos : 0 < Q3 := by
      have : Q3 = 2 ^ C.γ ⟨0, by omega⟩ * 3 ^ C.γ ⟨1, by omega⟩ * 5 ^ C.γ ⟨2, by omega⟩ := by
        simp only [Q3, C.hp0, C.hp1, C.hp2]
      rw [this]; positivity
    refine ⟨Nat.pos_of_dvd_of_pos ha hQ3_pos, fun q hpr hqa => ?_⟩
    have hqQ3 : q ∣ 2 ^ C.γ ⟨0, by omega⟩ * 3 ^ C.γ ⟨1, by omega⟩ * 5 ^ C.γ ⟨2, by omega⟩ := by
      simpa only [Q3, C.hp0, C.hp1, C.hp2] using dvd_trans hqa ha
    rcases hpr.dvd_mul.mp hqQ3 with h23 | h5
    · rcases hpr.dvd_mul.mp h23 with h2 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2); omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3); omega
    · have := (Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 5)).mp (hpr.dvd_of_dvd_pow h5); omega
  -- Define D_mj(m, j) = {a ∣ Q3 | a * m * pi^j ∈ N_at i}
  let Dmj (m j : ℕ) : Finset ℕ := Q3.divisors.filter (fun a => a * m * pi ^ j ∈ C.N_at i)
  have hDmj_sm : ∀ m j, ∀ a ∈ Dmj m j, IsSmooth 5 a := fun m j a ha =>
    hsmooth5_of_dvd_Q3 a (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
  have hDmj_ant : ∀ m j, IsDivAntichain (Dmj m j) := fun m j a ha b hb hab => by
    have haN := (Finset.mem_filter.mp ha).2
    have hbN := (Finset.mem_filter.mp hb).2
    have haD := (Finset.mem_filter.mp (Finset.mem_sdiff.mp haN).1).1
    have hbD := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbN).1).1
    have heq := C.hD_ant _ haD _ hbD (mul_dvd_mul_right (mul_dvd_mul_right hab m) (pi ^ j))
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
      subst hm0; exact (C.hD_pos 0 (by simpa using haD)).ne' rfl
    exact Nat.eq_of_mul_eq_mul_right hm_pos (Nat.eq_of_mul_eq_mul_right (pow_pos hpi_pr.pos j) heq)
  -- Reindex N_at i via (m, j, a) ∈ R.divisors × Icc 1 (γ i) × Q3.divisors
  let T := (R.divisors ×ˢ Finset.Icc 1 (C.γ ⟨i, hi⟩))
  have hdecomp : ∀ d ∈ C.N_at i,
      ∃ (m j a : ℕ), m ∈ R.divisors ∧ j ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩) ∧ a ∈ Dmj m j ∧
        d = a * m * pi ^ j ∧ Nat.gcd d (C.Q i) = a * m ∧ d / Nat.gcd d (C.Q i) = pi ^ j := by
    intro d hd
    have hdQ1 : d ∣ C.Q (i + 1) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
    have hd_notQ : ¬ d ∣ C.Q i := fun h =>
      (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1, h⟩)
    let j := Nat.factorization d pi
    let s := Nat.gcd d (pi ^ C.γ ⟨i, hi⟩)
    let g := Nat.gcd d (C.Q i)
    have hcop_q := (C.coprime_p_pow_Q hi (C.γ ⟨i, hi⟩)).symm
    have hd_eq1 : d = g * s := by
      have := Nat.Coprime.gcd_mul d hcop_q
      rw [← C.Q_succ hi, Nat.gcd_eq_left hdQ1] at this; exact this
    have hs_eq_pow : s = pi ^ j := by
      have hd_pos := C.hD_pos d (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
      have hdvd_p : s ∣ pi ^ C.γ ⟨i, hi⟩ := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk_le, hsk⟩ := (Nat.dvd_prime_pow hpi_pr).mp hdvd_p
      have hg_not_p : ¬ pi ∣ g := fun hp => by
        have hcop_pi : Nat.gcd pi (C.Q i) = 1 := C.coprime_p_Q hi
        have hdvd_g : pi ∣ Nat.gcd pi (C.Q i) := Nat.dvd_gcd dvd_rfl (dvd_trans hp (Nat.gcd_dvd_right _ _))
        exact hpi_pr.not_dvd_one (hcop_pi ▸ hdvd_g)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (C.Q_pos i)
      have hkj : j = k := by
        show d.factorization pi = k
        rw [hd_eq1, hsk, Nat.factorization_mul hg_pos.ne' (pow_pos hpi_pr.pos k).ne',
          Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hg_not_p,
          Nat.Prime.factorization_pow hpi_pr]; simp
      rw [hsk, hkj]
    have hj_pos : 1 ≤ j := by
      by_contra h0; push Not at h0
      have hj0 : j = 0 := by omega
      apply hd_notQ
      rw [hd_eq1, hs_eq_pow, hj0, pow_zero, mul_one]; exact Nat.gcd_dvd_right _ _
    have hj_le : j ≤ C.γ ⟨i, hi⟩ := by
      have hdvd : pi ^ j ∣ pi ^ C.γ ⟨i, hi⟩ := hs_eq_pow ▸ Nat.gcd_dvd_right _ _
      exact (Nat.pow_dvd_pow_iff_le_right hpi_pr.one_lt).mp hdvd
    let a := Nat.gcd g Q3
    let m := Nat.gcd g R
    have hg_eq : g = a * m := by
      have := Nat.Coprime.gcd_mul g hcop_Q3R
      rw [← hQi_eq, Nat.gcd_eq_left (Nat.gcd_dvd_right _ _)] at this; exact this
    have hR_pos : 0 < R := Finset.prod_pos fun k _ => pow_pos (C.hp k).pos _
    have hQ3_pos : 0 < Q3 := mul_pos (mul_pos (pow_pos (C.hp _).pos _) (pow_pos (C.hp _).pos _))
      (pow_pos (C.hp _).pos _)
    have hm_mem : m ∈ R.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hR_pos.ne'⟩
    have ha_div : a ∈ Q3.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hQ3_pos.ne'⟩
    have hd_eq : d = a * m * pi ^ j := by rw [hd_eq1, hs_eq_pow, hg_eq]
    have hdiv_eq : d / g = pi ^ j := by
      rw [hd_eq1, hs_eq_pow, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_right d (C.Q_pos i))]
    exact ⟨m, j, a, hm_mem, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩,
      Finset.mem_filter.mpr ⟨ha_div, hd_eq ▸ hd⟩, hd_eq, hg_eq, hdiv_eq⟩
  let F : ℕ × ℕ → Finset ℕ := fun mj => (Dmj mj.1 mj.2).image (fun a => a * mj.1 * pi ^ mj.2)
  have hN_eq : C.N_at i = T.biUnion F := by
    ext d; simp only [Finset.mem_biUnion, T, Finset.mem_product, F, Finset.mem_image]
    constructor
    · intro hd
      obtain ⟨m, j, a, hm, hj, ha, hdeq, _, _⟩ := hdecomp d hd
      exact ⟨(m, j), ⟨hm, hj⟩, a, ha, hdeq.symm⟩
    · rintro ⟨⟨m, j⟩, _, a, ha, rfl⟩
      exact (Finset.mem_filter.mp ha).2
  have hdisj_T : Set.PairwiseDisjoint (T : Set (ℕ × ℕ)) F := by
    intro ⟨m₁, j₁⟩ h₁ ⟨m₂, j₂⟩ h₂ hne
    refine Finset.disjoint_left.mpr fun d hd₁ hd₂ => hne ?_
    obtain ⟨a₁, ha₁, heq₁⟩ := Finset.mem_image.mp hd₁
    obtain ⟨a₂, ha₂, heq₂⟩ := Finset.mem_image.mp hd₂
    have heq : a₁ * m₁ * pi ^ j₁ = a₂ * m₂ * pi ^ j₂ := heq₁.trans heq₂.symm
    have hR_pos : 0 < R := Finset.prod_pos fun k _ => pow_pos (C.hp k).pos _
    have hQ3_pos : 0 < Q3 := mul_pos (mul_pos (pow_pos (C.hp _).pos _) (pow_pos (C.hp _).pos _))
      (pow_pos (C.hp _).pos _)
    have hm₁d : m₁ ∣ R := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).1).1
    have hm₂d : m₂ ∣ R := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).1).1
    have ha₁d : a₁ ∣ Q3 := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₁).1).1
    have ha₂d : a₂ ∣ Q3 := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₂).1).1
    have hpi_not : ∀ k : ℕ, k ∣ C.Q i → ¬ pi ∣ k := fun k hk hpk => by
      have hcop_pi : Nat.gcd pi (C.Q i) = 1 := C.coprime_p_Q hi
      exact hpi_pr.not_dvd_one (hcop_pi ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hpk hk))
    have hj_eq : j₁ = j₂ := by
      have h1 := congrArg (fun n => n.factorization pi) heq
      have ham₁ : 0 < a₁ * m₁ := mul_pos (Nat.pos_of_dvd_of_pos ha₁d hQ3_pos) (Nat.pos_of_dvd_of_pos hm₁d hR_pos)
      have ham₂ : 0 < a₂ * m₂ := mul_pos (Nat.pos_of_dvd_of_pos ha₂d hQ3_pos) (Nat.pos_of_dvd_of_pos hm₂d hR_pos)
      have hzero1 : (a₁ * m₁).factorization pi = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hpi_not _ (hQi_eq ▸ mul_dvd_mul ha₁d hm₁d))
      have hzero2 : (a₂ * m₂).factorization pi = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (hpi_not _ (hQi_eq ▸ mul_dvd_mul ha₂d hm₂d))
      rw [Nat.factorization_mul ham₁.ne' (pow_pos hpi_pr.pos j₁).ne',
        Nat.factorization_mul ham₂.ne' (pow_pos hpi_pr.pos j₂).ne',
        Finsupp.add_apply, Finsupp.add_apply, hzero1, hzero2,
        Nat.Prime.factorization_pow hpi_pr, Nat.Prime.factorization_pow hpi_pr] at h1
      simpa using h1
    subst hj_eq
    have ham_eq : a₁ * m₁ = a₂ * m₂ := Nat.eq_of_mul_eq_mul_right (pow_pos hpi_pr.pos j₁) heq
    have hm_eq : m₁ = m₂ := Nat.dvd_antisymm
      ((hcop_Q3R.coprime_dvd_left ha₂d |>.coprime_dvd_right hm₁d).symm.dvd_of_dvd_mul_left
        (ham_eq ▸ dvd_mul_left m₁ a₁))
      ((hcop_Q3R.coprime_dvd_left ha₁d |>.coprime_dvd_right hm₂d).symm.dvd_of_dvd_mul_left
        (ham_eq.symm ▸ dvd_mul_left m₂ a₂))
    exact Prod.ext hm_eq rfl
  -- Step 3: Rewrite double sum over T × T and apply sum_inv_lcm_five_smooth_le!
  have hbound : ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
        ((1 : ℚ) / ((d₁ / Nat.gcd d₁ (C.Q i) : ℕ) * (d₂ / Nat.gcd d₂ (C.Q i) : ℕ) : ℚ)) *
        (C.ν (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i))) /
          (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i)) : ℚ)) ≤
      (17 / 10 : ℚ) *
        ((∑ j ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩), (1 : ℚ) / (pi : ℚ) ^ j) ^ 2) *
        (∑ m₁ ∈ R.divisors, ∑ m₂ ∈ R.divisors, C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)) := by
    have hsum_eq : ∑ d₁ ∈ C.N_at i, ∑ d₂ ∈ C.N_at i,
          ((1 : ℚ) / ((d₁ / Nat.gcd d₁ (C.Q i) : ℕ) * (d₂ / Nat.gcd d₂ (C.Q i) : ℕ) : ℚ)) *
          (C.ν (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i))) /
            (Nat.lcm (Nat.gcd d₁ (C.Q i)) (Nat.gcd d₂ (C.Q i)) : ℚ)) =
        ∑ mj₁ ∈ T, ∑ mj₂ ∈ T,
          ((1 : ℚ) / ((pi : ℚ) ^ mj₁.2 * (pi : ℚ) ^ mj₂.2)) *
          (C.ν (Nat.lcm mj₁.1 mj₂.1) / (Nat.lcm mj₁.1 mj₂.1 : ℚ)) *
          (∑ a₁ ∈ Dmj mj₁.1 mj₁.2, ∑ a₂ ∈ Dmj mj₂.1 mj₂.2, (1 : ℚ) / (Nat.lcm a₁ a₂ : ℚ)) := by
      conv_lhs => rw [hN_eq]
      rw [Finset.sum_biUnion hdisj_T]
      refine Finset.sum_congr rfl fun ⟨m₁, j₁⟩ h₁ => ?_
      have hm₁d : m₁ ∣ R := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).1).1
      have hR_pos : 0 < R := Finset.prod_pos fun k _ => pow_pos (C.hp k).pos _
      have hQ3_pos : 0 < Q3 := mul_pos (mul_pos (pow_pos (C.hp _).pos _) (pow_pos (C.hp _).pos _))
        (pow_pos (C.hp _).pos _)
      have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁d hR_pos
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hm₁_pos
        (Nat.eq_of_mul_eq_mul_right (pow_pos hpi_pr.pos j₁) h))]
      conv_lhs => arg 2; ext a₁; rw [Finset.sum_biUnion hdisj_T]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ⟨m₂, j₂⟩ h₂ => ?_
      have hm₂d : m₂ ∣ R := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).1).1
      have hm₂_pos : 0 < m₂ := Nat.pos_of_dvd_of_pos hm₂d hR_pos
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hm₂_pos
        (Nat.eq_of_mul_eq_mul_right (pow_pos hpi_pr.pos j₂) h)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
      have ha₁d : a₁ ∣ Q3 := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₁).1).1
      have ha₂d : a₂ ∣ Q3 := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha₂).1).1
      have hgcd_d : ∀ (a m j : ℕ), a ∣ Q3 → m ∣ R →
          Nat.gcd (a * m * pi ^ j) (C.Q i) = a * m ∧ (a * m * pi ^ j) / (a * m) = pi ^ j := by
        intro a m j ha hm
        have hcop_am : Nat.Coprime (pi ^ j) (C.Q i) := C.coprime_p_pow_Q hi j
        have ham_dvd : a * m ∣ C.Q i := hQi_eq ▸ mul_dvd_mul ha hm
        have ham_pos : 0 < a * m := mul_pos (Nat.pos_of_dvd_of_pos ha hQ3_pos) (Nat.pos_of_dvd_of_pos hm hR_pos)
        have h1 : Nat.gcd (a * m * pi ^ j) (C.Q i) = a * m :=
          Nat.dvd_antisymm
            ((hcop_am.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * m * pi ^ j) (C.Q i))).dvd_of_dvd_mul_right
              (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd (dvd_mul_right _ _) ham_dvd)
        exact ⟨h1, Nat.mul_div_cancel_left _ ham_pos⟩
      have ⟨hg1, hd1⟩ := hgcd_d a₁ m₁ j₁ ha₁d hm₁d
      have ⟨hg2, hd2⟩ := hgcd_d a₂ m₂ j₂ ha₂d hm₂d
      rw [hg1, hg2, hd1, hd2]
      have hlcm_am : Nat.lcm (a₁ * m₁) (a₂ * m₂) = Nat.lcm a₁ a₂ * Nat.lcm m₁ m₂ := by
        have hcl : Nat.Coprime (Nat.lcm a₁ a₂) (Nat.lcm m₁ m₂) :=
          hcop_Q3R.coprime_dvd_left (Nat.lcm_dvd ha₁d ha₂d) |>.coprime_dvd_right (Nat.lcm_dvd hm₁d hm₂d)
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
            (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))
        · exact hcl.mul_dvd_of_dvd_of_dvd
            (Nat.lcm_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _))
              (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _)))
            (Nat.lcm_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _))
              (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)))
      have hcl_am : Nat.Coprime (Nat.lcm a₁ a₂) (Nat.lcm m₁ m₂) :=
        hcop_Q3R.coprime_dvd_left (Nat.lcm_dvd ha₁d ha₂d) |>.coprime_dvd_right (Nat.lcm_dvd hm₁d hm₂d)
      rw [hlcm_am, C.ν_mul_of_coprime hcl_am, hν_Q3' _ (Nat.lcm_dvd ha₁d ha₂d)]
      push_cast; ring
    rw [hsum_eq]
    calc ∑ mj₁ ∈ T, ∑ mj₂ ∈ T,
            ((1 : ℚ) / ((pi : ℚ) ^ mj₁.2 * (pi : ℚ) ^ mj₂.2)) *
            (C.ν (Nat.lcm mj₁.1 mj₂.1) / (Nat.lcm mj₁.1 mj₂.1 : ℚ)) *
            (∑ a₁ ∈ Dmj mj₁.1 mj₁.2, ∑ a₂ ∈ Dmj mj₂.1 mj₂.2, (1 : ℚ) / (Nat.lcm a₁ a₂ : ℚ))
        ≤ ∑ mj₁ ∈ T, ∑ mj₂ ∈ T,
            ((1 : ℚ) / ((pi : ℚ) ^ mj₁.2 * (pi : ℚ) ^ mj₂.2)) *
            (C.ν (Nat.lcm mj₁.1 mj₂.1) / (Nat.lcm mj₁.1 mj₂.1 : ℚ)) * (17 / 10 : ℚ) :=
          Finset.sum_le_sum fun mj₁ _ => Finset.sum_le_sum fun mj₂ _ =>
            mul_le_mul_of_nonneg_left
              (sum_inv_lcm_five_smooth_le (hDmj_sm _ _) (hDmj_sm _ _) (hDmj_ant _ _) (hDmj_ant _ _))
              (mul_nonneg (by positivity) (div_nonneg (C.ν_pos _).le (Nat.cast_nonneg _)))
      _ = (17 / 10 : ℚ) *
            ((∑ j ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩), (1 : ℚ) / (pi : ℚ) ^ j) ^ 2) *
            (∑ m₁ ∈ R.divisors, ∑ m₂ ∈ R.divisors, C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)) := by
          simp only [T, Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
          -- Reorder 4 nested sums cleanly
          rw [show (∑ m₁ ∈ R.divisors, ∑ j₁ ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩),
                ∑ m₂ ∈ R.divisors, ∑ j₂ ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩),
                  (1 : ℚ) / ((pi : ℚ) ^ j₁ * (pi : ℚ) ^ j₂) *
                    (C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)) * (17 / 10)) =
              ∑ m₁ ∈ R.divisors, ∑ m₂ ∈ R.divisors,
                ∑ j₁ ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩), ∑ j₂ ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩),
                  (17 / 10 : ℚ) * ((1 : ℚ) / (pi : ℚ) ^ j₁) * ((1 : ℚ) / (pi : ℚ) ^ j₂) *
                    (C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)) from
            Finset.sum_congr rfl fun m₁ _ => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => by ring]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [Nat.lcm_comm]; ring
  -- Step 4: Bound geometric sum and R-divisor sum
  have hgeom : (∑ j ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩), (1 : ℚ) / (pi : ℚ) ^ j) ^ 2 ≤
      (1 : ℚ) / ((pi : ℚ) - 1) ^ 2 := by
    have h1 := sum_inv_pow_le pi (C.γ ⟨i, hi⟩) hpi_pr.two_le
    have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1 2
    simpa [div_pow] using h2
  have hRbd := C.sum_lcm_divisors_le J (fun j hj => (Finset.mem_filter.mp hj).2.1)
  have hfin := hexp.trans hbound
  refine hfin.trans ?_
  calc (17 / 10 : ℚ) * ((∑ j ∈ Finset.Icc 1 (C.γ ⟨i, hi⟩), (1 : ℚ) / (pi : ℚ) ^ j) ^ 2) *
          (∑ m₁ ∈ R.divisors, ∑ m₂ ∈ R.divisors, C.ν (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ))
      ≤ (17 / 10 : ℚ) * ((1 : ℚ) / ((pi : ℚ) - 1) ^ 2) *
          (∏ j ∈ J, (1 + (4 / 3 : ℚ) * (3 * (C.p j : ℚ) - 1) / ((C.p j : ℚ) - 1) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hgeom (by norm_num)) hRbd
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            div_nonneg (C.ν_pos _).le (Nat.cast_nonneg _))
          (by positivity)
    _ = _ := by ring

/-- Base bound (`i < 3`): `∑_{i < 3} Pr_{i+1}(B_i) ≤ 1 / 3`, hence `μ_3 ≥ 2 / 3`. -/
theorem sum_first_three_B_le :
    (∑ z ∈ C.B_at 0, C.Pr 1 z) + (∑ z ∈ C.B_at 1, C.Pr 2 z) + (∑ z ∈ C.B_at 2, C.Pr 3 z) ≤ 1 / 3 := by
  have h3n : 3 ≤ C.n := C.hn
  -- For i < 3, δ_i = 0 so Pr_i is uniform on ZMod (Q_i)
  have hPr_unif : ∀ i ≤ 3, ∀ z : ZMod (C.Q i), C.Pr i z = 1 / (C.Q i : ℚ) := by
    intro i hi
    induction i with
    | zero => intro z; rw [C.Q_zero]; simp [Pr]
    | succ i ih =>
      intro z
      have hQ := C.Q_succ_eq_mul_qStep i
      have hδ := C.hδ_zero i (by omega)
      simp only [Pr, hδ, ih (by omega)]
      have hbase : 1 / (C.Q i : ℚ) / (C.qStep i : ℚ) = 1 / (C.Q (i + 1) : ℚ) := by
        rw [hQ]; push_cast; ring
      rw [hbase]
      by_cases hB : z ∈ C.B_at i
      · rw [ite_eq_left hB]
        have hpos_card : 0 < ((C.fiber i (C.castPrev i z)).filter (fun w => w ∈ C.B_at i)).card :=
          Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hB⟩⟩
        have ha_pos : 0 < C.α i (C.castPrev i z) :=
          div_pos (by exact_mod_cast hpos_card) (by exact_mod_cast C.qStep_pos i)
        rw [ite_eq_right (by linarith : ¬ C.α i (C.castPrev i z) ≤ 0)]
        field_simp [ha_pos.ne']; ring
      · rw [ite_eq_right hB]
        by_cases had : C.α i (C.castPrev i z) ≤ 0
        · rw [ite_eq_left had]
          have ha0 : C.α i (C.castPrev i z) = 0 := le_antisymm had (C.α_nonneg i _)
          rw [ha0]; norm_num
        · rw [ite_eq_right had]; norm_num
  have hpres : ∀ i (hi : i < 3), ∑ z ∈ C.B_at i, C.Pr (i + 1) z =
      ((Finset.univ.filter (fun z : ZMod (C.Q 3) => C.castLe (show i + 1 ≤ 3 by omega) z ∈ C.B_at i)).card : ℚ) /
        (C.Q 3 : ℚ) := by
    intro i hi
    rw [← C.sum_preimage_Pr_eq (show i + 1 ≤ 3 by omega) (C.B_at i)]
    rw [show ∑ z ∈ Finset.univ.filter (fun z : ZMod (C.Q 3) => C.castLe (show i + 1 ≤ 3 by omega) z ∈ C.B_at i),
        C.Pr 3 z =
        ∑ _z ∈ Finset.univ.filter (fun z : ZMod (C.Q 3) => C.castLe (show i + 1 ≤ 3 by omega) z ∈ C.B_at i),
          (1 / (C.Q 3 : ℚ)) from Finset.sum_congr rfl fun z _ => hPr_unif 3 le_rfl z,
      Finset.sum_const, nsmul_eq_mul]; ring
  -- All moduli in D_at 3 are 5-smooth, antichain, no prime power!
  have hsm5 : ∀ d ∈ C.D_at 3, IsSmooth 5 d := by
    intro d hd
    have hdQ : d ∣ C.Q 3 := (Finset.mem_filter.mp hd).2
    have hQ3_eq : C.Q 3 = 2 ^ C.γ ⟨0, by omega⟩ * 3 ^ C.γ ⟨1, by omega⟩ * 5 ^ C.γ ⟨2, by omega⟩ := by
      rw [C.Q_succ (by omega : 2 < C.n), C.Q_succ (by omega : 1 < C.n),
        C.Q_succ (by omega : 0 < C.n), C.Q_zero, C.hp0, C.hp1, C.hp2]; ring
    refine ⟨C.hD_pos d (Finset.mem_filter.mp hd).1, fun q hpr hqd => ?_⟩
    have hqQ : q ∣ 2 ^ C.γ ⟨0, by omega⟩ * 3 ^ C.γ ⟨1, by omega⟩ * 5 ^ C.γ ⟨2, by omega⟩ :=
      hQ3_eq ▸ dvd_trans hqd hdQ
    rcases hpr.dvd_mul.mp hqQ with h23 | h5
    · rcases hpr.dvd_mul.mp h23 with h2 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2); omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3); omega
    · have := (Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 5)).mp (hpr.dvd_of_dvd_pow h5); omega
  have hant3 : IsDivAntichain (C.D_at 3) := fun a ha b hb hab =>
    C.hD_ant a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  have hnopp3 : ∀ d ∈ C.D_at 3, ∀ q k : ℕ, q.Prime → d ≠ q ^ k := fun d hd =>
    C.hD_nopp d (Finset.mem_filter.mp hd).1
  have hcard_AP : ∀ d ∈ C.D_at 3,
      ((Finset.univ : Finset (ZMod (C.Q 3))).filter (fun z => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card =
        C.Q 3 / d := by
    intro d hd
    have hdQ : d ∣ C.Q 3 := (Finset.mem_filter.mp hd).2
    have hd_pos : 0 < d := C.hD_pos d (Finset.mem_filter.mp hd).1
    let r₀ : ℕ := (C.res d % (d : ℤ)).toNat
    have hr₀_lt : r₀ < d := by
      have h1 := Int.emod_lt_of_pos (C.res d) (by exact_mod_cast hd_pos : (0 : ℤ) < d)
      have h2 := Int.emod_nonneg (C.res d) (by exact_mod_cast hd_pos.ne' : (d : ℤ) ≠ 0)
      omega
    have hr₀_eq : (r₀ : ℤ) = C.res d % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (C.res d) (by exact_mod_cast hd_pos.ne'))
    refine (Finset.card_bij (fun (t : Fin (C.Q 3 / d)) _ => ((r₀ + t.1 * d : ℕ) : ZMod (C.Q 3)))
      ?_ ?_ ?_).symm.trans (Finset.card_univ.trans (Fintype.card_fin _))
    · intro t _
      have hlt : r₀ + t.1 * d < C.Q 3 := by
        have ht : (t.1 + 1) * d ≤ (C.Q 3 / d) * d := Nat.mul_le_mul_right d t.2
        rw [Nat.div_mul_cancel hdQ, Nat.add_mul, one_mul] at ht; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      change ((r₀ + t.1 * d : ℕ) : ℤ) % (d : ℤ) = C.res d % (d : ℤ)
      push_cast; rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg r₀)
        (by exact_mod_cast hr₀_lt), hr₀_eq]
    · intro t₁ _ t₂ _ h
      have hlt1 : r₀ + t₁.1 * d < C.Q 3 := by
        have ht : (t₁.1 + 1) * d ≤ (C.Q 3 / d) * d := Nat.mul_le_mul_right d t₁.2
        rw [Nat.div_mul_cancel hdQ, Nat.add_mul, one_mul] at ht; omega
      have hlt2 : r₀ + t₂.1 * d < C.Q 3 := by
        have ht : (t₂.1 + 1) * d ≤ (C.Q 3 / d) * d := Nat.mul_le_mul_right d t₂.2
        rw [Nat.div_mul_cancel hdQ, Nat.add_mul, one_mul] at ht; omega
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos (by omega))
    · intro z hz
      have hmod := (Finset.mem_filter.mp hz).2
      have hz_mod : z.val % d = r₀ := by
        have : (z.val : ℤ) % (d : ℤ) = C.res d % (d : ℤ) := hmod
        rw [← hr₀_eq] at this
        have hnat := congrArg Int.toNat this
        have h1 : ((z.val : ℤ) % (d : ℤ)).toNat = z.val % d := by
          have : (z.val : ℤ) % (d : ℤ) = ((z.val % d : ℕ) : ℤ) := (Int.natCast_emod z.val d).symm
          rw [this, Int.toNat_natCast]
        rw [h1] at hnat; exact hnat
      have hdiv_lt : z.val / d < C.Q 3 / d := by
        have hzlt : z.val < C.Q 3 := ZMod.val_lt z
        have heq := Nat.div_add_mod z.val d
        have hqs := Nat.div_mul_cancel hdQ; nlinarith
      refine ⟨⟨z.val / d, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
      have heq : r₀ + (z.val / d) * d = z.val := by
        have := Nat.div_add_mod z.val d; rw [hz_mod] at this; linarith
      rw [heq, ZMod.natCast_zmod_val]
  have hsingle_le : ∀ i (hi : i < 3),
      ((Finset.univ.filter (fun z : ZMod (C.Q 3) => C.castLe (show i + 1 ≤ 3 by omega) z ∈ C.B_at i)).card : ℚ) /
        (C.Q 3 : ℚ) ≤ ∑ d ∈ C.N_at i, (1 : ℚ) / (d : ℚ) := by
    intro i hi
    have hsub : Finset.univ.filter (fun z : ZMod (C.Q 3) => C.castLe (show i + 1 ≤ 3 by omega) z ∈ C.B_at i) ⊆
        (C.N_at i).biUnion (fun d => Finset.univ.filter (fun z : ZMod (C.Q 3) => (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])) := by
      intro z hz
      have hB := (Finset.mem_filter.mp hz).2
      obtain ⟨d, hd, hmod⟩ := (by simpa only [B_at, Finset.mem_filter, Finset.mem_univ, true_and] using hB)
      have hdQ : d ∣ C.Q (i + 1) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
      have hcz : ((C.castLe (show i + 1 ≤ 3 by omega) z).val : ℤ) ≡ (z.val : ℤ) [ZMOD (C.Q (i + 1) : ℤ)] := by
        have : (C.castLe (show i + 1 ≤ 3 by omega) z : ZMod (C.Q (i + 1))) = ((z.val : ℤ) : ZMod (C.Q (i + 1))) := by
          conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q 3)) from (ZMod.natCast_zmod_val z).symm]
          simp [castLe]
        rw [← ZMod.natCast_zmod_val (C.castLe (show i + 1 ≤ 3 by omega) z)] at this
        have hcast_eq : ((((C.castLe (show i + 1 ≤ 3 by omega) z).val : ℕ) : ℤ) : ZMod (C.Q (i + 1))) =
            ((z.val : ℤ) : ZMod (C.Q (i + 1))) := by simpa using this
        exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast_eq
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcz.symm.of_dvd (Int.natCast_dvd_natCast.mpr hdQ)).trans hmod⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hQ3_pos : (0 : ℚ) < (C.Q 3 : ℚ) := by exact_mod_cast C.Q_pos 3
    calc _ ≤ ((∑ d ∈ C.N_at i, (Finset.univ.filter (fun z : ZMod (C.Q 3) =>
            (z.val : ℤ) ≡ C.res d [ZMOD (d : ℤ)])).card : ℕ) : ℚ) / (C.Q 3 : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) hQ3_pos.le
      _ = ∑ d ∈ C.N_at i, ((C.Q 3 / d : ℕ) : ℚ) / (C.Q 3 : ℚ) := by
          push_cast; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd3 : d ∈ C.D_at 3 := Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1,
             dvd_trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2 (C.Q_dvd_of_le (by omega))⟩
          rw [hcard_AP d hd3]
      _ = ∑ d ∈ C.N_at i, (1 : ℚ) / (d : ℚ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd3 : d ∣ C.Q 3 := dvd_trans (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2 (C.Q_dvd_of_le (by omega))
          have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast C.hD_pos d (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
          have : ((C.Q 3 / d : ℕ) : ℚ) * (d : ℚ) = (C.Q 3 : ℚ) := by exact_mod_cast Nat.div_mul_cancel hd3
          field_simp [hQ3_pos.ne', hd_pos.ne']; linarith
  have hN_part : C.D_at 3 = (C.N_at 0 ∪ C.N_at 1) ∪ C.N_at 2 := by
    have hD0 : C.D_at 0 = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd hd1 => by
      rw [C.Q_zero] at hd1
      have hd_eq : d = 1 := Nat.eq_one_of_dvd_one hd1
      exact C.hD_nopp d hd 2 0 (by norm_num) (by simpa using hd_eq)
    have hsub01 : C.D_at 0 ⊆ C.D_at 1 := fun d hd =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, dvd_trans (Finset.mem_filter.mp hd).2 (C.Q_dvd_succ 0)⟩
    have hsub12 : C.D_at 1 ⊆ C.D_at 2 := fun d hd =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, dvd_trans (Finset.mem_filter.mp hd).2 (C.Q_dvd_succ 1)⟩
    have hsub23 : C.D_at 2 ⊆ C.D_at 3 := fun d hd =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, dvd_trans (Finset.mem_filter.mp hd).2 (C.Q_dvd_succ 2)⟩
    ext d; simp only [N_at, Finset.mem_union, Finset.mem_sdiff, hD0, Finset.notMem_empty, not_false_eq_true, and_true]
    constructor
    · intro h3
      by_cases h1 : d ∈ C.D_at 1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : d ∈ C.D_at 2
        · exact Or.inl (Or.inr ⟨h2, h1⟩)
        · exact Or.inr ⟨h3, h2⟩
    · rintro ((h1 | ⟨h2, _⟩) | ⟨h3, _⟩)
      · exact hsub23 (hsub12 h1)
      · exact hsub23 h2
      · exact h3
  have hd01 : Disjoint (C.N_at 0) (C.N_at 1) := Finset.disjoint_left.mpr fun d h0 h1 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h0).1
  have hd012 : Disjoint (C.N_at 0 ∪ C.N_at 1) (C.N_at 2) := Finset.disjoint_left.mpr fun d h01 h2 => by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have h0d := (Finset.mem_sdiff.mp h0).1
      exact (Finset.mem_sdiff.mp h2).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h0d).1, dvd_trans (Finset.mem_filter.mp h0d).2 (C.Q_dvd_succ 1)⟩)
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [hpres 0 (by omega), hpres 1 (by omega), hpres 2 (by omega)]
  have hsum_N := add_le_add (add_le_add (hsingle_le 0 (by omega)) (hsingle_le 1 (by omega))) (hsingle_le 2 (by omega))
  have hsum_eq : (∑ d ∈ C.N_at 0, (1 : ℚ) / (d : ℚ)) + (∑ d ∈ C.N_at 1, (1 : ℚ) / (d : ℚ)) +
      (∑ d ∈ C.N_at 2, (1 : ℚ) / (d : ℚ)) = ∑ d ∈ C.D_at 3, (1 : ℚ) / (d : ℚ) := by
    rw [hN_part, Finset.sum_union hd012, Finset.sum_union hd01]
  exact (hsum_N.trans_eq hsum_eq).trans (sum_inv_five_smooth_antichain_le hsm5 hant3 hnopp3)

/-- Main non-covering conclusion: if `∑_{i < n} Pr_{i+1}(B_i) < 1`, then the system does not
cover `ℤ`! -/
theorem not_covers_of_sum_B_lt_one (hlt : ∑ i ∈ Finset.range C.n, ∑ z ∈ C.B_at i, C.Pr (i + 1) z < 1) :
    ∃ m : ℤ, ∀ d ∈ C.D, ¬ m ≡ C.res d [ZMOD (d : ℤ)] := by
  have h3n : 3 ≤ C.n := C.hn
  let bad (i : ℕ) : Finset (ZMod (C.Q C.n)) :=
    if hi : i < C.n then
      Finset.univ.filter fun z => C.castLe (show i + 1 ≤ C.n by omega) z ∈ C.B_at i
    else ∅
  let allBad : Finset (ZMod (C.Q C.n)) := (Finset.range C.n).biUnion bad
  have hbiu : ∀ S : Finset ℕ, ∑ z ∈ S.biUnion bad, C.Pr C.n z ≤ ∑ i ∈ S, ∑ z ∈ bad i, C.Pr C.n z := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hsplit := Finset.sum_union_inter (s₁ := bad a) (s₂ := s.biUnion bad) (f := C.Pr C.n)
      have hnn : 0 ≤ ∑ z ∈ bad a ∩ s.biUnion bad, C.Pr C.n z :=
        Finset.sum_nonneg fun _ _ => C.Pr_nonneg C.n _
      linarith
  have hbad_lt : ∑ z ∈ allBad, C.Pr C.n z < 1 := by
    calc ∑ z ∈ allBad, C.Pr C.n z
        ≤ ∑ i ∈ Finset.range C.n, ∑ z ∈ bad i, C.Pr C.n z := hbiu (Finset.range C.n)
      _ = ∑ i ∈ Finset.range C.n, ∑ z ∈ C.B_at i, C.Pr (i + 1) z := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i < C.n := Finset.mem_range.mp hi
          simp only [bad, dite_eq_left hilt]
          exact C.sum_preimage_Pr_eq (show i + 1 ≤ C.n by omega) (C.B_at i)
      _ < 1 := hlt
  have hex : ∃ z : ZMod (C.Q C.n), z ∉ allBad := by
    by_contra hall; push Not at hall
    have huniv : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, C.sum_Pr_one C.n] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨z, hz_not⟩ := hex
  refine ⟨(z.val : ℤ), fun d hd hmod => ?_⟩
  have hdQ : d ∣ C.Q C.n := C.Q_n_eq ▸ C.hD_dvd d hd
  have hex_i : ∃ i, i < C.n ∧ d ∣ C.Q (i + 1) := ⟨C.n - 1, by omega, by
    rw [show C.n - 1 + 1 = C.n by omega]; exact hdQ⟩
  let i := Nat.find hex_i
  have ⟨hi_lt, hi_dvd⟩ := Nat.find_spec hex_i
  have hi_min : ¬ d ∣ C.Q i := by
    by_cases hi0 : i = 0
    · rw [hi0, C.Q_zero]; intro h1
      exact C.hD_nopp d hd 2 0 (by norm_num) (by simpa using Nat.eq_one_of_dvd_one h1)
    · have := Nat.find_min hex_i (show i - 1 < i by omega)
      intro hd'
      exact this ⟨by omega, by rw [show i - 1 + 1 = i by omega]; exact hd'⟩
  have hdN : d ∈ C.N_at i := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hd, hi_dvd⟩, fun h => hi_min (Finset.mem_filter.mp h).2⟩
  apply hz_not
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
  have hmem_B : C.castLe (show i + 1 ≤ C.n by omega) z ∈ C.B_at i := by
    classical
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hdN, ?_⟩
    have hcz : ((C.castLe (show i + 1 ≤ C.n by omega) z).val : ℤ) ≡ (z.val : ℤ) [ZMOD (C.Q (i + 1) : ℤ)] := by
      have : (C.castLe (show i + 1 ≤ C.n by omega) z : ZMod (C.Q (i + 1))) = ((z.val : ℤ) : ZMod (C.Q (i + 1))) := by
        conv_lhs => rw [show z = ((z.val : ℕ) : ZMod (C.Q C.n)) from (ZMod.natCast_zmod_val z).symm]
        simp [castLe]
      rw [← ZMod.natCast_zmod_val (C.castLe (show i + 1 ≤ C.n by omega) z)] at this
      have hcast_eq : ((((C.castLe (show i + 1 ≤ C.n by omega) z).val : ℕ) : ℤ) : ZMod (C.Q (i + 1))) =
          ((z.val : ℤ) : ZMod (C.Q (i + 1))) := by simpa using this
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast_eq
    exact (hcz.of_dvd (Int.natCast_dvd_natCast.mpr hi_dvd)).trans hmod
  change z ∈ if hi : i < C.n then Finset.univ.filter fun z => C.castLe (show i + 1 ≤ C.n by omega) z ∈ C.B_at i else ∅
  rw [dite_eq_left hi_lt]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_B⟩

end SieveCtx

end JSP000475
