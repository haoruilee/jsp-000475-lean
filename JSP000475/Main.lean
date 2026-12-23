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

public import JSP000475.Sieve
public import JSP000475.PrimeLower
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic

/-!
# Proof of Schinzel's Conjecture (Erdős Problem #586 / JSP-000475)

Contains the verbatim `CoveringSystem` / `StrictCoveringSystem` definitions from
`FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean` and proves the verbatim target
theorem `Erdos586.erdos_586` from `FormalConjectures/ErdosProblems/586.lean`:
no covering system of `ℤ` has moduli forming a divisibility antichain.

The proof follows Section 9 of Balister–Bollobás–Morris–Sahasrabudhe–Tiba,
*On the Erdős covering problem: the density of the uncovered set*, Invent. Math. 2022
(`arXiv:1811.03547`), using the distortion sieve with `δ_0 = δ_1 = δ_2 = 0` and fixed
`δ_i = 1 / 4` for all primes `p_i ≥ 7` (`i ≥ 3`), a kernel-checked certificate up to
`p_{419} = 2903`, and an elementary Chebyshev `30`-trick tail induction for all `i ≥ 420`.
-/

@[expose] public section

open Pointwise Finset BigOperators Real

/--
A covering system of a semiring `R` is a finite set of cosets of non-zero ideals whose union
covers the whole ring. In the case where `R = ℤ`, this corresponds to a choice of finitely many
congruence relations such that every integer satisfies at least one of the relations.
-/
structure CoveringSystem (R : Type*) [CommSemiring R] where
  ι : Type
  [fintypeIndex : Fintype ι]
  residue : ι → R
  moduli : ι → Ideal R
  unionCovers : ⋃ i, ({residue i} : Set R) + (moduli i : Set R) = @Set.univ R
  ne_bot : ∀ i, moduli i ≠ ⊥
  ne_top : ∀ i, moduli i ≠ ⊤

/--
We say a covering system is strict if all the congruence relations that define it are take modulo
a different ideal (or number).

Note: this corresponds to the notion of a covering system that Erdos was using in
[ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number theory. Monographies de L'Enseignement Mathematique (1980).
-/
structure StrictCoveringSystem (R : Type*) [CommSemiring R] extends CoveringSystem R where
  injective_moduli : moduli.Injective

namespace CoveringSystem

variable {R : Type*} [CommSemiring R]

def coset (c : CoveringSystem R) (i : c.ι) : Set R :=
  {c.residue i} + c.moduli i

@[simp]
theorem iUnion_cosets (c : CoveringSystem R) : ⋃ i, c.coset i = Set.univ :=
  c.unionCovers

end CoveringSystem

namespace JSP000475

/-- The BBMST22 recurrence sequence for Schinzel's conjecture with `δ_i = 1/4` for `i ≥ 3`. -/
private noncomputable def fSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 51 / 20
  | i + 1 =>
      let p := (Nat.nth Nat.Prime i : ℝ)
      let fp := fSeq i
      (1 + (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2) /
        (1 - (4 / 3 : ℝ) * fp / (p - 1) ^ 2) * fp

private lemma fSeq_three : fSeq 3 = 51 / 20 := rfl

private lemma fSeq_succ {i : ℕ} (hi : 3 ≤ i) :
    fSeq (i + 1) =
      (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) /
        (1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) * fSeq i := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => omega
      | succ i => rfl

/-- Elementary lower bound `log 420 ≥ 181 / 30` via `exp 6 < 403.5` and `exp (1/30) ≤ 30/29`. -/
private lemma log_420_ge : (181 / 30 : ℝ) ≤ Real.log 420 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp6 : Real.exp 6 < 404 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he1 : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hexp_frac : Real.exp (1 / 30 : ℝ) ≤ 30 / 29 := by
    have h1 : (29 / 30 : ℝ) ≤ Real.exp (-(1 / 30 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 30 : ℝ)); linarith
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 30 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    linarith
  have hsplit : Real.exp (181 / 30 : ℝ) = Real.exp 6 * Real.exp (1 / 30 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith [Real.exp_pos (1 / 30 : ℝ)]

/-- Global BBMST22 invariant: for every `i ≥ 3`, `0 ≤ fSeq i` and `4 * fSeq i < 3 * (p_i - 1)^2`. -/
private theorem fSeq_bounds :
    ∀ i : ℕ, 3 ≤ i → 0 ≤ fSeq i ∧ 4 * fSeq i < 3 * ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 := by
  have hpr : ∀ k, (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hnn_up : ∀ i : ℕ, 3 ≤ i → i ≤ 420 → 0 ≤ fSeq i := by
    intro i hi3 hi420
    -- Use strong induction via certificate: define truncated nonnegative sequence!
    exact by
      let g : ℕ → ℝ := fun k => if 0 ≤ fSeq k then fSeq k else 0
      have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; split_ifs with h <;> linarith
      have hg3 : g 3 ≤ 51 / 20 := by dsimp only [g]; rw [fSeq_three]; norm_num
      have hg_eq : ∀ k : ℕ, 3 ≤ k → k ≤ 420 → 0 ≤ fSeq k ∧ g k = fSeq k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk3 hk420
          by_cases hk_eq3 : k = 3
          · rw [hk_eq3]; exact ⟨by norm_num [fSeq_three], by dsimp only [g]; rw [fSeq_three]; norm_num⟩
          · have hk_ge4 : 4 ≤ k := by omega
            have hk1_ge3 : 3 ≤ k - 1 := by omega
            have ⟨hnn_k, hgk⟩ := ih (k - 1) (by omega) hk1_ge3 (by omega)
            -- Show 4 * fSeq (k - 1) < 3 * (p_{k-1} - 1)^2 by checking cert on a truncated sequence equal to fSeq up to k - 1!
            let h : ℕ → ℝ := fun r => if r ≤ k - 1 then fSeq r else 0
            have hh_nn : ∀ r, 0 ≤ h r := fun r => by
              dsimp only [h]; split_ifs with hr
              · by_cases hr3 : 3 ≤ r
                · exact (ih r (by omega) hr3 (by omega)).1
                · interval_cases r <;> simp [fSeq]
              · exact le_rfl
            have hh3 : h 3 ≤ 51 / 20 := by simp [h, hk1_ge3, fSeq_three]
            have hh_step : ∀ r : ℕ, 3 ≤ r → r < 420 →
                4 * h r < 3 * ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2 →
                h (r + 1) ≤
                  (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime r : ℝ) - 1) /
                      ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2) /
                    (1 - (4 / 3 : ℝ) * h r / ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2) * h r := by
              intro r hr3 hr420 h4r
              by_cases hrk : r + 1 ≤ k - 1
              · have h1 : h r = fSeq r := by simp [h, (by omega : r ≤ k - 1)]
                have h2 : h (r + 1) = fSeq (r + 1) := by simp [h, hrk]
                rw [h1, h2, fSeq_succ hr3]
              · have hzero : h (r + 1) = 0 := by simp [h, hrk]
                rw [hzero]
                have hpr2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime r : ℝ) := by exact_mod_cast (hpr r).two_le
                have hpm1 : 0 < (Nat.nth Nat.Prime r : ℝ) - 1 := by linarith
                have hden : 0 < 1 - (4 / 3 : ℝ) * h r / ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2 := by
                  have hlt1 : (4 / 3 : ℝ) * h r / ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2 < 1 := by
                    rw [div_lt_one (pow_pos hpm1 2)]; linarith
                  linarith
                have hnum : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime r : ℝ) - 1) /
                    ((Nat.nth Nat.Prime r : ℝ) - 1) ^ 2 := by
                  have : 0 ≤ 3 * (Nat.nth Nat.Prime r : ℝ) - 1 := by linarith
                  positivity
                exact mul_nonneg (div_nonneg hnum hden.le) (hh_nn r)
            have h4k := (cert_bbmst_up_to_420 hh_nn hh3 hh_step).1 (k - 1) hk1_ge3 (by omega)
            have hhk : h (k - 1) = fSeq (k - 1) := by simp [h]
            rw [hhk] at h4k
            have hpr2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime (k - 1) : ℝ) := by exact_mod_cast (hpr (k - 1)).two_le
            have hpm1 : 0 < (Nat.nth Nat.Prime (k - 1) : ℝ) - 1 := by linarith
            have hden : 0 < 1 - (4 / 3 : ℝ) * fSeq (k - 1) / ((Nat.nth Nat.Prime (k - 1) : ℝ) - 1) ^ 2 := by
              have hlt1 : (4 / 3 : ℝ) * fSeq (k - 1) / ((Nat.nth Nat.Prime (k - 1) : ℝ) - 1) ^ 2 < 1 := by
                rw [div_lt_one (pow_pos hpm1 2)]; linarith
              linarith
            have hnum : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime (k - 1) : ℝ) - 1) /
                ((Nat.nth Nat.Prime (k - 1) : ℝ) - 1) ^ 2 := by
              have : 0 ≤ 3 * (Nat.nth Nat.Prime (k - 1) : ℝ) - 1 := by linarith
              positivity
            have hnn_next : 0 ≤ fSeq k := by
              rw [show k = (k - 1) + 1 by omega, fSeq_succ hk1_ge3]
              exact mul_nonneg (div_nonneg hnum hden.le) hnn_k
            exact ⟨hnn_next, by simp [g, hnn_next]⟩
      exact (hg_eq i hi3 hi420).1
  let fT (k : ℕ) : ℝ := if k ≤ 420 then fSeq k else 0
  have hfT_nn : ∀ k, 0 ≤ fT k := fun k => by
    dsimp only [fT]; split_ifs with hk
    · by_cases h3 : 3 ≤ k
      · exact hnn_up k h3 hk
      · interval_cases k <;> simp [fSeq]
    · exact le_rfl
  have hfT_cert := cert_bbmst_up_to_420 hfT_nn (by simp [fT, fSeq_three]) fun r hr3 hr420 h4r => by
    have h1 : fT r = fSeq r := by simp [fT, (by omega : r ≤ 420)]
    have h2 : fT (r + 1) = fSeq (r + 1) := by simp [fT, (by omega : r + 1 ≤ 420)]
    rw [h1, h2, fSeq_succ hr3]
  have hf420_le : fSeq 420 ≤ (867 / 1600 : ℝ) * (Real.log (420 : ℝ) - 5 / 2) ^ 2 * 420 := by
    have h2800 : fSeq 420 ≤ 2800 := by simpa [fT] using hfT_cert.2
    have hl : (181 / 30 - 5 / 2 : ℝ) ≤ Real.log 420 - 5 / 2 := by linarith [log_420_ge]
    have hsq : (181 / 30 - 5 / 2 : ℝ) ^ 2 ≤ (Real.log 420 - 5 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hl 2
    nlinarith
  have htail : ∀ k : ℕ, 420 ≤ k →
      0 ≤ fSeq k ∧
      fSeq k ≤ (867 / 1600 : ℝ) * (Real.log (k : ℝ) - 5 / 2) ^ 2 * (k : ℝ) ∧
      4 * fSeq k < 3 * ((Nat.nth Nat.Prime k : ℝ) - 1) ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hnn := hnn_up 420 (by omega) le_rfl
      -- p_{420} ≥ 421 > 420, and 3 * (420 - 1)^2 = 526683 > 11200 = 4 * 2800.
      have hp420 : (420 : ℝ) ≤ (Nat.nth Nat.Prime 420 : ℝ) := by
        have hge : ∀ m : ℕ, m + 1 ≤ Nat.nth Nat.Prime m := fun m => by
          induction m with
          | zero => exact Nat.le_of_lt (hpr 0).one_lt
          | succ m ihm =>
            have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
              Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
            omega
        exact_mod_cast (by have := hge 420; omega : 420 ≤ Nat.nth Nat.Prime 420)
      refine ⟨hnn, hf420_le, ?_⟩
      have h2800 : fSeq 420 ≤ 2800 := by simpa [fT] using hfT_cert.2
      nlinarith
    | succ k hk ih =>
      have ⟨hnn_k, hle_k, h4_k⟩ := ih
      have hstep := bbmst_tail_step (i := k + 1) (by omega) hnn_k (by simpa using hle_k)
      have hf_eq := fSeq_succ (by omega : 3 ≤ k)
      have hle_next : fSeq (k + 1) ≤
          (867 / 1600 : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - 5 / 2) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
        rw [hf_eq]; exact hstep.2
      have hpr2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast (hpr k).two_le
      have hpm1 : 0 < (Nat.nth Nat.Prime k : ℝ) - 1 := by linarith
      have hden : 0 < 1 - (4 / 3 : ℝ) * fSeq k / ((Nat.nth Nat.Prime k : ℝ) - 1) ^ 2 := by
        have hlt1 : (4 / 3 : ℝ) * fSeq k / ((Nat.nth Nat.Prime k : ℝ) - 1) ^ 2 < 1 := by
          rw [div_lt_one (pow_pos hpm1 2)]; linarith
        linarith
      have hnum : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime k : ℝ) - 1) /
          ((Nat.nth Nat.Prime k : ℝ) - 1) ^ 2 := by
        have : 0 ≤ 3 * (Nat.nth Nat.Prime k : ℝ) - 1 := by linarith
        positivity
      have hnn_next : 0 ≤ fSeq (k + 1) := by
        rw [hf_eq]; exact mul_nonneg (div_nonneg hnum hden.le) hnn_k
      have hstep_next := bbmst_tail_step (i := k + 2) (by omega) hnn_next (by simpa using hle_next)
      refine ⟨hnn_next, hle_next, ?_⟩
      simpa using hstep_next.1
  intro i hi3
  by_cases hi420 : i < 420
  · refine ⟨hnn_up i hi3 hi420.le, ?_⟩
    simpa [fT, hi420.le] using hfT_cert.1 i hi3 hi420
  · have h := htail i (by omega)
    exact ⟨h.1, h.2.2⟩

/-- Minimal covering with no prime-power moduli exists given any antichain covering of `ℤ`. -/
private lemma exists_no_pp_covering {D₀ : Finset ℕ} {res : ℕ → ℤ}
    (hge2 : ∀ d ∈ D₀, 2 ≤ d) (hant : IsDivAntichain D₀)
    (hcov : ∀ z : ℤ, ∃ d ∈ D₀, z ≡ res d [ZMOD (d : ℤ)]) :
    ∃ D : Finset ℕ, (∀ d ∈ D, 2 ≤ d) ∧ IsDivAntichain D ∧
      (∀ d ∈ D, ∀ q k : ℕ, q.Prime → d ≠ q ^ k) ∧
      (∀ z : ℤ, ∃ d ∈ D, z ≡ res d [ZMOD (d : ℤ)]) := by
  let P (k : ℕ) : Prop :=
    ∃ D : Finset ℕ, D.card = k ∧ (∀ d ∈ D, 2 ≤ d) ∧ IsDivAntichain D ∧
      (∀ z : ℤ, ∃ d ∈ D, z ≡ res d [ZMOD (d : ℤ)])
  have hex : ∃ k, P k := ⟨D₀.card, D₀, rfl, hge2, hant, hcov⟩
  classical
  let kmin := Nat.find hex
  obtain ⟨D, hcard, hDge2, hDant, hDcov⟩ := Nat.find_spec hex
  have hmin : ∀ D' : Finset ℕ, D'.card < D.card →
      ¬ ((∀ d ∈ D', 2 ≤ d) ∧ IsDivAntichain D' ∧
          ∀ z : ℤ, ∃ d ∈ D', z ≡ res d [ZMOD (d : ℤ)]) := by
    intro D' hlt ⟨h1, h2, h3⟩
    exact Nat.find_min hex (hcard ▸ hlt) ⟨D', rfl, h1, h2, h3⟩
  refine ⟨D, hDge2, hDant, ?_, hDcov⟩
  intro d₀ hd₀ q k hq hpow
  subst hpow
  have hk1 : 1 ≤ k := by
    have h2 := hDge2 _ hd₀
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    subst hk0; norm_num at h2
  let D' := D.erase (q ^ k)
  have hcard_lt : D'.card < D.card := Finset.card_erase_lt_of_mem hd₀
  have hnot_cov : ¬ ∀ z : ℤ, ∃ d ∈ D', z ≡ res d [ZMOD (d : ℤ)] := fun hc' =>
    hmin D' hcard_lt ⟨fun d hd => hDge2 d (Finset.mem_of_mem_erase hd),
      fun a ha b hb hab => hDant a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab,
      hc'⟩
  push Not at hnot_cov
  obtain ⟨z₀, hz₀⟩ := hnot_cov
  let M : ℕ := D'.lcm id
  have hM_not_dvd : ¬ q ^ k ∣ M := by
    intro hdvd
    have hM_pos : 0 < M := by
      have : ∀ S : Finset ℕ, (∀ d ∈ S, 0 < d) → 0 < S.lcm id := fun S hS => by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
          rw [Finset.lcm_insert]
          exact Nat.lcm_pos (hS a (Finset.mem_insert_self _ _))
            (ih fun d hd => hS d (Finset.mem_insert_of_mem hd))
      exact this D' fun d hd => by have := hDge2 d (Finset.mem_of_mem_erase hd); omega
    have hle_fac : ∀ S : Finset ℕ, (∀ d ∈ S, 0 < d) →
        (S.lcm id).factorization q ≤ S.sup (fun d => d.factorization q) := fun S hS => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        rw [Finset.lcm_insert, Finset.sup_insert,
          show GCDMonoid.lcm (id a) (s.lcm id) = Nat.lcm a (s.lcm id) from rfl,
          Nat.factorization_lcm (hS a (Finset.mem_insert_self _ _)).ne' (by
            have hpos : ∀ T : Finset ℕ, (∀ d ∈ T, 0 < d) → 0 < T.lcm id := fun T hT => by
              induction T using Finset.induction_on with
              | empty => simp
              | @insert x t _ iht =>
                rw [Finset.lcm_insert]
                exact Nat.lcm_pos (hT x (Finset.mem_insert_self _ _))
                  (iht fun d hd => hT d (Finset.mem_insert_of_mem hd))
            exact (hpos s fun d hd => hS d (Finset.mem_insert_of_mem hd)).ne')]
        simp only [Finsupp.sup_apply]
        exact max_le_max le_rfl (ih fun d hd => hS d (Finset.mem_insert_of_mem hd))
    have hk_le_sup : k ≤ D'.sup (fun d => d.factorization q) := by
      have h1 := (hq.pow_dvd_iff_le_factorization hM_pos.ne').mp hdvd
      exact h1.trans (hle_fac D' fun d hd => by have := hDge2 d (Finset.mem_of_mem_erase hd); omega)
    have hD'_ne : D'.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sup_empty] at hk_le_sup; simp at hk_le_sup; omega
    obtain ⟨d₁, hd₁, hsup_eq⟩ := Finset.exists_mem_eq_sup D' hD'_ne (fun d => d.factorization q)
    have hk_le_d1 : k ≤ d₁.factorization q := hsup_eq ▸ hk_le_sup
    have hd1_pos : 0 < d₁ := by have := hDge2 d₁ (Finset.mem_of_mem_erase hd₁); omega
    have hpow_dvd : q ^ k ∣ d₁ := (hq.pow_dvd_iff_le_factorization hd1_pos.ne').mpr hk_le_d1
    have heq := hDant (q ^ k) hd₀ d₁ (Finset.mem_of_mem_erase hd₁) hpow_dvd
    exact (Finset.ne_of_mem_erase hd₁) heq.symm
  -- Either z₀ or z₀ + M misses res (q ^ k) mod q ^ k, while both miss every d ∈ D'!
  have hmiss_D' : ∀ z : ℤ, z ≡ z₀ [ZMOD (M : ℤ)] → ∀ d ∈ D', ¬ z ≡ res d [ZMOD (d : ℤ)] :=
    fun z hzz d hd hzd => hz₀ d hd ((hzz.of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hd))).symm.trans hzd)
  by_cases h0 : z₀ ≡ res (q ^ k) [ZMOD ((q ^ k : ℕ) : ℤ)]
  · obtain ⟨d, hd, hzd⟩ := hDcov (z₀ + (M : ℤ))
    by_cases hdeq : d = q ^ k
    · subst hdeq
      have hM_mod : (M : ℤ) ≡ 0 [ZMOD ((q ^ k : ℕ) : ℤ)] := by
        have := hzd.trans h0.symm
        simpa using Int.ModEq.sub_right z₀ this
      have : ((q ^ k : ℕ) : ℤ) ∣ (M : ℤ) := by
        have := Int.modEq_zero_iff_dvd.mp hM_mod; exact this
      exact hM_not_dvd (Int.natCast_dvd_natCast.mp this)
    · exact hmiss_D' (z₀ + (M : ℤ)) (by
        change (z₀ + (M : ℤ)) % (M : ℤ) = z₀ % (M : ℤ)
        exact Int.add_emod_right z₀ M) d (Finset.mem_erase.mpr ⟨hdeq, hd⟩) hzd
  · obtain ⟨d, hd, hzd⟩ := hDcov z₀
    by_cases hdeq : d = q ^ k
    · subst hdeq; exact h0 hzd
    · exact hmiss_D' z₀ Int.ModEq.rfl d (Finset.mem_erase.mpr ⟨hdeq, hd⟩) hzd

/-- No finite collection of `≥ 2` pairwise non-dividing moduli covers `ℤ`. -/
theorem no_antichain_covering {D₀ : Finset ℕ} {res : ℕ → ℤ}
    (hge2 : ∀ d ∈ D₀, 2 ≤ d) (hant : IsDivAntichain D₀)
    (hcov : ∀ z : ℤ, ∃ d ∈ D₀, z ≡ res d [ZMOD (d : ℤ)]) : False := by
  obtain ⟨D, hDge2, hDant, hDnopp, hDcov⟩ := exists_no_pp_covering hge2 hant hcov
  have hD_pos : ∀ d ∈ D, 0 < d := fun d hd => by have := hDge2 d hd; omega
  let Qmax : ℕ := D.lcm id
  have hQmax_pos : 0 < Qmax := by
    induction D using Finset.induction_on with
    | empty => simp [Qmax]
    | @insert a s _ ih =>
      show 0 < (insert a s).lcm id
      rw [Finset.lcm_insert]
      exact Nat.lcm_pos (hD_pos a (Finset.mem_insert_self _ _))
        (by
          have : ∀ T : Finset ℕ, (∀ d ∈ T, 0 < d) → 0 < T.lcm id := fun T hT => by
            induction T using Finset.induction_on with
            | empty => simp
            | @insert x t _ iht =>
              rw [Finset.lcm_insert]
              exact Nat.lcm_pos (hT x (Finset.mem_insert_self _ _))
                (iht fun d hd => hT d (Finset.mem_insert_of_mem hd))
          exact this s fun d hd => hD_pos d (Finset.mem_insert_of_mem hd))
  let n : ℕ := max 420 (Nat.count Nat.Prime (Qmax + 1))
  have hpr : ∀ k, (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hnth0 : Nat.nth Nat.Prime 0 = 2 := by
    rw [show (0 : ℕ) = Nat.count Nat.Prime 2 by decide, Nat.nth_count (by norm_num : Nat.Prime 2)]
  have hnth1 : Nat.nth Nat.Prime 1 = 3 := by
    rw [show (1 : ℕ) = Nat.count Nat.Prime 3 by decide, Nat.nth_count (by norm_num : Nat.Prime 3)]
  have hnth2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [show (2 : ℕ) = Nat.count Nat.Prime 5 by decide, Nat.nth_count (by norm_num : Nat.Prime 5)]
  have hnth3 : Nat.nth Nat.Prime 3 = 7 := by
    rw [show (3 : ℕ) = Nat.count Nat.Prime 7 by decide, Nat.nth_count (by norm_num : Nat.Prime 7)]
  let C : SieveCtx := {
    n := n
    hn := by omega
    p := fun i => Nat.nth Nat.Prime i.1
    hp := fun i => hpr i.1
    hinj := fun i j h => Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
    hp0 := hnth0
    hp1 := hnth1
    hp2 := hnth2
    hp_ge7 := fun i hi => by
      have hmono : Nat.nth Nat.Prime 3 ≤ Nat.nth Nat.Prime i.1 :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi
      omega
    γ := fun i => Qmax.factorization (Nat.nth Nat.Prime i.1)
    D := D
    hD_pos := hD_pos
    hD_ant := hDant
    hD_nopp := hDnopp
    hD_dvd := fun d hd => by
      refine dvd_trans (Finset.dvd_lcm (f := id) hd) ?_
      have hQeq : Qmax = ∏ q ∈ Qmax.primeFactors, q ^ Qmax.factorization q :=
        (Nat.prod_factorization_pow_eq_self hQmax_pos.ne').symm
      let img := Finset.univ.image (fun i : Fin n => Nat.nth Nat.Prime i.1)
      have hsub : Qmax.primeFactors ⊆ img := by
        intro q hq
        have hqpr := Nat.prime_of_mem_primeFactors hq
        have hqle : q ≤ Qmax := Nat.le_of_dvd hQmax_pos (Nat.dvd_of_mem_primeFactors hq)
        have hcnt_lt : Nat.count Nat.Prime q < n := by
          have h1 : Nat.count Nat.Prime q < Nat.count Nat.Prime (Qmax + 1) :=
            Nat.count_strict_mono hqpr (by omega)
          omega
        exact Finset.mem_image.mpr ⟨⟨Nat.count Nat.Prime q, hcnt_lt⟩, Finset.mem_univ _,
          Nat.nth_count hqpr⟩
      have hprod_eq : ∏ i : Fin n, Nat.nth Nat.Prime i.1 ^ Qmax.factorization (Nat.nth Nat.Prime i.1) =
          ∏ q ∈ img, q ^ Qmax.factorization q := by
        rw [Finset.prod_image (fun i _ j _ h => Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h))]
      have hdiv := Finset.prod_dvd_prod_of_subset Qmax.primeFactors img
        (fun q => q ^ Qmax.factorization q) hsub
      rw [← hprod_eq] at hdiv
      exact (dvd_of_eq hQeq).trans hdiv
    res := res
    δ := fun i => if i < 3 then 0 else 1 / 4
    hδ_zero := fun i hi => by simp [hi]
    hδ_val := fun i hi => by simp [show ¬ i < 3 by omega]
  }
  -- Inductive sieve invariant: for all 3 ≤ i ≤ n, 0 < μ_i and (17/10) * P_i / μ_i ≤ fSeq i
  let μ (i : ℕ) : ℝ := 1 - ∑ j ∈ Finset.range i, ∑ z ∈ C.B_at j, (C.Pr (j + 1) z : ℝ)
  let P (i : ℕ) : ℝ := ∏ j ∈ Finset.Ico 3 i,
    (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime j : ℝ) - 1) / ((Nat.nth Nat.Prime j : ℝ) - 1) ^ 2)
  have hinv : ∀ i : ℕ, 3 ≤ i → i ≤ n → 0 < μ i ∧ (17 / 10 : ℝ) * P i / μ i ≤ fSeq i := by
    intro i hi3 hin
    induction i, hi3 using Nat.le_induction with
    | base =>
      have h3 := C.sum_first_three_B_le
      have h3r : (∑ j ∈ Finset.range 3, ∑ z ∈ C.B_at j, (C.Pr (j + 1) z : ℝ)) ≤ 1 / 3 := by
        rw [show Finset.range 3 = {0, 1, 2} by decide, Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        have hcast : ((∑ z ∈ C.B_at 0, C.Pr 1 z) + (∑ z ∈ C.B_at 1, C.Pr 2 z) +
            (∑ z ∈ C.B_at 2, C.Pr 3 z) : ℚ) ≤ 1 / 3 := h3
        have hr : (((∑ z ∈ C.B_at 0, C.Pr 1 z) + (∑ z ∈ C.B_at 1, C.Pr 2 z) +
            (∑ z ∈ C.B_at 2, C.Pr 3 z) : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by exact_mod_cast hcast
        push_cast at hr; linarith
      have hμ3 : (2 / 3 : ℝ) ≤ μ 3 := by dsimp only [μ]; linarith
      have hP3 : P 3 = 1 := by simp [P]
      refine ⟨by linarith, ?_⟩
      rw [hP3, mul_one, fSeq_three, div_le_iff₀ (by linarith)]; linarith
    | succ i hi3 ih =>
      have ⟨hμ_pos, hrat⟩ := ih (by omega)
      have ⟨hf_nn, h4_lt⟩ := fSeq_bounds i hi3
      have hCn : C.n = n := rfl
      have hM2_q := (C.Pr_B_le_second_moment hi3).trans
        (mul_le_mul_of_nonneg_left (C.M2_schinzel_le hi3 (by rw [hCn]; omega)) (by norm_num : (0 : ℚ) ≤ 4 / 3))
      have hM2_r : ∑ z ∈ C.B_at i, (C.Pr (i + 1) z : ℝ) ≤
          (4 / 3 : ℝ) * (17 / 10 : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * P i := by
        have hr : ((∑ z ∈ C.B_at i, C.Pr (i + 1) z : ℚ) : ℝ) ≤
            (((4 / 3 : ℚ) * ((17 / 10 : ℚ) / ((C.p ⟨i, by rw [hCn]; omega⟩ : ℚ) - 1) ^ 2 *
              ∏ j ∈ Finset.univ.filter (fun j : Fin C.n => 3 ≤ j.1 ∧ j.1 < i),
                (1 + (4 / 3 : ℚ) * (3 * (C.p j : ℚ) - 1) / ((C.p j : ℚ) - 1) ^ 2)) : ℚ) : ℝ) := by
          exact_mod_cast hM2_q
        push_cast at hr
        have hpeq : (∏ j ∈ Finset.univ.filter (fun j : Fin C.n => 3 ≤ j.1 ∧ j.1 < i),
            (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime j.1 : ℝ) - 1) /
              ((Nat.nth Nat.Prime j.1 : ℝ) - 1) ^ 2)) = P i := by
          dsimp only [P]
          refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
          · intro j hj; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          · intro _ _ _ _ h; exact Fin.ext h
          · intro k hk; have ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
            exact ⟨⟨k, by rw [hCn]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
          · intro _ _; rfl
        have hrew : (∏ j ∈ Finset.univ.filter (fun j : Fin C.n => 3 ≤ j.1 ∧ j.1 < i),
            (1 + (4 / 3 : ℝ) * (3 * (C.p j : ℝ) - 1) / ((C.p j : ℝ) - 1) ^ 2)) = P i := hpeq
        rw [hrew] at hr
        refine hr.trans_eq ?_
        have hcp : (C.p ⟨i, by rw [hCn]; omega⟩ : ℝ) = (Nat.nth Nat.Prime i : ℝ) := rfl
        rw [hcp]; ring
      have hpr2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime i : ℝ) := by exact_mod_cast (hpr i).two_le
      have hpm1 : 0 < (Nat.nth Nat.Prime i : ℝ) - 1 := by linarith
      have hB_le : ∑ z ∈ C.B_at i, (C.Pr (i + 1) z : ℝ) ≤
          (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * μ i := by
        have h1 : (17 / 10 : ℝ) * P i ≤ fSeq i * μ i := (div_le_iff₀ hμ_pos).mp hrat
        have h2 : (4 / 3 : ℝ) * (17 / 10 : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * P i =
            (4 / 3 : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * ((17 / 10 : ℝ) * P i) := by ring
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2)
        have h4 : (4 / 3 : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * (fSeq i * μ i) =
            (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 * μ i := by ring
        linarith
      have hμ_step : μ i * (1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) ≤ μ (i + 1) := by
        dsimp only [μ]; rw [Finset.sum_range_succ]; linarith
      have hden_pos : 0 < 1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 := by
        have hlt1 : (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 < 1 := by
          rw [div_lt_one (pow_pos hpm1 2)]; linarith
        linarith
      have hμ_next_pos : 0 < μ (i + 1) := lt_of_lt_of_le (mul_pos hμ_pos hden_pos) hμ_step
      have hP_succ : P (i + 1) = P i *
          (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
            ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) := by
        dsimp only [P]
        have hIco : Finset.Ico 3 (i + 1) = insert i (Finset.Ico 3 i) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp), mul_comm]
      have hnum_nn : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
          ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 := by
        have : 0 ≤ 3 * (Nat.nth Nat.Prime i : ℝ) - 1 := by linarith
        positivity
      refine ⟨hμ_next_pos, ?_⟩
      rw [hP_succ, fSeq_succ hi3]
      calc (17 / 10 : ℝ) * (P i * (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
              ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2)) / μ (i + 1)
          ≤ (17 / 10 : ℝ) * (P i * (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
              ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2)) /
              (μ i * (1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2)) := by
            have hPnn : 0 ≤ P i := Finset.prod_nonneg fun j _ => by
              have hjp : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast (hpr j).two_le
              have : 0 ≤ 3 * (Nat.nth Nat.Prime j : ℝ) - 1 := by linarith
              positivity
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos hμ_pos hden_pos) hμ_step
        _ = (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
              ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) /
              (1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) *
              ((17 / 10 : ℝ) * P i / μ i) := by field_simp [hμ_pos.ne', hden_pos.ne']
        _ ≤ (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
              ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) /
              (1 - (4 / 3 : ℝ) * fSeq i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) * fSeq i :=
            mul_le_mul_of_nonneg_left hrat (div_nonneg hnum_nn hden_pos.le)
  have hμn_pos : 0 < μ n := (hinv n (by omega) le_rfl).1
  have hsum_lt1 : ∑ i ∈ Finset.range C.n, ∑ z ∈ C.B_at i, C.Pr (i + 1) z < 1 := by
    have hr : ((∑ i ∈ Finset.range n, ∑ z ∈ C.B_at i, C.Pr (i + 1) z : ℚ) : ℝ) < (1 : ℝ) := by
      push_cast; dsimp only [μ] at hμn_pos; linarith
    exact_mod_cast hr
  obtain ⟨m, hm⟩ := C.not_covers_of_sum_B_lt_one hsum_lt1
  obtain ⟨d, hd, hmd⟩ := hDcov m
  exact hm d hd hmd

end JSP000475

namespace Erdos586

/--
Is there a covering system such that no two of the moduli divide each other?

Asked by Schinzel, motivated by a question of Erdős and Selfridge (see
[7](https://www.erdosproblems.com/7)). The answer is no, as proved by Balister, Bollobás,
Morris, Sahasrabudhe, and Tiba [BBMST22].

The moduli of a `CoveringSystem ℤ` are the ideals $(m_i)$; the modulus $m_i$ divides $m_j$
exactly when $(m_j)\subseteq (m_i)$.
-/
theorem erdos_586 :
    ¬ ∃ c : CoveringSystem ℤ, Pairwise fun i j ↦ ¬ c.moduli j ≤ c.moduli i := by
  rintro ⟨c, hpw⟩
  let := c.fintypeIndex
  let d : c.ι → ℕ := fun i => (Submodule.IsPrincipal.generator (c.moduli i)).natAbs
  have hspan : ∀ i : c.ι, c.moduli i = Ideal.span {(d i : ℤ)} := fun i => by
    have h1 := (Submodule.IsPrincipal.span_singleton_generator (c.moduli i)).symm
    rw [h1, Ideal.span_singleton_eq_span_singleton]
    exact Int.associated_natAbs _
  have hd_ge2 : ∀ i : c.ι, 2 ≤ d i := fun i => by
    have hne0 : d i ≠ 0 := fun h0 => c.ne_bot i (by rw [hspan i, h0]; simp)
    have hne1 : d i ≠ 1 := fun h1 => c.ne_top i (by rw [hspan i, h1]; simp [Ideal.span_singleton_one])
    omega
  have hd_inj : Function.Injective d := fun i j hij => by
    by_contra hne
    apply hpw hne
    rw [hspan i, hspan j, hij]
  let D : Finset ℕ := Finset.univ.image d
  have hDge2 : ∀ m ∈ D, 2 ≤ m := fun m hm => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact hd_ge2 i
  have hDant : JSP000475.IsDivAntichain D := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases hij : i = j
    · subst hij; rfl
    · exfalso; apply hpw hij
      rw [hspan i, hspan j, Ideal.span_singleton_le_span_singleton]
      exact Int.natCast_dvd_natCast.mpr hab
  classical
  let res : ℕ → ℤ := fun m =>
    if h : ∃ i : c.ι, d i = m then c.residue h.choose else 0
  have hcov : ∀ z : ℤ, ∃ m ∈ D, z ≡ res m [ZMOD (m : ℤ)] := by
    intro z
    have hmem : z ∈ ⋃ i, ({c.residue i} : Set ℤ) + (c.moduli i : Set ℤ) := by
      rw [c.unionCovers]; exact Set.mem_univ z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨r, hr, y, hy, rfl⟩ := Set.mem_add.mp hi
    rw [Set.mem_singleton_iff.mp hr]
    have hye : (d i : ℤ) ∣ y := by
      have : y ∈ Ideal.span {(d i : ℤ)} := hspan i ▸ hy
      exact Ideal.mem_span_singleton.mp this
    refine ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i), ?_⟩
    have hchoose : (⟨i, rfl⟩ : ∃ j : c.ι, d j = d i).choose = i :=
      hd_inj (Exists.choose_spec (⟨i, rfl⟩ : ∃ j : c.ι, d j = d i))
    have hres_eq : res (d i) = c.residue i := by
      dsimp only [res]
      rw [dite_eq_left ⟨i, rfl⟩, hchoose]
    rw [hres_eq]
    exact (Int.modEq_iff_dvd.mpr (by simpa using hye.neg_right)).symm
  exact JSP000475.no_antichain_covering hDge2 hDant hcov

end Erdos586
