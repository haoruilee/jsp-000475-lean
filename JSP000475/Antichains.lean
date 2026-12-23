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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic

/-!
# Finite Sums Over 3-Smooth and 5-Smooth Divisibility Antichains

Self-contained elementary proofs of the three antichain inequalities from
Balister–Bollobás–Morris–Sahasrabudhe–Tiba (Invent. Math. 2022, `arXiv:1811.03547`,
Section 9, Lemmas 9.2–9.4):

1. `sum_inv_five_smooth_antichain_le`: if `D` is a 5-smooth divisibility antichain containing
   no prime power (and not `1`), then `∑ d ∈ D, (1 : ℚ) / d ≤ 1 / 3`.
2. `sum_inv_lcm_three_smooth_le`: if `A, B` are 3-smooth divisibility antichains not both `{1}`
   and not both `{2, 3}`, then `∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / Nat.lcm a b ≤ 31 / 36`.
3. `sum_inv_lcm_five_smooth_le`: for any 5-smooth divisibility antichains `A, B`,
   `∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / Nat.lcm a b ≤ 17 / 10`.
-/

@[expose] public section

open Finset BigOperators

namespace JSP000475

/-- Finite identity for `∑_{t=1}^k (2t + 1) / p^t ≤ (3p - 1) / (p - 1)^2`. -/
lemma sum_odd_div_pow_le (p k : ℕ) (hp : 2 ≤ p) :
    ∑ t ∈ Finset.Icc 1 k, (2 * (t : ℚ) + 1) / (p : ℚ) ^ t ≤
      (3 * (p : ℚ) - 1) / ((p : ℚ) - 1) ^ 2 := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hexact : ∀ m : ℕ,
      ((p : ℚ) - 1) ^ 2 * ∑ t ∈ Finset.Icc 1 m, (2 * (t : ℚ) + 1) / (p : ℚ) ^ t =
        (3 * (p : ℚ) - 1) - ((2 * (m : ℚ) + 3) * (p : ℚ) - (2 * (m : ℚ) + 1)) / (p : ℚ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
      have hp0 : (p : ℚ) ≠ 0 := by
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
        linarith
      push_cast
      rw [pow_succ]
      field_simp [hp0]
      ring
  have hrem : 0 ≤ ((2 * (k : ℚ) + 3) * (p : ℚ) - (2 * (k : ℚ) + 1)) / (p : ℚ) ^ k := by
    apply div_nonneg
    · have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      nlinarith
    · positivity
  have hle : ((p : ℚ) - 1) ^ 2 * ∑ t ∈ Finset.Icc 1 k, (2 * (t : ℚ) + 1) / (p : ℚ) ^ t ≤
      3 * (p : ℚ) - 1 := by
    linarith [hexact k, hrem]
  exact (le_div_iff₀ (pow_pos hp1 2)).mpr (by linarith)

/-- `∑_{t=0}^k (2t + 1) / 5^t ≤ 15 / 8`. -/
lemma sum_odd_div_five_pow_le (k : ℕ) :
    ∑ t ∈ Finset.range (k + 1), (2 * (t : ℚ) + 1) / (5 : ℚ) ^ t ≤ 15 / 8 := by
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h := sum_odd_div_pow_le 5 k (by norm_num)
  norm_num at h ⊢
  linarith

/-- Finite geometric bound `∑_{t=1}^k 1 / p^t ≤ 1 / (p - 1)`. -/
lemma sum_inv_pow_le (p k : ℕ) (hp : 2 ≤ p) :
    ∑ t ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ t ≤ 1 / ((p : ℚ) - 1) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hexact : ∀ m : ℕ,
      ((p : ℚ) - 1) * ∑ t ∈ Finset.Icc 1 m, (1 : ℚ) / (p : ℚ) ^ t = 1 - 1 / (p : ℚ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), mul_add, ih, pow_succ]
      field_simp [hp0]; ring
  have hle : ((p : ℚ) - 1) * ∑ t ∈ Finset.Icc 1 k, (1 : ℚ) / (p : ℚ) ^ t ≤ 1 := by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ k := by positivity
    linarith [hexact k]
  exact (le_div_iff₀ hp1).mpr (by linarith)

/-- A finite set of natural numbers is a divisibility antichain if no distinct elements divide each
other. -/
def IsDivAntichain (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ∣ b → a = b

/-- A natural number is `p`-smooth if it is positive and every prime factor is `≤ p`. -/
def IsSmooth (p n : ℕ) : Prop :=
  0 < n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p

/-- Every `3`-smooth number equals `2^a * 3^b` uniquely. -/
lemma eq_two_pow_mul_three_pow_of_smooth3 {n : ℕ} (hn : IsSmooth 3 n) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  have hprod : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    (Nat.prod_factorization_pow_eq_self hn.1.ne').symm
  have hsub : n.primeFactors ⊆ {2, 3} := by
    intro q hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hle : q ≤ 3 := hn.2 q hpr (Nat.dvd_of_mem_primeFactors hq)
    have hge : 2 ≤ q := hpr.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hprod]
  calc ∏ q ∈ n.primeFactors, q ^ n.factorization q
      = ∏ q ∈ ({2, 3} : Finset ℕ), q ^ n.factorization q := by
          refine Finset.prod_subset hsub fun q hq hnot => ?_
          have hpr : q.Prime := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> norm_num
          rw [Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
            hnot (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn.1.ne'⟩)]
          simp
    _ = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
          rw [Finset.prod_pair (by norm_num)]
    _ = 2 ^ (∏ q ∈ n.primeFactors, q ^ n.factorization q).factorization 2 *
        3 ^ (∏ q ∈ n.primeFactors, q ^ n.factorization q).factorization 3 := by
          rw [← hprod]

/-- Every `5`-smooth number equals `5^k * m` where `m` is `3`-smooth. -/
lemma eq_five_pow_mul_smooth3_of_smooth5 {n : ℕ} (hn : IsSmooth 5 n) :
    ∃ k m : ℕ, IsSmooth 3 m ∧ n = 5 ^ k * m ∧ k = n.factorization 5 := by
  have hprod : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    (Nat.prod_factorization_pow_eq_self hn.1.ne').symm
  have hsub : n.primeFactors ⊆ {2, 3, 5} := by
    intro q hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hle : q ≤ 5 := hn.2 q hpr (Nat.dvd_of_mem_primeFactors hq)
    have hge : 2 ≤ q := hpr.two_le
    have hne4 : q ≠ 4 := fun h => by subst h; norm_num at hpr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hn_eq : n = 5 ^ n.factorization 5 * (2 ^ n.factorization 2 * 3 ^ n.factorization 3) := by
    rw [hprod]
    calc ∏ q ∈ n.primeFactors, q ^ n.factorization q
        = ∏ q ∈ ({2, 3, 5} : Finset ℕ), q ^ n.factorization q := by
            refine Finset.prod_subset hsub fun q hq hnot => ?_
            have hpr : q.Prime := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl <;> norm_num
            rw [Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
              hnot (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn.1.ne'⟩)]
            simp
      _ = 5 ^ n.factorization 5 * (2 ^ n.factorization 2 * 3 ^ n.factorization 3) := by
            rw [Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]; ring
      _ = 5 ^ (∏ q ∈ n.primeFactors, q ^ n.factorization q).factorization 5 *
          (2 ^ (∏ q ∈ n.primeFactors, q ^ n.factorization q).factorization 2 *
            3 ^ (∏ q ∈ n.primeFactors, q ^ n.factorization q).factorization 3) := by
            rw [← hprod]
  refine ⟨n.factorization 5, 2 ^ n.factorization 2 * 3 ^ n.factorization 3, ⟨by positivity, ?_⟩,
    hn_eq, rfl⟩
  intro q hpr hdvd
  rcases hpr.dvd_mul.mp hdvd with h2 | h3
  · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2); omega
  · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3); omega

/-- Divisibility of `2^a * 3^b` corresponds to componentwise inequality of exponents. -/
lemma two_three_dvd_iff {a₁ b₁ a₂ b₂ : ℕ} :
    2 ^ a₁ * 3 ^ b₁ ∣ 2 ^ a₂ * 3 ^ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  constructor
  · intro h
    constructor
    · have h1 : 2 ^ a₁ ∣ 2 ^ a₂ * 3 ^ b₂ := dvd_trans (dvd_mul_right _ _) h
      have hcop : Nat.Coprime (2 ^ a₁) (3 ^ b₂) :=
        (show Nat.Coprime 2 3 by norm_num).pow a₁ b₂
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h1)
    · have h1 : 3 ^ b₁ ∣ 2 ^ a₂ * 3 ^ b₂ := dvd_trans (dvd_mul_left _ _) h
      have hcop : Nat.Coprime (3 ^ b₁) (2 ^ a₂) :=
        (show Nat.Coprime 3 2 by norm_num).pow b₁ a₂
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_left h1)
  · rintro ⟨ha, hb⟩
    exact mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 3 hb)

/-- `lcm (2^a₁ * 3^b₁) (2^a₂ * 3^b₂) = 2^(max a₁ a₂) * 3^(max b₁ b₂)`. -/
lemma lcm_two_three (a₁ b₁ a₂ b₂ : ℕ) :
    Nat.lcm (2 ^ a₁ * 3 ^ b₁) (2 ^ a₂ * 3 ^ b₂) = 2 ^ max a₁ a₂ * 3 ^ max b₁ b₂ := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (two_three_dvd_iff.mpr ⟨le_max_left _ _, le_max_left _ _⟩)
      (two_three_dvd_iff.mpr ⟨le_max_right _ _, le_max_right _ _⟩)
  · have h1 : 2 ^ max a₁ a₂ ∣ Nat.lcm (2 ^ a₁ * 3 ^ b₁) (2 ^ a₂ * 3 ^ b₂) := by
      rcases le_total a₁ a₂ with h | h
      · rw [max_eq_right h]; exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _)
      · rw [max_eq_left h]; exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _)
    have h2 : 3 ^ max b₁ b₂ ∣ Nat.lcm (2 ^ a₁ * 3 ^ b₁) (2 ^ a₂ * 3 ^ b₂) := by
      rcases le_total b₁ b₂ with h | h
      · rw [max_eq_right h]; exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)
      · rw [max_eq_left h]; exact dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _)
    exact ((show Nat.Coprime 2 3 by norm_num).pow _ _).mul_dvd_of_dvd_of_dvd h1 h2

/-- A list of pairs `(a_i, b_i)` is an antichain chain if `a` is strictly decreasing and `b` is
strictly increasing. -/
def Is3Chain (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise fun p q => q.1 < p.1 ∧ p.2 < q.2

private lemma two_three_inj : Function.Injective (fun p : ℕ × ℕ => 2 ^ p.1 * 3 ^ p.2) := by
  intro p q h
  dsimp only at h
  have h1 : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := two_three_dvd_iff.mp (h ▸ dvd_rfl)
  have h2 : q.1 ≤ p.1 ∧ q.2 ≤ p.2 := two_three_dvd_iff.mp (h.symm ▸ dvd_rfl)
  exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i : Fin l.length, l[i.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

/-- Extract the canonical sorted list of exponent pairs from a `3`-smooth antichain. -/
lemma exists_chain_of_smooth3_antichain {D : Finset ℕ}
    (hsm : ∀ d ∈ D, IsSmooth 3 d) (hant : IsDivAntichain D) :
    ∃ L : List (ℕ × ℕ), Is3Chain L ∧ L.Nodup ∧
      D = L.toFinset.image (fun p => 2 ^ p.1 * 3 ^ p.2) ∧
      ∀ p ∈ L, 2 ^ p.1 * 3 ^ p.2 ∈ D := by
  let S : Finset (ℕ × ℕ) := D.image (fun d => (d.factorization 2, d.factorization 3))
  have hS_ant : ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 ∧ p.2 ≤ q.2 → p = q := by
    intro p hp q hq hle
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hq
    have hdvd : d₁ ∣ d₂ := by
      rw [eq_two_pow_mul_three_pow_of_smooth3 (hsm d₁ hd₁),
        eq_two_pow_mul_three_pow_of_smooth3 (hsm d₂ hd₂)]
      exact two_three_dvd_iff.mpr hle
    rw [hant d₁ hd₁ d₂ hd₂ hdvd]
  have hfst_inj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q := by
    intro p hp q hq h1
    rcases le_total p.2 q.2 with h2 | h2
    · exact hS_ant p hp q hq ⟨h1.le, h2⟩
    · exact (hS_ant q hq p hp ⟨h1.ge, h2⟩).symm
  -- Sort the first coordinates in descending order, then pick the unique matching pair!
  let A1 : List ℕ := ((S.image Prod.fst).sort (· ≤ ·)).reverse
  let pick (a : ℕ) : ℕ × ℕ :=
    match S.toList.find? (fun p => p.1 == a) with
    | some p => p
    | none => (a, 0)
  have hpick_mem : ∀ a ∈ S.image Prod.fst, pick a ∈ S ∧ (pick a).1 = a := by
    intro a ha
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp ha
    have hsome : ∃ p, S.toList.find? (fun p => p.1 == p₀.1) = some p := by
      cases hf : S.toList.find? (fun p => p.1 == p₀.1) with
      | none =>
        have hnone := List.find?_eq_none.mp hf p₀ (Finset.mem_toList.mpr hp₀)
        simp at hnone
      | some p => exact ⟨p, rfl⟩
    obtain ⟨p, hp⟩ := hsome
    have hpm : p ∈ S := Finset.mem_toList.mp (List.mem_of_find?_eq_some hp)
    have hpe : p.1 = p₀.1 := by simpa using List.find?_some hp
    exact ⟨by simp [pick, hp, hpm], by simp [pick, hp, hpe]⟩
  let L : List (ℕ × ℕ) := A1.map pick
  have hA1_nd : A1.Nodup := List.nodup_reverse.mpr (Finset.sort_nodup _ _)
  have hA1_pw : A1.Pairwise (· > ·) := by
    have hsort : ((S.image Prod.fst).sort (· ≤ ·)).Pairwise (· < ·) :=
      ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
    exact List.pairwise_reverse.mpr hsort
  have hA1_mem : ∀ a, a ∈ A1 ↔ a ∈ S.image Prod.fst := fun a => by
    simp [A1, Finset.mem_sort]
  have hL_pw : L.Pairwise (fun p q => q.1 < p.1 ∧ p.2 < q.2) := by
    rw [List.pairwise_map]
    refine hA1_pw.imp_of_mem fun {a b} ha hb hab => ?_
    have ⟨hpa, h1a⟩ := hpick_mem a ((hA1_mem a).mp ha)
    have ⟨hpb, h1b⟩ := hpick_mem b ((hA1_mem b).mp hb)
    refine ⟨by omega, ?_⟩
    by_contra h; push Not at h
    have heq := hS_ant (pick b) hpb (pick a) hpa ⟨by omega, h⟩
    have : (pick b).1 = (pick a).1 := congrArg Prod.fst heq
    omega
  have hL_nd : L.Nodup := hL_pw.imp fun h heq => by have := congrArg Prod.fst heq; omega
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ S := by
    intro p; constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact (hpick_mem a ((hA1_mem a).mp ha)).1
    · intro hp
      have ha : p.1 ∈ A1 := (hA1_mem p.1).mpr (Finset.mem_image_of_mem _ hp)
      have ⟨hpa, h1a⟩ := hpick_mem p.1 ((hA1_mem p.1).mp ha)
      have : pick p.1 = p := hfst_inj _ hpa p hp h1a
      rw [← this]; exact List.mem_map_of_mem ha
  refine ⟨L, hL_pw, hL_nd, ?_, ?_⟩
  · ext d
    simp only [Finset.mem_image, List.mem_toFinset, hL_mem]
    constructor
    · intro hd
      exact ⟨(d.factorization 2, d.factorization 3), Finset.mem_image_of_mem _ hd,
        (eq_two_pow_mul_three_pow_of_smooth3 (hsm d hd)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨d', hd', hdeq⟩ := Finset.mem_image.mp hp
      have : 2 ^ p.1 * 3 ^ p.2 = d' := by
        rw [← hdeq]; exact (eq_two_pow_mul_three_pow_of_smooth3 (hsm d' hd')).symm
      rw [this]; exact hd'
  · intro p hp
    have hpS : p ∈ S := (hL_mem p).mp hp
    obtain ⟨d', hd', hdeq⟩ := Finset.mem_image.mp hpS
    have : 2 ^ p.1 * 3 ^ p.2 = d' := by
      rw [← hdeq]; exact (eq_two_pow_mul_three_pow_of_smooth3 (hsm d' hd')).symm
    rw [this]; exact hd'

/-- Exact geometric identity for compressed `3`-smooth chains:
`∑_{i=0}^{k-1} 2^{-(k-1-i)} * 3^{-i} = 6 * (2^{-k} - 3^{-k})`. -/
lemma sum_compressed_three_smooth (k : ℕ) :
    ∑ i ∈ Finset.range k, ((1 : ℚ) / (2 ^ (k - 1 - i) * 3 ^ i : ℕ)) =
      6 * ((1 : ℚ) / 2 ^ k - (1 : ℚ) / 3 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpull : ∑ i ∈ Finset.range k, ((1 : ℚ) / (2 ^ (k - i) * 3 ^ i : ℕ)) =
        (1 / 2 : ℚ) * ∑ i ∈ Finset.range k, ((1 : ℚ) / (2 ^ (k - 1 - i) * 3 ^ i : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hsub : k - i = (k - 1 - i) + 1 := by omega
      rw [hsub, pow_succ]
      push_cast; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hpull, ih, pow_succ, pow_succ]
    push_cast; ring

/-- Any `3`-smooth chain of length `k` with `a_i ≥ k - 1 - i` and `b_i ≥ i` (automatic!). -/
lemma chain_lower_bounds {L : List (ℕ × ℕ)} (hc : Is3Chain L) :
    ∀ (i : ℕ) (hi : i < L.length), L.length - 1 - i ≤ (L[i]).1 ∧ i ≤ (L[i]).2 := by
  have hstep : ∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) → i < j →
      (L[j]).1 + (j - i) ≤ (L[i]).1 ∧ (L[i]).2 + (j - i) ≤ (L[j]).2 := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hpw := List.pairwise_iff_getElem.mp hc
      by_cases heq : i = j
      · subst heq
        have h := hpw i (i + 1) hi hj (by omega)
        omega
      · have hprev := ih (by omega) (by omega)
        have h := hpw j (j + 1) (by omega) hj (by omega)
        omega
  intro i hi
  constructor
  · by_cases hlast : i = L.length - 1
    · omega
    · have := (hstep i (L.length - 1) hi (by omega) (by omega)).1
      omega
  · by_cases hzero : i = 0
    · omega
    · have := (hstep 0 i (by omega) hi (by omega)).2
      omega

/-- Sum of reciprocals of any `3`-smooth chain of length `k` is at most
`6 * (2^{-k} - 3^{-k})`, and even smaller if it is not `{2^{k-1}, ..., 3^{k-1}}`. -/
lemma sum_inv_chain_le_compressed {L : List (ℕ × ℕ)} (hc : Is3Chain L) :
    (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ)).sum ≤
      6 * ((1 : ℚ) / 2 ^ L.length - (1 : ℚ) / 3 ^ L.length) := by
  rw [← sum_compressed_three_smooth L.length, list_sum_eq_fin_sum, ← Fin.sum_univ_eq_sum_range]
  have heq : ∑ i : Fin (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ)).length,
        (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ))[i.1] =
      ∑ i : Fin L.length, (1 : ℚ) / (2 ^ (L[i.1]).1 * 3 ^ (L[i.1]).2 : ℕ) :=
    Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.1, by simp [b.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => by simp)
  rw [heq]
  refine Finset.sum_le_sum fun i _ => ?_
  have ⟨h1, h2⟩ := chain_lower_bounds hc i.1 i.2
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1)
    (Nat.pow_le_pow_right (by norm_num) h2)

/-- Maximum of `6 * (2^{-k} - 3^{-k})` is `5/6` (at `k = 2`), and `0` at `k = 0`. -/
lemma compressed_le_five_sixths {k : ℕ} (hk1 : k ≠ 1) :
    6 * ((1 : ℚ) / 2 ^ k - (1 : ℚ) / 3 ^ k) ≤ 5 / 6 := by
  match k with
  | 0 => norm_num
  | 1 => exact absurd rfl hk1
  | 2 => norm_num
  | 3 => norm_num
  | k + 4 =>
    have hpow : 6 * ((1 : ℚ) / 2 ^ (k + 4) - (1 : ℚ) / 3 ^ (k + 4)) ≤
        6 * ((1 : ℚ) / 2 ^ (k + 4)) := by
      have : (0 : ℚ) ≤ (1 : ℚ) / 3 ^ (k + 4) := by positivity
      linarith
    have h2 : (16 : ℚ) ≤ (2 : ℚ) ^ (k + 4) := by
      have : (2 : ℕ) ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hdiv : (1 : ℚ) / 2 ^ (k + 4) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h2
    linarith

/-- Sum of reciprocals of any `3`-smooth antichain `D` satisfies `∑ 1/d ≤ 1`. -/
lemma sum_inv_smooth3_antichain_le_one {D : Finset ℕ}
    (hsm : ∀ d ∈ D, IsSmooth 3 d) (hant : IsDivAntichain D) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) ≤ 1 := by
  by_cases h1 : 1 ∈ D
  · have hD : D = {1} := by
      ext d; constructor
      · intro hd; exact Finset.mem_singleton.mpr (hant 1 h1 d hd (one_dvd d)).symm
      · intro hd; rw [Finset.mem_singleton.mp hd]; exact h1
    rw [hD]; norm_num
  · obtain ⟨L, hc, hnd, hEq, _⟩ := exists_chain_of_smooth3_antichain hsm hant
    have hsum_eq : ∑ d ∈ D, (1 : ℚ) / (d : ℚ) =
        (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ)).sum := by
      rw [hEq, Finset.sum_image (fun p _ q _ h => two_three_inj h), List.sum_toFinset _ hnd]
    rw [hsum_eq]
    have h1 := sum_inv_chain_le_compressed hc
    have h2 : 6 * ((1 : ℚ) / 2 ^ L.length - (1 : ℚ) / 3 ^ L.length) ≤ 1 := by
      by_cases hk1 : L.length = 1
      · rw [hk1]; norm_num
      · exact (compressed_le_five_sixths hk1).trans (by norm_num)
    exact h1.trans h2

/-- If `1 ∉ D`, a `3`-smooth antichain satisfies `∑ 1/d ≤ 5/6`. -/
lemma sum_inv_smooth3_antichain_no_one {D : Finset ℕ}
    (hsm : ∀ d ∈ D, IsSmooth 3 d) (hant : IsDivAntichain D) (hno1 : 1 ∉ D) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) ≤ 5 / 6 := by
  obtain ⟨L, hc, hnd, hEq, hmem⟩ := exists_chain_of_smooth3_antichain hsm hant
  have hsum_eq : ∑ d ∈ D, (1 : ℚ) / (d : ℚ) =
      (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ)).sum := by
    rw [hEq, Finset.sum_image (fun p _ q _ h => two_three_inj h), List.sum_toFinset _ hnd]
  rw [hsum_eq]
  by_cases hk : L.length = 1
  · match hL : L with
    | [p] =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hne : p ≠ (0, 0) := by
        intro h; subst h; exact hno1 (by simpa using hmem (0, 0) (by simp [hL]))
      have hge2 : 2 ≤ 2 ^ p.1 * 3 ^ p.2 := by
        by_contra hlt; push Not at hlt
        have hp1 : p.1 = 0 := by by_contra h0; have : 2 ≤ 2 ^ p.1 := Nat.le_self_pow h0 2; nlinarith [Nat.one_le_pow p.2 3 (by norm_num)]
        have hp2 : p.2 = 0 := by by_contra h0; have : 3 ≤ 3 ^ p.2 := Nat.le_self_pow h0 3; nlinarith [Nat.one_le_pow p.1 2 (by norm_num)]
        exact hne (Prod.ext hp1 hp2)
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) (by exact_mod_cast hge2)).trans (by norm_num)
    | [] => simp [hL] at hk
    | _ :: _ :: _ => simp [hL] at hk
  · exact (sum_inv_chain_le_compressed hc).trans (compressed_le_five_sixths hk)

/-- If `D` is a `3`-smooth antichain with `1 ∉ D` and `D ≠ {2, 3}`, then `∑ 1/d ≤ 11 / 18`. -/
lemma sum_inv_smooth3_antichain_ne_two_three {D : Finset ℕ}
    (hsm : ∀ d ∈ D, IsSmooth 3 d) (hant : IsDivAntichain D) (hno1 : 1 ∉ D)
    (hne : D ≠ {2, 3}) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) ≤ 11 / 18 := by
  obtain ⟨L, hc, hnd, hEq, hmem⟩ := exists_chain_of_smooth3_antichain hsm hant
  have hsum_eq : ∑ d ∈ D, (1 : ℚ) / (d : ℚ) =
      (L.map fun p => (1 : ℚ) / (2 ^ p.1 * 3 ^ p.2 : ℕ)).sum := by
    rw [hEq, Finset.sum_image (fun p _ q _ h => two_three_inj h), List.sum_toFinset _ hnd]
  rw [hsum_eq]
  have hchain_sum := sum_inv_chain_le_compressed hc
  match hL : L with
  | [] => norm_num
  | [p] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hne0 : p ≠ (0, 0) := fun h => hno1 (by subst h; simpa using hmem (0, 0) (by simp [hL]))
    have hge2 : 2 ≤ 2 ^ p.1 * 3 ^ p.2 := by
      by_contra hlt; push Not at hlt
      have hp1 : p.1 = 0 := by by_contra h0; have : 2 ≤ 2 ^ p.1 := Nat.le_self_pow h0 2; nlinarith [Nat.one_le_pow p.2 3 (by norm_num)]
      have hp2 : p.2 = 0 := by by_contra h0; have : 3 ≤ 3 ^ p.2 := Nat.le_self_pow h0 3; nlinarith [Nat.one_le_pow p.1 2 (by norm_num)]
      exact hne0 (Prod.ext hp1 hp2)
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) (by exact_mod_cast hge2)).trans (by norm_num)
  | [p, q] =>
    have hpw := List.pairwise_cons.mp (hL ▸ hc)
    have ⟨hgt1, hlt2⟩ := hpw.1 q (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h1 : p.1 ≥ 2
    · have h1q : (4 : ℚ) ≤ (2 ^ p.1 * 3 ^ p.2 : ℕ) := by
        have : 4 ≤ 2 ^ p.1 := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1
        have : 1 ≤ 3 ^ p.2 := Nat.one_le_pow _ _ (by norm_num)
        exact_mod_cast (by nlinarith : 4 ≤ 2 ^ p.1 * 3 ^ p.2)
      have h2q : (3 : ℚ) ≤ (2 ^ q.1 * 3 ^ q.2 : ℕ) := by
        have : 1 ≤ 2 ^ q.1 := Nat.one_le_pow _ _ (by norm_num)
        have : 3 ≤ 3 ^ q.2 := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (by omega : 1 ≤ q.2)
        exact_mod_cast (by nlinarith : 3 ≤ 2 ^ q.1 * 3 ^ q.2)
      have ha := one_div_le_one_div_of_le (by norm_num) h1q
      have hb := one_div_le_one_div_of_le (by norm_num) h2q
      linarith
    · have hp1 : p.1 = 1 := by omega
      have hq1 : q.1 = 0 := by omega
      by_cases h2 : q.2 ≥ 2
      · have h1q : (2 : ℚ) ≤ (2 ^ p.1 * 3 ^ p.2 : ℕ) := by
          rw [hp1]; exact_mod_cast (by nlinarith [Nat.one_le_pow p.2 3 (by norm_num)] : 2 ≤ 2 ^ 1 * 3 ^ p.2)
        have h2q : (9 : ℚ) ≤ (2 ^ q.1 * 3 ^ q.2 : ℕ) := by
          rw [hq1]; have : 9 ≤ 3 ^ q.2 := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) h2
          exact_mod_cast (by linarith : 9 ≤ 2 ^ 0 * 3 ^ q.2)
        have ha := one_div_le_one_div_of_le (by norm_num) h1q
        have hb := one_div_le_one_div_of_le (by norm_num) h2q
        linarith
      · have hq2 : q.2 = 1 := by omega
        have hp2 : p.2 = 0 := by omega
        exfalso; apply hne
        rw [hEq, hL]
        ext x; simp [hp1, hp2, hq1, hq2]
  | p :: q :: r :: rest =>
    rw [hL] at hchain_sum
    have hk : 3 ≤ (p :: q :: r :: rest).length := by simp
    refine hchain_sum.trans ?_
    have hval : 6 * ((1 : ℚ) / 2 ^ (p :: q :: r :: rest).length -
        (1 : ℚ) / 3 ^ (p :: q :: r :: rest).length) ≤ 11 / 18 := by
      generalize (p :: q :: r :: rest).length = k at hk ⊢
      match k with
      | 3 => norm_num
      | 4 => norm_num
      | k + 5 =>
        have h2 : (32 : ℚ) ≤ (2 : ℚ) ^ (k + 5) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 5 ≤ k + 5)
        have hdiv : (1 : ℚ) / 2 ^ (k + 5) ≤ 1 / 32 := one_div_le_one_div_of_le (by norm_num) h2
        have hpos : (0 : ℚ) ≤ (1 : ℚ) / 3 ^ (k + 5) := by positivity
        linarith
    exact hval

/-- If `D` is a `3`-smooth antichain containing no prime power (and not `1`), then
`∑ 1/d ≤ 1/6`. -/
lemma sum_inv_smooth3_no_pp {D : Finset ℕ}
    (_hsm : ∀ d ∈ D, IsSmooth 3 d) (hant : IsDivAntichain D)
    (hnopp : ∀ d ∈ D, ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ d = 2 ^ a * 3 ^ b) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) ≤ 1 / 6 := by
  let D' : Finset ℕ := D.image (· / 6)
  have hD_eq : D = D'.image (· * 6) := by
    ext d; constructor
    · intro hd
      obtain ⟨a, b, ha, hb, hdeq⟩ := hnopp d hd
      subst hdeq
      refine Finset.mem_image.mpr ⟨(2 ^ a * 3 ^ b) / 6, Finset.mem_image_of_mem _ hd, ?_⟩
      exact Nat.div_mul_cancel (by simpa using two_three_dvd_iff.mpr ⟨ha, hb⟩)
    · intro hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, b, ha, hb, rfl⟩ := hnopp d' hd'
      have hdvd : 6 ∣ 2 ^ a * 3 ^ b := by simpa using two_three_dvd_iff.mpr ⟨ha, hb⟩
      rwa [Nat.div_mul_cancel hdvd]
  have hsm' : ∀ x ∈ D', IsSmooth 3 x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, b, ha, hb, rfl⟩ := hnopp d hd
    have hdiv : (2 ^ a * 3 ^ b) / 6 = 2 ^ (a - 1) * 3 ^ (b - 1) := by
      have heq : 2 ^ a * 3 ^ b = (2 ^ (a - 1) * 3 ^ (b - 1)) * 6 := by
        have h2 : 2 ^ a = 2 ^ (a - 1) * 2 := by conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        have h3 : 3 ^ b = 3 ^ (b - 1) * 3 := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
        rw [h2, h3]; ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv]
    refine ⟨by positivity, fun q hpr hdvd => ?_⟩
    rcases hpr.dvd_mul.mp hdvd with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2); omega
    · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp (hpr.dvd_of_dvd_pow h3); omega
  have hant' : IsDivAntichain D' := by
    intro x hx y hy hxy
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := hnopp d₁ hd₁
    obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := hnopp d₂ hd₂
    have h6₁ : 6 ∣ 2 ^ a₁ * 3 ^ b₁ := by simpa using two_three_dvd_iff.mpr ⟨ha₁, hb₁⟩
    have h6₂ : 6 ∣ 2 ^ a₂ * 3 ^ b₂ := by simpa using two_three_dvd_iff.mpr ⟨ha₂, hb₂⟩
    have hdvd : 2 ^ a₁ * 3 ^ b₁ ∣ 2 ^ a₂ * 3 ^ b₂ := by
      rw [← Nat.div_mul_cancel h6₁, ← Nat.div_mul_cancel h6₂]
      exact mul_dvd_mul_right hxy 6
    rw [hant _ hd₁ _ hd₂ hdvd]
  rw [hD_eq, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by norm_num) h)]
  have hfac : ∑ x ∈ D', (1 : ℚ) / ((x * 6 : ℕ) : ℚ) = (1 / 6 : ℚ) * ∑ x ∈ D', (1 : ℚ) / (x : ℚ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [hfac]
  have hle := sum_inv_smooth3_antichain_le_one hsm' hant'
  linarith

/-- Decompose a `5`-smooth antichain `D` into slices `D_k = {m | 5^k * m ∈ D ∧ IsSmooth 3 m}`. -/
def slice5 (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (D.filter (fun d => d.factorization 5 = k)).image (fun d => d / 5 ^ k)

lemma mem_slice5_iff {D : Finset ℕ} (hsm : ∀ d ∈ D, IsSmooth 5 d) {k m : ℕ} :
    m ∈ slice5 D k ↔ IsSmooth 3 m ∧ 5 ^ k * m ∈ D := by
  constructor
  · intro hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    have ⟨hdD, hfk⟩ := Finset.mem_filter.mp hd
    obtain ⟨j, m', hm'3, hdeq, hjeq⟩ := eq_five_pow_mul_smooth3_of_smooth5 (hsm d hdD)
    have hjk : j = k := by rw [hjeq, hfk]
    subst hjk
    have hdiv : d / 5 ^ j = m' := by rw [hdeq, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv]; exact ⟨hm'3, hdeq ▸ hdD⟩
  · rintro ⟨hm3, hmem⟩
    have h5not : ¬ 5 ∣ m := fun h5 => by have := hm3.2 5 (by norm_num) h5; omega
    have hfk : (5 ^ k * m).factorization 5 = k := by
      rw [Nat.factorization_mul (by positivity) hm3.1.ne',
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
      simp [Nat.factorization_eq_zero_of_not_dvd h5not]
    refine Finset.mem_image.mpr ⟨5 ^ k * m, Finset.mem_filter.mpr ⟨hmem, hfk⟩, ?_⟩
    exact Nat.mul_div_cancel_left _ (by positivity)

lemma slice5_smooth3 {D : Finset ℕ} (hsm : ∀ d ∈ D, IsSmooth 5 d) (k : ℕ) :
    ∀ m ∈ slice5 D k, IsSmooth 3 m := fun _ hm => ((mem_slice5_iff hsm).mp hm).1

lemma slice5_antichain {D : Finset ℕ} (hsm : ∀ d ∈ D, IsSmooth 5 d) (hant : IsDivAntichain D) (k : ℕ) :
    IsDivAntichain (slice5 D k) := by
  intro a ha b hb hab
  have haD := ((mem_slice5_iff hsm).mp ha).2
  have hbD := ((mem_slice5_iff hsm).mp hb).2
  have heq := hant _ haD _ hbD (mul_dvd_mul_left (5 ^ k) hab)
  exact Nat.eq_of_mul_eq_mul_left (by positivity) heq

lemma slice5_cross_not_dvd {D : Finset ℕ} (hsm : ∀ d ∈ D, IsSmooth 5 d) (hant : IsDivAntichain D)
    {i j a b : ℕ} (hij : i < j) (ha : a ∈ slice5 D i) (hb : b ∈ slice5 D j) : ¬ a ∣ b := by
  intro hab
  have haD := ((mem_slice5_iff hsm).mp ha).2
  have hbD := ((mem_slice5_iff hsm).mp hb).2
  have heq := hant _ haD _ hbD (mul_dvd_mul (Nat.pow_dvd_pow 5 hij.le) hab)
  have h5a : (5 ^ i * a).factorization 5 = i := by
    have hsm3 := ((mem_slice5_iff hsm).mp ha).1
    have h5not : ¬ 5 ∣ a := fun h => by have := hsm3.2 5 (by norm_num) h; omega
    rw [Nat.factorization_mul (by positivity) hsm3.1.ne',
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd h5not]
  have h5b : (5 ^ j * b).factorization 5 = j := by
    have hsm3 := ((mem_slice5_iff hsm).mp hb).1
    have h5not : ¬ 5 ∣ b := fun h => by have := hsm3.2 5 (by norm_num) h; omega
    rw [Nat.factorization_mul (by positivity) hsm3.1.ne',
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
    simp [Nat.factorization_eq_zero_of_not_dvd h5not]
  have : i = j := by rw [← h5a, heq, h5b]
  omega

/-- Sum over a `5`-smooth antichain decomposes by `5`-adic valuation. -/
lemma sum_inv_decomp_five {D : Finset ℕ} (hsm : ∀ d ∈ D, IsSmooth 5 d)
    {K : ℕ} (hK : ∀ d ∈ D, d.factorization 5 ≤ K) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) =
      ∑ k ∈ Finset.range (K + 1), (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ) := by
  have hpart : D = (Finset.range (K + 1)).biUnion (fun k => D.filter (fun d => d.factorization 5 = k)) := by
    ext d; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hd; exact ⟨d.factorization 5, Nat.lt_succ_of_le (hK d hd), hd, rfl⟩
    · rintro ⟨_, _, hd, _⟩; exact hd
  have hdisj : Set.PairwiseDisjoint ((Finset.range (K + 1) : Finset ℕ) : Set ℕ)
      (fun k => D.filter (fun d => d.factorization 5 = k)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun d h1 h2 =>
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have himg : D.filter (fun d => d.factorization 5 = k) = (slice5 D k).image (fun m => 5 ^ k * m) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hd, hfk⟩
      obtain ⟨j, m, hm3, hdeq, hjeq⟩ := eq_five_pow_mul_smooth3_of_smooth5 (hsm d hd)
      have hjk : j = k := by rw [hjeq, hfk]
      subst hjk
      exact ⟨m, (mem_slice5_iff hsm).mpr ⟨hm3, hdeq ▸ hd⟩, hdeq.symm⟩
    · rintro ⟨m, hm, rfl⟩
      have ⟨hm3, hmem⟩ := (mem_slice5_iff hsm).mp hm
      have h5not : ¬ 5 ∣ m := fun h => by have := hm3.2 5 (by norm_num) h; omega
      refine ⟨hmem, ?_⟩
      rw [Nat.factorization_mul (by positivity) hm3.1.ne',
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
      simp [Nat.factorization_eq_zero_of_not_dvd h5not]
  rw [himg, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by push_cast; ring

/-- Lemma 9.2 (`BBMST22`): Any `5`-smooth divisibility antichain containing no prime power
(and not `1`) satisfies `∑ d ∈ D, 1 / d ≤ 1 / 3`. -/
theorem sum_inv_five_smooth_antichain_le {D : Finset ℕ}
    (hsm : ∀ d ∈ D, IsSmooth 5 d) (hant : IsDivAntichain D)
    (hnopp : ∀ d ∈ D, ∀ p k : ℕ, p.Prime → d ≠ p ^ k) :
    ∑ d ∈ D, (1 : ℚ) / (d : ℚ) ≤ 1 / 3 := by
  let K := D.sup (fun d => d.factorization 5)
  have hK : ∀ d ∈ D, d.factorization 5 ≤ K := fun d hd => Finset.le_sup (f := fun x => x.factorization 5) hd
  rw [sum_inv_decomp_five hsm hK]
  have hno1 : ∀ k : ℕ, 1 ≤ k → 1 ∉ slice5 D k := fun k hk h1 => by
    have hmem := ((mem_slice5_iff hsm).mp h1).2
    rw [mul_one] at hmem
    exact hnopp _ hmem 5 k (by norm_num) rfl
  have h0_le : ∑ m ∈ slice5 D 0, (1 : ℚ) / (m : ℚ) ≤ 1 / 6 := by
    refine sum_inv_smooth3_no_pp (slice5_smooth3 hsm 0) (slice5_antichain hsm hant 0) fun m hm => ?_
    have ⟨hm3, hmem⟩ := (mem_slice5_iff hsm).mp hm
    rw [pow_zero, one_mul] at hmem
    have heq := eq_two_pow_mul_three_pow_of_smooth3 hm3
    refine ⟨m.factorization 2, m.factorization 3, ?_, ?_, heq⟩
    · by_contra h0; push Not at h0
      have ha : m.factorization 2 = 0 := by omega
      rw [ha, pow_zero, one_mul] at heq
      exact hnopp _ hmem 3 (m.factorization 3) (by norm_num) heq
    · by_contra h0; push Not at h0
      have hb : m.factorization 3 = 0 := by omega
      rw [hb, pow_zero, mul_one] at heq
      exact hnopp _ hmem 2 (m.factorization 2) (by norm_num) heq
  by_cases h1_eq : slice5 D 1 = {2, 3}
  · have hhi : ∀ k : ℕ, 2 ≤ k → slice5 D k = ∅ := by
      intro k hk
      refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
      have ⟨hm3, _⟩ := (mem_slice5_iff hsm).mp hm
      have h23 := eq_two_pow_mul_three_pow_of_smooth3 hm3
      have h2mem : 2 ∈ slice5 D 1 := by rw [h1_eq]; simp
      have h3mem : 3 ∈ slice5 D 1 := by rw [h1_eq]; simp
      have ha0 : m.factorization 2 = 0 := by
        by_contra ha
        have hdvd : 2 ∣ m := by rw [h23]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _
        exact slice5_cross_not_dvd hsm hant (by omega : 1 < k) h2mem hm hdvd
      have hb0 : m.factorization 3 = 0 := by
        by_contra hb
        have hdvd : 3 ∣ m := by rw [h23]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hb) _
        exact slice5_cross_not_dvd hsm hant (by omega : 1 < k) h3mem hm hdvd
      have hm1 : m = 1 := by rw [h23, ha0, hb0]; norm_num
      exact hno1 k (by omega) (hm1 ▸ hm)
    have hsum_cut : ∑ k ∈ Finset.range (K + 1), (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ) ≤
        (1 / (5 : ℚ) ^ 0) * ∑ m ∈ slice5 D 0, (1 : ℚ) / (m : ℚ) +
        (1 / (5 : ℚ) ^ 1) * ∑ m ∈ slice5 D 1, (1 : ℚ) / (m : ℚ) := by
      by_cases hK0 : K = 0
      · rw [hK0]; simp; positivity
      · have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (K + 1) := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
        have heq_sum : ∑ k ∈ Finset.range (K + 1), (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ) =
            (1 / (5 : ℚ) ^ 0) * ∑ m ∈ slice5 D 0, (1 : ℚ) / (m : ℚ) +
            (1 / (5 : ℚ) ^ 1) * ∑ m ∈ slice5 D 1, (1 : ℚ) / (m : ℚ) := by
          calc _ = ∑ k ∈ ({0, 1} : Finset ℕ), (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ) := by
                symm; refine Finset.sum_subset hsub fun k _ hk => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                rw [hhi k (by omega)]; simp
            _ = _ := by rw [Finset.sum_pair (by norm_num)]
        exact heq_sum.le
    have h1_sum : ∑ m ∈ slice5 D 1, (1 : ℚ) / (m : ℚ) = 5 / 6 := by
      rw [h1_eq, Finset.sum_pair (by norm_num)]; norm_num
    rw [h1_sum] at hsum_cut
    have h0_eq : (1 / (5 : ℚ) ^ 0) * ∑ m ∈ slice5 D 0, (1 : ℚ) / (m : ℚ) =
        ∑ m ∈ slice5 D 0, (1 : ℚ) / (m : ℚ) := by norm_num
    linarith
  · have h1_le : ∑ m ∈ slice5 D 1, (1 : ℚ) / (m : ℚ) ≤ 11 / 18 :=
      sum_inv_smooth3_antichain_ne_two_three (slice5_smooth3 hsm 1) (slice5_antichain hsm hant 1)
        (hno1 1 le_rfl) h1_eq
    have hrest : ∑ k ∈ Finset.Icc 2 K, (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ) ≤ 1 / 24 := by
      calc ∑ k ∈ Finset.Icc 2 K, (1 / (5 : ℚ) ^ k) * ∑ m ∈ slice5 D k, (1 : ℚ) / (m : ℚ)
          ≤ ∑ k ∈ Finset.Icc 2 K, (1 / (5 : ℚ) ^ k) * (5 / 6) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (sum_inv_smooth3_antichain_no_one (slice5_smooth3 hsm k) (slice5_antichain hsm hant k)
                (hno1 k (by have := (Finset.mem_Icc.mp hk).1; omega))) (by positivity)
        _ = (1 / 6 : ℚ) * ∑ j ∈ Finset.Icc 1 (K - 1), (1 : ℚ) / (5 : ℚ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
            · intro j hj; have := Finset.mem_Icc.mp hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; have := (Finset.mem_Icc.mp hk).1
              rw [show k = (k - 1) + 1 by omega, pow_succ]; push_cast; ring
        _ ≤ (1 / 6 : ℚ) * (1 / ((5 : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_le 5 (K - 1) (by norm_num)) (by norm_num)
        _ = 1 / 24 := by norm_num
    by_cases hK0 : K = 0
    · rw [hK0]; norm_num at h0_le ⊢; linarith
    · have hsplit : Finset.range (K + 1) = insert 0 (insert 1 (Finset.Icc 2 K)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      norm_num at h0_le h1_le hrest ⊢
      linarith

/-- Compression bound for `∑_{a ∈ A} ∑_{b ∈ B} 1 / lcm a b` when `A, B` are `3`-smooth chains. -/
private lemma sum_inv_lcm_pair_le_single {A B : Finset ℕ}
    (hA : ∀ a ∈ A, IsSmooth 3 a) (hB : ∀ b ∈ B, IsSmooth 3 b) (_hantB : IsDivAntichain B) :
    ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) ≤
      (A.card : ℚ) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ) := by
  calc ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ)
      ≤ ∑ _a ∈ A, ∑ b ∈ B, (1 : ℚ) / (b : ℚ) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          one_div_le_one_div_of_le (by exact_mod_cast (hB b hb).1)
            (by exact_mod_cast Nat.le_of_dvd (Nat.lcm_pos (hA a ha).1 (hB b hb).1) (Nat.dvd_lcm_right a b))
    _ = (A.card : ℚ) * ∑ b ∈ B, (1 : ℚ) / (b : ℚ) := by simp

/-- For `k ≥ 5` and `m ≤ k`, `m * 6 * (2^{-k} - 3^{-k}) ≤ 31 / 36`. -/
private lemma card_mul_compressed_le {m k : ℕ} (hmk : m ≤ k) (hk5 : 5 ≤ k) :
    (m : ℚ) * (6 * ((1 : ℚ) / 2 ^ k - (1 : ℚ) / 3 ^ k)) ≤ 31 / 36 := by
  have h1 : (m : ℚ) * (6 * ((1 : ℚ) / 2 ^ k - (1 : ℚ) / 3 ^ k)) ≤
      (k : ℚ) * (6 * ((1 : ℚ) / 2 ^ k - (1 : ℚ) / 3 ^ k)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) (by
      have : (1 : ℚ) / 3 ^ k ≤ 1 / 2 ^ k := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_left (by norm_num) k)
      linarith)
  refine h1.trans ?_
  have hdec : ∀ j : ℕ, 5 ≤ j →
      ((j + 1 : ℕ) : ℚ) * (6 / 2 ^ (j + 1)) ≤ (j : ℚ) * (6 / 2 ^ j) := by
    intro j hj; push_cast; rw [pow_succ]
    have : ((j : ℚ) + 1) ≤ 2 * (j : ℚ) := by
      have : (5 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
      linarith
    have hpos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
    calc ((j : ℚ) + 1) * (6 / ((2 : ℚ) ^ j * 2))
        = (((j : ℚ) + 1) / 2) * (6 / (2 : ℚ) ^ j) := by ring
      _ ≤ (j : ℚ) * (6 / (2 : ℚ) ^ j) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  match k with
  | 5 => norm_num
  | 6 => norm_num
  | 7 => norm_num
  | k + 8 =>
    have hle6 : ∀ j : ℕ, ((j + 8 : ℕ) : ℚ) * (6 / 2 ^ (j + 8)) ≤ (8 : ℚ) * (6 / 2 ^ 8) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        exact (hdec (j + 8) (by omega)).trans ih
    have hpos3 : (0 : ℚ) ≤ (6 : ℚ) / 3 ^ (k + 8) := by positivity
    have hbd := hle6 k
    norm_num at hbd
    have hdrop : ((k + 8 : ℕ) : ℚ) * (6 * ((1 : ℚ) / 2 ^ (k + 8) - (1 : ℚ) / 3 ^ (k + 8))) ≤
        ((k + 8 : ℕ) : ℚ) * (6 / 2 ^ (k + 8)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [show (6 : ℚ) * (1 / 2 ^ (k + 8) - 1 / 3 ^ (k + 8)) = 6 / 2 ^ (k + 8) - 6 / 3 ^ (k + 8) by ring]
      linarith
    push_cast at hdrop hbd ⊢
    linarith

/-- Compression bound for `lcm` sums of two `3`-smooth chains. -/
private lemma sum_lcm_chains_mono {L₁ L₂ : List (ℕ × ℕ)} (h1 : Is3Chain L₁) (h2 : Is3Chain L₂) :
    (∑ i : Fin L₁.length, ∑ j : Fin L₂.length,
        (1 : ℚ) / (Nat.lcm (2 ^ (L₁[i.1]).1 * 3 ^ (L₁[i.1]).2)
                           (2 ^ (L₂[j.1]).1 * 3 ^ (L₂[j.1]).2) : ℚ)) ≤
      ∑ i : Fin L₁.length, ∑ j : Fin L₂.length,
        (1 : ℚ) / (2 ^ max (L₁.length - 1 - i.1) (L₂.length - 1 - j.1) *
                   3 ^ max i.1 j.1 : ℕ) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [lcm_two_three]
  have ⟨ha1, hb1⟩ := chain_lower_bounds h1 i.1 i.2
  have ⟨ha2, hb2⟩ := chain_lower_bounds h2 j.1 j.2
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.mul_le_mul
    (Nat.pow_le_pow_right (by norm_num) (max_le_max ha1 ha2))
    (Nat.pow_le_pow_right (by norm_num) (max_le_max hb1 hb2))

/-- Helper: value of the compressed `k × m` lcm sum. -/
private def compLcmSum (k m : ℕ) : ℚ :=
  ∑ i : Fin k, ∑ j : Fin m,
    (1 : ℚ) / (2 ^ max (k - 1 - i.1) (m - 1 - j.1) * 3 ^ max i.1 j.1 : ℕ)

/-- Direct finite verification of `compLcmSum k m ≤ 31 / 36` for `k, m ≤ 4` except `(1,1)` and `(2,2)`. -/
private lemma compLcmSum_le_small {k m : ℕ} (hk : k ≤ 4) (hm : m ≤ 4)
    (hne1 : ¬ (k = 1 ∧ m = 1)) (hne2 : ¬ (k = 2 ∧ m = 2)) :
    compLcmSum k m ≤ 31 / 36 := by
  interval_cases k <;> interval_cases m <;>
    simp_all [compLcmSum, Fin.sum_univ_succ] <;> norm_num

/-- Lemma 9.3 (`BBMST22`): For any two `3`-smooth divisibility antichains `A, B`,
`∑ a ∈ A, ∑ b ∈ B, 1 / lcm a b ≤ 31 / 36`, unless `A = B = {1}` or `A = B = {2, 3}`. -/
theorem sum_inv_lcm_three_smooth_le {A B : Finset ℕ}
    (hA : ∀ a ∈ A, IsSmooth 3 a) (hB : ∀ b ∈ B, IsSmooth 3 b)
    (hantA : IsDivAntichain A) (hantB : IsDivAntichain B)
    (hne1 : ¬ (A = {1} ∧ B = {1})) (hne2 : ¬ (A = {2, 3} ∧ B = {2, 3})) :
    ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) ≤ 31 / 36 := by
  obtain ⟨L₁, hc1, hnd1, hEq1, hmem1⟩ := exists_chain_of_smooth3_antichain hA hantA
  obtain ⟨L₂, hc2, hnd2, hEq2, hmem2⟩ := exists_chain_of_smooth3_antichain hB hantB
  have hlen1 : A.card = L₁.length := by
    rw [hEq1, Finset.card_image_of_injOn (fun p _ q _ h => two_three_inj h),
      List.toFinset_card_of_nodup hnd1]
  have hlen2 : B.card = L₂.length := by
    rw [hEq2, Finset.card_image_of_injOn (fun p _ q _ h => two_three_inj h),
      List.toFinset_card_of_nodup hnd2]
  have hsum_eq : ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) =
      ∑ i : Fin L₁.length, ∑ j : Fin L₂.length,
        (1 : ℚ) / (Nat.lcm (2 ^ (L₁[i.1]).1 * 3 ^ (L₁[i.1]).2)
                           (2 ^ (L₂[j.1]).1 * 3 ^ (L₂[j.1]).2) : ℚ) := by
    rw [hEq1, hEq2, Finset.sum_image (fun p _ q _ h => two_three_inj h)]
    have h1 := List.sum_toFinset (f := fun p : ℕ × ℕ => ∑ b ∈ L₂.toFinset.image (fun q : ℕ × ℕ => 2 ^ q.1 * 3 ^ q.2), (1 : ℚ) / (Nat.lcm (2 ^ p.1 * 3 ^ p.2) b : ℚ)) hnd1
    rw [h1, list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by simpa using i.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.1, by simp [b.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    simp only [List.getElem_map]
    rw [Finset.sum_image (fun p _ q _ h => two_three_inj h)]
    have h2 := List.sum_toFinset (f := fun q : ℕ × ℕ => (1 : ℚ) / (Nat.lcm (2 ^ (L₁[i.1]).1 * 3 ^ (L₁[i.1]).2) (2 ^ q.1 * 3 ^ q.2) : ℚ)) hnd2
    rw [h2, list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun j _ => ⟨j.1, by simpa using j.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ => ⟨⟨b.1, by simp [b.2]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => by simp)
  -- Large case: max |A| |B| ≥ 5
  by_cases hbig : 5 ≤ max L₁.length L₂.length
  · rcases le_total L₁.length L₂.length with hle | hle
    · have hk5 : 5 ≤ L₂.length := by rwa [max_eq_right hle] at hbig
      have h1 := sum_inv_lcm_pair_le_single hA hB hantB
      have h2 : ∑ b ∈ B, (1 : ℚ) / (b : ℚ) ≤
          6 * ((1 : ℚ) / 2 ^ L₂.length - (1 : ℚ) / 3 ^ L₂.length) := by
        rw [hEq2, Finset.sum_image (fun p _ q _ h => two_three_inj h),
          List.sum_toFinset _ hnd2]
        exact sum_inv_chain_le_compressed hc2
      exact (h1.trans (by rw [hlen1]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))).trans
        (card_mul_compressed_le hle hk5)
    · have hk5 : 5 ≤ L₁.length := by rwa [max_eq_left hle] at hbig
      have hcomm : ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) =
          ∑ b ∈ B, ∑ a ∈ A, (1 : ℚ) / (Nat.lcm b a : ℚ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Nat.lcm_comm]
      rw [hcomm]
      have h1 := sum_inv_lcm_pair_le_single hB hA hantA
      have h2 : ∑ a ∈ A, (1 : ℚ) / (a : ℚ) ≤
          6 * ((1 : ℚ) / 2 ^ L₁.length - (1 : ℚ) / 3 ^ L₁.length) := by
        rw [hEq1, Finset.sum_image (fun p _ q _ h => two_three_inj h),
          List.sum_toFinset _ hnd1]
        exact sum_inv_chain_le_compressed hc1
      exact (h1.trans (by rw [hlen2]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))).trans
        (card_mul_compressed_le hle hk5)
  · -- Small case: |A| ≤ 4 and |B| ≤ 4
    have hk4 : L₁.length ≤ 4 := by omega
    have hm4 : L₂.length ≤ 4 := by omega
    rw [hsum_eq]
    by_cases h11 : L₁.length = 1 ∧ L₂.length = 1
    · rcases h11 with ⟨hL1, hL2⟩
      match h1e : L₁, h2e : L₂ with
      | [p], [q] =>
        have hne00 : ¬ (p = (0, 0) ∧ q = (0, 0)) := by
          rintro ⟨rfl, rfl⟩; apply hne1; constructor
          · rw [hEq1, h1e]; simp
          · rw [hEq2, h2e]; simp
        simp only [lcm_two_three]
        have hpos : 1 ≤ max p.1 q.1 ∨ 1 ≤ max p.2 q.2 := by
          by_contra h; push Not at h
          exact hne00 ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
        have hge2 : (2 : ℚ) ≤ (2 ^ max p.1 q.1 * 3 ^ max p.2 q.2 : ℕ) := by
          rcases hpos with h | h
          · have : 2 ≤ 2 ^ max p.1 q.1 := Nat.le_self_pow (by omega) 2
            have : 1 ≤ 3 ^ max p.2 q.2 := Nat.one_le_pow _ _ (by norm_num)
            exact_mod_cast (by nlinarith : 2 ≤ 2 ^ max p.1 q.1 * 3 ^ max p.2 q.2)
          · have : 1 ≤ 2 ^ max p.1 q.1 := Nat.one_le_pow _ _ (by norm_num)
            have : 3 ≤ 3 ^ max p.2 q.2 := Nat.le_self_pow (by omega) 3
            exact_mod_cast (by nlinarith : 2 ≤ 2 ^ max p.1 q.1 * 3 ^ max p.2 q.2)
        have hsum1 : ∑ i : Fin [p].length, ∑ j : Fin [q].length,
            (1 : ℚ) / (2 ^ max [p][i.1].1 [q][j.1].1 * 3 ^ max [p][i.1].2 [q][j.1].2 : ℕ) =
            (1 : ℚ) / (2 ^ max p.1 q.1 * 3 ^ max p.2 q.2 : ℕ) := by simp
        rw [hsum1]
        exact (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hge2).trans (by norm_num)
      | [], _ => simp [h1e] at hL1
      | _ :: _ :: _, _ => simp [h1e] at hL1
      | [_], [] => simp [h2e] at hL2
      | [_], _ :: _ :: _ => simp [h2e] at hL2
    · by_cases h22 : L₁.length = 2 ∧ L₂.length = 2
      · rcases h22 with ⟨hL1, hL2⟩
        match h1e : L₁, h2e : L₂ with
        | [p₁, p₂], [q₁, q₂] =>
          have hcp := (List.pairwise_cons.mp (h1e ▸ hc1)).1 p₂ (by simp)
          have hcq := (List.pairwise_cons.mp (h2e ▸ hc2)).1 q₂ (by simp)
          have hnotboth : ¬ (p₁ = (1, 0) ∧ p₂ = (0, 1) ∧ q₁ = (1, 0) ∧ q₂ = (0, 1)) := by
            rintro ⟨rfl, rfl, rfl, rfl⟩; apply hne2
            constructor
            · rw [hEq1, h1e]; ext x; simp
            · rw [hEq2, h2e]; ext x; simp
          have hgap : 2 ≤ max p₁.1 q₁.1 ∨ 2 ≤ max p₂.2 q₂.2 ∨
              1 ≤ max p₁.2 q₁.2 ∨ 1 ≤ max p₂.1 q₂.1 := by
            by_contra h; push Not at h
            apply hnotboth
            exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega),
                   Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
          simp only [lcm_two_three]
          have hsum2 : (∑ i : Fin [p₁, p₂].length, ∑ j : Fin [q₁, q₂].length,
              (1 : ℚ) / (2 ^ max [p₁, p₂][i.1].1 [q₁, q₂][j.1].1 * 3 ^ max [p₁, p₂][i.1].2 [q₁, q₂][j.1].2 : ℕ)) =
              (1 : ℚ) / (2 ^ max p₁.1 q₁.1 * 3 ^ max p₁.2 q₁.2 : ℕ) +
              (1 : ℚ) / (2 ^ max p₁.1 q₂.1 * 3 ^ max p₁.2 q₂.2 : ℕ) +
              (1 : ℚ) / (2 ^ max p₂.1 q₁.1 * 3 ^ max p₂.2 q₁.2 : ℕ) +
              (1 : ℚ) / (2 ^ max p₂.1 q₂.1 * 3 ^ max p₂.2 q₂.2 : ℕ) := by
            change (∑ i : Fin 2, ∑ j : Fin 2,
              (1 : ℚ) / (2 ^ max [p₁, p₂][i.1].1 [q₁, q₂][j.1].1 * 3 ^ max [p₁, p₂][i.1].2 [q₁, q₂][j.1].2 : ℕ)) = _
            simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
              List.getElem_cons_zero, List.getElem_cons_succ]; ring
          rw [hsum2]
          have hd_le : ∀ (a₁ b₁ a₂ b₂ : ℕ), a₁ ≤ a₂ → b₁ ≤ b₂ →
              (1 : ℚ) / (2 ^ a₂ * 3 ^ b₂ : ℕ) ≤ (1 : ℚ) / (2 ^ a₁ * 3 ^ b₁ : ℕ) :=
            fun _ _ _ _ ha hb => one_div_le_one_div_of_le (by positivity)
              (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
                (Nat.pow_le_pow_right (by norm_num) hb)))
          have hm1 : 1 ≤ max p₁.1 q₁.1 := by omega
          have hm2 : 1 ≤ max p₂.2 q₂.2 := by omega
          have hm12 : 1 ≤ max p₁.1 q₂.1 := by omega
          have hm12b : 1 ≤ max p₁.2 q₂.2 := by omega
          have hm21 : 1 ≤ max p₂.1 q₁.1 := by omega
          have hm21b : 1 ≤ max p₂.2 q₁.2 := by omega
          rcases hgap with hg | hg | hg | hg
          · by_cases hp1 : 2 ≤ p₁.1
            · have h00' := hd_le 2 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) (le_trans hp1 (le_max_left _ _)) (Nat.zero_le _)
              have h01' := hd_le 2 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) (le_trans hp1 (le_max_left _ _)) hm12b
              have h10' := hd_le 1 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 hm21b
              have h11' := hd_le 0 1 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) hm2
              norm_num at h00' h01' h10' h11' ⊢; linarith
            · have hq1 : 2 ≤ q₁.1 := by omega
              have h00' := hd_le 2 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) (le_trans hq1 (le_max_right _ _)) (Nat.zero_le _)
              have h01' := hd_le 1 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 hm12b
              have h10' := hd_le 2 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) (le_trans hq1 (le_max_right _ _)) hm21b
              have h11' := hd_le 0 1 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) hm2
              norm_num at h00' h01' h10' h11' ⊢; linarith
          · by_cases hp2 : 2 ≤ p₂.2
            · have h00' := hd_le 1 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) hm1 (Nat.zero_le _)
              have h01' := hd_le 1 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 hm12b
              have h10' := hd_le 1 2 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 (le_trans hp2 (le_max_left _ _))
              have h11' := hd_le 0 2 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) (le_trans hp2 (le_max_left _ _))
              norm_num at h00' h01' h10' h11' ⊢; linarith
            · have hq2 : 2 ≤ q₂.2 := by omega
              have h00' := hd_le 1 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) hm1 (Nat.zero_le _)
              have h01' := hd_le 1 2 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 (le_trans hq2 (le_max_right _ _))
              have h10' := hd_le 1 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 hm21b
              have h11' := hd_le 0 2 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) (le_trans hq2 (le_max_right _ _))
              norm_num at h00' h01' h10' h11' ⊢; linarith
          · have hg2 : 2 ≤ max p₂.2 q₂.2 := by
              by_cases h1p : 1 ≤ p₁.2
              · have := hcp.2; omega
              · have := hcq.2; omega
            by_cases hp2 : 2 ≤ p₂.2
            · have h00' := hd_le 1 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) hm1 (Nat.zero_le _)
              have h01' := hd_le 1 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 hm12b
              have h10' := hd_le 1 2 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 (le_trans hp2 (le_max_left _ _))
              have h11' := hd_le 0 2 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) (le_trans hp2 (le_max_left _ _))
              norm_num at h00' h01' h10' h11' ⊢; linarith
            · have hq2 : 2 ≤ q₂.2 := by omega
              have h00' := hd_le 1 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) hm1 (Nat.zero_le _)
              have h01' := hd_le 1 2 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 (le_trans hq2 (le_max_right _ _))
              have h10' := hd_le 1 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 hm21b
              have h11' := hd_le 0 2 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) (le_trans hq2 (le_max_right _ _))
              norm_num at h00' h01' h10' h11' ⊢; linarith
          · by_cases hp1 : 2 ≤ p₁.1
            · have h00' := hd_le 2 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) (le_trans hp1 (le_max_left _ _)) (Nat.zero_le _)
              have h01' := hd_le 2 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) (le_trans hp1 (le_max_left _ _)) hm12b
              have h10' := hd_le 1 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) hm21 hm21b
              have h11' := hd_le 0 1 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) hm2
              norm_num at h00' h01' h10' h11' ⊢; linarith
            · have hq1 : 2 ≤ q₁.1 := by
                by_cases h1p : 1 ≤ p₂.1
                · have := hcp.1; omega
                · have := hcq.1; omega
              have h00' := hd_le 2 0 (max p₁.1 q₁.1) (max p₁.2 q₁.2) (le_trans hq1 (le_max_right _ _)) (Nat.zero_le _)
              have h01' := hd_le 1 1 (max p₁.1 q₂.1) (max p₁.2 q₂.2) hm12 hm12b
              have h10' := hd_le 2 1 (max p₂.1 q₁.1) (max p₂.2 q₁.2) (le_trans hq1 (le_max_right _ _)) hm21b
              have h11' := hd_le 0 1 (max p₂.1 q₂.1) (max p₂.2 q₂.2) (Nat.zero_le _) hm2
              norm_num at h00' h01' h10' h11' ⊢; linarith
        | [], _ => simp [h1e] at hL1
        | [_], _ => simp [h1e] at hL1
        | _ :: _ :: _ :: _, _ => simp [h1e] at hL1
        | [_, _], [] => simp [h2e] at hL2
        | [_, _], [_] => simp [h2e] at hL2
        | [_, _], _ :: _ :: _ :: _ => simp [h2e] at hL2
      · exact (sum_lcm_chains_mono hc1 hc2).trans (compLcmSum_le_small hk4 hm4 h11 h22)

/-- `lcm (5^i * a) (5^j * b) = 5^(max i j) * lcm a b` for `3`-smooth `a, b`. -/
lemma lcm_five_mul_smooth3 {i j a b : ℕ} (ha : IsSmooth 3 a) (hb : IsSmooth 3 b) :
    Nat.lcm (5 ^ i * a) (5 ^ j * b) = 5 ^ max i j * Nat.lcm a b := by
  have h5a : Nat.Coprime (5 ^ i) a :=
    Nat.Coprime.pow_left i ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr fun h => by
      have := ha.2 5 (by norm_num) h; omega)
  have h5b : Nat.Coprime (5 ^ j) b :=
    Nat.Coprime.pow_left j ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr fun h => by
      have := hb.2 5 (by norm_num) h; omega)
  have h5lcm : Nat.Coprime (5 ^ max i j) (Nat.lcm a b) :=
    Nat.Coprime.pow_left _ ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mpr fun h => by
      have := (show Nat.Prime 5 by norm_num).dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul a b))
      rcases this with h1 | h2
      · have := ha.2 5 (by norm_num) h1; omega
      · have := hb.2 5 (by norm_num) h2; omega)
  apply Nat.dvd_antisymm
  · refine Nat.lcm_dvd ?_ ?_
    · exact mul_dvd_mul (Nat.pow_dvd_pow 5 (le_max_left _ _)) (Nat.dvd_lcm_left _ _)
    · exact mul_dvd_mul (Nat.pow_dvd_pow 5 (le_max_right _ _)) (Nat.dvd_lcm_right _ _)
  · refine h5lcm.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rcases le_total i j with h | h
      · rw [max_eq_right h]; exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _)
      · rw [max_eq_left h]; exact dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _)
    · exact Nat.lcm_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _))

/-- Sum of `5^{-max i j}` over `i, j ∈ range (K + 1)` is at most `15 / 8`. -/
lemma sum_five_pow_neg_max_le (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), (1 : ℚ) / (5 : ℚ) ^ max i j ≤ 15 / 8 := by
  have hcount : ∀ m : ℕ,
      (((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => max p.1 p.2 = m)).card) =
        if m ≤ K then 2 * m + 1 else 0 := by
    intro m
    split_ifs with hm
    · have heq : (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => max p.1 p.2 = m) =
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
        Finset.disjoint_left.mpr fun p h1 h2 => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, hj, heq'⟩ := Finset.mem_image.mp h2
          have := congrArg Prod.snd heq'; rw [Finset.mem_range] at hj; omega
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
        Finset.card_range, Finset.card_range]
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨i, j⟩ hp hmx
      have ⟨hi, hj⟩ := Finset.mem_product.mp hp
      rw [Finset.mem_range] at hi hj; omega
  have hre : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1), (1 : ℚ) / (5 : ℚ) ^ max i j =
      ∑ m ∈ Finset.range (K + 1), (2 * (m : ℚ) + 1) / (5 : ℚ) ^ m := by
    rw [← Finset.sum_product']
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.range (K + 1) ×ˢ Finset.range (K + 1))
      (t := Finset.range (K + 1)) (g := fun p => max p.1 p.2)
      (f := fun p => (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2)
      (fun ⟨i, j⟩ hp => by
        have ⟨hi, hj⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_range] at hi hj ⊢; omega)
    rw [← this]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmK : m ≤ K := by have := Finset.mem_range.mp hm; omega
    have hcon : ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => max p.1 p.2 = m),
        (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 =
        ∑ _p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p => max p.1 p.2 = m),
          (1 : ℚ) / (5 : ℚ) ^ m :=
      Finset.sum_congr rfl fun _ hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, hcount m, ite_eq_left hmK]
    push_cast; ring
  rw [hre]; exact sum_odd_div_five_pow_le K

/-- Helper: double-sum decomposition by `5`-adic valuation. -/
private lemma sum_lcm_decomp_five {A B : Finset ℕ}
    (hA : ∀ a ∈ A, IsSmooth 5 a) (hB : ∀ b ∈ B, IsSmooth 5 b)
    {K : ℕ} (hKA : ∀ a ∈ A, a.factorization 5 ≤ K) (hKB : ∀ b ∈ B, b.factorization 5 ≤ K) :
    ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) =
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (1 : ℚ) / (5 : ℚ) ^ max i j *
          ∑ x ∈ slice5 A i, ∑ y ∈ slice5 B j, (1 : ℚ) / (Nat.lcm x y : ℚ) := by
  have hpart : ∀ (D : Finset ℕ), (∀ d ∈ D, IsSmooth 5 d) → (∀ d ∈ D, d.factorization 5 ≤ K) →
      D = (Finset.range (K + 1)).biUnion (fun k => D.filter (fun d => d.factorization 5 = k)) := by
    intro D _ hKD; ext d; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hd => ⟨d.factorization 5, Nat.lt_succ_of_le (hKD d hd), hd, rfl⟩,
           fun ⟨_, _, hd, _⟩ => hd⟩
  have hdisj : ∀ (D : Finset ℕ), Set.PairwiseDisjoint ((Finset.range (K + 1) : Finset ℕ) : Set ℕ)
      (fun k => D.filter (fun d => d.factorization 5 = k)) := fun D i _ j _ hij =>
    Finset.disjoint_left.mpr fun d h1 h2 =>
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have himg : ∀ (D : Finset ℕ), (∀ d ∈ D, IsSmooth 5 d) → ∀ k,
      D.filter (fun d => d.factorization 5 = k) = (slice5 D k).image (fun m => 5 ^ k * m) := by
    intro D hD k; ext d; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hd, hfk⟩
      obtain ⟨j, m, hm3, hdeq, hjeq⟩ := eq_five_pow_mul_smooth3_of_smooth5 (hD d hd)
      have hjk : j = k := by rw [hjeq, hfk]
      subst hjk
      exact ⟨m, (mem_slice5_iff hD).mpr ⟨hm3, hdeq ▸ hd⟩, hdeq.symm⟩
    · rintro ⟨m, hm, rfl⟩
      have ⟨hm3, hmem⟩ := (mem_slice5_iff hD).mp hm
      have h5not : ¬ 5 ∣ m := fun h => by have := hm3.2 5 (by norm_num) h; omega
      refine ⟨hmem, ?_⟩
      rw [Nat.factorization_mul (by positivity) hm3.1.ne',
        Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
      simp [Nat.factorization_eq_zero_of_not_dvd h5not]
  conv_lhs => rw [hpart A hA hKA]
  rw [Finset.sum_biUnion (hdisj A)]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ a ∈ A.filter (fun d => d.factorization 5 = i), ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ)
      = ∑ a ∈ A.filter (fun d => d.factorization 5 = i),
          ∑ j ∈ Finset.range (K + 1), ∑ b ∈ B.filter (fun d => d.factorization 5 = j),
            (1 : ℚ) / (Nat.lcm a b : ℚ) :=
        Finset.sum_congr rfl fun a _ => by
          conv_lhs => rw [hpart B hB hKB]
          exact Finset.sum_biUnion (hdisj B)
    _ = ∑ j ∈ Finset.range (K + 1),
          ∑ a ∈ A.filter (fun d => d.factorization 5 = i),
            ∑ b ∈ B.filter (fun d => d.factorization 5 = j), (1 : ℚ) / (Nat.lcm a b : ℚ) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (K + 1), (1 : ℚ) / (5 : ℚ) ^ max i j *
          ∑ x ∈ slice5 A i, ∑ y ∈ slice5 B j, (1 : ℚ) / (Nat.lcm x y : ℚ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [himg A hA i, himg B hB j,
          Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [lcm_five_mul_smooth3 (slice5_smooth3 hA i x hx) (slice5_smooth3 hB j y hy)]
        push_cast; ring

/-- Lemma 9.4 (`BBMST22`): For ANY two `5`-smooth divisibility antichains `A, B`,
`∑ a ∈ A, ∑ b ∈ B, 1 / lcm a b ≤ 17 / 10`. -/
theorem sum_inv_lcm_five_smooth_le {A B : Finset ℕ}
    (hA : ∀ a ∈ A, IsSmooth 5 a) (hB : ∀ b ∈ B, IsSmooth 5 b)
    (hantA : IsDivAntichain A) (hantB : IsDivAntichain B) :
    ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) / (Nat.lcm a b : ℚ) ≤ 17 / 10 := by
  let K := max (A.sup fun a => a.factorization 5) (B.sup fun b => b.factorization 5)
  have hKA : ∀ a ∈ A, a.factorization 5 ≤ K := fun a ha =>
    (Finset.le_sup (f := fun x => x.factorization 5) ha).trans (le_max_left _ _)
  have hKB : ∀ b ∈ B, b.factorization 5 ≤ K := fun b hb =>
    (Finset.le_sup (f := fun x => x.factorization 5) hb).trans (le_max_right _ _)
  let f (i j : ℕ) : ℚ := ∑ x ∈ slice5 A i, ∑ y ∈ slice5 B j, (1 : ℚ) / (Nat.lcm x y : ℚ)
  rw [sum_lcm_decomp_five hA hB hKA hKB]
  have hbase : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
      (1 : ℚ) / (5 : ℚ) ^ max i j * (31 / 36 : ℚ) ≤ (31 / 36) * (15 / 8) := by
    have hpull : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (1 : ℚ) / (5 : ℚ) ^ max i j * (31 / 36 : ℚ) =
        (31 / 36 : ℚ) * ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
          (1 : ℚ) / (5 : ℚ) ^ max i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (sum_five_pow_neg_max_le K) (by norm_num)
  have hgap_pt : ∀ i j, f i j ≤ 31 / 36 +
      (if slice5 A i = {1} ∧ slice5 B j = {1} then (5 / 36 : ℚ) else 0) +
      (if slice5 A i = {2, 3} ∧ slice5 B j = {2, 3} then (11 / 36 : ℚ) else 0) := by
    intro i j
    by_cases h1 : slice5 A i = {1} ∧ slice5 B j = {1}
    · rcases h1 with ⟨hAi, hBj⟩
      simp only [f, hAi, hBj, Finset.sum_singleton, and_self, ↓reduceIte,
        show ¬ (({1} : Finset ℕ) = {2, 3}) by decide]; norm_num
    · by_cases h2 : slice5 A i = {2, 3} ∧ slice5 B j = {2, 3}
      · rcases h2 with ⟨hAi, hBj⟩
        simp only [f, hAi, hBj, and_self, ↓reduceIte,
          show ¬ (({2, 3} : Finset ℕ) = {1}) by decide]
        rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
          Finset.sum_pair (by norm_num)]; norm_num
      · simp only [h1, h2, ↓reduceIte, add_zero]
        exact sum_inv_lcm_three_smooth_le (slice5_smooth3 hA i) (slice5_smooth3 hB j)
          (slice5_antichain hA hantA i) (slice5_antichain hB hantB j) h1 h2
  have huniq1_A : ∀ i₁ i₂, slice5 A i₁ = {1} → slice5 A i₂ = {1} → i₁ = i₂ := by
    intro i₁ i₂ h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact slice5_cross_not_dvd hA hantA hlt (a := 1) (by rw [h1]; simp) (b := 1) (by rw [h2]; simp) dvd_rfl
    · exact slice5_cross_not_dvd hA hantA hgt (a := 1) (by rw [h2]; simp) (b := 1) (by rw [h1]; simp) dvd_rfl
  have huniq1_B : ∀ j₁ j₂, slice5 B j₁ = {1} → slice5 B j₂ = {1} → j₁ = j₂ := by
    intro j₁ j₂ h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact slice5_cross_not_dvd hB hantB hlt (a := 1) (by rw [h1]; simp) (b := 1) (by rw [h2]; simp) dvd_rfl
    · exact slice5_cross_not_dvd hB hantB hgt (a := 1) (by rw [h2]; simp) (b := 1) (by rw [h1]; simp) dvd_rfl
  have huniq2_A : ∀ i₁ i₂, slice5 A i₁ = {2, 3} → slice5 A i₂ = {2, 3} → i₁ = i₂ := by
    intro i₁ i₂ h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact slice5_cross_not_dvd hA hantA hlt (a := 2) (by rw [h1]; simp) (b := 2) (by rw [h2]; simp) dvd_rfl
    · exact slice5_cross_not_dvd hA hantA hgt (a := 2) (by rw [h2]; simp) (b := 2) (by rw [h1]; simp) dvd_rfl
  have huniq2_B : ∀ j₁ j₂, slice5 B j₁ = {2, 3} → slice5 B j₂ = {2, 3} → j₁ = j₂ := by
    intro j₁ j₂ h1 h2; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact slice5_cross_not_dvd hB hantB hlt (a := 2) (by rw [h1]; simp) (b := 2) (by rw [h2]; simp) dvd_rfl
    · exact slice5_cross_not_dvd hB hantB hgt (a := 2) (by rw [h2]; simp) (b := 2) (by rw [h1]; simp) dvd_rfl
  have hone_le_sum : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P] (c : ℚ), 0 ≤ c →
      (∀ i₁ j₁ i₂ j₂, P i₁ j₁ → P i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) →
      (∀ i j, P i j → max i j ≥ 1) →
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (1 : ℚ) / (5 : ℚ) ^ max i j * (if P i j then c else 0) ≤ c / 5 := by
    intro P _ c hc huniq hge1
    rw [← Finset.sum_product']
    by_cases hex : ∃ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), P p.1 p.2
    · obtain ⟨⟨i₀, j₀⟩, hp₀, hP₀⟩ := hex
      have hsingle : ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 * (if P p.1 p.2 then c else 0) =
          (1 : ℚ) / (5 : ℚ) ^ max i₀ j₀ * c := by
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp [hP₀]
        · intro ⟨i, j⟩ _ hne
          have : ¬ P i j := fun h => hne (by
            have ⟨h1, h2⟩ := huniq i j i₀ j₀ h hP₀; exact Prod.ext h1 h2)
          simp [this]
        · intro h; exact absurd hp₀ h
      rw [hsingle]
      have hpow5 : (5 : ℚ) ≤ (5 : ℚ) ^ max i₀ j₀ := by
        exact_mod_cast Nat.le_self_pow (by have := hge1 i₀ j₀ hP₀; omega) 5
      have hd : (1 : ℚ) / (5 : ℚ) ^ max i₀ j₀ ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpow5
      nlinarith
    · push Not at hex
      have h0 : ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
          (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 * (if P p.1 p.2 then c else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [hex p hp]
      rw [h0]; linarith
  -- Case 1: slice5 A 0 = {1} and slice5 B 0 = {1}
  by_cases h01 : slice5 A 0 = {1} ∧ slice5 B 0 = {1}
  · have hA1 : A = {1} := by
      ext a; constructor
      · intro ha
        obtain ⟨k, m, hm3, rfl, _⟩ := eq_five_pow_mul_smooth3_of_smooth5 (hA a ha)
        have hmem : m ∈ slice5 A k := (mem_slice5_iff hA).mpr ⟨hm3, ha⟩
        by_cases hk : k = 0
        · subst hk; rw [h01.1, Finset.mem_singleton] at hmem; simp [hmem]
        · exfalso; exact slice5_cross_not_dvd hA hantA (by omega : 0 < k) (a := 1) (by rw [h01.1]; simp) hmem (one_dvd m)
      · intro ha; rw [Finset.mem_singleton.mp ha]
        simpa using ((mem_slice5_iff hA).mp (by rw [h01.1]; simp : 1 ∈ slice5 A 0)).2
    have hB1 : B = {1} := by
      ext b; constructor
      · intro hb
        obtain ⟨k, m, hm3, rfl, _⟩ := eq_five_pow_mul_smooth3_of_smooth5 (hB b hb)
        have hmem : m ∈ slice5 B k := (mem_slice5_iff hB).mpr ⟨hm3, hb⟩
        by_cases hk : k = 0
        · subst hk; rw [h01.2, Finset.mem_singleton] at hmem; simp [hmem]
        · exfalso; exact slice5_cross_not_dvd hB hantB (by omega : 0 < k) (a := 1) (by rw [h01.2]; simp) hmem (one_dvd m)
      · intro hb; rw [Finset.mem_singleton.mp hb]
        simpa using ((mem_slice5_iff hB).mp (by rw [h01.2]; simp : 1 ∈ slice5 B 0)).2
    rw [sum_lcm_decomp_five hA hB hKA hKB |>.symm, hA1, hB1]; norm_num
  · -- Case 2: slice5 A 0 = {2, 3} and slice5 B 0 = {2, 3}
    by_cases h02 : slice5 A 0 = {2, 3} ∧ slice5 B 0 = {2, 3}
    · have hsub1 : ∀ (D : Finset ℕ), (∀ d ∈ D, IsSmooth 5 d) → IsDivAntichain D →
          slice5 D 0 = {2, 3} → ∀ k, 1 ≤ k → slice5 D k ⊆ {1} := by
        intro D hD hantD hD0 k hk m hm
        have ⟨hm3, _⟩ := (mem_slice5_iff hD).mp hm
        have h23 := eq_two_pow_mul_three_pow_of_smooth3 hm3
        have ha0 : m.factorization 2 = 0 := by
          by_contra ha
          exact slice5_cross_not_dvd hD hantD (by omega : 0 < k) (a := 2) (by rw [hD0]; simp) hm
            (by rw [h23]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _)
        have hb0 : m.factorization 3 = 0 := by
          by_contra hb
          exact slice5_cross_not_dvd hD hantD (by omega : 0 < k) (a := 3) (by rw [hD0]; simp) hm
            (by rw [h23]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hb) _)
        exact Finset.mem_singleton.mpr (by rw [h23, ha0, hb0]; norm_num)
      have hterm00 : f 0 0 = 7 / 6 := by
        simp only [f, h02.1, h02.2]
        rw [Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num),
          Finset.sum_pair (by norm_num)]; norm_num
      have hA_hi := hsub1 A hA hantA h02.1
      have hB_hi := hsub1 B hB hantB h02.2
      have h0j : ∀ j, 1 ≤ j → f 0 j ≤ 5 / 6 := fun j hj => by
        calc f 0 j ≤ ∑ x ∈ ({2, 3} : Finset ℕ), ∑ y ∈ ({1} : Finset ℕ), (1 : ℚ) / (Nat.lcm x y : ℚ) := by
              change ∑ x ∈ slice5 A 0, ∑ y ∈ slice5 B j, (1 : ℚ) / (Nat.lcm x y : ℚ) ≤ _
              rw [h02.1]
              exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
                (hB_hi j hj) fun _ _ _ => by positivity
          _ = 5 / 6 := by rw [Finset.sum_pair (by norm_num)]; norm_num
      have hi0 : ∀ i, 1 ≤ i → f i 0 ≤ 5 / 6 := fun i hi => by
        calc f i 0 ≤ ∑ x ∈ ({1} : Finset ℕ), ∑ y ∈ ({2, 3} : Finset ℕ), (1 : ℚ) / (Nat.lcm x y : ℚ) := by
              change ∑ x ∈ slice5 A i, ∑ y ∈ slice5 B 0, (1 : ℚ) / (Nat.lcm x y : ℚ) ≤ _
              rw [h02.2]
              exact Finset.sum_le_sum_of_subset_of_nonneg (hA_hi i hi)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          _ = 5 / 6 := by rw [Finset.sum_singleton, Finset.sum_pair (by norm_num)]; norm_num
      have hij : ∀ i j, 1 ≤ i → 1 ≤ j → f i j ≤ 1 := fun i j hi hj => by
        calc f i j ≤ ∑ x ∈ ({1} : Finset ℕ), ∑ y ∈ ({1} : Finset ℕ), (1 : ℚ) / (Nat.lcm x y : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (hA_hi i hi) (fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => by positivity) |>.trans
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (hB_hi j hj)
                fun _ _ _ => by positivity)
          _ = 1 := by norm_num
      have huniq_hi_A : ∀ i₁ i₂, 1 ≤ i₁ → 1 ≤ i₂ → (slice5 A i₁).Nonempty → (slice5 A i₂).Nonempty → i₁ = i₂ := by
        intro i₁ i₂ hi₁ hi₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        have hx1 : x₁ = 1 := Finset.mem_singleton.mp (hA_hi i₁ hi₁ hx₁)
        have hx2 : x₂ = 1 := Finset.mem_singleton.mp (hA_hi i₂ hi₂ hx₂)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact slice5_cross_not_dvd hA hantA hlt (hx1 ▸ hx₁) (hx2 ▸ hx₂) dvd_rfl
        · exact slice5_cross_not_dvd hA hantA hgt (hx2 ▸ hx₂) (hx1 ▸ hx₁) dvd_rfl
      have huniq_hi_B : ∀ j₁ j₂, 1 ≤ j₁ → 1 ≤ j₂ → (slice5 B j₁).Nonempty → (slice5 B j₂).Nonempty → j₁ = j₂ := by
        intro j₁ j₂ hj₁ hj₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
        have hy1 : y₁ = 1 := Finset.mem_singleton.mp (hB_hi j₁ hj₁ hy₁)
        have hy2 : y₂ = 1 := Finset.mem_singleton.mp (hB_hi j₂ hj₂ hy₂)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact slice5_cross_not_dvd hB hantB hlt (hy1 ▸ hy₁) (hy2 ▸ hy₂) dvd_rfl
        · exact slice5_cross_not_dvd hB hantB hgt (hy2 ▸ hy₂) (hy1 ▸ hy₁) dvd_rfl
      have hsum_0j : ∑ j ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ j * f 0 j ≤ 1 / 6 := by
        by_cases hBne : ∃ j ∈ Finset.Icc 1 K, (slice5 B j).Nonempty
        · obtain ⟨j₀, hj₀, hne₀⟩ := hBne
          rw [Finset.sum_eq_single j₀]
          · have h1 := h0j j₀ (Finset.mem_Icc.mp hj₀).1
            have hpow5 : (5 : ℚ) ≤ (5 : ℚ) ^ j₀ := by
              exact_mod_cast Nat.le_self_pow (by have := (Finset.mem_Icc.mp hj₀).1; omega) 5
            have hd := one_div_le_one_div_of_le (by norm_num) hpow5
            have hfnn : 0 ≤ f 0 j₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
          · intro j hj hne
            have hemp : slice5 B j = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h =>
              hne (huniq_hi_B j j₀ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj₀).1 h hne₀)
            simp [f, hemp]
          · intro h; exact absurd hj₀ h
        · push Not at hBne
          have h0 : ∑ j ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ j * f 0 j = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [f, hBne j hj]
          rw [h0]; norm_num
      have hsum_i0 : ∑ i ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ i * f i 0 ≤ 1 / 6 := by
        by_cases hAne : ∃ i ∈ Finset.Icc 1 K, (slice5 A i).Nonempty
        · obtain ⟨i₀, hi₀, hne₀⟩ := hAne
          rw [Finset.sum_eq_single i₀]
          · have h1 := hi0 i₀ (Finset.mem_Icc.mp hi₀).1
            have hpow5 : (5 : ℚ) ≤ (5 : ℚ) ^ i₀ := by
              exact_mod_cast Nat.le_self_pow (by have := (Finset.mem_Icc.mp hi₀).1; omega) 5
            have hd := one_div_le_one_div_of_le (by norm_num) hpow5
            have hfnn : 0 ≤ f i₀ 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
          · intro i hi hne
            have hemp : slice5 A i = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h =>
              hne (huniq_hi_A i i₀ (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi₀).1 h hne₀)
            simp [f, hemp]
          · intro h; exact absurd hi₀ h
        · push Not at hAne
          have h0 : ∑ i ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ i * f i 0 = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [f, hAne i hi]
          rw [h0]; norm_num
      have hsum_ij : ∑ i ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K,
          (1 : ℚ) / (5 : ℚ) ^ max i j * f i j ≤ 1 / 5 := by
        rw [← Finset.sum_product']
        by_cases hex : ∃ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
            (slice5 A p.1).Nonempty ∧ (slice5 B p.2).Nonempty
        · obtain ⟨⟨i₀, j₀⟩, hp₀, hA₀, hB₀⟩ := hex
          have ⟨hi₀, hj₀⟩ := Finset.mem_product.mp hp₀
          rw [Finset.sum_eq_single (i₀, j₀)]
          · have h1 := hij i₀ j₀ (Finset.mem_Icc.mp hi₀).1 (Finset.mem_Icc.mp hj₀).1
            have hpow5 : (5 : ℚ) ≤ (5 : ℚ) ^ max i₀ j₀ := by
              exact_mod_cast Nat.le_self_pow (by have := (Finset.mem_Icc.mp hi₀).1; omega) 5
            have hd := one_div_le_one_div_of_le (by norm_num) hpow5
            have hfnn : 0 ≤ f i₀ j₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
            nlinarith
          · intro ⟨i, j⟩ hp hne
            have ⟨hi, hj⟩ := Finset.mem_product.mp hp
            by_cases hAi : (slice5 A i).Nonempty
            · have hi_eq := huniq_hi_A i i₀ (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi₀).1 hAi hA₀
              have hBemp : slice5 B j = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hBj =>
                hne (Prod.ext hi_eq (huniq_hi_B j j₀ (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj₀).1 hBj hB₀))
              simp [f, hBemp]
            · simp [f, Finset.not_nonempty_iff_eq_empty.mp hAi]
          · intro h; exact absurd hp₀ h
        · push Not at hex
          have h0 : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
              (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 * f p.1 p.2 = 0 :=
            Finset.sum_eq_zero fun p hp => by
              by_cases hA_ : (slice5 A p.1).Nonempty
              · simp [f, hex p hp hA_]
              · simp [f, Finset.not_nonempty_iff_eq_empty.mp hA_]
          rw [h0]; norm_num
      have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hrow0 : ∑ j ∈ insert 0 (Finset.Icc 1 K), (1 : ℚ) / (5 : ℚ) ^ max 0 j * f 0 j =
          f 0 0 + ∑ j ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ j * f 0 j := by
        rw [Finset.sum_insert (by simp)]; simp
      have hrows : ∑ i ∈ Finset.Icc 1 K, ∑ j ∈ insert 0 (Finset.Icc 1 K),
          (1 : ℚ) / (5 : ℚ) ^ max i j * f i j =
          (∑ i ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ i * f i 0) +
          ∑ i ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 K, (1 : ℚ) / (5 : ℚ) ^ max i j * f i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_insert (by simp)]; simp
      rw [hrow0, hrows, hterm00]
      linarith
    · -- Case 3: Neither (0,0) pair is {1},{1} nor {2,3},{2,3}
      have htot : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
          (1 : ℚ) / (5 : ℚ) ^ max i j * f i j ≤
          (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (1 : ℚ) / (5 : ℚ) ^ max i j * (31 / 36 : ℚ)) +
          (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (1 : ℚ) / (5 : ℚ) ^ max i j *
              (if slice5 A i = {1} ∧ slice5 B j = {1} then (5 / 36 : ℚ) else 0)) +
          (∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (1 : ℚ) / (5 : ℚ) ^ max i j *
              (if slice5 A i = {2, 3} ∧ slice5 B j = {2, 3} then (11 / 36 : ℚ) else 0)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hg := mul_le_mul_of_nonneg_left (hgap_pt i j)
          (show (0 : ℚ) ≤ (1 : ℚ) / (5 : ℚ) ^ max i j by positivity)
        linarith
      by_cases hex2 : ∃ i₀ j₀, slice5 A i₀ = {2, 3} ∧ slice5 B j₀ = {2, 3}
      · obtain ⟨i₀, j₀, hAi₀, hBj₀⟩ := hex2
        have hmax2 : 1 ≤ max i₀ j₀ := by
          by_contra hlt; push Not at hlt
          have hi0 : i₀ = 0 := by omega
          have hj0 : j₀ = 0 := by omega
          subst hi0; subst hj0; exact h02 ⟨hAi₀, hBj₀⟩
        have hadd2 := hone_le_sum (fun i j => slice5 A i = {2, 3} ∧ slice5 B j = {2, 3}) (11 / 36) (by norm_num)
          (fun i₁ j₁ i₂ j₂ h1 h2 => ⟨huniq2_A i₁ i₂ h1.1 h2.1, huniq2_B j₁ j₂ h1.2 h2.2⟩)
          (fun i j h => by
            have hi := huniq2_A i i₀ h.1 hAi₀
            have hj := huniq2_B j j₀ h.2 hBj₀
            subst hi; subst hj; exact hmax2)
        have hadd1_tight : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (1 : ℚ) / (5 : ℚ) ^ max i j *
              (if slice5 A i = {1} ∧ slice5 B j = {1} then (5 / 36 : ℚ) else 0) ≤ (5 / 36) / 25 := by
          rw [← Finset.sum_product']
          by_cases hex1 : ∃ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
              slice5 A p.1 = {1} ∧ slice5 B p.2 = {1}
          · obtain ⟨⟨i₁, j₁⟩, hp₁, hAi₁, hBj₁⟩ := hex1
            have hi_gt : i₀ < i₁ := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · have : (1 : ℕ) ∈ ({2, 3} : Finset ℕ) := by rw [← hAi₀, hAi₁]; simp
                simp at this
              · exact slice5_cross_not_dvd hA hantA hlt (a := 1) (by rw [hAi₁]; simp)
                  (b := 2) (by rw [hAi₀]; simp) (one_dvd 2)
            have hj_gt : j₀ < j₁ := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with rfl | hlt
              · have : (1 : ℕ) ∈ ({2, 3} : Finset ℕ) := by rw [← hBj₀, hBj₁]; simp
                simp at this
              · exact slice5_cross_not_dvd hB hantB hlt (a := 1) (by rw [hBj₁]; simp)
                  (b := 2) (by rw [hBj₀]; simp) (one_dvd 2)
            have hsingle : ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
                (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 *
                  (if slice5 A p.1 = {1} ∧ slice5 B p.2 = {1} then (5 / 36 : ℚ) else 0) =
                (1 : ℚ) / (5 : ℚ) ^ max i₁ j₁ * (5 / 36) := by
              rw [Finset.sum_eq_single (i₁, j₁)]
              · simp [hAi₁, hBj₁]
              · intro ⟨i, j⟩ _ hne
                have : ¬ (slice5 A i = {1} ∧ slice5 B j = {1}) := fun h => hne
                  (Prod.ext (huniq1_A i i₁ h.1 hAi₁) (huniq1_B j j₁ h.2 hBj₁))
                simp [this]
              · intro h; exact absurd hp₁ h
            rw [hsingle]
            have hpow25 : (25 : ℚ) ≤ (5 : ℚ) ^ max i₁ j₁ := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) (by omega : 2 ≤ max i₁ j₁)
            have hd := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 25) hpow25
            linarith
          · push Not at hex1
            have h0 : ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1),
                (1 : ℚ) / (5 : ℚ) ^ max p.1 p.2 *
                  (if slice5 A p.1 = {1} ∧ slice5 B p.2 = {1} then (5 / 36 : ℚ) else 0) = 0 :=
              Finset.sum_eq_zero fun p hp => by
                have : ¬ (slice5 A p.1 = {1} ∧ slice5 B p.2 = {1}) := fun h => hex1 p hp h.1 h.2
                simp [this]
            rw [h0]; norm_num
        dsimp only [f] at htot
        simp only [one_div] at htot hbase hadd1_tight hadd2 ⊢
        linarith
      · push Not at hex2
        have hadd1 := hone_le_sum (fun i j => slice5 A i = {1} ∧ slice5 B j = {1}) (5 / 36) (by norm_num)
          (fun i₁ j₁ i₂ j₂ h1 h2 => ⟨huniq1_A i₁ i₂ h1.1 h2.1, huniq1_B j₁ j₂ h1.2 h2.2⟩)
          (fun i j h => by
            by_contra hlt; push Not at hlt
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0; exact h01 h)
        have hadd2_zero : ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
            (1 : ℚ) / (5 : ℚ) ^ max i j *
              (if slice5 A i = {2, 3} ∧ slice5 B j = {2, 3} then (11 / 36 : ℚ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
            have : ¬ (slice5 A i = {2, 3} ∧ slice5 B j = {2, 3}) := fun h => hex2 i j h.1 h.2
            simp [this]
        rw [hadd2_zero] at htot
        dsimp only [f] at htot
        simp only [one_div] at htot hbase hadd1 ⊢
        linarith

end JSP000475
