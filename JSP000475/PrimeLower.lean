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

public import JSP000475.PrimeCert
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic

/-!
# Elementary Chebyshev Prime Lower Bound and BBMST22 Tail Induction

1. `log_lcm_le`: `Real.log ((Finset.Icc 1 n).lcm id : ℝ) ≤ (20 / 17 : ℝ) * n` for all `n ≥ 1`,
   proved by Chebyshev's `30`-trick (`T(n) = n! ⌊n/30⌋! / (⌊n/2⌋! ⌊n/3⌋! ⌊n/5⌋!)`) and Mathlib's
   `Stirling` bounds, with base case `n ≤ 200` discharged by `PrimeCert.checkLcmAux_200`.
2. `nth_prime_ge`: `Nat.nth Nat.Prime i ≥ (17 / 20) * (i + 1) * (log (i + 1) - 1)` for all `i : ℕ`.
3. `bbmst_tail_step`: for `i ≥ 420` (`i` is 1-indexed prime index, `p_i ≥ (17/20) * i * (log i - 1)`),
   if `f_{i-1} ≤ α * (log (i-1) - 5/2)^2 * (i-1)` (`α = (17/20)^2 * 3/4 = 867/1600`), then
   `4 * f_{i-1} < 3 * (p_i - 1)^2` and `f_i ≤ α * (log i - 5/2)^2 * i`.
4. `cert_extract_primes_and_f`: connects `PrimeCert.checkWitnesses_ok` and `PrimeCert.checkFCert_ok`
   to `Nat.nth Nat.Prime`.
-/

@[expose] public section

open Finset BigOperators Real

namespace JSP000475

/-! ### Part 1: Chebyshev's `30`-trick via `lcm(1..n)` -/

/-- `lcmUpTo n = lcm {1, ..., n}`. -/
def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

lemma lcmUpTo_zero : lcmUpTo 0 = 1 := by
  simp [lcmUpTo]

lemma lcmUpTo_succ (n : ℕ) : lcmUpTo (n + 1) = Nat.lcm (lcmUpTo n) (n + 1) := by
  unfold lcmUpTo
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.lcm_insert, Nat.lcm_comm]; rfl

lemma lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  induction n with
  | zero => simp [lcmUpTo_zero]
  | succ n ih => rw [lcmUpTo_succ]; exact Nat.lcm_pos ih (by omega)

lemma factorization_lcmUpTo_eq (n p : ℕ) (hp : p.Prime) :
    (lcmUpTo n).factorization p = Nat.log p n := by
  have hle : (lcmUpTo n).factorization p ≤ Nat.log p n := by
    have haux : ∀ m, (lcmUpTo m).factorization p ≤ Nat.log p m := by
      intro m; induction m with
      | zero => simp [lcmUpTo_zero]
      | succ m ih =>
        rw [lcmUpTo_succ, Nat.factorization_lcm (lcmUpTo_pos m).ne' (by omega)]
        simp only [Finsupp.sup_apply]
        exact max_le (ih.trans (Nat.log_mono_right (by omega)))
          (Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (m + 1) p)))
    exact haux n
  have hge : Nat.log p n ≤ (lcmUpTo n).factorization p := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hpow_mem : p ^ Nat.log p n ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨pow_pos hp.pos _, Nat.pow_log_le_self p hn⟩
      have hdvd : p ^ Nat.log p n ∣ lcmUpTo n := Finset.dvd_lcm hpow_mem
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp (lcmUpTo_pos n).ne').mp hdvd
  exact le_antisymm hle hge

/-- Chebyshev's periodic step function `f(x) = x + ⌊x/30⌋ - ⌊x/2⌋ - ⌊x/3⌋ - ⌊x/5⌋ ∈ {0, 1}`. -/
private lemma cheb_step_nonneg (x : ℕ) :
    x / 2 + x / 3 + x / 5 ≤ x + x / 30 := by omega

private lemma cheb_step_ge_one {x : ℕ} (h1 : x % 30 = 1 ∨ x % 30 = 2 ∨ x % 30 = 3 ∨
    x % 30 = 4 ∨ x % 30 = 5) :
    x / 2 + x / 3 + x / 5 + 1 ≤ x + x / 30 := by omega

/-- Integer Chebyshev quotient identity: `⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋! ∣ n! * ⌊n/30⌋!`, and moreover
`lcmUpTo n * (⌊n/2⌋! * ⌊n/3⌋! * ⌊n/5⌋!) ∣ lcmUpTo (n / 6) * n! * ⌊n/30⌋!`. -/
lemma lcmUpTo_dvd_lcm_six_mul_T (n : ℕ) :
    lcmUpTo n * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial) ∣
      lcmUpTo (n / 6) * (n.factorial * (n / 30).factorial) := by
  have hposL : (lcmUpTo n * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial)) ≠ 0 := by
    have := lcmUpTo_pos n; positivity
  have hposR : (lcmUpTo (n / 6) * (n.factorial * (n / 30).factorial)) ≠ 0 := by
    have := lcmUpTo_pos (n / 6); positivity
  refine (Nat.factorization_le_iff_dvd hposL hposR).mp ?_
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (lcmUpTo_pos n).ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (lcmUpTo_pos (n / 6)).ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply, factorization_lcmUpTo_eq _ p hp]
    -- Show ∑_{k ∈ Ico 1 (n+1)} (⌊n/p^k⌋ + ⌊n/(30 p^k)⌋ - ⌊n/(2 p^k)⌋ - ⌊n/(3 p^k)⌋ - ⌊n/(5 p^k)⌋)
    --   ≥ log_p(n) - log_p(n/6)!
    have hfac_eq : ∀ m : ℕ, m ≤ n → m.factorial.factorization p =
        ∑ k ∈ Finset.Icc 1 (Nat.log p n), (m / p ^ k) := fun m hm => by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp,
        multiplicity_factorial (Nat.lt_succ_of_le (Nat.log_mono_right hm))]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.succ_eq_add_one]; omega)
        (fun _ _ => rfl)
    have h2 := hfac_eq (n / 2) (Nat.div_le_self _ _)
    have h3 := hfac_eq (n / 3) (Nat.div_le_self _ _)
    have h5 := hfac_eq (n / 5) (Nat.div_le_self _ _)
    have h30 := hfac_eq (n / 30) (Nat.div_le_self _ _)
    have h1 := hfac_eq n le_rfl
    -- Wait: we only need to check the exact 0/1 inequality at each k ∈ Icc 1 (log p n)!
    have hdiv_eq : ∀ a k : ℕ, (n / a) / p ^ k = (n / p ^ k) / a := fun a k => by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p n),
        (if n / 6 < p ^ k then 1 else 0) +
          ((n / 2) / p ^ k + (n / 3) / p ^ k + (n / 5) / p ^ k) ≤
        n / p ^ k + (n / 30) / p ^ k := fun k hk => by
      rw [hdiv_eq 2 k, hdiv_eq 3 k, hdiv_eq 5 k, hdiv_eq 30 k]
      split_ifs with hgt
      · have hpk_le : p ^ k ≤ n :=
          (Nat.pow_le_pow_right hp.pos (Finset.mem_Icc.mp hk).2).trans
            (Nat.pow_log_le_self p (by
              intro h0; subst h0
              have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2
              simp at this; omega))
        have hlt6 : n / p ^ k < 6 := by
          by_contra hge; push Not at hge
          have : 6 * p ^ k ≤ n := (Nat.le_div_iff_mul_le (pow_pos hp.pos k)).mp hge
          omega
        have hpos1 : 1 ≤ n / p ^ k := Nat.div_pos hpk_le (pow_pos hp.pos k)
        have : n / p ^ k % 30 = 1 ∨ n / p ^ k % 30 = 2 ∨ n / p ^ k % 30 = 3 ∨
            n / p ^ k % 30 = 4 ∨ n / p ^ k % 30 = 5 := by omega
        linarith [cheb_step_ge_one this]
      · simpa using cheb_step_nonneg (n / p ^ k)
    have hsum := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib] at hsum
    have hcard_gt : ∑ k ∈ Finset.Icc 1 (Nat.log p n), (if n / 6 < p ^ k then 1 else 0) =
        Nat.log p n - Nat.log p (n / 6) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have heq : (Finset.Icc 1 (Nat.log p n)).filter (fun k => n / 6 < p ^ k) =
          Finset.Ioc (Nat.log p (n / 6)) (Nat.log p n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hk1, hkn⟩, hgt⟩
          refine ⟨?_, hkn⟩
          by_contra hle; push Not at hle
          by_cases h0 : n / 6 = 0
          · rw [h0, Nat.log_zero_right] at hle; omega
          · have := (Nat.pow_le_pow_right hp.pos hle).trans (Nat.pow_log_le_self p h0); omega
        · rintro ⟨hgt, hkn⟩
          refine ⟨⟨by omega, hkn⟩, ?_⟩
          exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (n / 6))
            (Nat.pow_le_pow_right hp.pos (by omega))
      rw [heq, Nat.card_Ioc]
    have hle_log : Nat.log p (n / 6) ≤ Nat.log p n := Nat.log_mono_right (Nat.div_le_self _ _)
    have hsum_eq : (Nat.log p n - Nat.log p (n / 6)) +
        ((n / 2).factorial.factorization p + (n / 3).factorial.factorization p + (n / 5).factorial.factorization p) ≤
        n.factorial.factorization p + (n / 30).factorial.factorization p := by
      rw [h1, h2, h3, h5, h30, ← hcard_gt]; exact hsum
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Elementary upper bound on `log (m!)` from Mathlib's `Stirling.log_stirlingSeq'_antitone`:
for `m ≥ 1`, `log (m!) ≤ (m + 1/2) * log m - m + 1`. -/
lemma log_factorial_le_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (a := 0) (b := m - 1) (Nat.zero_le _) |> fun h => by
      simpa [show m - 1 + 1 = m by omega] using h
  have hlog_le : Real.log (Stirling.stirlingSeq m) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Real.log_le_log (by simpa [show m - 1 + 1 = m by omega] using Stirling.stirlingSeq'_pos (m - 1)) hanti
  have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr (by norm_num)).ne',
      Real.log_exp, Real.log_sqrt (by norm_num)]
  have hf := Stirling.log_stirlingSeq_formula m
  rw [Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hf
  have hlog2 : 0 ≤ Real.log 2 / 2 := by linarith [Real.log_two_gt_d9]
  have hstep : Real.log (m.factorial : ℝ) - Real.log (2 * (m : ℝ)) / 2 -
      (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ 1 - Real.log 2 / 2 := by
    linarith [hlog_le, h1, hf]
  rw [Real.log_mul (by norm_num) hm_pos.ne'] at hstep
  linarith

/-- Elementary lower bound on `log (m!)` from Mathlib's `Stirling.le_log_factorial_stirling`:
for `m ≥ 1`, `(m + 1/2) * log m - m + 9 / 10 ≤ log (m!)`. -/
lemma le_log_factorial_stirling_strong {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + 9 / 10 ≤ Real.log (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h := Stirling.le_log_factorial_stirling (by omega : m ≠ 0)
  have h2pi : (9 / 5 : ℝ) ≤ Real.log (2 * Real.pi) := by
    have h6 : (6.28 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
    have he : Real.exp (9 / 5 : ℝ) ≤ 6.28 := by
      have hpow : Real.exp (9 / 5 : ℝ) ^ 5 = Real.exp 9 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h9 : Real.exp 9 < (6.28 : ℝ) ^ 5 := by
        have : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by norm_num) (by linarith [hpow, h9])
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact he.trans h6
  linarith

/-- Helper: `m * log m - m` lower bound under floor `⌊n/k⌋ ≥ n/k - 1`. -/
private lemma mul_log_sub_floor_ge {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : x - 1 ≤ (m : ℝ)) :
    x * Real.log x - x - Real.log x ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) := by
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hx_pos : 0 < x := by linarith
  have h1 : (x - 1) * Real.log (x - 1) - (x - 1) ≤ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) := by
    by_cases hxm : (m : ℝ) = x - 1
    · rw [hxm]
    · have hlt : x - 1 < (m : ℝ) := lt_of_le_of_ne hm (Ne.symm hxm)
      have hmono : ∀ u v : ℝ, 1 ≤ u → u ≤ v → u * Real.log u - u ≤ v * Real.log v - v := by
        intro u v hu huv
        have hv : 0 < v := by linarith
        have hu_pos : 0 < u := by linarith
        -- (v log v - v) - (u log u - u) = v log(v/u) + u log(v/u) ... wait:
        -- v log(v/u) ≥ v * (1 - u/v) = v - u! And (v - u) log u ≥ 0!
        have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
        have hlb : 1 - u / v ≤ Real.log (v / u) := by
          have := Real.log_le_sub_one_of_pos (div_pos hu_pos hv)
          rw [Real.log_div hu_pos.ne' hv.ne'] at this
          rw [Real.log_div hv.ne' hu_pos.ne']; linarith
        have hmul := mul_le_mul_of_nonneg_left hlb hv.le
        rw [Real.log_div hv.ne' hu_pos.ne'] at hmul
        have hvu : v * (1 - u / v) = v - u := by field_simp [hv.ne']
        have h2 : 0 ≤ (v - u) * Real.log u := mul_nonneg (by linarith) hlu
        linarith
      exact hmono (x - 1) (m : ℝ) (by linarith) hlt.le
  -- Show (x - 1) * log (x - 1) - (x - 1) ≥ x * log x - x - log x
  -- ⟺ (x - 1) * log ((x - 1) / x) + 1 ≥ 0 ⟺ (x - 1) * log (x / (x - 1)) ≤ 1!
  have h2 : x * Real.log x - x - Real.log x ≤ (x - 1) * Real.log (x - 1) - (x - 1) := by
    have hlog_le : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hx_pos (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ x - 1)
    rw [Real.log_div hx_pos.ne' (by linarith : (x - 1) ≠ 0)] at hmul
    have hr : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp [(by linarith : x - 1 ≠ 0)]; ring
    linarith
  exact h2.trans h1

/-- Chebyshev constant `A = log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30 < 0.9213`. -/
noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

lemma chebA_lt : chebA < 0.925 := by
  unfold chebA
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]
  have h2_hi := Real.log_two_lt_d9
  have h3_hi : Real.log 3 < (11 / 10 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (3 : ℝ) ^ 10 < Real.exp (11 / 10 : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (11 / 10) = 11 by norm_num,
        show Real.exp 11 = Real.exp 1 ^ 11 by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 11)
    exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow
  have h5_hi : Real.log 5 < (13 / 8 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (5 : ℝ) ^ 8 < Real.exp (13 / 8 : ℝ) ^ 8 := by
      rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (13 / 8) = 13 by norm_num,
        show Real.exp 13 = Real.exp 1 ^ 13 by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 13)
    exact lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le hpow
  linarith

/-- Chebyshev step bound: for `n ≥ 200`, `ψ(n) - ψ(n/6) ≤ chebA * n + 2.5 * log n - 1`. -/
lemma log_lcmUpTo_step {n : ℕ} (hn : 200 ≤ n) :
    Real.log (lcmUpTo n : ℝ) ≤
      Real.log (lcmUpTo (n / 6) : ℝ) + chebA * (n : ℝ) + (5 / 2 : ℝ) * Real.log (n : ℝ) - 1 := by
  have hposL := lcmUpTo_pos n
  have hposL6 := lcmUpTo_pos (n / 6)
  have hdvd := lcmUpTo_dvd_lcm_six_mul_T n
  have hle_nat := Nat.le_of_dvd (by positivity) hdvd
  have hlog_le : Real.log (lcmUpTo n : ℝ) +
      (Real.log ((n / 2).factorial : ℝ) + Real.log ((n / 3).factorial : ℝ) + Real.log ((n / 5).factorial : ℝ)) ≤
      Real.log (lcmUpTo (n / 6) : ℝ) + Real.log (n.factorial : ℝ) + Real.log ((n / 30).factorial : ℝ) := by
    have h := Real.log_le_log (by positivity) (by exact_mod_cast hle_nat :
      ((lcmUpTo n * ((n / 2).factorial * (n / 3).factorial * (n / 5).factorial) : ℕ) : ℝ) ≤
      ((lcmUpTo (n / 6) * (n.factorial * (n / 30).factorial) : ℕ) : ℝ))
    push_cast at h
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := log_factorial_le_stirling (by omega : 1 ≤ n)
  have h30 : Real.log ((n / 30).factorial : ℝ) ≤
      ((n : ℝ) / 30 + 1 / 2) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 + 1 := by
    have hs := log_factorial_le_stirling (by omega : 1 ≤ n / 30)
    have hle30 : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := by
      have : (n / 30) * 30 ≤ n := Nat.div_mul_le_self n 30
      have : ((n / 30 : ℕ) : ℝ) * 30 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hpos30 : (1 : ℝ) ≤ ((n / 30 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 30)
    have hmono : ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ) - ((n / 30 : ℕ) : ℝ) ≤
        ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 := by
      have hlu := Real.log_nonneg hpos30
      have hp30 : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by linarith
      have hp30r : (0 : ℝ) < (n : ℝ) / 30 := by linarith
      have hlb : 1 - ((n / 30 : ℕ) : ℝ) / ((n : ℝ) / 30) ≤
          Real.log (((n : ℝ) / 30) / ((n / 30 : ℕ) : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hp30 hp30r)
        rw [Real.log_div hp30.ne' hp30r.ne'] at h
        rw [Real.log_div hp30r.ne' hp30.ne']; linarith
      have hm := mul_le_mul_of_nonneg_left hlb hp30r.le
      rw [Real.log_div hp30r.ne' hp30.ne'] at hm
      have hvu : ((n : ℝ) / 30) * (1 - ((n / 30 : ℕ) : ℝ) / ((n : ℝ) / 30)) =
          (n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ) := by field_simp [hp30r.ne']
      have h2 := mul_nonneg (by linarith : 0 ≤ (n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ)) hlu
      linarith
    have hlog30 : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 30) :=
      Real.log_le_log (by linarith) hle30
    linarith
  have hlow_k : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      ((n : ℝ) / (k : ℝ)) * Real.log ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ) -
        (1 / 2) * Real.log ((n : ℝ) / (k : ℝ)) + 84 / 100 ≤
      Real.log ((n / k).factorial : ℝ) := by
    intro k hk2 hk5
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hxk : (40 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      have : (n : ℝ) ≥ 200 := by exact_mod_cast hn
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
      rw [le_div_iff₀ hk_pos]; nlinarith
    have hm_lo : (n : ℝ) / (k : ℝ) - 1 ≤ ((n / k : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod n k
      have h2 := Nat.mod_lt n (by omega : 0 < k)
      have h3 : n < (n / k + 1) * k := by nlinarith
      have h4 : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h3
      rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]; linarith
    have hm_pos : (39 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by linarith
    have hnk_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by linarith
    have hxk_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := by linarith
    have hs := le_log_factorial_stirling_strong (by
      have : 1 ≤ n / k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ))
      exact this)
    have hg := mul_log_sub_floor_ge (by linarith : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ)) hm_lo
    have hlog_dif : Real.log ((n : ℝ) / (k : ℝ)) - Real.log ((n / k : ℕ) : ℝ) ≤ 1 / 10 := by
      rw [← Real.log_div hxk_pos.ne' hnk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hxk_pos hnk_pos)
      have h2 : ((n : ℝ) / (k : ℝ)) / ((n / k : ℕ) : ℝ) - 1 ≤ 1 / ((n / k : ℕ) : ℝ) := by
        rw [div_sub_one hnk_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hnk_pos.le
      have h3 : 1 / ((n / k : ℕ) : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    linarith
  have h2 := hlow_k 2 (by norm_num) (by norm_num)
  have h3 := hlow_k 3 (by norm_num) (by norm_num)
  have h5 := hlow_k 5 (by norm_num) (by norm_num)
  have hlog_div_eq : ∀ k : ℕ, 0 < k → Real.log ((n : ℝ) / (k : ℝ)) = Real.log (n : ℝ) - Real.log (k : ℝ) :=
    fun k hk => Real.log_div hn_pos.ne' (by exact_mod_cast hk.ne')
  norm_num at h2 h3 h5 h30
  rw [Real.log_div hn_pos.ne' (by norm_num : (30 : ℝ) ≠ 0)] at h30
  rw [Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h2
  rw [Real.log_div hn_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h3
  rw [Real.log_div hn_pos.ne' (by norm_num : (5 : ℝ) ≠ 0)] at h5
  have hlog_sum : (1 / 2) * Real.log (n : ℝ) + (1 / 2) * (Real.log (n : ℝ) - Real.log 30) +
      (1 / 2) * (Real.log (n : ℝ) - Real.log 2) + (1 / 2) * (Real.log (n : ℝ) - Real.log 3) +
      (1 / 2) * (Real.log (n : ℝ) - Real.log 5) ≤ (5 / 2) * Real.log (n : ℝ) - 3 := by
    have h30eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    have h30_gt : (3 : ℝ) < Real.log 30 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    linarith [h30eq, h30_gt]
  have hmain : chebA * (n : ℝ) =
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) +
      ((n : ℝ) / 30) * (Real.log (n : ℝ) - Real.log 30) - (n : ℝ) / 30 -
      ((n : ℝ) / 2) * (Real.log (n : ℝ) - Real.log 2) + (n : ℝ) / 2 -
      ((n : ℝ) / 3) * (Real.log (n : ℝ) - Real.log 3) + (n : ℝ) / 3 -
      ((n : ℝ) / 5) * (Real.log (n : ℝ) - Real.log 5) + (n : ℝ) / 5 := by
    unfold chebA; ring
  linarith

/-- Global Chebyshev upper bound: `log (lcmUpTo n) ≤ (20 / 17) * n` for ALL `n : ℕ`. -/
theorem log_lcmUpTo_le (n : ℕ) :
    Real.log (lcmUpTo n : ℝ) ≤ (20 / 17 : ℝ) * (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h250 : n ≤ 250
    · by_cases h0 : n = 0
      · subst h0; simp [lcmUpTo_zero]
      · have hsound : ∀ k m l p5 p16 : ℕ, checkLcmAux m l p5 p16 k = true →
            l = lcmUpTo (m - 1) → 1 ≤ m → p5 = 5 ^ (m - 1) → p16 = 16 ^ (m - 1) →
            ∀ j, j < k → 5 ^ (m + j) * lcmUpTo (m + j) ≤ 16 ^ (m + j) := by
          intro k
          induction k with
          | zero => intro _ _ _ _ _ _ _ _ _ j hj; omega
          | succ k ihk =>
            intro m l p5 p16 hbool hl hm hp5 hp16 j hj
            simp only [checkLcmAux, Bool.and_eq_true, decide_eq_true_eq] at hbool
            have hl' : Nat.lcm l m = lcmUpTo m := by
              rw [hl, show m = (m - 1) + 1 by omega]; exact (lcmUpTo_succ (m - 1)).symm
            have hp5' : p5 * 5 = 5 ^ m := by rw [hp5, ← pow_succ, show m - 1 + 1 = m by omega]
            have hp16' : p16 * 16 = 16 ^ m := by rw [hp16, ← pow_succ, show m - 1 + 1 = m by omega]
            cases j with
            | zero => simpa [hl', hp5', hp16'] using hbool.1
            | succ j =>
              have := ihk (m + 1) (Nat.lcm l m) (p5 * 5) (p16 * 16) hbool.2
                (by simpa using hl') (by omega) (by simpa using hp5') (by simpa using hp16')
                j (by omega)
              rwa [show m + 1 + j = m + (j + 1) by omega] at this
        have hnat := hsound 250 1 1 1 1 checkLcmAux_250 (by simp [lcmUpTo_zero]) le_rfl
          (by simp) (by simp) (n - 1) (by omega)
        rw [show 1 + (n - 1) = n by omega] at hnat
        have hlog16 : Real.log ((16 : ℝ) / 5) ≤ 20 / 17 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hpow : ((16 : ℝ) / 5) ^ 17 ≤ Real.exp (20 / 17 : ℝ) ^ 17 := by
            rw [← Real.exp_nat_mul, show ((17 : ℕ) : ℝ) * (20 / 17) = 20 by norm_num,
              show Real.exp 20 = Real.exp 1 ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
            exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 20)
          exact le_of_pow_le_pow_left₀ (by norm_num : 17 ≠ 0) (Real.exp_pos _).le hpow
        have hlog_n : Real.log (lcmUpTo n : ℝ) ≤ (n : ℝ) * Real.log ((16 : ℝ) / 5) := by
          have h1 : (lcmUpTo n : ℝ) ≤ ((16 : ℝ) / 5) ^ n := by
            rw [div_pow, le_div_iff₀ (by positivity)]
            have : ((5 ^ n * lcmUpTo n : ℕ) : ℝ) ≤ ((16 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at this; linarith
          have h2 := Real.log_le_log (by exact_mod_cast lcmUpTo_pos n) h1
          rwa [Real.log_pow] at h2
        have hmul := mul_le_mul_of_nonneg_left hlog16 (Nat.cast_nonneg n)
        linarith
    · have h200 : 200 ≤ n := by omega
      have hstep := log_lcmUpTo_step h200
      have hih := ih (n / 6) (by omega)
      have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        have : ((n / 6 : ℕ) : ℝ) * 6 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 6
        linarith
      have hA := chebA_lt
      have hlog_lin : (5 / 2 : ℝ) * Real.log (n : ℝ) - 1 ≤ (0.055 : ℝ) * (n : ℝ) := by
        have h250r : (250 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 250 ≤ n)
        have hlog250 : Real.log (250 : ℝ) ≤ 5.55 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hpow : (250 : ℝ) ^ 20 ≤ Real.exp (5.55 : ℝ) ^ 20 := by
            rw [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 5.55 = 111 by norm_num,
              show Real.exp 111 = Real.exp 1 ^ 111 by rw [← Real.exp_nat_mul]; norm_num]
            exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 111)
          exact le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (Real.exp_pos _).le hpow
        have hlog_n : Real.log (n : ℝ) ≤ 5.55 + ((n : ℝ) / 250 - 1) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
          have h := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 250))
          rw [Real.log_div hn_pos.ne' (by norm_num)] at h
          linarith
        linarith
      nlinarith

/-- Global prime lower bound: `p_i ≥ (17 / 20) * (i + 1) * (log (i + 1) - 1)` for all `i : ℕ`. -/
theorem nth_prime_ge (i : ℕ) :
    (17 / 20 : ℝ) * ((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) ≤
      (Nat.nth Nat.Prime i : ℝ) := by
  let p := Nat.nth Nat.Prime i
  have hpr : ∀ k, (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hprod_dvd : (∏ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j) ∣ lcmUpTo p := by
    have haux : ∀ k ≤ i + 1, (∏ j ∈ Finset.range k, Nat.nth Nat.Prime j) ∣ lcmUpTo p := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hcop : Nat.Coprime (∏ j ∈ Finset.range k, Nat.nth Nat.Prime j) (Nat.nth Nat.Prime k) :=
          Nat.Coprime.prod_left fun j hj =>
            (Nat.coprime_primes (hpr j) (hpr k)).mpr fun h => by
              have := Nat.nth_injective Nat.infinite_setOfPred_prime h
              have := Finset.mem_range.mp hj; omega
        have hk_le : Nat.nth Nat.Prime k ≤ p :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
        exact hcop.mul_dvd_of_dvd_of_dvd (ih (by omega))
          (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(hpr k).pos, hk_le⟩))
    exact haux (i + 1) le_rfl
  have hfac_le_prod : (i + 1).factorial ≤ ∏ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j := by
    have hge : ∀ k : ℕ, k + 1 ≤ Nat.nth Nat.Prime k := fun k => by
      induction k with
      | zero => exact (hpr 0).pos
      | succ k ih =>
        have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
        omega
    have haux : ∀ m : ℕ, m.factorial ≤ ∏ j ∈ Finset.range m, Nat.nth Nat.Prime j := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.factorial_succ, Finset.prod_range_succ, mul_comm]
        exact Nat.mul_le_mul ih (hge k)
    exact haux (i + 1)
  have hfac_le_lcm : (i + 1).factorial ≤ lcmUpTo p :=
    hfac_le_prod.trans (Nat.le_of_dvd (lcmUpTo_pos p) hprod_dvd)
  have hlog_fac : ((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) ≤
      Real.log ((i + 1).factorial : ℝ) := by
    have hst := le_log_factorial_stirling_strong (by omega : 1 ≤ i + 1)
    have hln : 0 ≤ Real.log ((i + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i + 1))
    linarith
  have hlog_lcm := (Real.log_le_log (by positivity) (by exact_mod_cast hfac_le_lcm :
    ((i + 1).factorial : ℝ) ≤ (lcmUpTo p : ℝ))).trans (log_lcmUpTo_le p)
  linarith

/-! ### Part 2: BBMST22 Tail Induction (`i ≥ 420`) -/

set_option maxHeartbeats 400000 in
/-- For `i ≥ 420`, with `α = 867 / 1600 = (3/4) * (17/20)^2` and `β = 5 / 2`,
the BBMST22 step with `δ = 1/4` preserves `f_i ≤ α * (log i - β)^2 * i` and `4 * f_{i-1} < 3 * (p_i - 1)^2`. -/
theorem bbmst_tail_step {i : ℕ} (hi : 420 ≤ i) {fPrev : ℝ}
    (hf_nn : 0 ≤ fPrev)
    (hf_le : fPrev ≤ (867 / 1600 : ℝ) * (Real.log ((i - 1 : ℕ) : ℝ) - 5 / 2) ^ 2 * ((i - 1 : ℕ) : ℝ)) :
    let p := (Nat.nth Nat.Prime (i - 1) : ℝ)
    4 * fPrev < 3 * (p - 1) ^ 2 ∧
    (1 + (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2) /
        (1 - (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2) * fPrev ≤
      (867 / 1600 : ℝ) * (Real.log (i : ℝ) - 5 / 2) ^ 2 * (i : ℝ) := by
  intro p
  let c : ℝ := 17 / 20
  let α : ℝ := 3 / 4 * c ^ 2
  have hα : α = 867 / 1600 := by norm_num [α, c]
  have hi_r : (420 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi1_eq : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hlog_i : (6 : ℝ) ≤ Real.log (i : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hpow : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have h6 : Real.exp 6 < 420 := by
      rw [hpow]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
    linarith
  have hlam_diff : 1 / (i : ℝ) ≤ Real.log (i : ℝ) - Real.log ((i : ℝ) - 1) := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
    have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hi1_pos hi_pos)
    rw [Real.log_div hi1_pos.ne' hi_pos.ne'] at h
    have : ((i : ℝ) - 1) / (i : ℝ) - 1 = -(1 / (i : ℝ)) := by field_simp [hi_pos.ne']; ring
    linarith
  let lam : ℝ := Real.log ((i : ℝ) - 1) - 5 / 2
  let lam' : ℝ := Real.log (i : ℝ) - 5 / 2
  have hlam_pos : (3 : ℝ) ≤ lam := by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
    have hi1_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
    have h1 : Real.log ((i : ℝ) - 1) ≥ Real.log (i : ℝ) - 1 / ((i : ℝ) - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hi_pos hi1_pos)
      rw [Real.log_div hi_pos.ne' hi1_pos.ne'] at h
      have : (i : ℝ) / ((i : ℝ) - 1) - 1 = 1 / ((i : ℝ) - 1) := by field_simp [hi1_pos.ne']; ring
      linarith
    have : 1 / ((i : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [lam]; linarith
  have hlam'_ge : lam + 1 / (i : ℝ) ≤ lam' := by dsimp only [lam, lam']; linarith
  have hpm1_lo : c * (lam + 7 / 5) * (i : ℝ) ≤ p - 1 := by
    have hnth := nth_prime_ge (i - 1)
    rw [show i - 1 + 1 = i by omega] at hnth
    have hsub : lam + 7 / 5 + 1 / 10 ≤ Real.log (i : ℝ) - 1 := by
      have : lam ≤ Real.log (i : ℝ) - 5 / 2 := by
        have := Real.log_le_log (by linarith) (by linarith : (i : ℝ) - 1 ≤ (i : ℝ))
        dsimp only [lam]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (by dsimp only [c]; positivity : 0 ≤ c * (i : ℝ))
    have hci : (1 : ℝ) ≤ c * (i : ℝ) * (1 / 10) := by dsimp only [c]; nlinarith
    linarith
  have hpm1_pos : 0 < p - 1 := by
    have : 0 < c * (lam + 7 / 5) * (i : ℝ) := by dsimp only [c]; positivity
    linarith
  let q : ℝ := c * (lam + 7 / 5) * (i : ℝ)
  have hq_pos : 0 < q := by dsimp only [q, c]; positivity
  -- Bound (4/3) * fPrev / (p - 1)^2 ≤ (4/3) * α * lam^2 * (i - 1) / q^2 = lam^2 * (i - 1) / ((lam + 7/5)^2 * i^2) < 1!
  have hbf_le : (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2 ≤
      lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) := by
    have hf' : fPrev ≤ α * lam ^ 2 * ((i : ℝ) - 1) := by
      rw [hα]; simpa [hi1_eq, lam] using hf_le
    have hα_pos : 0 < α := by rw [hα]; norm_num
    have hi1_nn : 0 ≤ (i : ℝ) - 1 := by linarith
    calc (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2
        ≤ (4 / 3 : ℝ) * (α * lam ^ 2 * ((i : ℝ) - 1)) / q ^ 2 :=
          div_le_div₀ (by positivity : 0 ≤ (4 / 3 : ℝ) * (α * lam ^ 2 * ((i : ℝ) - 1)))
            (mul_le_mul_of_nonneg_left hf' (by norm_num)) (pow_pos hq_pos 2)
            (pow_le_pow_left₀ hq_pos.le hpm1_lo 2)
      _ = lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) := by
          dsimp only [α, q, c]; field_simp [(by linarith : lam + 7 / 5 ≠ 0), (by linarith : (i : ℝ) ≠ 0)]
  have hbf_lt1 : lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : lam ^ 2 ≤ (lam + 7 / 5) ^ 2 := by nlinarith
    have h2 : (i : ℝ) - 1 < (i : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h4_lt : 4 * fPrev < 3 * (p - 1) ^ 2 := by
    have h1 : (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2 < 1 := lt_of_le_of_lt hbf_le hbf_lt1
    have h2 := (div_lt_one (pow_pos hpm1_pos 2)).mp h1
    linarith
  refine ⟨h4_lt, ?_⟩
  -- Monotonicity: (1 + 4(3p-1)/(3(p-1)^2)) / (1 - 4*fPrev/(3(p-1)^2)) * fPrev is increasing in fPrev and decreasing in p!
  have ha_le : (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2 ≤ (4 * q + 8 / 3) / q ^ 2 := by
    have h1 : (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2 = 4 / (p - 1) + (8 / 3) / (p - 1) ^ 2 := by
      field_simp [hpm1_pos.ne']; ring
    have h2 : (4 * q + 8 / 3) / q ^ 2 = 4 / q + (8 / 3) / q ^ 2 := by
      field_simp [hq_pos.ne']
    rw [h1, h2]
    have d1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hq_pos hpm1_lo
    have d2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8 / 3) (pow_pos hq_pos 2)
      (pow_le_pow_left₀ hq_pos.le hpm1_lo 2)
    linarith
  have hstep1 : (1 + (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2) /
        (1 - (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2) * fPrev ≤
      (1 + (4 * q + 8 / 3) / q ^ 2) /
        (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) *
        (α * lam ^ 2 * ((i : ℝ) - 1)) := by
    have hnum_le : 1 + (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2 ≤ 1 + (4 * q + 8 / 3) / q ^ 2 := by linarith
    have hden_ge : 0 < 1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) := by linarith
    have hden_le : 1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) ≤
        1 - (4 / 3 : ℝ) * fPrev / (p - 1) ^ 2 := by linarith
    have hf' : fPrev ≤ α * lam ^ 2 * ((i : ℝ) - 1) := by
      rw [hα]; simpa [hi1_eq, lam] using hf_le
    have hnum_nn : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * p - 1) / (p - 1) ^ 2 := by
      have : 0 ≤ 3 * p - 1 := by linarith
      positivity
    exact mul_le_mul (div_le_div₀ (by positivity) hnum_le hden_ge hden_le) hf' hf_nn (by positivity)
  have htarget_ge : α * lam * (lam * (i : ℝ) + 2) ≤ α * lam' ^ 2 * (i : ℝ) := by
    have hsq : lam ^ 2 + 2 * lam / (i : ℝ) ≤ lam' ^ 2 := by
      have hpos_l : 0 ≤ lam + 1 / (i : ℝ) := add_nonneg (by linarith) (div_nonneg zero_le_one (by linarith))
      have h1 := pow_le_pow_left₀ hpos_l hlam'_ge 2
      have h2 : (lam + 1 / (i : ℝ)) ^ 2 = lam ^ 2 + 2 * lam / (i : ℝ) + (1 / (i : ℝ)) ^ 2 := by ring
      have hnn : 0 ≤ (1 / (i : ℝ)) ^ 2 := sq_nonneg _
      linarith
    have heq : α * lam * (lam * (i : ℝ) + 2) = α * (lam ^ 2 + 2 * lam / (i : ℝ)) * (i : ℝ) := by
      field_simp [(by linarith : (i : ℝ) ≠ 0)]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity [hα])) (by linarith)
  have hcore : (1 + (4 * q + 8 / 3) / q ^ 2) /
        (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) *
        (α * lam ^ 2 * ((i : ℝ) - 1)) ≤ α * lam * (lam * (i : ℝ) + 2) := by
    have hden_pos : 0 < 1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2) := by linarith
    rw [show (1 + (4 * q + 8 / 3) / q ^ 2) /
          (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) *
          (α * lam ^ 2 * ((i : ℝ) - 1)) =
        (α * lam ^ 2 * ((i : ℝ) - 1) * (1 + (4 * q + 8 / 3) / q ^ 2)) /
          (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) by ring]
    rw [div_le_iff₀ hden_pos]
    have hα_pos : 0 < α := by rw [hα]; norm_num
    have hL : 0 < (lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2 := by dsimp only [c]; positivity
    have hpoly : 0 ≤ ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2) *
        (lam * (lam * (i : ℝ) + 2) * (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) -
         lam ^ 2 * ((i : ℝ) - 1) * (1 + (4 * q + 8 / 3) / q ^ 2)) := by
      have ht1 : ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2) *
          (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) =
          c ^ 2 * ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 - lam ^ 2 * ((i : ℝ) - 1)) := by
        have hne1 : lam + 7 / 5 ≠ 0 := by linarith
        have hne2 : (i : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2]
      have ht2 : ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2) * (1 + (4 * q + 8 / 3) / q ^ 2) =
          q ^ 2 + 4 * q + 8 / 3 := by
        have hqeq : (lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2 = q ^ 2 := by dsimp only [q]; ring
        rw [hqeq]; field_simp [hq_pos.ne']; ring
      have hlhs : ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 * c ^ 2) *
          (lam * (lam * (i : ℝ) + 2) * (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) -
           lam ^ 2 * ((i : ℝ) - 1) * (1 + (4 * q + 8 / 3) / q ^ 2)) =
          lam * (lam * (i : ℝ) + 2) * (c ^ 2 * ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 - lam ^ 2 * ((i : ℝ) - 1))) -
          lam ^ 2 * ((i : ℝ) - 1) * (q ^ 2 + 4 * q + 8 / 3) := by
        rw [mul_sub, mul_left_comm _ (lam * (lam * (i : ℝ) + 2)), ht1,
          mul_left_comm _ (lam ^ 2 * ((i : ℝ) - 1)), ht2]
      rw [hlhs]
      have hsub : lam * (lam * (i : ℝ) + 2) * (c ^ 2 * ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2 - lam ^ 2 * ((i : ℝ) - 1))) -
          lam ^ 2 * ((i : ℝ) - 1) * (q ^ 2 + 4 * q + 8 / 3) =
          lam * ((i : ℝ) ^ 2 * (c ^ 2 * (lam + 7 / 5) ^ 2 * (lam + 2) - 4 * c * (lam + 7 / 5) * lam - c ^ 2 * lam ^ 3) +
            (i : ℝ) * (c ^ 2 * lam ^ 3 - 2 * c ^ 2 * lam ^ 2 + 4 * c * (lam + 7 / 5) * lam - (8 / 3) * lam) +
            (2 * c ^ 2 * lam ^ 2 + (8 / 3) * lam)) := by
        dsimp only [q]; ring
      rw [hsub]
      have hc2 : 0 ≤ c ^ 2 * (lam + 7 / 5) ^ 2 * (lam + 2) - 4 * c * (lam + 7 / 5) * lam - c ^ 2 * lam ^ 3 := by
        rw [show c ^ 2 * (lam + 7 / 5) ^ 2 * (lam + 2) - 4 * c * (lam + 7 / 5) * lam - c ^ 2 * lam ^ 3 =
          (17 / 250 : ℝ) * lam ^ 2 + (7021 / 10000) * lam + (14161 / 5000) by dsimp only [c]; ring]
        positivity
      have hc1 : 0 ≤ c ^ 2 * lam ^ 3 - 2 * c ^ 2 * lam ^ 2 + 4 * c * (lam + 7 / 5) * lam - (8 / 3) * lam := by
        rw [show c ^ 2 * lam ^ 3 - 2 * c ^ 2 * lam ^ 2 + 4 * c * (lam + 7 / 5) * lam - (8 / 3) * lam =
          (289 / 400 : ℝ) * lam ^ 3 + (391 / 200) * lam ^ 2 + (314 / 150) * lam by dsimp only [c]; ring]
        positivity
      have hc0 : 0 ≤ 2 * c ^ 2 * lam ^ 2 + (8 / 3) * lam := by positivity
      have hi_nn : 0 ≤ (i : ℝ) := by linarith
      have hl_nn : 0 ≤ lam := by linarith
      positivity
    have hdiv_nn : 0 ≤ lam * (lam * (i : ℝ) + 2) *
          (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) -
        lam ^ 2 * ((i : ℝ) - 1) * (1 + (4 * q + 8 / 3) / q ^ 2) :=
      nonneg_of_mul_nonneg_right hpoly hL
    have hmul := mul_le_mul_of_nonneg_left (show
        lam ^ 2 * ((i : ℝ) - 1) * (1 + (4 * q + 8 / 3) / q ^ 2) ≤
        lam * (lam * (i : ℝ) + 2) *
          (1 - lam ^ 2 * ((i : ℝ) - 1) / ((lam + 7 / 5) ^ 2 * (i : ℝ) ^ 2)) by linarith) hα_pos.le
    linarith
  rw [hα] at hstep1 htarget_ge hcore
  exact hstep1.trans (hcore.trans htarget_ge)

/-! ### Part 3: Decode `PrimeCert` into `Nat.nth Nat.Prime` and `f_420 ≤ 2800` -/

/-- All elements of `smallPrimes` are prime, and every prime `≤ 53` lies in `smallPrimes`. -/
private lemma isPrime_of_isPrimeCert {n : ℕ} (hn : n ≤ 2903) (h : isPrimeCert n = true) :
    n.Prime := by
  simp only [isPrimeCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt'.mpr ⟨h.1, fun m hm2 hmlt hdvd => ?_⟩
  let q := n.minFac
  have hq_pr : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_n : q ∣ n := Nat.minFac_dvd n
  have hnot_pr : ¬ n.Prime := fun hpr => by
    rcases hpr.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega
  have hq_sq : q * q ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot_pr
  have hq_le53 : q ≤ 53 := by nlinarith
  have hq_mem : q ∈ smallPrimes := by
    by_contra hnot
    have hcomp : ∀ p : ℕ, p ≤ 53 → 2 ≤ p → ¬ p ∈ smallPrimes →
        ∃ d ∈ smallPrimes, d < p ∧ p % d = 0 := by
      decide
    obtain ⟨d, hd_mem, hdlt, hmod⟩ := hcomp q hq_le53 hq_pr.two_le hnot
    have hdvd_d : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq_pr.eq_one_or_self_of_dvd d hdvd_d with h1 | hself
    · have hd2 : 2 ≤ d := (by decide : ∀ x ∈ smallPrimes, 2 ≤ x) d hd_mem
      omega
    · omega
  rcases h.2 q hq_mem with hgt | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hq_dvd_n)

/-- Soundness of `checkWitnesses`: for each offset `k < ds.length`, `ds[k] == 0 ↔ (n + k).Prime`. -/
lemma checkWitnesses_sound : ∀ (n : ℕ) (ds : List ℕ), checkWitnesses n ds = true →
    n + ds.length ≤ 2904 →
    ∀ (k : ℕ) (hk : k < ds.length), (ds[k] == 0) = true ↔ (n + k).Prime
  | _, [], _, _, _, hk => absurd hk (by simp)
  | n, d :: ds, hok, hbd, k, hk => by
    simp only [checkWitnesses, Bool.and_eq_true] at hok
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      constructor
      · intro hd0
        rw [ite_eq_left hd0] at hok
        exact isPrime_of_isPrimeCert (by simp at hbd; omega) hok.1
      · intro hpr
        by_contra hne
        have hd_ne : (d == 0) = false := Bool.eq_false_iff.mpr hne
        simp only [hd_ne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        have ⟨⟨hd2, hdlt⟩, hmod⟩ := hok.1
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (eq_of_beq hmod)
        rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    | succ k =>
      have hih := checkWitnesses_sound (n + 1) ds hok.2 (by simp at hbd ⊢; omega) k (by simp at hk ⊢; omega)
      simpa [show n + 1 + k = n + (k + 1) by omega] using hih

/-- Combined certificate theorem: for `f : ℕ → ℝ` starting at `f 3 ≤ 51/20` and obeying the
BBMST22 `δ = 1/4` recurrence with `Nat.nth Nat.Prime`, we have `∀ i < 420, 4 * f i < 3 * (p_i - 1)^2`
and `f 420 ≤ 2800`. -/
theorem cert_bbmst_up_to_420 {f : ℕ → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf3 : f 3 ≤ 51 / 20)
    (hstep : ∀ i : ℕ, 3 ≤ i → i < 420 → 4 * f i < 3 * ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 →
      f (i + 1) ≤ (1 + (4 / 3 : ℝ) * (3 * (Nat.nth Nat.Prime i : ℝ) - 1) /
          ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) /
        (1 - (4 / 3 : ℝ) * f i / ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) * f i) :
    (∀ i : ℕ, 3 ≤ i → i < 420 → 4 * f i < 3 * ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2) ∧
      f 420 ≤ 2800 := by
  -- First, primeWitness characterizes primality on [2, 2903]!
  have hpr_iff : ∀ m : ℕ, (hm2 : 2 ≤ m) → (hmhi : m ≤ 2903) →
      (primeWitness[m - 2]'(by rw [primeWitness_length]; omega) == 0) = true ↔ m.Prime := by
    intro m hm2 hmhi
    have := checkWitnesses_sound 2 primeWitness checkWitnesses_ok
      (by rw [primeWitness_length]) (m - 2) (by rw [primeWitness_length]; omega)
    rwa [show 2 + (m - 2) = m by omega] at this
  -- Walk checkFCertAux linking n with Nat.nth Nat.Prime i!
  have hwalk : ∀ (n i : ℕ) (ds : List ℕ) (fs : List ℕ),
      checkFCertAux n ds fs = true →
      7 ≤ n → 3 ≤ i → n + ds.length = 2904 →
      (∀ k : ℕ, (hk : k < ds.length) → (ds[k] == 0) = true ↔ (n + k).Prime) →
      (∀ j : ℕ, j < i → Nat.nth Nat.Prime j < n) →
      (∀ m : ℕ, m < n → m.Prime → ∃ j < i, Nat.nth Nat.Prime j = m) →
      ∀ (f0 : ℕ), fs.head? = some f0 →
      i + (fs.length - 1) ≤ 420 →
      f i ≤ (f0 : ℝ) / (fScale : ℝ) →
      (∀ r : ℕ, r < fs.length - 1 →
        4 * f (i + r) < 3 * ((Nat.nth Nat.Prime (i + r) : ℝ) - 1) ^ 2) ∧
      f (i + (fs.length - 1)) ≤ (fs.getLastD 0 : ℝ) / (fScale : ℝ) := by
    have hpr_nth : ∀ k, (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
    intro n i ds
    induction ds generalizing n i with
    | nil =>
      intro fs hok _ _ _ _ _ _ f0 hhead _ hfi
      match fs with
      | [] => simp at hhead
      | [a] =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; simp [hfi]
      | _ :: _ :: _ => simp [checkFCertAux] at hok
    | cons d ds ih =>
      intro fs hok hn7 hi3 hlen hiff hlt hcov f0 hhead hbd hfi
      match fs with
      | [] => simp at hhead
      | [a] =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; simp [hfi]
      | fPrev :: fNext :: rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [checkFCertAux] at hok
        by_cases hd0 : (d == 0) = true
        · rw [ite_eq_left hd0] at hok
          simp only [Bool.and_eq_true, checkFStep, decide_eq_true_eq] at hok
          have hn_pr : n.Prime := (hiff 0 (by simp)).mp (by simpa using hd0)
          have hnth_eq : Nat.nth Nat.Prime i = n := by
            have hge : n ≤ Nat.nth Nat.Prime i := by
              by_contra hlt_n; push Not at hlt_n
              obtain ⟨j, hji, hjeq⟩ := hcov _ hlt_n (hpr_nth i)
              have := Nat.nth_injective Nat.infinite_setOfPred_prime hjeq; omega
            have hle : Nat.nth Nat.Prime i ≤ n := by
              have hcnt := Nat.count_eq_card_filter_range Nat.Prime n
              have hle_cnt : i ≤ Nat.count Nat.Prime n := by
                have hsub : (Finset.range i).image (Nat.nth Nat.Prime) ⊆
                    (Finset.range n).filter Nat.Prime := by
                  intro m hm
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt j (Finset.mem_range.mp hj)),
                    hpr_nth j⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
                  Finset.card_range, ← hcnt] at hc
                exact hc
              have hcount_lt : Nat.count Nat.Prime n = i := by
                refine le_antisymm ?_ hle_cnt
                rw [Nat.count_eq_card_filter_range]
                have hsub : (Finset.range n).filter Nat.Prime ⊆
                    (Finset.range i).image (Nat.nth Nat.Prime) := by
                  intro m hm
                  have ⟨hmn, hmpr⟩ := Finset.mem_filter.mp hm
                  obtain ⟨j, hji, rfl⟩ := hcov m (Finset.mem_range.mp hmn) hmpr
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hji, rfl⟩
                have hc := Finset.card_le_card hsub
                rwa [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
                  Finset.card_range] at hc
              rw [← hcount_lt, Nat.nth_count hn_pr]
            exact le_antisymm hle hge
          have ⟨⟨h4_int, hstep_int⟩, hrest_ok⟩ := hok
          have hS_pos : (0 : ℝ) < (fScale : ℝ) := by norm_num [fScale]
          have hp_ge7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
          have hpm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          have h4_r : 4 * f i < 3 * ((Nat.nth Nat.Prime i : ℝ) - 1) ^ 2 := by
            rw [hnth_eq]
            have h1 : (4 * fPrev : ℝ) < (3 * fScale * (n - 1) * (n - 1) : ℝ) := by
              have := (Nat.cast_lt (α := ℝ)).mpr h4_int
              push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this; linarith
            have : (4 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) < 3 * ((n : ℝ) - 1) ^ 2 := by
              rw [show (4 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) = (4 * (fPrev : ℝ)) / (fScale : ℝ) by ring,
                div_lt_iff₀ hS_pos]; linarith
            linarith
          have hf_next : f (i + 1) ≤ (fNext : ℝ) / (fScale : ℝ) := by
            have hst := hstep i hi3 (by simp at hbd; omega) h4_r
            rw [hnth_eq] at hst
            have hden_pos : (0 : ℝ) < 1 - (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2 := by
              have h1 : (4 * fPrev : ℝ) < (3 * fScale * (n - 1) * (n - 1) : ℝ) := by
                have := (Nat.cast_lt (α := ℝ)).mpr h4_int
                push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this; linarith
              have : (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2 < 1 := by
                rw [div_lt_one (pow_pos hpm1_pos 2)]
                field_simp [hS_pos.ne']; linarith
              linarith
            have hnum_nn : 0 ≤ 1 + (4 / 3 : ℝ) * (3 * (n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2 := by
              have : 0 ≤ 3 * (n : ℝ) - 1 := by linarith
              positivity
            have hmono : (1 + (4 / 3 : ℝ) * (3 * (n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2) /
                  (1 - (4 / 3 : ℝ) * f i / ((n : ℝ) - 1) ^ 2) * f i ≤
                (1 + (4 / 3 : ℝ) * (3 * (n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2) /
                  (1 - (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2) *
                  ((fPrev : ℝ) / (fScale : ℝ)) :=
              mul_le_mul
                (div_le_div_of_nonneg_left hnum_nn hden_pos (by
                  have : (4 / 3 : ℝ) * f i / ((n : ℝ) - 1) ^ 2 ≤
                      (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2 :=
                    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
                  linarith))
                hfi (hf_nn i) (div_nonneg hnum_nn hden_pos.le)
            have hcert_r : (1 + (4 / 3 : ℝ) * (3 * (n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2) /
                  (1 - (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2) *
                  ((fPrev : ℝ) / (fScale : ℝ)) ≤ (fNext : ℝ) / (fScale : ℝ) := by
              have h1 := (Nat.cast_le (α := ℝ)).mpr hstep_int
              push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ 3 * n),
                Nat.cast_sub h4_int.le] at h1
              have hden_nat : 0 < (3 * (fScale : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) - 4 * (fPrev : ℝ)) := by
                have := (Nat.cast_lt (α := ℝ)).mpr h4_int
                push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this; linarith
              have heq : (1 + (4 / 3 : ℝ) * (3 * (n : ℝ) - 1) / ((n : ℝ) - 1) ^ 2) /
                    (1 - (4 / 3 : ℝ) * ((fPrev : ℝ) / (fScale : ℝ)) / ((n : ℝ) - 1) ^ 2) *
                    ((fPrev : ℝ) / (fScale : ℝ)) =
                  ((fPrev : ℝ) * (3 * ((n : ℝ) - 1) * ((n : ℝ) - 1) + 4 * (3 * (n : ℝ) - 1)) * (fScale : ℝ)) /
                    ((fScale : ℝ) * (3 * (fScale : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) - 4 * (fPrev : ℝ))) := by
                field_simp [hS_pos.ne', hpm1_pos.ne', hden_nat.ne']
              rw [heq, div_le_div_iff₀ (mul_pos hS_pos hden_nat) hS_pos]
              have h1' : (fPrev : ℝ) * (3 * ((n : ℝ) - 1) * ((n : ℝ) - 1) + 4 * (3 * (n : ℝ) - 1)) * (fScale : ℝ) ≤
                  (fNext : ℝ) * (3 * (fScale : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) - 4 * (fPrev : ℝ)) := by
                linarith
              have := mul_le_mul_of_nonneg_right h1' hS_pos.le
              linarith
            exact (hst.trans hmono).trans hcert_r
          have hih := ih (n + 1) (i + 1) (fNext :: rest) hrest_ok (by omega) (by omega) (by simp at hlen ⊢; omega)
            (fun k hk => by
              have h0 := hiff (k + 1) (by simp at hk ⊢; omega)
              rw [List.getElem_cons_succ] at h0
              rwa [show n + (k + 1) = n + 1 + k by omega] at h0)
            (fun j hj => by
              by_cases hji : j = i
              · subst hji; rw [hnth_eq]; omega
              · have := hlt j (by omega); omega)
            (fun m hm hmpr => by
              by_cases hmn : m = n
              · subst hmn; exact ⟨i, by omega, hnth_eq⟩
              · obtain ⟨j, hji, hjeq⟩ := hcov m (by omega) hmpr; exact ⟨j, by omega, hjeq⟩)
            fNext rfl (by simp at hbd ⊢; omega) hf_next
          constructor
          · intro r hr
            cases r with
            | zero => simpa using h4_r
            | succ r => simpa [show i + 1 + r = i + (r + 1) by omega] using hih.1 r (by simp at hr ⊢; omega)
          · have hlast : (fPrev :: fNext :: rest).getLastD 0 = (fNext :: rest).getLastD 0 := rfl
            rw [hlast]
            have hidx : i + 1 + ((fNext :: rest).length - 1) = i + ((fPrev :: fNext :: rest).length - 1) := by
              simp; omega
            rw [← hidx]; exact hih.2
        · rw [ite_eq_right hd0] at hok
          have hn_not : ¬ n.Prime := fun hpr => hd0 (by
            have h0 := (hiff 0 (by simp)).mpr hpr; simpa using h0)
          exact ih (n + 1) i (fPrev :: fNext :: rest) hok (by omega) hi3 (by simp at hlen ⊢; omega)
            (fun k hk => by
              have h0 := hiff (k + 1) (by simp at hk ⊢; omega)
              rw [List.getElem_cons_succ] at h0
              rwa [show n + (k + 1) = n + 1 + k by omega] at h0)
            (fun j hj => by have := hlt j hj; omega)
            (fun m hm hmpr => hcov m (by
              by_contra h; push Not at h
              have hmn : m = n := by omega
              subst hmn; exact hn_not hmpr) hmpr)
            fPrev rfl hbd hfi
  have hres := hwalk 7 3 (primeWitness.drop 5) fCert checkFCert_ok (by norm_num) (by norm_num)
    (by simp [primeWitness_length])
    (fun k hk => by
      simp only [List.getElem_drop]
      have hpr := hpr_iff (7 + k) (by omega) (by simp [primeWitness_length] at hk; omega)
      have heq : (primeWitness[5 + k]'(by rw [primeWitness_length]; simp [primeWitness_length] at hk; omega)) =
          primeWitness[7 + k - 2]'(by rw [primeWitness_length]; simp [primeWitness_length] at hk; omega) := by
        congr 1; omega
      rwa [heq])
    (fun j hj => by
      have h2 : Nat.nth Nat.Prime 2 = 5 := by
        rw [show (2 : ℕ) = Nat.count Nat.Prime 5 by decide, Nat.nth_count (by norm_num : Nat.Prime 5)]
      have hmono : Nat.nth Nat.Prime j ≤ Nat.nth Nat.Prime 2 :=
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show j ≤ 2 by omega)
      omega)
    (fun m hm hmpr => by
      interval_cases m
      · norm_num at hmpr
      · norm_num at hmpr
      · exact ⟨0, by omega, by rw [show (0 : ℕ) = Nat.count Nat.Prime 2 by decide, Nat.nth_count (by norm_num : Nat.Prime 2)]⟩
      · exact ⟨1, by omega, by rw [show (1 : ℕ) = Nat.count Nat.Prime 3 by decide, Nat.nth_count (by norm_num : Nat.Prime 3)]⟩
      · norm_num at hmpr
      · exact ⟨2, by omega, by rw [show (2 : ℕ) = Nat.count Nat.Prime 5 by decide, Nat.nth_count (by norm_num : Nat.Prime 5)]⟩
      · norm_num at hmpr)
    2550000 fCert_head (by rw [fCert_length])
    (by norm_num [fScale]; linarith)
  constructor
  · intro i hi3 hi420
    have := hres.1 (i - 3) (by rw [fCert_length]; omega)
    rwa [show 3 + (i - 3) = i by omega] at this
  · have hlast := hres.2
    rw [fCert_length] at hlast
    have h420 : (fCert.getLastD 0 : ℝ) / (fScale : ℝ) ≤ 2800 := by
      have hle_r : (fCert.getLastD 0 : ℝ) ≤ 2800000000 := by exact_mod_cast fCert_last_le
      have hsc : (fScale : ℝ) = 1000000 := by norm_num [fScale]
      rw [hsc]; linarith
    have hidx : 3 + (418 - 1) = 420 := by norm_num
    rw [hidx] at hlast
    exact hlast.trans h420

end JSP000475
