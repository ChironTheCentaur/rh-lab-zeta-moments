/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypRight.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib



/-!
# The mollified zeta function far to the right

`moll N s = ∑_{n<N} μ(n+1)(n+1)^{−s}` is the mollifier `∑_{d≤N} μ(d) d^{−s}`.

`norm_zeta_mul_moll_sub_one_le`: for `N ≥ 1` and `Re s ≥ 3`, `|ζ(s) M_N(s) − 1| ≤ 2 N^{3 − Re s}`.

Proof. As Dirichlet series (Mathlib's `LSeries_convolution'`), `ζ(s) M_N(s) = ∑ c_n n^{−s}` with
`c_n = ∑_{d ∣ n, d ≤ N} μ(d)`. For `n ≤ N` every divisor is `≤ N`, so `c_n = ∑_{d ∣ n} μ(d) = [n = 1]`
(`ArithmeticFunction.moebius_mul_coe_zeta`); for `n > N`, `|c_n| ≤ d(n) ≤ n`. Hence
`|ζM − 1| ≤ ∑_{n>N} n^{1−σ} ≤ N^{3−σ} ∑ n^{−2} ≤ (π²/6) N^{3−σ}`.
-/

@[expose] public section

open Complex ArithmeticFunction LSeries
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

noncomputable section

namespace LeanClassics.DensityHyp

/-- Möbius truncated to `n ≤ N`. -/
def muTrunc (N : ℕ) (n : ℕ) : ℂ := if n ≤ N then (μ n : ℂ) else 0

/-- The mollifier `M_N(s) = ∑_{n<N} μ(n+1)(n+1)^{−s}`. -/
def moll (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range N, (μ (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s

lemma hasSum_muTrunc (N : ℕ) (s : ℂ) : HasSum (term (muTrunc N) s) (moll N s) := by
  have h : HasSum (term (muTrunc N) s) (∑ n ∈ Finset.range (N + 1), term (muTrunc N) s n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      simp [term, muTrunc, show ¬ n ≤ N by omega])
  convert h using 1
  rw [Finset.sum_range_succ']
  simp only [term_zero, add_zero, moll]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_range] at hn
  rw [term_of_ne_zero (by omega), muTrunc, if_pos (by omega)]
  push_cast; ring_nf

lemma LSeriesSummable_muTrunc (N : ℕ) (s : ℂ) : LSeriesSummable (muTrunc N) s :=
  (hasSum_muTrunc N s).summable

lemma LSeries_muTrunc (N : ℕ) (s : ℂ) : LSeries (muTrunc N) s = moll N s :=
  (hasSum_muTrunc N s).tsum_eq

/-- `(ζ ⍟ μ_N)(n) = ∑_{d ∣ n} μ_N(d)`. -/
lemma conv_apply (N n : ℕ) : (↗ζ ⍟ muTrunc N) n = ∑ d ∈ n.divisors, muTrunc N d := by
  rw [convolution_def]
  simp only
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => (↗ζ x : ℂ) * muTrunc N y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hd
  have hq : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.divisor_le hd) hd0
    omega
  simp [zeta_apply, hq]

lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  have h' := congrArg (fun x : ℤ => (x : ℂ)) h
  simp only [Int.cast_sum] at h'
  rw [h']
  split_ifs <;> simp

lemma conv_of_le {N n : ℕ} (hn : n ≤ N) : (↗ζ ⍟ muTrunc N) n = if n = 1 then 1 else 0 := by
  rw [conv_apply, ← sum_moebius_divisors]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [muTrunc, if_pos ((Nat.divisor_le hd).trans hn)]

lemma norm_conv_le (N n : ℕ) : ‖(↗ζ ⍟ muTrunc N) n‖ ≤ n := by
  rw [conv_apply]
  calc ‖∑ d ∈ n.divisors, muTrunc N d‖ ≤ ∑ d ∈ n.divisors, ‖muTrunc N d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        unfold muTrunc
        split_ifs
        · rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
        · simp
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ n := by exact_mod_cast Nat.card_divisors_le_self n

/-- **`|ζ(s) M_N(s) − 1| ≤ 2 N^{3−Re s}` for `Re s ≥ 3`.** -/
theorem norm_zeta_mul_moll_sub_one_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 3 ≤ s.re) :
    ‖riemannZeta s * moll N s - 1‖ ≤ 2 * (N : ℝ) ^ (3 - s.re) := by
  have hs1 : 1 < s.re := by linarith
  have hζ : LSeriesSummable ↗ζ s := LSeriesSummable_zeta_iff.mpr hs1
  have hprod : riemannZeta s * moll N s = LSeries (↗ζ ⍟ muTrunc N) s := by
    rw [LSeries_convolution' hζ (LSeriesSummable_muTrunc N s), LSeries_zeta_eq_riemannZeta hs1,
      LSeries_muTrunc]
  have hδ : HasSum (term δ s) 1 := by
    have : term δ s = fun n => if n = 1 then 1 else 0 := funext fun n => term_delta s n
    rw [this]; exact hasSum_ite_eq 1 1
  have hsum : HasSum (fun n => term (↗ζ ⍟ muTrunc N) s n - term δ s n)
      (riemannZeta s * moll N s - 1) := by
    have h1 : HasSum (term (↗ζ ⍟ muTrunc N) s) (LSeries (↗ζ ⍟ muTrunc N) s) :=
      (hζ.convolution (LSeriesSummable_muTrunc N s)).LSeriesHasSum
    rw [hprod]
    exact h1.sub hδ
  set σ := s.re
  set B : ℝ := (N : ℝ) ^ (3 - σ)
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ n : ℕ, ‖term (↗ζ ⍟ muTrunc N) s n - term δ s n‖ ≤ B * (1 / (n : ℝ) ^ 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    rcases le_or_gt n N with hnN | hnN
    · have h1 : term (↗ζ ⍟ muTrunc N) s n = term δ s n := by
        rw [term_of_ne_zero hn0.ne', term_of_ne_zero hn0.ne', conv_of_le hnN, delta]
      rw [h1, sub_self, norm_zero]; positivity
    · have hn1 : n ≠ 1 := by omega
      rw [term_delta, if_neg hn1, sub_zero, norm_term_eq, if_neg hn0.ne']
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN.le
      have hpow : (n : ℝ) / (n : ℝ) ^ σ = (n : ℝ) ^ (3 - σ) * (1 / (n : ℝ) ^ 2) := by
        rw [Real.rpow_sub hnR]
        have e3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [e3]
        have : (0 : ℝ) < (n : ℝ) ^ σ := by positivity
        field_simp
      calc ‖(↗ζ ⍟ muTrunc N) n‖ / (n : ℝ) ^ σ ≤ (n : ℝ) / (n : ℝ) ^ σ := by
            gcongr; exact norm_conv_le N n
        _ = (n : ℝ) ^ (3 - σ) * (1 / (n : ℝ) ^ 2) := hpow
        _ ≤ B * (1 / (n : ℝ) ^ 2) := by
            gcongr
            exact Real.rpow_le_rpow_of_nonpos hNR hNn (by linarith)
  have h2 := tsum_of_norm_bounded (hasSum_zeta_two.mul_left B) hbound
  rw [hsum.tsum_eq] at h2
  refine h2.trans ?_
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  nlinarith

end LeanClassics.DensityHyp
