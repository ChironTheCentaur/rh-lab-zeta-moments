/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/SmoothedAFE.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.SmoothedAFEKernel
public import LeanClassics.ZetaSecondMoment



/-!
# Rung 4b (Part 2): `L²([X, 2X])` Smoothed Approximate Functional Equation (`SmoothedZetaSqL2`)

Assembles `InghamR1.SmoothedZetaSqL2` from `SmoothedAFEKernel` (`zeta_sq_eq_B_add_conj` and
`norm_B_sub_B_main_le`) together with the three disjoint subagent outputs:
* `DivisorSqSumBound` (proved in `ZetaMomentsFC/DivisorMeanValue.lean`)
* `MellinWeightSpec` (proved in `ZetaMomentsFC/MellinWeight.lean`)
* `InghamR1.DivisorSqHarmonicAsymp` (proved in `ZetaMomentsFC/DivisorFourth.lean`)

Splitting `B_main t` at `N₁(X) = ⌊X (log X)^{1/4}⌋₊` and `M(X) = ⌊X²⌋₊`:
1. `n > M(X)`: `‖afeW x‖ ≪ x^{-3}` gives pointwise `O(1)` (`L²` norm squared `O(X)`).
2. `N₁(X) < n ≤ M(X)`: `afeW = mellinGaussLine (I*(π/2)) 2` + Cauchy–Schwarz in `v` +
   Montgomery–Vaughan (`ZetaSecondMoment.abs_integral_norm_sq_sum_sub_le`) gives
   `O(X (log X)^{13/4}) = o(X (log X)⁴)`.
3. `1 ≤ n ≤ N₁(X)` (`afeW - 1`): `afeW - 1 = mellinGaussLine (I*(π/2)) (-1/4)` + Cauchy–Schwarz +
   Montgomery–Vaughan + dyadic `d(n)² n^{-1/2}` bound gives `O(X (log X)^{27/8}) = o(X (log X)⁴)`.
4. `cutoff X < n ≤ N₁(X)` (`1`): Montgomery–Vaughan + `DivisorSqHarmonicAsymp` gives main-term
   cancellation `(log N₁)⁴ - (log (cutoff X))⁴ = O((log X)³ log(log X))`, yielding
   `o(X (log X)⁴)`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Topology intervalIntegral
open scoped Asymptotics Nat

noncomputable section

namespace InghamR4b

/-- Cumulative bound `∑_{1 ≤ n ≤ N} d(n)² ≤ N (1 + log N)³` (matched by `rfl` to
`InghamR3a.sum_sigma_zero_sq_le` in `ZetaMomentsFC/DivisorMeanValue.lean`). -/
def DivisorSqSumBound : Prop :=
  ∀ {N : ℕ}, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 ≤
      (N : ℝ) * (1 + Real.log N) ^ 3

/-- Contour-shift identities and cubic decay of `afeW` (matched by `rfl` to
`InghamR4a.W_eq_line`, `InghamR4a.W_sub_one_eq_line`, and `InghamR4a.norm_W_le_inv_cube`
in `ZetaMomentsFC/MellinWeight.lean`). -/
def MellinWeightSpec : Prop :=
  (∀ {σ : ℝ}, 0 < σ → ∀ {x : ℝ}, 0 < x → afeW x = mellinGaussLine (I * (π / 2)) σ x) ∧
  (∀ {x : ℝ}, 0 < x → afeW x - 1 = mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) x) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖afeW x‖ ≤ C * x ^ (-3 : ℝ))

/-- Upper transition scale `N₁(X) = ⌊X (log X)^{1/4}⌋₊`. -/
def upperCut (X : ℝ) : ℕ := ⌊X * (Real.log X) ^ (1 / 4 : ℝ)⌋₊

/-- Far-tail cutoff `M(X) = ⌊X²⌋₊`. -/
def farCut (X : ℝ) : ℕ := ⌊X ^ 2⌋₊

/-! ### Section 1: Weighted divisor sums from `DivisorSqSumBound` -/

private lemma sum_sigma_sq_sqrt_le (h_sq : DivisorSqSumBound) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤
      (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log N) ^ 3 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)
      ≤ ∑ n ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg n) hnN (by norm_num)) (by positivity)
    _ = (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) *
          (N : ℝ) ^ (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((N : ℝ) * (1 + Real.log N) ^ 3) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (h_sq hN) (by positivity)
    _ = (N : ℝ) ^ (3 / 2 : ℝ) * (1 + Real.log N) ^ 3 := by
        have hp : (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
          calc (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hNr]; norm_num
        calc ((N : ℝ) * (1 + Real.log N) ^ 3) * (N : ℝ) ^ (1 / 2 : ℝ)
            = ((N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (1 + Real.log N) ^ 3 := by ring
          _ = _ := by rw [hp]

private lemma sum_sigma_sq_inv_sqrt_two_pow (h_sq : DivisorSqSumBound) :
    ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 (2 ^ k),
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3
  | 0 => by
      simp only [pow_zero, Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.sigma_zero_apply,
        Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_pow, Real.one_rpow, mul_one,
        Real.log_one, add_zero]
      norm_num
  | k + 1 => by
      have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hk1_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hsplit : Finset.Icc 1 (2 ^ (k + 1)) =
          Finset.Icc 1 (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
        ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have ih := sum_sigma_sq_inv_sqrt_two_pow h_sq k
      set L1 : ℝ := (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ 3
      have hL_mono : (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3 ≤ L1 := by
        refine pow_le_pow_left₀ (by have : (1 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast hk_pos
                                    linarith [Real.log_nonneg this]) ?_ 3
        have hle : ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        have hp : (0 : ℝ) < (2 ^ k : ℕ) := by exact_mod_cast hk_pos
        linarith [Real.log_le_log hp hle]
      have h_first : ∑ n ∈ Finset.Icc 1 (2 ^ k),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 := by
        calc _ ≤ 10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3 := ih
          _ ≤ 10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 :=
              mul_le_mul_of_nonneg_left hL_mono (by positivity)
      have h_second : ∑ n ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 := by
        calc ∑ n ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)),
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ∑ n ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)),
                ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hge : ((2 ^ k : ℕ) : ℝ) ≤ n := by
                have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 2 ^ k ≤ n)
              have hp : (0 : ℝ) < (2 ^ k : ℕ) := by exact_mod_cast hk_pos
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hp hge (by norm_num)) (by positivity)
          _ = (∑ n ∈ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)),
                ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) *
              ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ n ∈ Finset.Icc 1 (2 ^ (k + 1)),
                ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) *
              ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          _ ≤ (((2 ^ (k + 1) : ℕ) : ℝ) * L1) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (h_sq hk1_pos) (by positivity)
          _ = 2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 := by
              have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
                rw [pow_succ']; push_cast; rfl
              have hp : (0 : ℝ) < (2 ^ k : ℕ) := by exact_mod_cast hk_pos
              have hrpow : ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
                  ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
                calc ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
                    = ((2 ^ k : ℕ) : ℝ) ^ (1 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
                      rw [Real.rpow_one]
                  _ = ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
              rw [hcast]
              calc (2 * ((2 ^ k : ℕ) : ℝ) * L1) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
                  = 2 * (((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * L1 := by ring
                _ = 2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 := by rw [hrpow]
      -- Combine: `12 * (2^k)^{1/2} ≤ 10 * (2^{k+1})^{1/2}` since `12 ≤ 10 * √2` (`144 ≤ 200`)
      have h12 : 12 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          10 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; rfl
        rw [hcast, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
        have hsqrt2 : (12 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (2 ^ k)) (1 / 2 : ℝ)]
      have hL1_nn : 0 ≤ L1 := by
        have : (1 : ℝ) ≤ (2 ^ (k + 1) : ℕ) := by exact_mod_cast hk1_pos
        exact pow_nonneg (by linarith [Real.log_nonneg this]) 3
      calc _ ≤ 10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 +
            2 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * L1 := add_le_add h_first h_second
        _ = (12 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * L1 := by ring
        _ ≤ (10 * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * L1 :=
            mul_le_mul_of_nonneg_right h12 hL1_nn

private lemma exists_two_pow_ge_le_two_mul {N : ℕ} (hN : 1 ≤ N) :
    ∃ k : ℕ, N ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * N := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨0, by norm_num, by norm_num⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (Nat.pos_of_ne_zero hm0)
      by_cases hle : m + 1 ≤ 2 ^ k
      · exact ⟨k, hle, by omega⟩
      · exact ⟨k + 1, by rw [pow_succ']; omega, by rw [pow_succ']; omega⟩

private lemma sum_sigma_sq_inv_sqrt_le (h_sq : DivisorSqSumBound) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      160 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log N) ^ 3 := by
  obtain ⟨k, hk1, hk2⟩ := exists_two_pow_ge_le_two_mul hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk2r : ((2 ^ k : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hk2
  have hsub : ∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 (2 ^ k),
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  have hpow : ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hk2r (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hlog : (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3 ≤ 8 * (1 + Real.log N) ^ 3 := by
    have hl : 1 + Real.log ((2 ^ k : ℕ) : ℝ) ≤ 2 * (1 + Real.log N) := by
      have hp : (0 : ℝ) < (2 ^ k : ℕ) := by exact_mod_cast (le_trans hN hk1)
      have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hp hk2r
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [Real.log_nonneg hNr]
    have h1ge : (1 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast (le_trans hN hk1)
    calc (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3 ≤ (2 * (1 + Real.log N)) ^ 3 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg h1ge]) hl 3
      _ = 8 * (1 + Real.log N) ^ 3 := by ring
  calc _ ≤ 10 * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ 3 :=
        hsub.trans (sum_sigma_sq_inv_sqrt_two_pow h_sq k)
    _ ≤ 10 * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (8 * (1 + Real.log N) ^ 3) := by
        have h1ge : (1 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast (le_trans hN hk1)
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hlog
          (pow_nonneg (by linarith [Real.log_nonneg h1ge]) 3) (by positivity)
    _ = 160 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log N) ^ 3 := by ring

/-! ### Section 2: Master `L²([X, 2X])` bound for `mellinGaussLine` Dirichlet sums -/

/-- Montgomery–Vaughan bound on an arbitrary finite subset `S : Finset ℕ` (`∀ n ∈ S, 1 ≤ n`):
`∫_X^{2X} ‖∑_{n ∈ S} c_n n^{-i t}‖² dt ≤ X ∑_{n ∈ S} ‖c_n‖² + 52 ∑_{n ∈ S} n ‖c_n‖²` for `X ≥ 0`. -/
private lemma integral_norm_sq_finset_dirichlet_le {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℕ → ℂ) {X : ℝ} (_hX : 0 ≤ X) :
    ∫ t in X..(2 * X), ‖∑ n ∈ S, c n * Complex.exp ((-Real.log n : ℂ) * t * I)‖ ^ 2 ≤
      X * ∑ n ∈ S, ‖c n‖ ^ 2 + 52 * ∑ n ∈ S, (n : ℝ) * ‖c n‖ ^ 2 := by
  let x : ↥S → ℂ := fun r => c r.1
  let freq : ↥S → ℝ := fun r => -Real.log ((r.1 - 1 : ℕ) + 1 : ℝ)
  let δ : ↥S → ℝ := fun r => 1 / (((r.1 - 1 : ℕ) : ℝ) + 2)
  have hr_eq : ∀ r : ↥S, ((r.1 - 1 : ℕ) : ℝ) + 1 = (r.1 : ℝ) := fun r => by
    have hr1 : 1 ≤ r.1 := hS r.1 r.2
    exact_mod_cast Nat.sub_add_cancel hr1
  have hinj : Function.Injective freq := by
    intro r₁ r₂ h
    simp only [freq, hr_eq, neg_inj] at h
    have hp1 : (0 : ℝ) < r₁.1 := by exact_mod_cast (hS r₁.1 r₁.2)
    have hp2 : (0 : ℝ) < r₂.1 := by exact_mod_cast (hS r₂.1 r₂.2)
    have heq := Real.log_injOn_pos (mem_Ioi.mpr hp1) (mem_Ioi.mpr hp2) h
    exact Subtype.ext (by exact_mod_cast heq)
  have hδ : ∀ r : ↥S, 0 < δ r := fun r => by simp only [δ]; positivity
  have hsep : ∀ r s : ↥S, r ≠ s → δ r ≤ |freq r - freq s| := by
    intro r s hrs
    have hsub_ne : r.1 - 1 ≠ s.1 - 1 := by
      intro heq
      apply hrs; apply Subtype.ext
      have hr1 := hS r.1 r.2; have hs1 := hS s.1 s.2
      omega
    exact LeanClassics.Density.log_sep hsub_ne
  have hmv := LeanClassics.ZetaSecondMoment.abs_integral_norm_sq_sum_sub_le x hinj hδ hsep
    (a := X) (b := 2 * X)
  have hsum_eq : ∀ t : ℝ, ∑ n ∈ S, c n * Complex.exp ((-Real.log n : ℂ) * t * I) =
      ∑ r : ↥S, x r * Complex.exp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [x, freq, hr_eq, ofReal_neg]
  simp_rw [hsum_eq]
  have hdiag : ∑ r : ↥S, ‖x r‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
    simp only [x]; exact Finset.sum_attach S fun n => ‖c n‖ ^ 2
  have hoff : 26 * ∑ r : ↥S, ‖x r‖ ^ 2 / δ r ≤ 52 * ∑ n ∈ S, (n : ℝ) * ‖c n‖ ^ 2 := by
    have h1 : ∑ r : ↥S, ‖x r‖ ^ 2 / δ r ≤ ∑ r : ↥S, 2 * (r.1 : ℝ) * ‖x r‖ ^ 2 := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hr1 : 1 ≤ r.1 := hS r.1 r.2
      have hδ_inv : 1 / δ r ≤ 2 * (r.1 : ℝ) := by
        simp only [δ, one_div_one_div]
        have : ((r.1 - 1 : ℕ) : ℝ) + 2 = (r.1 : ℝ) + 1 := by
          have h := hr_eq r; linarith
        rw [this]
        have hr1r : (1 : ℝ) ≤ r.1 := by exact_mod_cast hr1
        linarith
      rw [div_eq_mul_one_div, mul_comm (‖x r‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hδ_inv (sq_nonneg _)
    have h2 : ∑ r : ↥S, 2 * (r.1 : ℝ) * ‖x r‖ ^ 2 = 2 * ∑ n ∈ S, (n : ℝ) * ‖c n‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp only [x, mul_assoc]
      exact Finset.sum_attach S fun n => 2 * ((n : ℝ) * ‖c n‖ ^ 2)
    linarith
  have hba : 2 * X - X = X := by ring
  rw [hba, hdiag] at hmv
  have hle := (le_abs_self _).trans hmv
  linarith

/-- Elementary Cauchy–Schwarz `(∫ a * b)² ≤ (∫ a²) * (∫ b²)` via `0 ≤ ∫ ((I / M) a - b)²`
when `M = ∫ a² > 0`. -/
private lemma sq_integral_mul_le {a b : ℝ → ℝ} (ha2 : Integrable fun v => a v ^ 2)
    (hb2 : Integrable fun v => b v ^ 2) (hab : Integrable fun v => a v * b v)
    (hM_pos : 0 < ∫ v : ℝ, a v ^ 2) :
    (∫ v : ℝ, a v * b v) ^ 2 ≤ (∫ v : ℝ, a v ^ 2) * ∫ v : ℝ, b v ^ 2 := by
  set M : ℝ := ∫ v : ℝ, a v ^ 2
  set J : ℝ := ∫ v : ℝ, a v * b v
  have hnonneg : 0 ≤ ∫ v : ℝ, (((J / M) ^ 2 * a v ^ 2 - 2 * (J / M) * (a v * b v)) + b v ^ 2) := by
    refine integral_nonneg fun v => ?_
    have hsq : ((J / M) ^ 2 * a v ^ 2 - 2 * (J / M) * (a v * b v)) + b v ^ 2 =
        ((J / M) * a v - b v) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  have hexpand : ∫ v : ℝ, (((J / M) ^ 2 * a v ^ 2 - 2 * (J / M) * (a v * b v)) + b v ^ 2) =
      (J / M) ^ 2 * M - 2 * (J / M) * J + ∫ v : ℝ, b v ^ 2 := by
    have hf1 : Integrable (fun v => (J / M) ^ 2 * a v ^ 2 - 2 * (J / M) * (a v * b v)) :=
      (ha2.const_mul _).sub (hab.const_mul _)
    have h1 := MeasureTheory.integral_add hf1 hb2
    have h2 := MeasureTheory.integral_sub (ha2.const_mul ((J / M) ^ 2)) (hab.const_mul (2 * (J / M)))
    rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hexpand] at hnonneg
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hsimp : (J / M) ^ 2 * M - 2 * (J / M) * J = -(J ^ 2 / M) := by field_simp; ring
  rw [hsimp] at hnonneg
  have hdiv : J ^ 2 / M ≤ ∫ v : ℝ, b v ^ 2 := by linarith
  rw [div_le_iff₀ hM_pos, mul_comm] at hdiv
  exact hdiv

/-- **Master `L²([X, 2X])` bound** for `mellinGaussLine (I * (π / 2)) σ (2 * π * n / t)` on any
nonzero vertical line `σ ≠ 0`. -/
private theorem integral_norm_sq_mellinGaussLine_le {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ C_σ : ℝ, 0 ≤ C_σ ∧ ∀ (X : ℝ) (S : Finset ℕ), 1 ≤ X → (∀ n ∈ S, 1 ≤ n) →
      IntervalIntegrable (fun t : ℝ =>
        ‖∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)‖ ^ 2) volume X (2 * X) ∧
      ∫ t in X..(2 * X),
          ‖∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)‖ ^ 2 ≤
        C_σ * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) *
          (X * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * σ)) +
            52 * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ)) := by
  have hσ_abs : 0 < |σ| := abs_pos.mpr hσ
  -- Gaussian weight `a v = exp (-v^2 / 4)` with `a v ^ 2 = exp (-v^2 / 2)`
  let a : ℝ → ℝ := fun v => Real.exp (-(v ^ 2 / 4))
  have ha2_eq : (fun v : ℝ => a v ^ 2) = fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    funext v; simp only [a, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ha2_int : Integrable fun v : ℝ => a v ^ 2 := by
    rw [ha2_eq]; exact integrable_exp_neg_mul_sq (by norm_num)
  have hM_pos : 0 < ∫ v : ℝ, a v ^ 2 := by
    rw [ha2_eq, integral_gaussian (1 / 2 : ℝ)]
    positivity
  -- Kernel majorant `k_maj v = (1 / |σ|) * exp (σ^2 - v^2 - (π / 2) * v)`
  let k_maj : ℝ → ℝ := fun v => (1 / |σ|) * Real.exp (σ ^ 2 - v ^ 2 - (π / 2) * v)
  have hk_maj_int : Integrable k_maj := by
    have hfun : k_maj = fun v : ℝ =>
        ((1 / |σ|) * Real.exp (σ ^ 2 + π ^ 2 / 16)) * Real.exp (-1 * (v + π / 4) ^ 2) := by
      funext v; dsimp only [k_maj]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun]
    exact ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).comp_add_right (π / 4)).const_mul _
  have hk_weight_int : Integrable fun v : ℝ => (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 := by
    have hg : Integrable fun v : ℝ => Real.exp (-(3 / 2 : ℝ) * (v + π / 3) ^ 2) :=
      (integrable_exp_neg_mul_sq (b := 3 / 2) (by norm_num)).comp_add_right (π / 3)
    have hfun : (fun v : ℝ => (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2) =
        fun v : ℝ => ((1 / σ ^ 2) * Real.exp (2 * σ ^ 2 + π ^ 2 / 6)) *
          Real.exp (-(3 / 2 : ℝ) * (v + π / 3) ^ 2) := by
      funext v
      dsimp only [k_maj]
      rw [mul_assoc, ← Real.exp_add, mul_pow, one_div, inv_pow, sq_abs, ← Real.exp_nat_mul]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      · ring
      · congr 1; push_cast; ring
    rw [hfun]
    exact hg.const_mul _
  set M_a : ℝ := ∫ v : ℝ, a v ^ 2
  set M_k : ℝ := ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2
  set C_σ : ℝ := (2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * M_a * M_k
  have hC_nn : 0 ≤ C_σ := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hM_pos.le) ?_
    exact integral_nonneg fun v => sq_nonneg _
  refine ⟨C_σ, hC_nn, fun X S hX hS => ?_⟩
  have hX0 : 0 < X := by linarith
  -- Define kernel `K v` and Dirichlet polynomial `P v t`
  let K : ℝ → ℂ := fun v =>
    Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)
  let coeff : ℝ → ℕ → ℂ := fun v n =>
    ((((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 + σ)) : ℝ) : ℂ) *
      Complex.exp ((-Real.log n : ℂ) * v * I)
  let P : ℝ → ℝ → ℂ := fun v t =>
    ∑ n ∈ S, coeff v n * Complex.exp ((-Real.log n : ℂ) * t * I)
  have hK_norm : ∀ v : ℝ, ‖K v‖ ≤ k_maj v := by
    intro v
    dsimp only [K, k_maj]
    rw [norm_div, Complex.norm_exp]
    have hw_ge : |σ| ≤ ‖(σ : ℂ) + v * I‖ := by simpa using Complex.abs_re_le_norm ((σ : ℂ) + v * I)
    have hre : (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)).re =
        σ ^ 2 - v ^ 2 - (π / 2) * v := by
      have : ((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I) =
          ((σ ^ 2 - v ^ 2 - (π / 2) * v : ℝ) : ℂ) + ((2 * σ * v + (π / 2) * σ : ℝ) : ℂ) * I := by
        push_cast; ring_nf; rw [I_sq]; ring
      rw [this]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
        add_zero]
    rw [hre, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hσ_abs hw_ge
  have hP_bound_const : ∃ B_P : ℝ, 0 ≤ B_P ∧ ∀ v t : ℝ, ‖P v t‖ ≤ B_P := by
    refine ⟨∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 + σ)),
      Finset.sum_nonneg fun n _ => by positivity, fun v t => ?_⟩
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n _ => ?_)
    dsimp only [coeff]
    have hcexp1 : ∀ y : ℝ, ‖Complex.exp ((-Real.log n : ℂ) * (y : ℂ) * I)‖ = 1 := fun y => by
      have : (-Real.log n : ℂ) * (y : ℂ) * I = (((-Real.log n * y : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcexp1 v, hcexp1 t,
      mul_one, mul_one, abs_of_nonneg (by positivity)]
  obtain ⟨B_P, hBP0, hP_le⟩ := hP_bound_const
  -- Rewrite the sum on `t > 0` as a single `v`-integral
  have hsum_int_eq : ∀ t : ℝ, 0 < t →
      (∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
        mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        K v * ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) * P v t := by
    intro t ht0
    unfold mellinGaussLine
    have hpull2pi : (∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
        (((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
          Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I))) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∑ n ∈ S,
        (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          ∫ v : ℝ, Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hpull2pi]
    congr 1
    have hint_n : ∀ n ∈ S, Integrable fun v : ℝ =>
        (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          (Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)) := by
      intro n hn
      have hn1 : 1 ≤ n := hS n hn
      have hx0 : (0 : ℝ) < 2 * π * (n : ℝ) / t := by
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
        positivity
      refine (hk_maj_int.const_mul (‖(((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + I * t))‖ * (2 * π * (n : ℝ) / t) ^ (-σ))).mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable (continuous_const.mul (Continuous.div ?_ (by fun_prop)
          fun v hv0 => hσ (by simpa using congrArg Complex.re hv0)))
        refine (by fun_prop : Continuous _).mul ?_
        have heq : ∀ v : ℝ, ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) =
            Complex.exp (-((σ : ℂ) + v * I) * Complex.log ((2 * π * (n : ℝ) / t : ℝ) : ℂ)) := by
          intro v; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'), mul_comm]
        simp_rw [heq]; fun_prop
      · filter_upwards with v
        rw [norm_mul]
        have h1 : ‖Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)‖ =
            ‖K v‖ * (2 * π * (n : ℝ) / t) ^ (-σ) := by
          dsimp only [K]
          rw [mul_div_right_comm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          congr 2; simp
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_right (hK_norm v) (by positivity : (0 : ℝ) ≤ (2 * π * (n : ℝ) / t) ^ (-σ))
        have h3 := mul_le_mul_of_nonneg_left h2
          (norm_nonneg (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)))
        linarith
    have hpull_each : ∀ n ∈ S,
        (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          (∫ v : ℝ, Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)) =
        ∫ v : ℝ, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          (Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)) :=
      fun n _ => (MeasureTheory.integral_const_mul _ _).symm
    rw [Finset.sum_congr rfl hpull_each, ← MeasureTheory.integral_finsetSum S hint_n]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only [P]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := hS n hn
    have hnr0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hx0 : (0 : ℝ) < 2 * π * (n : ℝ) / t := by positivity
    have ht2pi0 : (0 : ℝ) < t / (2 * π) := by positivity
    have hcast_n : (n : ℂ) = ((n : ℝ) : ℂ) := rfl
    have hpow_id :
        ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t) =
          ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) *
            ((((n : ℝ) ^ (-(1 / 2 + σ)) : ℝ) : ℂ) *
              Complex.exp ((-Real.log n : ℂ) * v * I) *
              Complex.exp ((-Real.log n : ℂ) * t * I)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
        hcast_n, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnr0.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht2pi0.ne'),
        ← Complex.ofReal_log hx0.le, ← Complex.ofReal_log hnr0.le, ← Complex.ofReal_log ht2pi0.le,
        Real.rpow_def_of_pos hnr0, Complex.ofReal_exp, ← Complex.exp_sub, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlog : Real.log (2 * π * (n : ℝ) / t) = Real.log n - Real.log (t / (2 * π)) := by
        rw [Real.log_div (by positivity) ht0.ne', Real.log_mul (by positivity) hnr0.ne',
          Real.log_div ht0.ne' (by positivity)]
        ring
      rw [hlog]; push_cast; ring
    dsimp only [K, coeff]
    calc (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          (Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I))
        = (Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)) *
            (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
              (((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t))) := by ring
      _ = _ := by rw [hpow_id]; push_cast; ring
  -- Pointwise Cauchy–Schwarz bound on `‖sum‖ ^ 2` for `t ∈ [X, 2X]`
  have hpt_sq : ∀ t ∈ Icc X (2 * X),
      ‖∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
        mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)‖ ^ 2 ≤
      (2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) * M_a *
        ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
    rw [hsum_int_eq t ht0, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow]
    have ht_pow : ∀ v : ℝ, ‖((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I)‖ =
        (2 * π) ^ (-σ) * t ^ σ := fun v => by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hre : ((σ : ℂ) + v * I).re = σ := by simp
      rw [hre, div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
    have ht2σ_le : t ^ (2 * σ) ≤ max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) := by
      by_cases hσ0 : 0 ≤ 2 * σ
      · exact (Real.rpow_le_rpow ht0.le ht.2 hσ0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hX0 ht.1 (not_le.mp hσ0).le).trans (le_max_left _ _)
    -- Bound norm of integral by `t^σ (2π)^{-σ} * ∫ k_maj v * ‖P v t‖`, then apply `sq_integral_mul_le`
    let b_t : ℝ → ℝ := fun v => (k_maj v * Real.exp (v ^ 2 / 4)) * ‖P v t‖
    have hb2_int : Integrable fun v : ℝ => b_t v ^ 2 := by
      refine (hk_weight_int.mul_const (B_P ^ 2)).mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        dsimp only [b_t, k_maj, P, coeff]
        fun_prop
      · filter_upwards with v
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [b_t]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hP_le v t) 2) (sq_nonneg _)
    have hab_int : Integrable fun v : ℝ => a v * b_t v := by
      refine (hk_maj_int.mul_const B_P).mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        dsimp only [a, b_t, k_maj, P, coeff]
        fun_prop
      · filter_upwards with v
        have ha_cancel : a v * (k_maj v * Real.exp (v ^ 2 / 4)) = k_maj v := by
          dsimp only [a]; rw [mul_comm (k_maj v), ← mul_assoc, ← Real.exp_add]; simp
        have hnn : 0 ≤ a v * b_t v := by
          dsimp only [a, b_t, k_maj]
          positivity
        rw [Real.norm_of_nonneg hnn]
        dsimp only [b_t]
        rw [← mul_assoc, ha_cancel]
        exact mul_le_mul_of_nonneg_left (hP_le v t) (by dsimp only [k_maj]; positivity)
    have hnorm_int : ‖∫ v : ℝ, K v * ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) * P v t‖ ≤
        ((2 * π) ^ (-σ) * t ^ σ) * ∫ v : ℝ, a v * b_t v := by
      calc ‖∫ v : ℝ, K v * ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) * P v t‖
          ≤ ∫ v : ℝ, ‖K v * ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) * P v t‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, ((2 * π) ^ (-σ) * t ^ σ) * (a v * b_t v) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hab_int.const_mul _) (Eventually.of_forall fun v => ?_)
            dsimp only
            rw [norm_mul, norm_mul, ht_pow]
            have ha_cancel : a v * b_t v = k_maj v * ‖P v t‖ := by
              have hexp0 : Real.exp (-(v ^ 2 / 4)) * Real.exp (v ^ 2 / 4) = 1 := by
                rw [← Real.exp_add]; simp
              dsimp only [a, b_t]; linear_combination k_maj v * ‖P v t‖ * hexp0
            rw [ha_cancel]
            calc ‖K v‖ * ((2 * π) ^ (-σ) * t ^ σ) * ‖P v t‖
                = ((2 * π) ^ (-σ) * t ^ σ) * (‖K v‖ * ‖P v t‖) := by ring
              _ ≤ ((2 * π) ^ (-σ) * t ^ σ) * (k_maj v * ‖P v t‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (hK_norm v) (norm_nonneg _)) (by positivity)
        _ = ((2 * π) ^ (-σ) * t ^ σ) * ∫ v : ℝ, a v * b_t v := MeasureTheory.integral_const_mul _ _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
    have hcs := sq_integral_mul_le ha2_int hb2_int hab_int hM_pos
    have hpow_2pi : ((2 * π) ^ (-σ)) ^ 2 = (2 * π) ^ (-2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have hpow_t : (t ^ σ) ^ 2 = t ^ (2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have hb2_simp : ∀ v : ℝ, b_t v ^ 2 = (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2 :=
      fun v => mul_pow _ _ 2
    simp_rw [hb2_simp] at hcs
    calc (2 * π)⁻¹ ^ 2 * ‖∫ v : ℝ, K v * ((t / (2 * π) : ℝ) : ℂ) ^ ((σ : ℂ) + v * I) * P v t‖ ^ 2
        ≤ (2 * π)⁻¹ ^ 2 * (((2 * π) ^ (-σ) * t ^ σ) ^ 2 * (∫ v : ℝ, a v * b_t v) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [mul_pow] using hsq1
      _ ≤ (2 * π)⁻¹ ^ 2 * (((2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ))) *
            (M_a * ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2)) := by
          rw [mul_pow, hpow_2pi, hpow_t]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul (mul_le_mul_of_nonneg_left ht2σ_le (by positivity)) hcs
            (sq_nonneg _) (by positivity)
      _ = (2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) * M_a *
            ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2 := by ring
  -- Integrate `t ∈ [X, 2X]` and swap `∫_X^{2X} dt` with `∫_ℝ dv`
  have hLHS_int : IntervalIntegrable
      (fun t : ℝ => ‖∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
          (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
        mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)‖ ^ 2) volume X (2 * X) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    refine (ContinuousOn.norm (continuousOn_finsetSum S fun n hn => ContinuousOn.mul ?_ ?_)).pow 2
    · refine ContinuousOn.div continuousOn_const ?_ fun t _ht => ?_
      · have heq : ∀ t : ℝ, (n : ℂ) ^ ((1 / 2 : ℂ) + I * t) =
            Complex.exp (((1 / 2 : ℂ) + I * t) * Complex.log n) := fun t => by
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS n hn; omega)), mul_comm]
        simp_rw [heq]; fun_prop
      · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by have := hS n hn; omega)))
    · have hn1 : (0 : ℝ) < n := by exact_mod_cast (hS n hn)
      unfold mellinGaussLine
      refine continuousOn_const.mul ?_
      have hbound_cont : Integrable (fun v : ℝ => k_maj v *
          max ((2 * π * (n : ℝ) / X) ^ (-σ)) ((2 * π * (n : ℝ) / (2 * X)) ^ (-σ))) volume :=
        hk_maj_int.mul_const _
      refine MeasureTheory.continuousOn_of_dominated ?_ ?_ hbound_cont ?_
      · intro t ht
        have hx_pos : (0 : ℝ) < 2 * π * (n : ℝ) / t := by
          have ht_pos : 0 < t := lt_of_lt_of_le hX0 ht.1
          positivity
        refine Continuous.aestronglyMeasurable (Continuous.div ?_ (by fun_prop)
          fun v hv0 => hσ (by simpa using congrArg Complex.re hv0))
        refine (by fun_prop : Continuous _).mul ?_
        have heq : ∀ v : ℝ, ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) =
            Complex.exp (-((σ : ℂ) + v * I) * Complex.log ((2 * π * (n : ℝ) / t : ℝ) : ℂ)) := by
          intro v; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'), mul_comm]
        simp_rw [heq]; fun_prop
      · intro t ht
        filter_upwards with v
        have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
        have hx0 : 0 < 2 * π * (n : ℝ) / t := by positivity
        have h1 : ‖Complex.exp (((σ : ℂ) + v * I) ^ 2 + (I * (π / 2)) * ((σ : ℂ) + v * I)) *
            ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)‖ =
            ‖K v‖ * (2 * π * (n : ℝ) / t) ^ (-σ) := by
          dsimp only [K]; rw [mul_div_right_comm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          congr 2; simp
        rw [h1]
        refine mul_le_mul (hK_norm v) ?_ (by positivity) (by dsimp only [k_maj]; positivity)
        have hx_lo : 2 * π * (n : ℝ) / (2 * X) ≤ 2 * π * (n : ℝ) / t :=
          div_le_div_of_nonneg_left (by positivity) ht0 ht.2
        have hx_hi : 2 * π * (n : ℝ) / t ≤ 2 * π * (n : ℝ) / X :=
          div_le_div_of_nonneg_left (by positivity) hX0 ht.1
        by_cases hnegσ : 0 ≤ -σ
        · exact (Real.rpow_le_rpow hx0.le hx_hi hnegσ).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hx_lo (not_le.mp hnegσ).le).trans (le_max_right _ _)
      · filter_upwards with v
        refine ContinuousOn.div (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
          fun _ _ hv0 => hσ (by simpa using congrArg Complex.re hv0)
        have heq : Set.EqOn
            (fun t : ℝ => ((2 * π * (n : ℝ) / t : ℝ) : ℂ) ^ (-((σ : ℂ) + v * I)))
            (fun t : ℝ => Complex.exp (-((σ : ℂ) + v * I) * ((Real.log (2 * π * (n : ℝ) / t) : ℝ) : ℂ)))
            (Icc X (2 * X)) := by
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
          have hx0 : 0 < 2 * π * (n : ℝ) / t := by positivity
          dsimp only
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
            ← Complex.ofReal_log hx0.le, mul_comm]
        refine ContinuousOn.congr ?_ heq
        refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
        refine ContinuousOn.log (continuousOn_const.div continuousOn_id fun t ht => ?_) fun t ht => ?_
        · exact (lt_of_lt_of_le hX0 ht.1).ne'
        · have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
          exact (by positivity : (0 : ℝ) < 2 * π * (n : ℝ) / t).ne'
  -- Product integrability on `Ioc X (2 * X) × ℝ` for Fubini swap
  let μ_t : Measure ℝ := volume.restrict (Ioc X (2 * X))
  have hprod_int : Integrable (Function.uncurry fun (t v : ℝ) =>
      (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2) (μ_t.prod volume) := by
    have hconst_t : Integrable (fun _ : ℝ => B_P ^ 2) μ_t := integrableOn_const (by simp)
    refine (hconst_t.mul_prod hk_weight_int).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      dsimp only [Function.uncurry, k_maj, P, coeff]
      fun_prop
    · filter_upwards with p
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm (B_P ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hP_le p.2 p.1) 2) (sq_nonneg _)
  have hRHS_int : IntervalIntegrable
      (fun t : ℝ => (2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) *
        M_a * ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2) volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hprod_int.integral_prod_left.const_mul _
  -- Apply `integral_mono_on` + `integral_integral_swap` + Montgomery–Vaughan for each fixed `v`
  refine ⟨hLHS_int, ?_⟩
  calc ∫ t in X..(2 * X),
        ‖∑ n ∈ S, (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) /
            (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          mellinGaussLine (I * (π / 2)) σ (2 * π * (n : ℝ) / t)‖ ^ 2
      ≤ ∫ t in X..(2 * X),
          (2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) * M_a *
            ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * ‖P v t‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) hLHS_int hRHS_int hpt_sq
    _ = ((2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) * M_a) *
          ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 * (∫ t in X..(2 * X), ‖P v t‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
        congr 1
        rw [MeasureTheory.integral_integral_swap hprod_int]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only [μ_t]
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
    _ ≤ ((2 * π)⁻¹ ^ 2 * (2 * π) ^ (-2 * σ) * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) * M_a) *
          ∫ v : ℝ, (k_maj v * Real.exp (v ^ 2 / 4)) ^ 2 *
            (X * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * σ)) +
              52 * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ)) := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ (hk_weight_int.mul_const _)
          (Eventually.of_forall fun v => ?_)) ?_
        · exact Eventually.of_forall fun v => mul_nonneg (sq_nonneg _)
            (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)
        · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hmv := integral_norm_sq_finset_dirichlet_le hS (coeff v) hX0.le
          have hcn : ∀ n ∈ S, ‖coeff v n‖ ^ 2 =
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * σ)) := by
            intro n hn
            have hnr0 : (0 : ℝ) < n := by exact_mod_cast (hS n hn)
            dsimp only [coeff]
            have hcexp1 : ‖Complex.exp ((-Real.log n : ℂ) * (v : ℂ) * I)‖ = 1 := by
              have : (-Real.log n : ℂ) * (v : ℂ) * I = (((-Real.log n * v : ℝ) : ℂ) * I) := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcexp1, mul_one,
              abs_of_nonneg (by positivity), mul_pow,
              ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnr0.le]
            congr 2; push_cast; ring
          have hcn2 : ∀ n ∈ S, (n : ℝ) * ‖coeff v n‖ ^ 2 =
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ) := by
            intro n hn
            have hnr0 : (0 : ℝ) < n := by exact_mod_cast (hS n hn)
            rw [hcn n hn, mul_comm (n : ℝ), mul_assoc]
            congr 1
            conv_rhs => rw [show -2 * σ = -(1 + 2 * σ) + 1 by ring, Real.rpow_add hnr0, Real.rpow_one]
          rw [Finset.sum_congr rfl hcn, Finset.sum_congr rfl hcn2] at hmv
          exact hmv
        · have hm0 : 0 ≤ max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) :=
            le_trans (by positivity) (le_max_left _ _)
          exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hm0) hM_pos.le
    _ = C_σ * max (X ^ (2 * σ)) ((2 * X) ^ (2 * σ)) *
          (X * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * σ)) +
            52 * ∑ n ∈ S, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * σ)) := by
        rw [MeasureTheory.integral_mul_const]
        dsimp only [C_σ, M_k]
        ring

/-! ### Section 3: Far-tail (`n > ⌊X²⌋₊`) pointwise `O(1)` bound -/

private lemma tsum_tail_rpow_neg_five_halves_le {M : ℕ} (hM : 2 ≤ M) :
    (∑' k : ℕ, (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))) ≤ (2 / 3 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) := by
  -- Pointwise comparison via FTC on `[m - 1, m]`: `m^{-5/2} ≤ (2/3) ((m - 1)^{-3/2} - m^{-3/2})`
  have hstep : ∀ k : ℕ, (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
      (2 / 3 : ℝ) * ((((M + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) - (((M + 1 + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) := by
    intro k
    set a : ℝ := ((M + k : ℕ) : ℝ)
    have ha_pos : 2 ≤ a := by simp only [a]; exact_mod_cast (by omega : 2 ≤ M + k)
    have ha1_eq : ((M + 1 + k : ℕ) : ℝ) = a + 1 := by simp only [a]; push_cast; ring
    rw [ha1_eq]
    have hderiv : ∀ x ∈ uIcc a (a + 1),
        HasDerivAt (fun u : ℝ => -(2 / 3 : ℝ) * u ^ (-(3 / 2 : ℝ))) (x ^ (-(5 / 2 : ℝ))) x := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      convert (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := -(3 / 2 : ℝ))).const_mul (-(2 / 3 : ℝ)) using 1
      norm_num; ring
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-(5 / 2 : ℝ))) (uIcc a (a + 1)) := by
      rw [uIcc_of_le (by linarith)]
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (by linarith [hx.1])
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hmono : ∫ _x in a..(a + 1), (a + 1) ^ (-(5 / 2 : ℝ)) ≤
        ∫ x in a..(a + 1), x ^ (-(5 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hcont.intervalIntegrable fun x hx => ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by norm_num)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rw [hftc] at hmono
    linarith
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
      (2 / 3 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro K
    calc ∑ k ∈ Finset.range K, (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ))
        ≤ ∑ k ∈ Finset.range K, (2 / 3 : ℝ) *
            ((((M + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) - (((M + 1 + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (2 / 3 : ℝ) * (((M : ℝ) ^ (-(3 / 2 : ℝ))) - (((M + K : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) := by
          rw [← Finset.mul_sum]
          have hcongr : ∑ k ∈ Finset.range K,
                ((((M + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) - (((M + 1 + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) =
              ∑ k ∈ Finset.range K,
                ((((M + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) - (((M + (k + 1) : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) :=
            Finset.sum_congr rfl fun k _ => by rw [show M + 1 + k = M + (k + 1) by omega]
          rw [hcongr, Finset.sum_range_sub' (fun k : ℕ => (((M + k : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)))]
          simp
      _ ≤ (2 / 3 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have : 0 ≤ (((M + K : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) := by positivity
          linarith
  exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) hpart

private lemma norm_far_tail_le (hW3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ‖afeW x‖ ≤ C * x ^ (-3 : ℝ)) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ (X t : ℝ), 4 ≤ X → t ∈ Icc X (2 * X) →
      ‖B_main t - ∑ n ∈ Finset.Icc 1 (farCut X),
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            afeW (2 * π * (n : ℝ) / t)‖ ≤ C_tail := by
  obtain ⟨C₃, hC₃0, hW₃⟩ := hW3
  set C_tail : ℝ := C₃ * π ^ (-3 : ℝ) * 4
  refine ⟨C_tail, by positivity, fun X t hX ht => ?_⟩
  set M : ℕ := farCut X
  have hX0 : 0 < X := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hX0 ht.1
  have hM_ge2 : 2 ≤ M := by
    have : (16 : ℝ) ≤ X ^ 2 := by nlinarith
    have : 16 ≤ M := Nat.le_floor this
    omega
  have hM_ge_half : X ^ 2 / 2 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X ^ 2)
    have hX2 : (16 : ℝ) ≤ X ^ 2 := by nlinarith
    linarith [show (M : ℝ) = (⌊X ^ 2⌋₊ : ℝ) from rfl]
  -- Summability of the full `B_main t` series
  let term0 : ℕ → ℂ := fun k =>
    (((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℂ) / ((k : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
      afeW (2 * π * ((k : ℝ) + 1) / t)
  have hterm_maj : ∀ k : ℕ, ‖term0 k‖ ≤
      C₃ * (t / (2 * π)) ^ 3 * (((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
    intro k
    simp only [term0, norm_mul, norm_div, Complex.norm_natCast]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    have hcast_r : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, hcast_r, Complex.norm_cpow_eq_rpow_re_of_pos hk1_pos]
    have hre : ((1 / 2 : ℂ) + I * t).re = 1 / 2 := by simp
    rw [hre]
    have hdiv_le : ((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      exact_mod_cast Nat.card_divisors_le_self (k + 1)
    have hw_le := hW₃ (2 * π * ((k + 1 : ℕ) : ℝ) / t) (by positivity)
    have hrpow3 : (2 * π * ((k + 1 : ℕ) : ℝ) / t) ^ (-3 : ℝ) =
        (t / (2 * π)) ^ 3 * (((k + 1 : ℕ) : ℝ)) ^ (-3 : ℝ) := by
      have h1 : 2 * π * ((k + 1 : ℕ) : ℝ) / t = ((t / (2 * π))⁻¹) * ((k + 1 : ℕ) : ℝ) := by
        field_simp
      rw [h1, Real.mul_rpow (by positivity) hk1_pos.le,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        Real.rpow_ofNat]
    rw [hrpow3] at hw_le
    calc ((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          ‖afeW (2 * π * ((k + 1 : ℕ) : ℝ) / t)‖
        ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) *
            (C₃ * ((t / (2 * π)) ^ 3 * (((k + 1 : ℕ) : ℝ)) ^ (-3 : ℝ))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hdiv_le (by positivity)) hw_le
            (norm_nonneg _) (by positivity)
      _ = C₃ * (t / (2 * π)) ^ 3 *
            ((((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) / (((k + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) *
              (((k + 1 : ℕ) : ℝ)) ^ (-3 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = C₃ * (t / (2 * π)) ^ 3 * (((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
          rw [← Real.rpow_sub hk1_pos, ← Real.rpow_add hk1_pos]; norm_num
  have hsum_term0 : Summable fun k : ℕ => ‖term0 k‖ := by
    have hp : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp_shift : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr hp
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_maj (hp_shift.mul_left _)
  -- Split `∑' k, term0 k` at `M`
  have hIcc_eq_range : ∑ n ∈ Finset.Icc 1 M,
      (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
        afeW (2 * π * (n : ℝ) / t) = ∑ k ∈ Finset.range M, term0 k := by
    have : ∀ L : ℕ, ∑ k ∈ Finset.range L, term0 k =
        ∑ n ∈ Finset.Icc 1 L,
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            afeW (2 * π * (n : ℝ) / t) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
        simp only [term0]; push_cast; rfl
    exact (this M).symm
  have hBmain_split : B_main t - ∑ k ∈ Finset.range M, term0 k =
      ∑' k : ℕ, term0 (k + M) := by
    have h := (hsum_term0.of_norm).sum_add_tsum_nat_add M
    change ∑ k ∈ Finset.range M, term0 k + ∑' k : ℕ, term0 (k + M) = B_main t at h
    linear_combination -h
  rw [hIcc_eq_range, hBmain_split]
  have hsum_tail_norm : Summable fun k : ℕ => ‖term0 (k + M)‖ :=
    (summable_nat_add_iff M).mpr hsum_term0
  have ht_le_pi : (t / (2 * π)) ^ 3 ≤ π ^ (-3 : ℝ) * X ^ 3 := by
    have h1 : t / (2 * π) ≤ X / π := by
      rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
      nlinarith [ht.2, Real.pi_pos]
    calc (t / (2 * π)) ^ 3 ≤ (X / π) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = π ^ (-3 : ℝ) * X ^ 3 := by
          rw [div_pow, Real.rpow_neg Real.pi_pos.le, Real.rpow_ofNat, div_eq_inv_mul]
  have hXM : X ^ 3 * (M : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
    have hM_rpow : (M : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (X ^ 2 / 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hM_ge_half (by norm_num)
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have hsimp : X ^ 3 * (X ^ 2 / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have : X ^ 2 / 2 = X ^ 2 * (2 : ℝ)⁻¹ := by ring
      rw [this, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast X 2, ← Real.rpow_mul hX0.le,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by norm_num)]
      norm_num
      have hX3 : X ^ 3 ≠ 0 := pow_ne_zero 3 hX0.ne'
      field_simp
    calc X ^ 3 * (M : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ X ^ 3 * (X ^ 2 / 2) ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_rpow (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) := hsimp
      _ ≤ 4 := h2_32
  calc ‖∑' k : ℕ, term0 (k + M)‖
      ≤ ∑' k : ℕ, ‖term0 (k + M)‖ := norm_tsum_le_tsum_norm hsum_tail_norm
    _ ≤ ∑' k : ℕ, C₃ * (t / (2 * π)) ^ 3 * (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
        have hp : Summable fun n : ℕ => (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
          Real.summable_nat_rpow.mpr (by norm_num)
        have hp_M : Summable fun k : ℕ => (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) := by
          have := (summable_nat_add_iff (M + 1)).mpr hp
          exact this.congr fun k => by rw [Nat.add_comm k (M + 1)]
        refine Summable.tsum_le_tsum (fun k => ?_) hsum_tail_norm (hp_M.mul_left _)
        have hm := hterm_maj (k + M)
        rwa [show k + M + 1 = M + 1 + k by omega] at hm
    _ = C₃ * (t / (2 * π)) ^ 3 * ∑' k : ℕ, (((M + 1 + k : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) :=
        tsum_mul_left
    _ ≤ C₃ * (π ^ (-3 : ℝ) * X ^ 3) * ((2 / 3 : ℝ) * (M : ℝ) ^ (-(3 / 2 : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ht_le_pi hC₃0)
          (tsum_tail_rpow_neg_five_halves_le hM_ge2) (tsum_nonneg fun _ => by positivity)
          (by positivity)
    _ ≤ C₃ * π ^ (-3 : ℝ) * (X ^ 3 * (M : ℝ) ^ (-(3 / 2 : ℝ))) := by
        have hM_pos_r : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        nlinarith [mul_nonneg hC₃0 (Real.rpow_pos_of_pos Real.pi_pos (-3 : ℝ)).le,
          mul_nonneg (pow_nonneg hX0.le 3) (Real.rpow_pos_of_pos hM_pos_r (-(3 / 2 : ℝ))).le]
    _ ≤ C_tail := by
        exact mul_le_mul_of_nonneg_left hXM (by positivity)

/-! ### Section 4: Asymptotic `o(X (log X)⁴)` assembly for all pieces -/

private lemma isLittleO_X_rpow_log_lt_four {p : ℝ} (hp : p < 4) :
    (fun X : ℝ => X * (Real.log X) ^ p) =o[atTop] fun X : ℝ => X * (Real.log X) ^ 4 := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun X : ℝ => (Real.log X) ^ (p - 4)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 4 - p)).comp Real.tendsto_log_atTop
        |>.congr' (by filter_upwards with X; rw [Function.comp_apply, show -(4 - p) = p - 4 by ring])
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    have hlog0 : 0 < Real.log X := Real.log_pos hX
    rw [mul_div_mul_left _ _ hX0.ne', ← Real.rpow_natCast (Real.log X) 4,
      ← Real.rpow_sub hlog0]
    push_cast; rfl
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX h0
    have hX0 : 0 < X := by linarith
    have hlog0 : 0 < Real.log X := Real.log_pos hX
    have : 0 < X * Real.log X ^ 4 := by positivity
    linarith

/-- Bounds on `upperCut X`, `InghamR1.cutoff X`, and `farCut X` for `X ≥ exp 16`. -/
private lemma cuts_bounds {X : ℝ} (hX : Real.exp 16 ≤ X) :
    2 ≤ InghamR1.cutoff X ∧
    InghamR1.cutoff X ≤ upperCut X ∧
    upperCut X ≤ farCut X ∧
    (1 / 2 : ℝ) * X * (Real.log X) ^ (1 / 4 : ℝ) ≤ (upperCut X : ℝ) ∧
    (upperCut X : ℝ) ≤ X * (Real.log X) ^ (1 / 4 : ℝ) ∧
    1 + Real.log (upperCut X : ℝ) ≤ 2 * Real.log X := by
  have hX_gt16 : 65536 ≤ X := by
    have h1 := Real.add_one_le_exp 1
    have h16 : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith) 16
    have hexp16 : (Real.exp 1) ^ 16 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    norm_num at h16
    linarith
  have hX0 : 0 < X := by linarith
  have hlog_ge16 : 16 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 16) hX
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log X := by linarith
  have hl14_ge1 : 1 ≤ (Real.log X) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlog_le_rpow : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0 (1 / 4 : ℝ))
    rw [Real.log_rpow hX0] at h1
    linarith
  have hlog2_le : Real.log X ^ 2 ≤ 16 * X ^ (1 / 2 : ℝ) := by
    have hsq := pow_le_pow_left₀ hlog_pos.le hlog_le_rpow 2
    have hrp : (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
    linarith [show (4 * X ^ (1 / 4 : ℝ)) ^ 2 = 16 * (X ^ (1 / 4 : ℝ)) ^ 2 by ring]
  have hX_div_ge2 : 2 ≤ X / Real.log X ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hX12 : 256 ≤ X ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hX0.le]
      nlinarith
    have hX_split : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    nlinarith [Real.rpow_nonneg hX0.le (1 / 2 : ℝ)]
  have hcut_ge2 : 2 ≤ InghamR1.cutoff X := Nat.le_floor hX_div_ge2
  have hcut_le_upper : InghamR1.cutoff X ≤ upperCut X := by
    refine Nat.floor_mono ?_
    have : X / Real.log X ^ 2 ≤ X := div_le_self hX0.le (by nlinarith)
    calc X / Real.log X ^ 2 ≤ X := this
      _ ≤ X * (Real.log X) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right hX0.le hl14_ge1
  have hupper_le_far : upperCut X ≤ farCut X := by
    refine Nat.floor_mono ?_
    have hl14_le_X : (Real.log X) ^ (1 / 4 : ℝ) ≤ X := by
      calc (Real.log X) ^ (1 / 4 : ℝ) ≤ (Real.log X) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = Real.log X := Real.rpow_one _
        _ ≤ X := by linarith [Real.log_le_sub_one_of_pos hX0]
    calc X * (Real.log X) ^ (1 / 4 : ℝ) ≤ X * X := mul_le_mul_of_nonneg_left hl14_le_X hX0.le
      _ = X ^ 2 := (sq X).symm
  have hupper_hi : (upperCut X : ℝ) ≤ X * (Real.log X) ^ (1 / 4 : ℝ) :=
    Nat.floor_le (by positivity)
  have hupper_lo : (1 / 2 : ℝ) * X * (Real.log X) ^ (1 / 4 : ℝ) ≤ (upperCut X : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X * (Real.log X) ^ (1 / 4 : ℝ))
    have hprod_ge2 : 2 ≤ X * (Real.log X) ^ (1 / 4 : ℝ) := by nlinarith
    linarith [show (upperCut X : ℝ) = (⌊X * (Real.log X) ^ (1 / 4 : ℝ)⌋₊ : ℝ) from rfl]
  have hlog_upper : 1 + Real.log (upperCut X : ℝ) ≤ 2 * Real.log X := by
    have hu_pos : 0 < (upperCut X : ℝ) := by
      have := le_trans hcut_ge2 hcut_le_upper
      exact_mod_cast (by omega : 0 < upperCut X)
    have hl1 := Real.log_le_log hu_pos hupper_hi
    rw [Real.log_mul hX0.ne' (by positivity), Real.log_rpow hlog_pos] at hl1
    have hll_le : Real.log (Real.log X) ≤ Real.log X := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    linarith
  exact ⟨hcut_ge2, hcut_le_upper, hupper_le_far, hupper_lo, hupper_hi, hlog_upper⟩

/-- Pointwise bound `‖a₁ + a₂ + a₃ + a₄ + a₅‖² ≤ 5 (‖a₁‖² + ‖a₂‖² + ‖a₃‖² + ‖a₄‖² + ‖a₅‖²)`. -/
private lemma norm_add5_sq_le (a₁ a₂ a₃ a₄ a₅ : ℂ) :
    ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ^ 2 ≤
      5 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2 + ‖a₅‖ ^ 2) := by
  have htri : ‖a₁ + a₂ + a₃ + a₄ + a₅‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ := by
    have h1 := norm_add_le (a₁ + a₂ + a₃ + a₄) a₅
    have h2 := norm_add_le (a₁ + a₂ + a₃) a₄
    have h3 := norm_add_le (a₁ + a₂) a₃
    have h4 := norm_add_le a₁ a₂
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₄‖),
    sq_nonneg (‖a₁‖ - ‖a₅‖), sq_nonneg (‖a₂‖ - ‖a₃‖), sq_nonneg (‖a₂‖ - ‖a₄‖),
    sq_nonneg (‖a₂‖ - ‖a₅‖), sq_nonneg (‖a₃‖ - ‖a₄‖), sq_nonneg (‖a₃‖ - ‖a₅‖),
    sq_nonneg (‖a₄‖ - ‖a₅‖)]

private lemma isLittleO_E₃ (h_div : InghamR1.DivisorSqHarmonicAsymp) :
    (fun X : ℝ => ∫ t in X..(2 * X),
      ‖∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)‖ ^ 2)
      =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
  obtain ⟨C_pos, hCpos0, hMV_pos⟩ := integral_norm_sq_mellinGaussLine_le (σ := (2 : ℝ)) (by norm_num)
  obtain ⟨C_div, hCdiv0, hdiv_asymp⟩ := h_div
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (isLittleO_X_rpow_log_lt_four (p := 13 / 4) (by norm_num))
  refine Asymptotics.IsBigO.of_bound (16 * C_pos * 848 * (1 + 16 * C_div)) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  obtain ⟨hcut2, hcut_up, hup_far, hup_lo, _, _⟩ := cuts_bounds hX
  have hX_ge256 : 256 ≤ X := by
    have h1 := Real.add_one_le_exp 4
    have h4 : (5 : ℝ) ^ 4 ≤ (Real.exp 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hexp16 : (Real.exp 4) ^ 4 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hX0 : 0 < X := by linarith
  have hlog_ge16 : 16 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 16) hX; rwa [Real.log_exp] at this
  have hlog0 : 0 < Real.log X := by linarith
  obtain ⟨_, hm⟩ := hMV_pos X (Finset.Icc (upperCut X + 1) (farCut X)) (by linarith)
    (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  have hfar_ge2 : 2 ≤ farCut X := le_trans hcut2 (le_trans hcut_up hup_far)
  have hdiv_M := hdiv_asymp (farCut X) hfar_ge2
  have hlog_M : Real.log (farCut X : ℝ) ≤ 2 * Real.log X := by
    have hM_le : (farCut X : ℝ) ≤ X ^ 2 := Nat.floor_le (by positivity)
    have hM_pos : 0 < (farCut X : ℝ) := by exact_mod_cast (by omega : 0 < farCut X)
    have hl := Real.log_le_log hM_pos hM_le
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hsum_div_M : ∑ n ∈ Finset.Icc 1 (farCut X),
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n ≤
      (1 + 16 * C_div) * Real.log X ^ 4 := by
    have h1 := (sub_le_iff_le_add.mp (le_of_abs_le hdiv_M))
    have hM_pos : (1 : ℝ) ≤ farCut X := by exact_mod_cast (by omega : 1 ≤ farCut X)
    have hlogM_nn : 0 ≤ Real.log (farCut X : ℝ) := Real.log_nonneg hM_pos
    have hp4 : Real.log (farCut X : ℝ) ^ 4 ≤ 16 * Real.log X ^ 4 := by
      calc Real.log (farCut X : ℝ) ^ 4 ≤ (2 * Real.log X) ^ 4 := pow_le_pow_left₀ hlogM_nn hlog_M 4
        _ = 16 * Real.log X ^ 4 := by ring
    have hp3 : Real.log (farCut X : ℝ) ^ 3 ≤ 16 * Real.log X ^ 4 := by
      calc Real.log (farCut X : ℝ) ^ 3 ≤ (2 * Real.log X) ^ 3 := pow_le_pow_left₀ hlogM_nn hlog_M 3
        _ = 8 * Real.log X ^ 3 := by ring
        _ ≤ 16 * Real.log X ^ 4 := by nlinarith [pow_nonneg hlog0.le 3]
    have hpi2 : 1 / (4 * π ^ 2) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    nlinarith [pow_nonneg hlogM_nn 4]
  set N₁ : ℕ := upperCut X
  have hN₁_pos : (0 : ℝ) < N₁ := by
    have := le_trans hcut2 hcut_up; exact_mod_cast (by omega : 0 < N₁)
  have hsum5 : ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * (2 : ℝ))) ≤
      (N₁ : ℝ) ^ (-4 : ℝ) * ((1 + 16 * C_div) * Real.log X ^ 4) := by
    calc ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * (2 : ℝ)))
        ≤ ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
            (N₁ : ℝ) ^ (-4 : ℝ) * (((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_ge : (N₁ : ℝ) ≤ n := by
            have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : N₁ ≤ n)
          have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hN₁_pos hn_ge
          have hrp : (n : ℝ) ^ (-(1 + 2 * (2 : ℝ))) ≤ (N₁ : ℝ) ^ (-4 : ℝ) / n := by
            have hsplit : (n : ℝ) ^ (-(1 + 2 * (2 : ℝ))) = (n : ℝ) ^ (-4 : ℝ) / n := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
              norm_num
            rw [hsplit]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hN₁_pos hn_ge (by norm_num)) hn_pos.le
          calc ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-(1 + 2 * (2 : ℝ)))
              ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * ((N₁ : ℝ) ^ (-4 : ℝ) / n) :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
            _ = _ := by ring
      _ = (N₁ : ℝ) ^ (-4 : ℝ) * ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n := (Finset.mul_sum _ _ _).symm
      _ ≤ (N₁ : ℝ) ^ (-4 : ℝ) * ∑ n ∈ Finset.Icc 1 (farCut X),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_div_M (by positivity)
  have hsum4 : ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * (2 : ℝ)) ≤
      (N₁ : ℝ) ^ (-3 : ℝ) * ((1 + 16 * C_div) * Real.log X ^ 4) := by
    calc ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * (2 : ℝ))
        ≤ ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
            (N₁ : ℝ) ^ (-3 : ℝ) * (((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_ge : (N₁ : ℝ) ≤ n := by
            have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : N₁ ≤ n)
          have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hN₁_pos hn_ge
          have hrp : (n : ℝ) ^ (-2 * (2 : ℝ)) ≤ (N₁ : ℝ) ^ (-3 : ℝ) / n := by
            have hsplit : (n : ℝ) ^ (-2 * (2 : ℝ)) = (n : ℝ) ^ (-3 : ℝ) / n := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
              norm_num
            rw [hsplit]
            exact div_le_div_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hN₁_pos hn_ge (by norm_num)) hn_pos.le
          calc ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (-2 * (2 : ℝ))
              ≤ ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 * ((N₁ : ℝ) ^ (-3 : ℝ) / n) :=
                mul_le_mul_of_nonneg_left hrp (by positivity)
            _ = _ := by ring
      _ = (N₁ : ℝ) ^ (-3 : ℝ) * ∑ n ∈ Finset.Icc (N₁ + 1) (farCut X),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n := (Finset.mul_sum _ _ _).symm
      _ ≤ (N₁ : ℝ) ^ (-3 : ℝ) * ∑ n ∈ Finset.Icc 1 (farCut X),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_div_M (by positivity)
  have hmax4 : max (X ^ (2 * (2 : ℝ))) ((2 * X) ^ (2 * (2 : ℝ))) = 16 * X ^ 4 := by
    have h1 : X ^ (2 * (2 : ℝ)) = X ^ 4 := by norm_num
    have h2 : (2 * X) ^ (2 * (2 : ℝ)) = 16 * X ^ 4 := by norm_num; ring
    rw [h1, h2, max_eq_right (by nlinarith [pow_nonneg hX0.le 4])]
  have hN₁_inv4 : X ^ 4 * (X * (N₁ : ℝ) ^ (-4 : ℝ)) ≤ 16 * X * (Real.log X) ^ (-1 : ℝ) := by
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hup_lo (z := (-4 : ℝ)) (by norm_num)
    have hsimp : ((1 / 2 : ℝ) * X * (Real.log X) ^ (1 / 4 : ℝ)) ^ (-4 : ℝ) =
        16 * X ^ (-4 : ℝ) * (Real.log X) ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hX0.le, ← Real.rpow_mul hlog0.le]
      norm_num
    rw [hsimp] at hrp
    calc X ^ 4 * (X * (N₁ : ℝ) ^ (-4 : ℝ))
        ≤ X ^ 4 * (X * (16 * X ^ (-4 : ℝ) * (Real.log X) ^ (-1 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrp hX0.le) (by positivity)
      _ = 16 * X * (X ^ 4 * X ^ (-4 : ℝ)) * (Real.log X) ^ (-1 : ℝ) := by ring
      _ = 16 * X * (Real.log X) ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast X 4, ← Real.rpow_add hX0]; norm_num
  have hN₁_inv3 : X ^ 4 * ((N₁ : ℝ) ^ (-3 : ℝ)) ≤ 8 * X * (Real.log X) ^ (-(3 / 4 : ℝ)) := by
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hup_lo (z := (-3 : ℝ)) (by norm_num)
    have hsimp : ((1 / 2 : ℝ) * X * (Real.log X) ^ (1 / 4 : ℝ)) ^ (-3 : ℝ) =
        8 * X ^ (-3 : ℝ) * (Real.log X) ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hX0.le, ← Real.rpow_mul hlog0.le]
      norm_num
    rw [hsimp] at hrp
    calc X ^ 4 * ((N₁ : ℝ) ^ (-3 : ℝ))
        ≤ X ^ 4 * (8 * X ^ (-3 : ℝ) * (Real.log X) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrp (by positivity)
      _ = 8 * (X ^ 4 * X ^ (-3 : ℝ)) * (Real.log X) ^ (-(3 / 4 : ℝ)) := by ring
      _ = 8 * X * (Real.log X) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast X 4, ← Real.rpow_add hX0]; norm_num
  have hlog_3 : (Real.log X) ^ (-1 : ℝ) * Real.log X ^ 4 ≤ (Real.log X) ^ (13 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log X) 4, ← Real.rpow_add hlog0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog_134 : (Real.log X) ^ (-(3 / 4 : ℝ)) * Real.log X ^ 4 = (Real.log X) ^ (13 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log X) 4, ← Real.rpow_add hlog0]; norm_num
  rw [hmax4] at hm
  calc (∫ t in X..(2 * X),
        ‖∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
            (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
              mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)‖ ^ 2)
      ≤ C_pos * (16 * X ^ 4) *
          (X * ((N₁ : ℝ) ^ (-4 : ℝ) * ((1 + 16 * C_div) * Real.log X ^ 4)) +
            52 * ((N₁ : ℝ) ^ (-3 : ℝ) * ((1 + 16 * C_div) * Real.log X ^ 4))) := by
        refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact add_le_add (mul_le_mul_of_nonneg_left hsum5 hX0.le)
          (mul_le_mul_of_nonneg_left hsum4 (by norm_num))
    _ = 16 * C_pos * (1 + 16 * C_div) *
          ((X ^ 4 * (X * (N₁ : ℝ) ^ (-4 : ℝ))) * Real.log X ^ 4 +
            52 * (X ^ 4 * (N₁ : ℝ) ^ (-3 : ℝ)) * Real.log X ^ 4) := by ring
    _ ≤ 16 * C_pos * (1 + 16 * C_div) *
          ((16 * X * (Real.log X) ^ (-1 : ℝ)) * Real.log X ^ 4 +
            52 * (8 * X * (Real.log X) ^ (-(3 / 4 : ℝ))) * Real.log X ^ 4) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right hN₁_inv4 (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₁_inv3 (by norm_num)) (by positivity)
    _ ≤ 16 * C_pos * 848 * (1 + 16 * C_div) * (X * (Real.log X) ^ (13 / 4 : ℝ)) := by
        have h1 : (16 * X * (Real.log X) ^ (-1 : ℝ)) * Real.log X ^ 4 ≤
            16 * (X * (Real.log X) ^ (13 / 4 : ℝ)) := by
          calc (16 * X * (Real.log X) ^ (-1 : ℝ)) * Real.log X ^ 4
              = 16 * X * ((Real.log X) ^ (-1 : ℝ) * Real.log X ^ 4) := by ring
            _ ≤ 16 * X * (Real.log X) ^ (13 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hlog_3 (by positivity)
            _ = 16 * (X * (Real.log X) ^ (13 / 4 : ℝ)) := by ring
        have h2 : 52 * (8 * X * (Real.log X) ^ (-(3 / 4 : ℝ))) * Real.log X ^ 4 =
            416 * (X * (Real.log X) ^ (13 / 4 : ℝ)) := by
          calc 52 * (8 * X * (Real.log X) ^ (-(3 / 4 : ℝ))) * Real.log X ^ 4
              = 416 * X * ((Real.log X) ^ (-(3 / 4 : ℝ)) * Real.log X ^ 4) := by ring
            _ = 416 * (X * (Real.log X) ^ (13 / 4 : ℝ)) := by rw [hlog_134]; ring
        have h3 : 16 + 416 ≤ (848 : ℝ) := by norm_num
        nlinarith [mul_nonneg hCpos0 (by positivity : (0 : ℝ) ≤ 1 + 16 * C_div),
          mul_nonneg hX0.le (Real.rpow_pos_of_pos hlog0 (13 / 4 : ℝ)).le]

private lemma isLittleO_E₄ (h_sq : DivisorSqSumBound) :
    (fun X : ℝ => ∫ t in X..(2 * X),
      ‖∑ n ∈ Finset.Icc 1 (upperCut X),
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)‖ ^ 2)
      =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
  obtain ⟨C_neg, hCneg0, hMV_neg⟩ := integral_norm_sq_mellinGaussLine_le (σ := -(1 / 4 : ℝ)) (by norm_num)
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (isLittleO_X_rpow_log_lt_four (p := 27 / 8) (by norm_num))
  refine Asymptotics.IsBigO.of_bound (C_neg * 1700) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  obtain ⟨hcut2, hcut_up, _, _, hup_hi, hlog_up⟩ := cuts_bounds hX
  have hX_ge256 : 256 ≤ X := by
    have h1 := Real.add_one_le_exp 4
    have h4 : (5 : ℝ) ^ 4 ≤ (Real.exp 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hexp16 : (Real.exp 4) ^ 4 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hX0 : 0 < X := by linarith
  have hlog_ge16 : 16 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 16) hX; rwa [Real.log_exp] at this
  have hlog0 : 0 < Real.log X := by linarith
  set N₁ : ℕ := upperCut X
  have hN₁_ge1 : 1 ≤ N₁ := by have := le_trans hcut2 hcut_up; omega
  obtain ⟨_, hm⟩ := hMV_neg X (Finset.Icc 1 N₁) (by linarith) (fun n hn => (Finset.mem_Icc.mp hn).1)
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  have hmax_neg : max (X ^ (2 * -(1 / 4 : ℝ))) ((2 * X) ^ (2 * -(1 / 4 : ℝ))) = X ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 : ℝ) * -(1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [h1, max_eq_left (Real.rpow_le_rpow_of_nonpos hX0 (by linarith) (by norm_num))]
  have hexp1 : -(1 + 2 * -(1 / 4 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  have hexp2 : -2 * -(1 / 4 : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hmax_neg, hexp1, hexp2] at hm
  have hs1 := sum_sigma_sq_inv_sqrt_le h_sq hN₁_ge1
  have hs2 := sum_sigma_sq_sqrt_le h_sq hN₁_ge1
  have hL3 : (1 + Real.log N₁) ^ 3 ≤ 8 * Real.log X ^ 3 := by
    have hN₁r : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁_ge1
    calc (1 + Real.log N₁) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg hN₁r]) hlog_up 3
      _ = 8 * Real.log X ^ 3 := by ring
  have hN₁_12 : X ^ (-(1 / 2 : ℝ)) * X * (N₁ : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ 3 ≤
      X * (Real.log X) ^ (27 / 8 : ℝ) := by
    have hrp := Real.rpow_le_rpow (Nat.cast_nonneg N₁) hup_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.mul_rpow hX0.le (by positivity), ← Real.rpow_mul hlog0.le] at hrp
    have hX_comb : X ^ (-(1 / 2 : ℝ)) * X * X ^ (1 / 2 : ℝ) = X := by
      calc X ^ (-(1 / 2 : ℝ)) * X * X ^ (1 / 2 : ℝ)
          = X ^ (-(1 / 2 : ℝ)) * X ^ (1 : ℝ) * X ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = X := by rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
    have hlog_comb : (Real.log X) ^ ((1 / 4 : ℝ) * (1 / 2)) * Real.log X ^ 3 ≤
        (Real.log X) ^ (27 / 8 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_add hlog0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc X ^ (-(1 / 2 : ℝ)) * X * (N₁ : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ 3
        ≤ X ^ (-(1 / 2 : ℝ)) * X * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ ((1 / 4 : ℝ) * (1 / 2))) *
            Real.log X ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (by positivity)
      _ = (X ^ (-(1 / 2 : ℝ)) * X * X ^ (1 / 2 : ℝ)) *
            ((Real.log X) ^ ((1 / 4 : ℝ) * (1 / 2)) * Real.log X ^ 3) := by ring
      _ = X * ((Real.log X) ^ ((1 / 4 : ℝ) * (1 / 2)) * Real.log X ^ 3) := by rw [hX_comb]
      _ ≤ X * (Real.log X) ^ (27 / 8 : ℝ) := mul_le_mul_of_nonneg_left hlog_comb hX0.le
  have hN₁_32 : X ^ (-(1 / 2 : ℝ)) * (N₁ : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 3 ≤
      X * (Real.log X) ^ (27 / 8 : ℝ) := by
    have hrp := Real.rpow_le_rpow (Nat.cast_nonneg N₁) hup_hi (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hX0.le (by positivity), ← Real.rpow_mul hlog0.le] at hrp
    have hX_comb : X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    have hlog_comb : (Real.log X) ^ ((1 / 4 : ℝ) * (3 / 2)) * Real.log X ^ 3 =
        (Real.log X) ^ (27 / 8 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_add hlog0]; norm_num
    calc X ^ (-(1 / 2 : ℝ)) * (N₁ : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 3
        ≤ X ^ (-(1 / 2 : ℝ)) * (X ^ (3 / 2 : ℝ) * (Real.log X) ^ ((1 / 4 : ℝ) * (3 / 2))) *
            Real.log X ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (by positivity)
      _ = (X ^ (-(1 / 2 : ℝ)) * X ^ (3 / 2 : ℝ)) *
            ((Real.log X) ^ ((1 / 4 : ℝ) * (3 / 2)) * Real.log X ^ 3) := by ring
      _ = X * (Real.log X) ^ (27 / 8 : ℝ) := by rw [hX_comb, hlog_comb]
  calc (∫ t in X..(2 * X),
        ‖∑ n ∈ Finset.Icc 1 (upperCut X),
            (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
              mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)‖ ^ 2)
      ≤ C_neg * X ^ (-(1 / 2 : ℝ)) *
          (X * (160 * (N₁ : ℝ) ^ (1 / 2 : ℝ) * (8 * Real.log X ^ 3)) +
            52 * ((N₁ : ℝ) ^ (3 / 2 : ℝ) * (8 * Real.log X ^ 3))) := by
        refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
        · exact mul_le_mul_of_nonneg_left
            (hs1.trans (mul_le_mul_of_nonneg_left hL3 (by positivity))) hX0.le
        · exact mul_le_mul_of_nonneg_left
            (hs2.trans (mul_le_mul_of_nonneg_left hL3 (by positivity))) (by norm_num)
    _ = C_neg * (1280 * (X ^ (-(1 / 2 : ℝ)) * X * (N₁ : ℝ) ^ (1 / 2 : ℝ) * Real.log X ^ 3) +
          416 * (X ^ (-(1 / 2 : ℝ)) * (N₁ : ℝ) ^ (3 / 2 : ℝ) * Real.log X ^ 3)) := by ring
    _ ≤ C_neg * 1700 * (X * (Real.log X) ^ (27 / 8 : ℝ)) := by
        have hsum_1696 : 1280 + 416 ≤ (1700 : ℝ) := by norm_num
        nlinarith [hCneg0, mul_nonneg hX0.le (Real.rpow_pos_of_pos hlog0 (27 / 8 : ℝ)).le]

private lemma isLittleO_E₅ (h_sq : DivisorSqSumBound) (h_div : InghamR1.DivisorSqHarmonicAsymp) :
    (fun X : ℝ => ∫ t in X..(2 * X),
      ‖InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t‖ ^ 2)
      =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
  obtain ⟨C_div, hCdiv0, hdiv_asymp⟩ := h_div
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (isLittleO_X_rpow_log_lt_four (p := 7 / 2) (by norm_num))
  refine Asymptotics.IsBigO.of_bound (500 + 20 * C_div) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  obtain ⟨hcut2, hcut_up, _, _, hup_hi, hlog_up⟩ := cuts_bounds hX
  have hX_ge256 : 256 ≤ X := by
    have h1 := Real.add_one_le_exp 4
    have h4 : (5 : ℝ) ^ 4 ≤ (Real.exp 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hexp16 : (Real.exp 4) ^ 4 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hX0 : 0 < X := by linarith
  have hlog_ge16 : 16 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 16) hX; rwa [Real.log_exp] at this
  have hlog0 : 0 < Real.log X := by linarith
  have hll_ge2 : 2 ≤ Real.log (Real.log X) := by
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 2
        _ = 16 := by norm_num
    have hl := Real.log_le_log (Real.exp_pos 2) (le_trans he2 hlog_ge16)
    rwa [Real.log_exp] at hl
  set Y : ℕ := InghamR1.cutoff X
  set N₁ : ℕ := upperCut X
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  have hdiff_poly : ∀ t : ℝ, InghamR1.divPoly N₁ t - InghamR1.divPoly Y t =
      ∑ n ∈ Finset.Icc (Y + 1) N₁,
        ((((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-Real.log n : ℂ) * t * I) := by
    intro t
    unfold InghamR1.divPoly
    have hsplit : Finset.Icc 1 N₁ = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) N₁ := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Icc (Y + 1) N₁) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := rfl
    rw [div_eq_mul_one_div, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    congr 1
    rw [hcast, one_div, ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn0.ne'),
      ← Complex.ofReal_log hn0.le, Real.rpow_def_of_pos hn0, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hMV5 : (∫ t in X..(2 * X), ‖InghamR1.divPoly N₁ t - InghamR1.divPoly Y t‖ ^ 2) ≤
      X * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n +
        52 * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 := by
    simp_rw [hdiff_poly]
    have hmv := integral_norm_sq_finset_dirichlet_le (S := Finset.Icc (Y + 1) N₁)
      (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)
      (fun n => ((((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      hX0.le
    have hcn1 : ∀ n ∈ Finset.Icc (Y + 1) N₁,
        ‖((((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
      norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
    have hcn2 : ∀ n ∈ Finset.Icc (Y + 1) N₁,
        (n : ℝ) * ‖((((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
      rw [hcn1 n hn]; field_simp
    rw [Finset.sum_congr rfl hcn1, Finset.sum_congr rfl hcn2] at hmv
    exact hmv
  have hd_N₁ := hdiv_asymp N₁ (le_trans hcut2 hcut_up)
  have hd_Y := hdiv_asymp Y hcut2
  have hdiag_diff : ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n ≤
      (1 / (4 * π ^ 2)) * (Real.log N₁ ^ 4 - Real.log Y ^ 4) +
        C_div * (Real.log N₁ ^ 3 + Real.log Y ^ 3) := by
    have hsplit : Finset.Icc 1 N₁ = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) N₁ := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 Y) (Finset.Icc (Y + 1) N₁) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsum_u := Finset.sum_union hdisj (f := fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n)
    rw [← hsplit] at hsum_u
    rw [abs_le] at hd_N₁ hd_Y
    linarith [hd_N₁.2, hd_Y.1]
  have hlogN₁_hi : Real.log N₁ ≤ Real.log X + (1 / 4 : ℝ) * Real.log (Real.log X) := by
    have hpos : (0 : ℝ) < N₁ := by
      have := le_trans hcut2 hcut_up; exact_mod_cast (by omega : 0 < N₁)
    have hl := Real.log_le_log hpos hup_hi
    rwa [Real.log_mul hX0.ne' (by positivity), Real.log_rpow hlog0] at hl
  have hlogY_lo : Real.log X - 2 * Real.log (Real.log X) - 1 ≤ Real.log Y := by
    have hY_ge : (1 / 2 : ℝ) * (X / Real.log X ^ 2) ≤ Y := by
      have hlt := Nat.lt_floor_add_one (X / Real.log X ^ 2)
      have h2 : 2 ≤ X / Real.log X ^ 2 := by
        have : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hcut2
        exact le_trans this (Nat.floor_le (by positivity))
      linarith [show (Y : ℝ) = (⌊X / Real.log X ^ 2⌋₊ : ℝ) from rfl]
    have hl := Real.log_le_log (by positivity) hY_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hX0.ne' (by positivity),
      Real.log_pow, Nat.cast_ofNat, one_div, Real.log_inv] at hl
    linarith [Real.log_two_lt_d9]
  have hN₁r : (1 : ℝ) ≤ N₁ := by exact_mod_cast (by have := le_trans hcut2 hcut_up; omega : 1 ≤ N₁)
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hlogY_le_N₁ : Real.log Y ≤ Real.log N₁ :=
    Real.log_le_log (by positivity) (by exact_mod_cast hcut_up)
  have hlogN₁_le2 : Real.log N₁ ≤ 2 * Real.log X := by linarith
  have hdiff_logs : Real.log N₁ - Real.log Y ≤ 3 * Real.log (Real.log X) := by linarith
  have hdiff_pow4 : Real.log N₁ ^ 4 - Real.log Y ^ 4 ≤
      96 * Real.log X ^ 3 * Real.log (Real.log X) := by
    have hfac : Real.log N₁ ^ 4 - Real.log Y ^ 4 =
        (Real.log N₁ - Real.log Y) *
          (Real.log N₁ ^ 3 + Real.log N₁ ^ 2 * Real.log Y +
            Real.log N₁ * Real.log Y ^ 2 + Real.log Y ^ 3) := by ring
    rw [hfac]
    have hN₁0 : 0 ≤ Real.log N₁ := Real.log_nonneg hN₁r
    have hY0 : 0 ≤ Real.log Y := Real.log_nonneg hYr
    have hsum_p3 : Real.log N₁ ^ 3 + Real.log N₁ ^ 2 * Real.log Y +
        Real.log N₁ * Real.log Y ^ 2 + Real.log Y ^ 3 ≤ 4 * (2 * Real.log X) ^ 3 := by
      have hp3 : Real.log N₁ ^ 3 ≤ (2 * Real.log X) ^ 3 := pow_le_pow_left₀ hN₁0 hlogN₁_le2 3
      have hpY3 : Real.log Y ^ 3 ≤ Real.log N₁ ^ 3 := pow_le_pow_left₀ hY0 hlogY_le_N₁ 3
      have hp1 : Real.log N₁ ^ 2 * Real.log Y ≤ Real.log N₁ ^ 3 := by
        nlinarith [sq_nonneg (Real.log N₁)]
      have hp2 : Real.log N₁ * Real.log Y ^ 2 ≤ Real.log N₁ ^ 3 := by
        have : Real.log Y ^ 2 ≤ Real.log N₁ ^ 2 := pow_le_pow_left₀ hY0 hlogY_le_N₁ 2
        nlinarith
      linarith
    calc (Real.log N₁ - Real.log Y) *
          (Real.log N₁ ^ 3 + Real.log N₁ ^ 2 * Real.log Y +
            Real.log N₁ * Real.log Y ^ 2 + Real.log Y ^ 3)
        ≤ (3 * Real.log (Real.log X)) * (4 * (2 * Real.log X) ^ 3) :=
          mul_le_mul hdiff_logs hsum_p3 (by positivity) (by positivity)
      _ = 96 * Real.log X ^ 3 * Real.log (Real.log X) := by ring
  have hpow72 : Real.log X ^ 3 * (Real.log X) ^ (1 / 2 : ℝ) = (Real.log X) ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (Real.log X) 3, ← Real.rpow_add hlog0]; norm_num
  have hll_le : Real.log (Real.log X) ≤ 2 * (Real.log X) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlog0 (1 / 2 : ℝ))
    rw [Real.log_rpow hlog0] at h1
    linarith
  have hl12_ge1 : 1 ≤ (Real.log X) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hl14_le_12 : (Real.log X) ^ (1 / 4 : ℝ) ≤ (Real.log X) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hdiag_le : X * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n ≤
      (6 + 16 * C_div) * (X * (Real.log X) ^ (7 / 2 : ℝ)) := by
    have hpi2 : 1 / (4 * π ^ 2) ≤ 1 / 36 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hpow4_72 : Real.log N₁ ^ 4 - Real.log Y ^ 4 ≤ 192 * (Real.log X) ^ (7 / 2 : ℝ) := by
      calc Real.log N₁ ^ 4 - Real.log Y ^ 4
          ≤ 96 * Real.log X ^ 3 * Real.log (Real.log X) := hdiff_pow4
        _ ≤ 96 * Real.log X ^ 3 * (2 * (Real.log X) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hll_le (by positivity)
        _ = 192 * (Real.log X ^ 3 * (Real.log X) ^ (1 / 2 : ℝ)) := by ring
        _ = 192 * (Real.log X) ^ (7 / 2 : ℝ) := by rw [hpow72]
    have hpow3_72 : Real.log N₁ ^ 3 + Real.log Y ^ 3 ≤ 16 * (Real.log X) ^ (7 / 2 : ℝ) := by
      have hN₁0 : 0 ≤ Real.log N₁ := Real.log_nonneg hN₁r
      have hY0 : 0 ≤ Real.log Y := Real.log_nonneg hYr
      have hpN : Real.log N₁ ^ 3 ≤ 8 * Real.log X ^ 3 := by
        calc Real.log N₁ ^ 3 ≤ (2 * Real.log X) ^ 3 := pow_le_pow_left₀ hN₁0 hlogN₁_le2 3
          _ = 8 * Real.log X ^ 3 := by ring
      have hpY : Real.log Y ^ 3 ≤ 8 * Real.log X ^ 3 :=
        (pow_le_pow_left₀ hY0 hlogY_le_N₁ 3).trans hpN
      calc Real.log N₁ ^ 3 + Real.log Y ^ 3
          ≤ 16 * Real.log X ^ 3 * 1 := by linarith
        _ ≤ 16 * Real.log X ^ 3 * (Real.log X) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hl12_ge1 (by positivity)
        _ = 16 * (Real.log X) ^ (7 / 2 : ℝ) := by rw [← hpow72]; ring
    have hmain1 : (1 / (4 * π ^ 2)) * (Real.log N₁ ^ 4 - Real.log Y ^ 4) ≤
        6 * (Real.log X) ^ (7 / 2 : ℝ) := by
      have hdiff_nn : 0 ≤ Real.log N₁ ^ 4 - Real.log Y ^ 4 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (Real.log_nonneg hYr) hlogY_le_N₁ 4)
      calc (1 / (4 * π ^ 2)) * (Real.log N₁ ^ 4 - Real.log Y ^ 4)
          ≤ (1 / 36) * (192 * (Real.log X) ^ (7 / 2 : ℝ)) :=
            mul_le_mul hpi2 hpow4_72 hdiff_nn (by norm_num)
        _ ≤ 6 * (Real.log X) ^ (7 / 2 : ℝ) := by
            have hrp_nn : 0 ≤ (Real.log X) ^ (7 / 2 : ℝ) := by positivity
            linarith
    have hmain2 : C_div * (Real.log N₁ ^ 3 + Real.log Y ^ 3) ≤
        16 * C_div * (Real.log X) ^ (7 / 2 : ℝ) := by
      calc C_div * (Real.log N₁ ^ 3 + Real.log Y ^ 3)
          ≤ C_div * (16 * (Real.log X) ^ (7 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow3_72 hCdiv0
        _ = 16 * C_div * (Real.log X) ^ (7 / 2 : ℝ) := by ring
    calc X * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n
        ≤ X * (6 * (Real.log X) ^ (7 / 2 : ℝ) + 16 * C_div * (Real.log X) ^ (7 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hdiag_diff.trans (add_le_add hmain1 hmain2)) hX0.le
      _ = (6 + 16 * C_div) * (X * (Real.log X) ^ (7 / 2 : ℝ)) := by ring
  have hoff5 : 52 * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 ≤
      416 * (X * (Real.log X) ^ (7 / 2 : ℝ)) := by
    have hN₁_ge1 : 1 ≤ N₁ := by have := le_trans hcut2 hcut_up; omega
    have hsub : ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    have hL3 : (1 + Real.log N₁) ^ 3 ≤ 8 * Real.log X ^ 3 := by
      calc (1 + Real.log N₁) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg hN₁r]) hlog_up 3
        _ = 8 * Real.log X ^ 3 := by ring
    calc 52 * ∑ n ∈ Finset.Icc (Y + 1) N₁, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2
        ≤ 52 * ((N₁ : ℝ) * (1 + Real.log N₁) ^ 3) :=
          mul_le_mul_of_nonneg_left (hsub.trans (h_sq hN₁_ge1)) (by norm_num)
      _ ≤ 52 * ((X * (Real.log X) ^ (1 / 4 : ℝ)) * (8 * Real.log X ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hup_hi hL3 (by positivity) (by positivity)) (by norm_num)
      _ ≤ 52 * ((X * (Real.log X) ^ (1 / 2 : ℝ)) * (8 * Real.log X ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hl14_le_12 hX0.le) (by positivity)) (by norm_num)
      _ = 416 * (X * (Real.log X ^ 3 * (Real.log X) ^ (1 / 2 : ℝ))) := by ring
      _ = 416 * (X * (Real.log X) ^ (7 / 2 : ℝ)) := by rw [hpow72]
  have hrp_nn : 0 ≤ X * (Real.log X) ^ (7 / 2 : ℝ) := by positivity
  nlinarith [hMV5, hdiag_le, hoff5, hCdiv0, hrp_nn]

/-- **Main Rung 4b theorem**: `InghamR1.SmoothedZetaSqL2` follows from `DivisorSqSumBound`,
`MellinWeightSpec`, and `InghamR1.DivisorSqHarmonicAsymp`. -/
theorem smoothedZetaSqL2
    (h_sq : DivisorSqSumBound)
    (h_W : MellinWeightSpec)
    (h_div : InghamR1.DivisorSqHarmonicAsymp) :
    InghamR1.SmoothedZetaSqL2 := by
  obtain ⟨hW_eq, hW_sub, hW_cube⟩ := h_W
  obtain ⟨C_B, hCB0, hB_err⟩ := norm_B_sub_B_main_le
  obtain ⟨C_tail, hCtail0, htail_err⟩ := norm_far_tail_le hW_cube
  obtain ⟨_, _, hMV_neg⟩ := integral_norm_sq_mellinGaussLine_le (σ := -(1 / 4 : ℝ)) (by norm_num)
  obtain ⟨_, _, hMV_pos⟩ := integral_norm_sq_mellinGaussLine_le (σ := (2 : ℝ)) (by norm_num)
  let E₁ : ℝ → ℝ := fun X => C_B ^ 2 * X
  let E₂ : ℝ → ℝ := fun X => C_tail ^ 2 * X
  let E₃ : ℝ → ℝ := fun X => ∫ t in X..(2 * X),
    ‖∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
        (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)‖ ^ 2
  let E₄ : ℝ → ℝ := fun X => ∫ t in X..(2 * X),
    ‖∑ n ∈ Finset.Icc 1 (upperCut X),
        (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
          mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)‖ ^ 2
  let E₅ : ℝ → ℝ := fun X => ∫ t in X..(2 * X),
    ‖InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t‖ ^ 2
  have hE₁ : E₁ =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
    have h0 := isLittleO_X_rpow_log_lt_four (p := 0) (by norm_num)
    refine (h0.const_mul_left (C_B ^ 2)).congr' ?_ .rfl
    filter_upwards with X; dsimp only [E₁]; simp
  have hE₂ : E₂ =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
    have h0 := isLittleO_X_rpow_log_lt_four (p := 0) (by norm_num)
    refine (h0.const_mul_left (C_tail ^ 2)).congr' ?_ .rfl
    filter_upwards with X; dsimp only [E₂]; simp
  have hE₃ : E₃ =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := isLittleO_E₃ h_div
  have hE₄ : E₄ =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := isLittleO_E₄ h_sq
  have hE₅ : E₅ =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := isLittleO_E₅ h_sq h_div
  have hE_sum : (fun X : ℝ => 20 * (E₁ X + E₂ X + E₃ X + E₄ X + E₅ X)) =o[atTop]
      fun X : ℝ => X * Real.log X ^ 4 :=
    ((((hE₁.add hE₂).add hE₃).add hE₄).add hE₅).const_mul_left 20
  unfold InghamR1.SmoothedZetaSqL2
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hE_sum
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  obtain ⟨_, _, hup_far, _, _, _⟩ := cuts_bounds hX
  have hX_ge256 : 256 ≤ X := by
    have h1 := Real.add_one_le_exp 4
    have h4 : (5 : ℝ) ^ 4 ≤ (Real.exp 4) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hexp16 : (Real.exp 4) ^ 4 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hE₃_nn : 0 ≤ E₃ X := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hE₄_nn : 0 ≤ E₄ X := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hE₅_nn : 0 ≤ E₅ X := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hE₁_nn : 0 ≤ E₁ X := by dsimp only [E₁]; positivity
  have hE₂_nn : 0 ≤ E₂ X := by dsimp only [E₂]; positivity
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (by positivity), one_mul]
  have hLHS_int : IntervalIntegrable
      (fun t : ℝ => ‖riemannZeta (1 / 2 + I * t) ^ 2 - InghamR1.mainApprox X t‖ ^ 2)
      volume X (2 * X) :=
    (((InghamR1.continuous_zeta_half.pow 2).sub
      (InghamR1.continuous_mainApprox X)).norm.pow 2).intervalIntegrable _ _
  obtain ⟨hInt3, _⟩ := hMV_pos X (Finset.Icc (upperCut X + 1) (farCut X)) (by linarith)
    (fun n hn => by have := (Finset.mem_Icc.mp hn).1; omega)
  obtain ⟨hInt4, _⟩ := hMV_neg X (Finset.Icc 1 (upperCut X)) (by linarith)
    (fun n hn => (Finset.mem_Icc.mp hn).1)
  have hInt5 : IntervalIntegrable
      (fun t : ℝ => ‖InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t‖ ^ 2)
      volume X (2 * X) :=
    (((InghamR1.continuous_divPoly _).sub
      (InghamR1.continuous_divPoly _)).norm.pow 2).intervalIntegrable _ _
  have hRHS_int : IntervalIntegrable (fun t : ℝ =>
      20 * (C_B ^ 2 + C_tail ^ 2 +
        ‖∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
            (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
              mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)‖ ^ 2 +
        ‖∑ n ∈ Finset.Icc 1 (upperCut X),
            (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
              mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)‖ ^ 2 +
        ‖InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t‖ ^ 2))
      volume X (2 * X) :=
    (((((intervalIntegrable_const.add intervalIntegrable_const).add hInt3).add hInt4).add hInt5)).const_mul 20
  calc ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t) ^ 2 - InghamR1.mainApprox X t‖ ^ 2
      ≤ ∫ t in X..(2 * X),
          20 * (C_B ^ 2 + C_tail ^ 2 +
            ‖∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
                (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
                  mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)‖ ^ 2 +
            ‖∑ n ∈ Finset.Icc 1 (upperCut X),
                (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
                  mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)‖ ^ 2 +
            ‖InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith) hLHS_int hRHS_int fun t ht => ?_
        have ht_ge256 : 256 ≤ t := le_trans hX_ge256 ht.1
        have ht0 : 0 < t := by linarith
        let D : ℂ := B t - InghamR1.divPoly (InghamR1.cutoff X) t
        have hzeta_sub : riemannZeta (1 / 2 + I * t) ^ 2 - InghamR1.mainApprox X t =
            D + InghamR1.chi (1 / 2 + I * t) ^ 2 * starRingEnd ℂ D := by
          rw [zeta_sq_eq_B_add_conj t]
          unfold InghamR1.mainApprox
          dsimp only [D]
          rw [map_sub]
          ring
        have hnorm_le2 : ‖riemannZeta (1 / 2 + I * t) ^ 2 - InghamR1.mainApprox X t‖ ≤ 2 * ‖D‖ := by
          rw [hzeta_sub]
          calc ‖D + InghamR1.chi (1 / 2 + I * t) ^ 2 * starRingEnd ℂ D‖
              ≤ ‖D‖ + ‖InghamR1.chi (1 / 2 + I * t) ^ 2 * starRingEnd ℂ D‖ := norm_add_le _ _
            _ = ‖D‖ + ‖InghamR1.chi (1 / 2 + I * t)‖ ^ 2 * ‖D‖ := by
                rw [norm_mul, norm_pow, RCLike.norm_conj]
            _ = 2 * ‖D‖ := by rw [InghamR1.norm_chi_half t]; ring
        have hsq4 : ‖riemannZeta (1 / 2 + I * t) ^ 2 - InghamR1.mainApprox X t‖ ^ 2 ≤ 4 * ‖D‖ ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) hnorm_le2 2
          linarith [show (2 * ‖D‖) ^ 2 = 4 * ‖D‖ ^ 2 by ring]
        let termW : ℕ → ℂ := fun n =>
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            afeW (2 * π * (n : ℝ) / t)
        let e₁ : ℂ := B t - B_main t
        let e₂ : ℂ := B_main t - ∑ n ∈ Finset.Icc 1 (farCut X), termW n
        let e₃ : ℂ := ∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X),
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            mellinGaussLine (I * (π / 2)) 2 (2 * π * (n : ℝ) / t)
        let e₄ : ℂ := ∑ n ∈ Finset.Icc 1 (upperCut X),
          (((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)) *
            mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t)
        let e₅ : ℂ := InghamR1.divPoly (upperCut X) t - InghamR1.divPoly (InghamR1.cutoff X) t
        have hsum_mid : ∑ n ∈ Finset.Icc (upperCut X + 1) (farCut X), termW n = e₃ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by
            have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
          dsimp only [termW]
          rw [hW_eq (by norm_num : (0 : ℝ) < 2) (by positivity)]
        have hsum_low : ∑ n ∈ Finset.Icc 1 (upperCut X), termW n =
            e₄ + InghamR1.divPoly (upperCut X) t := by
          unfold InghamR1.divPoly
          dsimp only [e₄]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          have hw1 : afeW (2 * π * (n : ℝ) / t) =
              mellinGaussLine (I * (π / 2)) (-(1 / 4 : ℝ)) (2 * π * (n : ℝ) / t) + 1 :=
            eq_add_of_sub_eq (hW_sub (by positivity))
          dsimp only [termW]
          rw [hw1]
          ring
        have hsplit_far : ∑ n ∈ Finset.Icc 1 (farCut X), termW n =
            (e₄ + InghamR1.divPoly (upperCut X) t) + e₃ := by
          have hu : Finset.Icc 1 (farCut X) =
              Finset.Icc 1 (upperCut X) ∪ Finset.Icc (upperCut X + 1) (farCut X) := by
            ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hd : Disjoint (Finset.Icc 1 (upperCut X))
              (Finset.Icc (upperCut X + 1) (farCut X)) := by
            rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hu, Finset.sum_union hd, hsum_low, hsum_mid]
        have hD_eq : D = e₁ + e₂ + e₃ + e₄ + e₅ := by
          dsimp only [D, e₁, e₂, e₅]
          rw [hsplit_far]
          ring
        have he₁_sq : ‖e₁‖ ^ 2 ≤ C_B ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hB_err t ht_ge256) 2
        have he₂_sq : ‖e₂‖ ^ 2 ≤ C_tail ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (htail_err X t (by linarith) ht) 2
        have h5 := norm_add5_sq_le e₁ e₂ e₃ e₄ e₅
        rw [← hD_eq] at h5
        dsimp only [e₃, e₄, e₅] at h5 ⊢
        linarith only [hsq4, h5, he₁_sq, he₂_sq]
    _ = 20 * (E₁ X + E₂ X + E₃ X + E₄ X + E₅ X) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (((intervalIntegrable_const.add intervalIntegrable_const).add hInt3).add hInt4) hInt5,
          intervalIntegral.integral_add ((intervalIntegrable_const.add intervalIntegrable_const).add hInt3) hInt4,
          intervalIntegral.integral_add (intervalIntegrable_const.add intervalIntegrable_const) hInt3,
          intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_const,
          intervalIntegral.integral_const, intervalIntegral.integral_const]
        dsimp only [E₁, E₂, E₃, E₄, E₅]
        simp only [smul_eq_mul]
        ring

end InghamR4b
