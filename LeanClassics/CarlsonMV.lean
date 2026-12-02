/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/CarlsonMV.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityHypMV



/-!
# The Dirichlet polynomial `D_N(s) M_X(s) − 1` and its mean square

`D_N(s) = ∑_{n<N} (n+1)^{−s}` (the partial sum in `Density.zeta_split`) and
`M_X(s) = ∑_{n<X} μ(n+1)(n+1)^{−s}` (`DensityHyp.moll`).

* `dir_mul_moll_sub_one`: `D_N(s) M_X(s) − 1 = ∑_{n < NX} c_n (n+1)^{−s}` for every `s`, with
  `c_n = ∑_{de = n+1, d ≤ N, e ≤ X} μ(e) − [n = 0]` (`cf`), as finitely supported L-series
  (Mathlib's `LSeries_convolution'`).
* `cf_eq_zero_of_lt`: `c_n = 0` for `n < X ≤ N` (for `n + 1 ≤ min(N, X)` the sum is `∑_{e ∣ n+1} μ(e)`);
  `norm_cf_le`: `|c_n| ≤ d(n + 1)` for `n ≠ 0`.
* `integral_norm_sq_coeff_le'`: Montgomery–Vaughan's mean value theorem for arbitrary coefficients,
  `∫_a^b |∑_{n<L} c_n (n+1)^{−σ−it}|² dt ≤ (b − a) ∑ |c_n|² (n+1)^{−2σ} + 26 ∑ |c_n|² (n+1)^{−2σ} (n + 2)`
  (`Density.integral_norm_sq_sum_le` with the separations `1/(n + 2)` of `Density.log_sep`).
-/

@[expose] public section

open Complex Real Set LSeries
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation

noncomputable section

namespace LeanClassics.Carlson

open LeanClassics.Density LeanClassics.ZetaMeanSquare LeanClassics.DensityHyp

/-- **Montgomery–Vaughan mean value for arbitrary coefficients.** -/
theorem integral_norm_sq_coeff_le' (σ : ℝ) (len : ℕ) (c : ℕ → ℂ) {a b : ℝ} :
    ∫ t in a..b, ‖∑ n ∈ Finset.range len, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2 ≤
      (b - a) * ∑ n ∈ Finset.range len, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) +
        26 * ∑ n ∈ Finset.range len, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2) := by
  set x : Fin len → ℂ := fun i => c i * (((((i : ℕ) : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set freq : Fin len → ℝ := fun i => -Real.log (((i : ℕ) : ℝ) + 1)
  set sep : Fin len → ℝ := fun i => 1 / (((i : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hpos : ∀ r, 0 < sep r := fun r => by positivity
  have hsep : ∀ r s, r ≠ s → sep r ≤ |freq r - freq s| := fun r s h =>
    log_sep (fun e => h (Fin.ext e))
  have hmv := integral_norm_sq_sum_le x hinj hpos hsep (a := a) (b := b)
  have hfun : ∀ t : ℝ, ∑ n ∈ Finset.range len, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ∑ r, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Fin.sum_univ_eq_sum_range (fun n => c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [div_eq_mul_one_div, term_eq]
    simp only [x, freq]; ring
  have hxn : ∀ r : Fin len, ‖x r‖ ^ 2 = ‖c r‖ ^ 2 * (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := fun r => by
    simp only [x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    have hp : ((((r : ℕ) : ℝ) + 1) ^ (-σ)) ^ 2 = (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [mul_pow, hp]
  have hdiag : ∑ r, ‖x r‖ ^ 2 = ∑ n ∈ Finset.range len, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    simp_rw [hxn]
    exact Fin.sum_univ_eq_sum_range (fun n => ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))) len
  have hoff : ∑ r, ‖x r‖ ^ 2 / sep r =
      ∑ n ∈ Finset.range len, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2) := by
    simp_rw [hxn]
    simp only [sep, div_div_eq_mul_div, div_one]
    exact Fin.sum_univ_eq_sum_range
      (fun n => ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2)) len
  calc ∫ t in a..b, ‖∑ n ∈ Finset.range len, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
        simp_rw [hfun]
    _ ≤ (b - a) * ∑ r, ‖x r‖ ^ 2 + 26 * ∑ r, ‖x r‖ ^ 2 / sep r := hmv
    _ = _ := by rw [hdiag, hoff]

/-! ### Finitely supported L-series -/

lemma hasSum_term_of_support {f : ℕ → ℂ} {len : ℕ} (hf : ∀ n, len < n → f n = 0) (s : ℂ) :
    HasSum (term f s) (∑ n ∈ Finset.range len, f (n + 1) / ((n : ℂ) + 1) ^ s) := by
  have h : HasSum (term f s) (∑ n ∈ Finset.range (len + 1), term f s n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      rw [term_of_ne_zero (by omega), hf n (by omega), zero_div])
  convert h using 1
  rw [Finset.sum_range_succ']
  simp only [term_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n)]
  push_cast
  rfl

lemma LSeries_eq_of_support {f : ℕ → ℂ} {len : ℕ} (hf : ∀ n, len < n → f n = 0) (s : ℂ) :
    LSeries f s = ∑ n ∈ Finset.range len, f (n + 1) / ((n : ℂ) + 1) ^ s :=
  (hasSum_term_of_support hf s).tsum_eq

lemma LSeriesSummable_of_support {f : ℕ → ℂ} {len : ℕ} (hf : ∀ n, len < n → f n = 0) (s : ℂ) :
    LSeriesSummable f s :=
  (hasSum_term_of_support hf s).summable

/-! ### The coefficients of `D_N M_X` -/

/-- `1` on `n ≤ N` (the value at `0` is never read by an L-series). -/
def oneTrunc (N : ℕ) (n : ℕ) : ℂ := if n ≤ N then 1 else 0

/-- The partial sum `D_N(s) = ∑_{n<N} (n+1)^{−s}`. -/
def dir (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s

/-- The coefficients of `D_N M_X`: `∑_{de = n, d ≤ N, e ≤ X} μ(e)`. -/
def coef (N X : ℕ) : ℕ → ℂ := oneTrunc N ⍟ muTrunc X

lemma coef_apply (N X n : ℕ) :
    coef N X n = ∑ p ∈ n.divisorsAntidiagonal, oneTrunc N p.1 * muTrunc X p.2 := by
  rw [coef, LSeries.convolution_def]

lemma coef_eq_zero {N X n : ℕ} (h : N * X < n) : coef N X n = 0 := by
  rw [coef_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := Nat.mem_divisorsAntidiagonal.mp hp
  by_cases h1 : p.1 ≤ N
  · by_cases h2 : p.2 ≤ X
    · exfalso
      have := Nat.mul_le_mul h1 h2
      rw [hp'.1] at this
      omega
    · simp [muTrunc, h2]
  · simp [oneTrunc, h1]

lemma coef_eq_conv {N X n : ℕ} (hn : n ≤ N) : coef N X n = (↗ζ ⍟ muTrunc X) n := by
  rw [coef_apply, LSeries.convolution_def]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Nat.mem_divisorsAntidiagonal.mp hp
  have h1 : p.1 ≤ N :=
    le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hp'.2) ⟨p.2, hp'.1.symm⟩) hn
  have h0 : p.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
  simp [oneTrunc, h1, ArithmeticFunction.zeta_apply, h0]

lemma coef_of_le {N X n : ℕ} (hnN : n ≤ N) (hnX : n ≤ X) :
    coef N X n = if n = 1 then 1 else 0 := by
  rw [coef_eq_conv hnN, conv_of_le hnX]

lemma norm_coef_le (N X n : ℕ) : ‖coef N X n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [coef_apply]
  calc ‖∑ p ∈ n.divisorsAntidiagonal, oneTrunc N p.1 * muTrunc X p.2‖
      ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖oneTrunc N p.1 * muTrunc X p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_mul]
        have h1 : ‖oneTrunc N p.1‖ ≤ 1 := by unfold oneTrunc; split_ifs <;> simp
        have h2 : ‖muTrunc X p.2‖ ≤ 1 := by
          unfold muTrunc
          split_ifs
          · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          · simp
        exact mul_le_one₀ h1 (norm_nonneg _) h2
    _ = ∑ _i ∈ n.divisors, (1 : ℝ) := Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ))
    _ = (ArithmeticFunction.sigma 0 n : ℝ) := by
        simp [ArithmeticFunction.sigma_zero_apply]

lemma LSeries_oneTrunc (N : ℕ) (s : ℂ) : LSeries (oneTrunc N) s = dir N s := by
  rw [LSeries_eq_of_support (len := N) (fun n hn => by simp [oneTrunc, not_le.mpr hn]) s, dir]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : n + 1 ≤ N := Finset.mem_range.mp hn
  simp [oneTrunc, this]

/-- **`D_N M_X` as one Dirichlet polynomial.** -/
lemma dir_mul_moll (N X : ℕ) (s : ℂ) :
    dir N s * moll X s = ∑ n ∈ Finset.range (N * X), coef N X (n + 1) / ((n : ℂ) + 1) ^ s := by
  have hs1 : LSeriesSummable (oneTrunc N) s :=
    LSeriesSummable_of_support (len := N) (fun n hn => by simp [oneTrunc, not_le.mpr hn]) s
  rw [← LSeries_oneTrunc, ← LSeries_muTrunc, ← LSeries_convolution' hs1 (LSeriesSummable_muTrunc X s)]
  exact LSeries_eq_of_support (fun n hn => coef_eq_zero hn) s

/-- The coefficients of `D_N M_X − 1`. -/
def cf (N X : ℕ) (n : ℕ) : ℂ := coef N X (n + 1) - if n = 0 then 1 else 0

/-- **`D_N M_X − 1` as one Dirichlet polynomial.** -/
lemma dir_mul_moll_sub_one {N X : ℕ} (hN : 1 ≤ N) (hX : 1 ≤ X) (s : ℂ) :
    dir N s * moll X s - 1 = ∑ n ∈ Finset.range (N * X), cf N X n / ((n : ℂ) + 1) ^ s := by
  have hNX : 0 < N * X := Nat.mul_pos hN hX
  rw [dir_mul_moll]
  simp only [cf, sub_div, Finset.sum_sub_distrib, ite_div, zero_div]
  rw [Finset.sum_ite_eq' (Finset.range (N * X)) 0, if_pos (Finset.mem_range.mpr hNX)]
  simp

lemma cf_eq_zero_of_lt {N X n : ℕ} (hXN : X ≤ N) (hn : n < X) : cf N X n = 0 := by
  unfold cf
  rw [coef_of_le (by omega) (by omega)]
  rcases n with _ | n <;> simp

lemma norm_cf_le {N X n : ℕ} (hn : n ≠ 0) :
    ‖cf N X n‖ ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) := by
  simpa [cf, hn] using norm_coef_le N X (n + 1)

end LeanClassics.Carlson
