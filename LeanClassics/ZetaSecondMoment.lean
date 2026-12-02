/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaSecondMoment.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityMeanSquare



/-!
# Hardy–Littlewood: `∫₀ᵀ |ζ(1/2 + it)|² dt ∼ T log T`

`integral_norm_sq_zeta_half_sub_le`: there is `C` with
`|∫_1^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`.

`integral_zero_norm_sq_zeta_half_sub_le`: the same bound for `∫_0^X`.

`integral_norm_sq_zeta_half_isEquivalent`: `∫_0^T |ζ(1/2 + it)|² dt ∼ T log T` as `T → ∞`
(Hardy and Littlewood, 1918; Titchmarsh §7.3).

Only the main term is proved. The error `O(X √(log X))` is weaker than the classical
`T log(T/2π) + (2γ − 1)T + O(T^{1/2} log T)` (Ingham, Titchmarsh §7.4), which is not proved here.

Proof. On `Re s = 1/2`, with `N = ⌈X⌉`, the Euler–Maclaurin split used for `σ > 1/2`
(`Density.zeta_split`) writes `ζ(s) = A(t) + E(t)`, `A(t) = ∑_{n<N} (n+1)^{−s}`. The Montgomery–Vaughan
mean value theorem, now with both signs (`abs_integral_norm_sq_sum_sub_le`), gives
`|∫_1^X |A|² − (X − 1) H_N| ≤ 52 N`, `H_N = ∑_{n<N} 1/(n+1) = log X + O(1)`; so
`∫_1^X |A|² = X log X + O(X)`. The three remaining terms have mean square `O(X)` as in
`Density.integral_norm_sq_zeta_le` (`integral_norm_sq_E_le`). Then
`(1 − η)|a|² − (1 + 1/η)|e|² ≤ |a + e|² ≤ (1 + η)|a|² + (1 + 1/η)|e|²` with `η = 1/√(log X)`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Asymptotics

noncomputable section

namespace LeanClassics.ZetaSecondMoment

open LeanClassics.Density LeanClassics.ZetaMeanSquare

/-- **Mean value theorem with the Montgomery–Vaughan error, both signs**, on an interval `[a, b]`:
`|∫_a^b |∑ x_r e^{iλ_r t}|² dt − (b − a) ∑ |x_r|²| ≤ 26 ∑ |x_r|²/δ_r`. -/
theorem abs_integral_norm_sq_sum_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    {freq δ : ι → ℝ} (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    |(∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) - (b - a) * ∑ r, ‖x r‖ ^ 2| ≤
      26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
  set X := ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m, ∑ n, x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum']
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  set y : ℝ → ι → ℂ := fun u r => x r * cexp ((freq r : ℂ) * u * I) with hy
  set B : ℝ → ℂ := fun u => ∑ r, ∑ s, if r = s then (0 : ℂ) else
    y u r * (starRingEnd ℂ) (y u s) / ((freq r - freq s : ℝ) : ℂ) with hB
  have hyn : ∀ u r, ‖y u r‖ = ‖x r‖ := fun u r => by
    simp only [hy, norm_mul, norm_cexp_mul, mul_one]
  have hBle : ∀ u, ‖B u‖ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r := fun u => by
    have := Zeta23.MV.mvDiag_thirteen ι freq δ (y u) hinj hδ hsep
    simpa [hB, hyn] using this
  have hyy : ∀ u m n, y u m * (starRingEnd ℂ) (y u n) =
      x m * (starRingEnd ℂ) (x n) * cexp (((freq m - freq n : ℝ) : ℂ) * u * I) := by
    intro u m n
    simp only [hy, map_mul]
    rw [← exp_mul_conj]; ring
  have hoff : ∀ m n, m ≠ n → x m * (starRingEnd ℂ) (x n) *
      ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) =
      (y b m * (starRingEnd ℂ) (y b n) / ((freq m - freq n : ℝ) : ℂ) -
        y a m * (starRingEnd ℂ) (y a n) / ((freq m - freq n : ℝ) : ℂ)) * (-I) := by
    intro m n hmn
    have hc : ((freq m - freq n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr fun e => hmn (hinj e)
    have hcI : ((freq m - freq n : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero hc I_ne_zero
    have e : (fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * t * I)) =
        fun t : ℝ => cexp (((freq m - freq n : ℝ) : ℂ) * I * t) := by
      funext t; ring_nf
    rw [e, integral_exp_mul_complex hcI, hyy, hyy]
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hdiag : ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = ∑ m, ∑ n,
      (if m = n then x m * (starRingEnd ℂ) (x n) *
        ∫ t in a..b, cexp (((freq m - freq n : ℝ) : ℂ) * t * I) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, sub_self, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hsplit : (X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ) = (B b - B a) * (-I) := by
    rw [hX, hdiag, ← Finset.sum_sub_distrib, hB]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with h
    · simp
    · rw [sub_zero, hoff m n h]
  have hnorm : ‖(X : ℂ) - ((b - a) * ∑ r, ‖x r‖ ^ 2 : ℝ)‖ ≤ 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by
    rw [hsplit, norm_mul, norm_neg, Complex.norm_I, mul_one]
    calc ‖B b - B a‖ ≤ ‖B b‖ + ‖B a‖ := norm_sub_le _ _
      _ ≤ 13 * ∑ r, ‖x r‖ ^ 2 / δ r + 13 * ∑ r, ‖x r‖ ^ 2 / δ r := add_le_add (hBle b) (hBle a)
      _ = 26 * ∑ r, ‖x r‖ ^ 2 / δ r := by ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- **Mean square of `∑_{n<N} (n + 1)^{−s}` on `Re s = σ ≥ 1/2`, both signs**, on any interval. -/
theorem abs_integral_norm_sq_dirichlet_sub_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2) -
      (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ))| ≤ 52 * N := by
  set x : Fin N → ℂ := fun i => (((((i : ℕ) : ℝ) + 1) ^ (-σ) : ℝ) : ℂ)
  set freq : Fin N → ℝ := fun i => -Real.log (((i : ℕ) : ℝ) + 1)
  set δ : Fin N → ℝ := fun i => 1 / (((i : ℕ) : ℝ) + 2)
  have hinj : Function.Injective freq := by
    intro i j hij
    simp only [freq, neg_inj] at hij
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((i : ℕ) : ℝ) + 1))
      (Set.mem_Ioi.mpr (by positivity : (0:ℝ) < ((j : ℕ) : ℝ) + 1)) hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  have hδ : ∀ r, 0 < δ r := fun r => by positivity
  have hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s| := fun r s h =>
    log_sep (fun e => h (Fin.ext e))
  have hmv := abs_integral_norm_sq_sum_sub_le x hinj hδ hsep (a := a) (b := b)
  have hfun : ∀ t : ℝ, ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) =
      ∑ r, x r * cexp ((freq r : ℂ) * t * I) := fun t => by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [term_eq]
  have hxn : ∀ r : Fin N, ‖x r‖ ^ 2 = (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) := fun r => by
    simp only [x, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hdiag : ∑ r, ‖x r‖ ^ 2 = ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ)) := by
    simp_rw [hxn]
    exact Fin.sum_univ_eq_sum_range (fun n => ((n : ℝ) + 1) ^ (-(2 * σ))) N
  have hoff : ∑ r, ‖x r‖ ^ 2 / δ r ≤ 2 * N := by
    calc ∑ r, ‖x r‖ ^ 2 / δ r ≤ ∑ _r : Fin N, (2 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [hxn]
          have hr1 : (1 : ℝ) ≤ ((r : ℕ) : ℝ) + 1 := by
            linarith [(Nat.cast_nonneg (r : ℕ) : (0:ℝ) ≤ _)]
          have hp : (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤ (((r : ℕ) : ℝ) + 1) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
          rw [Real.rpow_neg_one] at hp
          simp only [δ, div_div_eq_mul_div, div_one]
          calc (((r : ℕ) : ℝ) + 1) ^ (-(2 * σ)) * (((r : ℕ) : ℝ) + 2)
              ≤ (((r : ℕ) : ℝ) + 1)⁻¹ * (((r : ℕ) : ℝ) + 2) := by gcongr
            _ ≤ 2 := by
              rw [inv_mul_le_iff₀ (by linarith)]; linarith
      _ = 2 * N := by simp [mul_comm]
  have hint : ∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2
      = ∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2 := by
    simp_rw [hfun]
  rw [hint, ← hdiag]
  linarith

/-- On `Re s = 1/2` the diagonal is the harmonic number: `∑_{n<N} (n + 1)^{−1} = H_N`. -/
lemma sum_rpow_half_eq_harmonic (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * (1 / 2 : ℝ))) = (harmonic N : ℝ) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- `|∫_1^X |∑_{n<N} (n+1)^{−1/2−it}|² dt − X log X| ≤ 106 X` for `N = ⌈X⌉`, `X ≥ 1`. -/
theorem abs_integral_dirichlet_half_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |(∫ t in (1 : ℝ)..X,
        ‖∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2) -
      X * Real.log X| ≤ 106 * X := by
  set N : ℕ := ⌈X⌉₊ with hNdef
  have hXN : X ≤ N := Nat.le_ceil X
  have hNX : (N : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hX0 : 0 < X := by linarith
  have hmv := abs_integral_norm_sq_dirichlet_sub_le (σ := 1 / 2) le_rfl N 1 X
  rw [sum_rpow_half_eq_harmonic] at hmv
  -- `log X ≤ H_N ≤ log X + 2`
  have hH1 : Real.log X ≤ (harmonic N : ℝ) := by
    have h := log_add_one_le_harmonic N
    have : Real.log X ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log hX0 (by push_cast; linarith)
    linarith
  have hH2 : (harmonic N : ℝ) ≤ Real.log X + 2 := by
    have h := harmonic_le_one_add_log N
    have hN2 : (N : ℝ) ≤ 2 * X := by linarith
    have : Real.log N ≤ Real.log X + 1 := by
      calc Real.log N ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hN2
        _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hX0.ne'
        _ ≤ Real.log X + 1 := by
          have := Real.log_two_lt_d9; linarith
    linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlogX : Real.log X ≤ X := by
    have := Real.log_le_sub_one_of_pos hX0; linarith
  rw [abs_le] at hmv ⊢
  constructor
  · nlinarith
  · nlinarith

/-- The Euler–Maclaurin remainder on `Re s = 1/2`: `ζ(1/2 + it)` minus the Dirichlet polynomial. -/
def E (X t : ℝ) : ℂ :=
  riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) -
    ∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I)

/-- `|a + b + c|² ≤ 3(|a|² + |b|² + |c|²)`. -/
lemma norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖),
    norm_nonneg a, norm_nonneg b, norm_nonneg c]

/-- **The remainder has mean square `O(X)`**: `∫_1^X |E(X, t)|² dt ≤ 3(3 + π) X` for `X ≥ 1`. -/
theorem integral_norm_sq_E_le {X : ℝ} (hX : 1 ≤ X) :
    ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 ≤ 3 * (3 + π) * X := by
  set σ : ℝ := 1 / 2 with hσdef
  have hσ0 : 0 < σ := by norm_num [hσdef]
  have hσh : 1 / 2 ≤ σ := le_rfl
  set N : ℕ := ⌈X⌉₊ with hNdef
  have hXN : X ≤ N := Nat.le_ceil X
  have hNX : (N : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hN1 : (1 : ℝ) ≤ N := le_trans hX hXN
  have hN : 0 < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have hNr : (0 : ℝ) < N := by linarith
  -- the pointwise bound on `[1, X]`
  have hpt : ∀ t ∈ Icc (1 : ℝ) X, ‖E X t‖ ^ 2 ≤
      3 * ((N : ℝ) * (t ^ (-2 : ℝ))) + 1 + 3 * (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    set s : ℂ := (σ : ℂ) + t * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hEeq : E X t = (-((N : ℂ) ^ (1 - s))) / (1 - s) + (-((N : ℂ) ^ (-s))) / 2 +
        s * tailFn N σ t := by
      rw [E, ← hNdef, zeta_split hσ0 ht0.ne' hN]
      ring
    rw [hEeq]
    refine (norm_add3_sq_le _ _ _).trans ?_
    have hB : ‖(-((N : ℂ) ^ (1 - s))) / (1 - s)‖ ^ 2 ≤ (N : ℝ) * t ^ (-2 : ℝ) := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have h1s : t ≤ ‖1 - s‖ := by
        have := Complex.abs_im_le_norm (1 - s)
        simp [hs] at this
        rwa [abs_of_pos ht0] at this
      have hre1 : (1 - s).re = 1 - σ := by simp [hs]
      rw [hre1, div_pow, Real.rpow_neg ht0.le, Real.rpow_two]
      have hpow : ((N : ℝ) ^ (1 - σ)) ^ 2 ≤ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
        calc (N : ℝ) ^ ((1 - σ) * ((2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; norm_num [hσdef])
          _ = N := Real.rpow_one _
      rw [div_eq_mul_inv]
      gcongr
    have hC : ‖(-((N : ℂ) ^ (-s))) / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN]
      have : (N : ℝ) ^ (-s).re ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hN1
        simp [hs]; linarith
      have h0 : 0 ≤ (N : ℝ) ^ (-s).re := Real.rpow_nonneg hNr.le _
      rw [show ‖(2 : ℂ)‖ = 2 by simp, div_pow]
      nlinarith
    have hD : ‖s * tailFn N σ t‖ ^ 2 ≤ (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      gcongr
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre]
      simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      have h2 : t * t ≤ X ^ 2 := by nlinarith [ht.2]
      nlinarith
    have hsum := add_le_add (add_le_add hB hC) hD
    nlinarith [hsum]
  -- integrability
  have hiB : IntervalIntegrable (fun t : ℝ => 3 * ((N : ℝ) * (t ^ (-2 : ℝ)))) volume 1 X := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hX]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl
      (lt_of_lt_of_le one_pos ht.1).ne')).continuousWithinAt
  have hiD : IntervalIntegrable (fun t => 3 * (σ ^ 2 + X ^ 2) * ‖tailFn N σ t‖ ^ 2) volume 1 X :=
    ((integrable_norm_sq_tailFn hσh hNr).const_mul _).intervalIntegrable
  have hiE : IntervalIntegrable (fun t : ℝ => ‖E X t‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht.1).ne'
    have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
      (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
    have hz := ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2 h1
    have hA : Continuous fun t : ℝ =>
        ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) := by
      have e : (fun t : ℝ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)) =
          fun t : ℝ => ∑ n ∈ Finset.range N, ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
            cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
        funext t
        exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n σ t
      rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
    exact ((hz.sub hA.continuousAt).norm.pow 2).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hX hiE
    ((hiB.add intervalIntegrable_const).add hiD) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add (hiB.add intervalIntegrable_const) hiD,
    intervalIntegral.integral_add hiB intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  have IB : ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hX]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    have : 0 < X ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have ID := integral_norm_sq_tail_le hσh hNr hX
  have hNinv : (N : ℝ) ^ (-(2 * σ)) = (N : ℝ)⁻¹ := by
    rw [show -(2 * σ) = -1 by norm_num [hσdef], Real.rpow_neg_one]
  rw [hNinv] at ID
  have hπ : 0 < π := Real.pi_pos
  have hIDp : 0 ≤ ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  -- `(σ² + X²)/N ≤ 1/4 + X`
  have hND : (σ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ)⁻¹) ≤ π / 2 * (1 / 4 + X) := by
    have h1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have h2 : X ^ 2 * (N : ℝ)⁻¹ ≤ X := by
      rw [← div_eq_mul_inv, div_le_iff₀ hNr]; nlinarith
    have h0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hs2 : σ ^ 2 = 1 / 4 := by norm_num [hσdef]
    rw [hs2]
    nlinarith
  have hD2 : 3 * (σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2 ≤
      3 * (π / 2 * (1 / 4 + X)) := by
    calc 3 * (σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2
        = 3 * ((σ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn N σ t‖ ^ 2) := by ring
      _ ≤ 3 * ((σ ^ 2 + X ^ 2) * (π / 2 * (N : ℝ)⁻¹)) := by gcongr
      _ ≤ 3 * (π / 2 * (1 / 4 + X)) := by gcongr
  simp only [smul_eq_mul, mul_one]
  have h3 : (N : ℝ) * ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ N := mul_le_of_le_one_right hNr.le IB
  have h4 : π / 2 * (1 / 4) ≤ π / 2 * X := by nlinarith
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) le_rfl) hD2) ?_
  nlinarith

/-- `(1 − η)|a|² − (1 + 1/η)|e|² ≤ |a + e|² ≤ (1 + η)|a|² + (1 + 1/η)|e|²` for `η > 0`. -/
lemma norm_add_sq_bounds (a e : ℂ) {η : ℝ} (hη : 0 < η) :
    (1 - η) * ‖a‖ ^ 2 - (1 + 1 / η) * ‖e‖ ^ 2 ≤ ‖a + e‖ ^ 2 ∧
      ‖a + e‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖e‖ ^ 2 := by
  -- `2uv ≤ ηu² + v²/η`
  have key : ∀ u v : ℝ, 2 * u * v ≤ η * u ^ 2 + 1 / η * v ^ 2 := fun u v => by
    have h := sq_nonneg (η * u - v)
    have : η * u ^ 2 + 1 / η * v ^ 2 - 2 * u * v = (η * u - v) ^ 2 / η := by
      field_simp; ring
    have : 0 ≤ (η * u - v) ^ 2 / η := div_nonneg h hη.le
    linarith
  set u := ‖a‖; set v := ‖e‖; set w := ‖a + e‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have h1 : w ≤ u + v := norm_add_le a e
  have h2 : u ≤ w + v := by
    have := norm_sub_le (a + e) e
    simp only [add_sub_cancel_right] at this
    exact this
  have hiη : 0 < 1 / η := by positivity
  constructor
  · -- `u² ≤ (1 + η) w² + (1 + 1/η) v²`, and `1/(1 + η) ≥ 1 − η`
    have hk := key w v
    have hu2 : u ^ 2 ≤ (1 + η) * w ^ 2 + (1 + 1 / η) * v ^ 2 := by nlinarith
    have hηu : 0 ≤ η ^ 2 * u ^ 2 := by positivity
    have hηv : 0 ≤ η * (1 + 1 / η) * v ^ 2 := by positivity
    nlinarith
  · have hk := key u v
    have : w ^ 2 ≤ (u + v) ^ 2 := pow_le_pow_left₀ hw h1 2
    nlinarith

/-- **Hardy–Littlewood's second moment**, with error `O(X √(log X))`: there is `C` with
`|∫_1^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`. -/
theorem integral_norm_sq_zeta_half_sub_le :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
      |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤
        C * X * Real.sqrt (Real.log X) := by
  set K : ℝ := 3 * (3 + π) with hK
  refine ⟨213 + 2 * K, fun X hX3 => ?_⟩
  have hX : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  set q := Real.sqrt L with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr hL1
  have hqq : q * q = L := Real.mul_self_sqrt (by linarith)
  set η := 1 / q with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by linarith)]; exact hq1
  have hiη : 1 / η = q := by rw [hη, one_div_one_div]
  have hηL : η * L = q := by rw [hη, ← hqq]; field_simp
  set A : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.range ⌈X⌉₊, 1 / ((n : ℂ) + 1) ^ (((1 / 2 : ℝ) : ℂ) + t * I) with hA
  have hcast : ∀ t : ℝ, (1 / 2 : ℂ) + t * I = ((1 / 2 : ℝ) : ℂ) + t * I := fun t => by
    push_cast; ring
  have hsplit : ∀ t : ℝ, riemannZeta (1 / 2 + t * I) = A t + E X t := fun t => by
    rw [E, hcast]; ring
  -- integrability
  have hcA : Continuous fun t : ℝ => ‖A t‖ ^ 2 := continuous_dirichlet (1 / 2) _
  have hiA : IntervalIntegrable (fun t : ℝ => ‖A t‖ ^ 2) volume 1 X := hcA.intervalIntegrable _ _
  have hiZ : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    have := continuousOn_norm_sq_zeta_line (1 / 2) (a := 1) (b := X) one_pos
    refine this.congr fun t _ => ?_
    simp only [hcast]
  have hiE : IntervalIntegrable (fun t : ℝ => ‖E X t‖ ^ 2) volume 1 X := by
    have : (fun t : ℝ => ‖E X t‖ ^ 2) =
        fun t : ℝ => ‖riemannZeta (1 / 2 + t * I) - A t‖ ^ 2 := by
      funext t; rw [hsplit]; ring_nf
    rw [this]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht.1).ne'
    have h1 : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) t := by fun_prop
    have h2 : ContinuousAt riemannZeta ((1 / 2 : ℂ) + t * I) := by
      rw [hcast]; exact (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
    have hz := ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) h2 h1
    have hAc : Continuous A := by
      have e : A = fun t : ℝ => ∑ n ∈ Finset.range ⌈X⌉₊,
          (((((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I)) := by
        funext t
        exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n (1 / 2) t
      rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
    exact ((hz.sub hAc.continuousAt).norm.pow 2).continuousWithinAt
  -- the two pointwise bounds, integrated
  have hup : ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 ≤
      (1 + η) * (∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2) + (1 + 1 / η) * ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hiA.const_mul _) (hiE.const_mul _)]
    refine intervalIntegral.integral_mono_on hX hiZ ((hiA.const_mul _).add (hiE.const_mul _))
      fun t _ => ?_
    rw [hsplit]; exact (norm_add_sq_bounds (A t) (E X t) hη0).2
  have hlo : (1 - η) * (∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2) -
      (1 + 1 / η) * (∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2) ≤
      ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hiA.const_mul _) (hiE.const_mul _)]
    refine intervalIntegral.integral_mono_on hX ((hiA.const_mul _).sub (hiE.const_mul _)) hiZ
      fun t _ => ?_
    rw [hsplit]; exact (norm_add_sq_bounds (A t) (E X t) hη0).1
  have hIA := abs_integral_dirichlet_half_sub_le hX
  have hIE := integral_norm_sq_E_le hX
  have hIE0 : 0 ≤ ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  rw [← hL, ← hK] at *
  rw [hiη] at hup hlo
  set IA := ∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2
  set IE := ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2
  set I := ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2
  rw [abs_le] at hIA ⊢
  have hK0 : 0 < K := by rw [hK]; have := Real.pi_pos; positivity
  -- `η · IA ≤ η (X L + 106 X) ≤ X q + 106 X`
  have hηIA : η * IA ≤ X * q + 106 * X := by
    have : η * IA ≤ η * (X * L + 106 * X) := by
      apply mul_le_mul_of_nonneg_left _ hη0.le; linarith [hIA.2]
    have h2 : η * (X * L + 106 * X) = X * (η * L) + η * (106 * X) := by ring
    rw [hηL] at h2
    have h3 : η * (106 * X) ≤ 106 * X := by nlinarith
    linarith
  have hηIA' : -(X * q + 106 * X) ≤ η * IA := by
    have : -(106 * X) ≤ η * IA := by
      have hIA0 : -(106 * X) ≤ IA := by
        have : 0 ≤ X * L := by positivity
        linarith [hIA.1]
      rcases le_or_gt 0 IA with h | h
      · have : 0 ≤ η * IA := mul_nonneg hη0.le h
        linarith
      · nlinarith
    have : 0 ≤ X * q := by positivity
    linarith
  have hEq : (1 + q) * IE ≤ (1 + q) * (K * X) := by
    apply mul_le_mul_of_nonneg_left hIE; linarith
  have hXq : X ≤ X * q := by nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- `t ↦ |ζ(1/2 + it)|²` is integrable on every interval (`1/2 + it ≠ 1`). -/
lemma intervalIntegrable_norm_sq_zeta_half (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) volume a b := by
  refine Continuous.intervalIntegrable ?_ _ _
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hne : (1 / 2 : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h1 : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + t * I) t := by fun_prop
  have h2 : ContinuousAt riemannZeta ((1 / 2 : ℂ) + t * I) :=
    (differentiableAt_riemannZeta hne).continuousAt
  exact (ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + t * I) h2 h1).norm.pow 2

/-- **Hardy–Littlewood's second moment from `0`**: there is `C` with
`|∫_0^X |ζ(1/2 + it)|² dt − X log X| ≤ C X √(log X)` for every `X ≥ 3`. -/
theorem integral_zero_norm_sq_zeta_half_sub_le :
    ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
      |(∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤
        C * X * Real.sqrt (Real.log X) := by
  obtain ⟨C, hC⟩ := integral_norm_sq_zeta_half_sub_le
  set c₀ := ∫ t in (0 : ℝ)..1, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2
  refine ⟨C + |c₀|, fun X hX3 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hsplit : ∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 =
      c₀ + ∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_norm_sq_zeta_half 0 1)
      (intervalIntegrable_norm_sq_zeta_half 1 X)).symm
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  have hq1 : 1 ≤ Real.sqrt (Real.log X) := Real.one_le_sqrt.mpr hL1
  have h1 : 1 ≤ X * Real.sqrt (Real.log X) := by nlinarith
  have hc : |c₀| ≤ |c₀| * X * Real.sqrt (Real.log X) := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg c₀)
    linarith [show |c₀| * X * Real.sqrt (Real.log X) = |c₀| * (X * Real.sqrt (Real.log X)) by ring]
  rw [hsplit]
  calc |c₀ + (∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X|
      = |c₀ + ((∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X)| := by
        rw [add_sub_assoc]
    _ ≤ |c₀| + |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| :=
        abs_add_le _ _
    _ ≤ |c₀| * X * Real.sqrt (Real.log X) + C * X * Real.sqrt (Real.log X) :=
        add_le_add hc (hC X hX3)
    _ = (C + |c₀|) * X * Real.sqrt (Real.log X) := by ring

/-- **Hardy–Littlewood (1918): `∫_0^T |ζ(1/2 + it)|² dt ∼ T log T`.** -/
theorem integral_norm_sq_zeta_half_isEquivalent :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) ~[atTop]
      fun T : ℝ => T * Real.log T := by
  obtain ⟨C, hC⟩ := integral_zero_norm_sq_zeta_half_sub_le
  refine IsLittleO.isEquivalent ?_
  refine isLittleO_iff.mpr fun c hc => ?_
  set M : ℝ := (|C| / c + 1) ^ 2
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop M] with X hX3 hXM
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log X
  set q := Real.sqrt L
  have hqq : q * q = L := Real.mul_self_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqM : |C| / c + 1 ≤ q := by
    rw [show q = Real.sqrt L from rfl]
    calc |C| / c + 1 = Real.sqrt ((|C| / c + 1) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hXM
  have hCq : |C| ≤ c * q := by
    have : |C| / c ≤ q := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hb := hC X hX3
  have hgL : 0 ≤ X * L := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgL]
  simp only [Pi.sub_apply]
  calc |(∫ t in (0 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * L|
      ≤ C * X * q := hb
    _ ≤ |C| * X * q := by
        have : C ≤ |C| := le_abs_self C
        have : 0 ≤ X * q := by positivity
        nlinarith
    _ ≤ (c * q) * X * q := by
        have : 0 ≤ X * q := by positivity
        nlinarith
    _ = c * (X * L) := by rw [← hqq]; ring

end LeanClassics.ZetaSecondMoment
