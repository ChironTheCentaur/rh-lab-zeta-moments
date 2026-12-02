/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/InghamReduction.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.Main
public import LeanClassics.ZetaFourthMoment



/-!
# Rung 1 reduction for Ingham's fourth moment (`RiemannZetaMoments.moment_isEquiv₂`)

Defines the four explicit `Prop` hypotheses for rungs 2–4:
1. `DivisorSqHarmonicAsymp` (rung 2):
   `∑_{1 ≤ n ≤ N} d(n)² / n = (1 / (4 π²)) (log N)⁴ + O((log N)³)`.
2. `DivisorDirichletMeanValue` (rung 3a):
   `∫_a^b ‖∑_{1 ≤ n ≤ N} d(n) n^{-1/2 - i t}‖² dt = (b - a) ∑_{1 ≤ n ≤ N} d(n)² / n + O(N (1 + log N)³)`.
3. `DivisorCrossTermBound` (rung 3b):
   `∫_X^{2X} Re(χ(1/2 + i t)² conj(A_{Y(X)}(t))²) dt = o(X (log X)⁴)` with `Y(X) = ⌊X / (log X)²⌋₊`.
4. `SmoothedZetaSqL2` (rung 4):
   `∫_X^{2X} ‖ζ(1/2 + i t)² - (A_{Y(X)}(t) + χ(1/2 + i t)² conj(A_{Y(X)}(t)))‖² dt = o(X (log X)⁴)`.

Proves unconditionally here:
* `norm_chi_half`: `‖χ(1/2 + i t)‖ = 1` for every real `t` (from Euler's reflection formula).
* `norm_mainApprox_sq`: `‖mainApprox X t‖² = 2 ‖divPoly (cutoff X) t‖² + 2 Re(χ(1/2 + i t)² conj(divPoly (cutoff X) t)²)`.
* `dyadic_zeta_fourth_isEquiv`: on `[X, 2X]`, `∫_X^{2X} ‖ζ(1/2 + i t)‖⁴ dt ~ (1 / (2 π²)) X (log X)⁴`.
* `moment_isEquiv₂_of_hypotheses_aux`: dyadic telescoping against the exact antiderivative of `(log t)⁴`
  yields `RiemannZetaMoments.moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4`.
-/

@[expose] public section

open Complex Filter Real Set MeasureTheory
open scoped Asymptotics Nat

noncomputable section

namespace InghamR1

/-- Length cutoff `Y(X) = ⌊X / (log X)²⌋₊` on the dyadic interval `[X, 2X]`. -/
def cutoff (X : ℝ) : ℕ := ⌊X / Real.log X ^ 2⌋₊

/-- Divisor Dirichlet polynomial `A_N(t) = ∑_{1 ≤ n ≤ N} d(n) n^{-1/2 - i t}`. -/
def divPoly (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + I * t)

/-- Functional-equation factor `χ(s) = 2 (2π)^{s - 1} Γ(1 - s) cos(π(1 - s)/2)`. -/
def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Complex.Gamma (1 - s) * Complex.cos (π * (1 - s) / 2)

/-- Critical-line main model `A_{Y(X)}(t) + χ(1/2 + i t)² conj(A_{Y(X)}(t))` on `[X, 2X]`. -/
def mainApprox (X t : ℝ) : ℂ :=
  divPoly (cutoff X) t + chi (1 / 2 + I * t) ^ 2 * starRingEnd ℂ (divPoly (cutoff X) t)

/-- **Rung 2 target**: `∑_{1 ≤ n ≤ N} d(n)² / n = (1 / (4 π²)) (log N)⁴ + O((log N)³)`. -/
def DivisorSqHarmonicAsymp : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
      (1 / (4 * π ^ 2)) * Real.log N ^ 4| ≤ C * Real.log N ^ 3

/-- **Rung 3a target**: Montgomery–Vaughan mean value for `divPoly N` on `[a, b]`. -/
def DivisorDirichletMeanValue : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a b : ℝ), 1 ≤ N → a ≤ b →
    |(∫ t in a..b, ‖divPoly N t‖ ^ 2) -
      (b - a) * ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n| ≤
        C * N * (1 + Real.log N) ^ 3

/-- **Rung 3b target**: oscillatory cross-term integral on `[X, 2X]` is `o(X (log X)⁴)`. -/
def DivisorCrossTermBound : Prop :=
  (fun X : ℝ => ∫ t in X..(2 * X),
      (chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (divPoly (cutoff X) t)) ^ 2).re)
    =o[atTop] fun X : ℝ => X * Real.log X ^ 4

/-- **Rung 4 target**: `L²([X, 2X])` error of the smoothed approximate functional equation. -/
def SmoothedZetaSqL2 : Prop :=
  (fun X : ℝ => ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2)
    =o[atTop] fun X : ℝ => X * Real.log X ^ 4

/-! ### Unimodularity of `χ` on the critical line -/

lemma norm_Gamma_half_sub_sq (t : ℝ) :
    ‖Complex.Gamma (1 / 2 - I * t)‖ ^ 2 = π / Real.cosh (π * t) := by
  set z : ℂ := 1 / 2 - I * t
  have hconj : starRingEnd ℂ z = 1 - z := by
    simp only [z, map_sub, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  rw [← hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hrefl
  have hsin : Complex.sin (π * z) = (Real.cosh (π * t) : ℂ) := by
    have hpz : (π : ℂ) * z = (π / 2 : ℂ) - ((π * t : ℝ) : ℂ) * I := by
      simp only [z]; push_cast; ring
    rw [hpz, Complex.sin_pi_div_two_sub, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  rw [hsin, ← Complex.ofReal_div] at hrefl
  exact Complex.ofReal_inj.mp hrefl

lemma two_mul_norm_cos_half_sub_sq (t : ℝ) :
    2 * ‖Complex.cos (π * (1 / 2 - I * t) / 2)‖ ^ 2 = Real.cosh (π * t) := by
  set w : ℂ := π * (1 / 2 - I * t) / 2
  have hw_add : w + starRingEnd ℂ w = π / 2 := by
    simp only [w, map_div₀, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  have hw_sub : w - starRingEnd ℂ w = -(((π * t : ℝ) : ℂ) * I) := by
    simp only [w, map_div₀, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  have hprod : ((2 * ‖Complex.cos w‖ ^ 2 : ℝ) : ℂ) =
      Complex.cos (w + starRingEnd ℂ w) + Complex.cos (w - starRingEnd ℂ w) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, ← Complex.cos_conj]
    rw [Complex.cos_add, Complex.cos_sub]
    ring
  rw [hw_add, hw_sub, Complex.cos_pi_div_two, zero_add, Complex.cos_neg,
    Complex.cos_mul_I, ← Complex.ofReal_cosh] at hprod
  exact Complex.ofReal_inj.mp hprod

/-- `‖χ(1/2 + i t)‖ = 1` for every real `t`. -/
theorem norm_chi_half (t : ℝ) : ‖chi (1 / 2 + I * t)‖ = 1 := by
  have hsq : ‖chi (1 / 2 + I * t)‖ ^ 2 = 1 := by
    unfold chi
    have h1 : (1 : ℂ) - (1 / 2 + I * t) = 1 / 2 - I * t := by ring
    have h2 : (1 / 2 + I * t : ℂ) - 1 = -(1 / 2 : ℂ) + I * t := by ring
    rw [h1, h2]
    have hpow : ‖(2 * (π : ℂ)) ^ (-(1 / 2 : ℂ) + I * t)‖ ^ 2 = (2 * π)⁻¹ := by
      have h2pi : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hre : (-(1 / 2 : ℂ) + I * t).re = -(1 / 2 : ℝ) := by simp
      rw [hre, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, Complex.norm_ofNat, hpow,
      norm_Gamma_half_sub_sq]
    have hcos := two_mul_norm_cos_half_sub_sq t
    have hcosh : Real.cosh (π * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hcos' : ‖Complex.cos (π * (1 / 2 - I * t) / 2)‖ ^ 2 = Real.cosh (π * t) / 2 := by
      linarith
    rw [hcos']
    field_simp
  nlinarith [norm_nonneg (chi (1 / 2 + I * t))]

/-- Algebraic expansion `‖a + u conj a‖² = 2 ‖a‖² + 2 Re(u (conj a)²)` when `‖u‖ = 1`. -/
lemma norm_sq_add_unit_mul_conj (a u : ℂ) (hu : ‖u‖ = 1) :
    ‖a + u * starRingEnd ℂ a‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * (u * (starRingEnd ℂ a) ^ 2).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, hu, one_mul, Complex.norm_conj]
  have h : (a * (starRingEnd ℂ) (u * (starRingEnd ℂ) a)).re =
      (u * (starRingEnd ℂ a) ^ 2).re := by
    have hconj : starRingEnd ℂ (a * (starRingEnd ℂ) (u * (starRingEnd ℂ) a)) =
        u * (starRingEnd ℂ a) ^ 2 := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [← Complex.conj_re (a * _), hconj]
  rw [h]
  ring

lemma norm_mainApprox_sq (X t : ℝ) :
    ‖mainApprox X t‖ ^ 2 =
      2 * ‖divPoly (cutoff X) t‖ ^ 2 +
        2 * (chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (divPoly (cutoff X) t)) ^ 2).re := by
  unfold mainApprox
  apply norm_sq_add_unit_mul_conj
  rw [norm_pow, norm_chi_half, one_pow]

/-! ### Continuity and interval integrability -/

lemma continuous_divPoly (N : ℕ) : Continuous (divPoly N) := by
  unfold divPoly
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  refine continuous_const.div ?_ (fun t => cpow_ne_zero_iff.mpr (Or.inl hnc))
  exact Continuous.const_cpow (by fun_prop) (Or.inl hnc)

lemma continuous_chi_half : Continuous (fun t : ℝ => chi (1 / 2 + I * t)) := by
  unfold chi
  refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) ?_
  · have h2pi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact Continuous.const_cpow (by fun_prop) (Or.inl h2pi)
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ∀ m : ℕ, (1 : ℂ) - (1 / 2 + I * t) ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hg : ContinuousAt Complex.Gamma ((1 : ℂ) - (1 / 2 + I * t)) :=
      (Complex.differentiableAt_Gamma _ h1).continuousAt
    have hf : ContinuousAt (fun t : ℝ => (1 : ℂ) - (1 / 2 + I * t)) t := by fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun t : ℝ => (1 : ℂ) - (1 / 2 + I * t)) hg hf
  · fun_prop

lemma continuous_mainApprox (X : ℝ) : Continuous (mainApprox X) := by
  unfold mainApprox
  exact (continuous_divPoly _).add
    ((continuous_chi_half.pow 2).mul (Complex.continuous_conj.comp (continuous_divPoly _)))

lemma continuous_zeta_half : Continuous (fun t : ℝ => riemannZeta (1 / 2 + I * t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hne : (1 / 2 : ℂ) + I * t ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hg : ContinuousAt riemannZeta ((1 / 2 : ℂ) + I * t) :=
    (differentiableAt_riemannZeta hne).continuousAt
  have hf : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + I * t) t := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 : ℂ) + I * t) hg hf

/-! ### Cutoff logarithm and dyadic block equivalence -/

lemma cutoff_bounds {X : ℝ} (hX : Real.exp 16 ≤ X) :
    2 ≤ cutoff X ∧ X / (2 * Real.log X ^ 2) ≤ (cutoff X : ℝ) ∧
      (cutoff X : ℝ) ≤ X / Real.log X ^ 2 := by
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  set u := Real.log X with hu_def
  have hu16 : 16 ≤ u := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hu_pos : 0 < u := by linarith
  have hexp_half : 1 + (u / 2) + (u / 2) ^ 2 / 2 ≤ Real.exp (u / 2) :=
    Real.quadratic_le_exp_of_nonneg (by positivity)
  have hexp_sq : (Real.exp (u / 2)) ^ 2 = X := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * (u / 2) = u := by push_cast; ring
    rw [this, hu_def, Real.exp_log hXpos]
  have h4u2 : 4 * u ^ 2 ≤ X := by
    have hsub : u ^ 2 / 8 ≤ 1 + (u / 2) + (u / 2) ^ 2 / 2 := by nlinarith
    have hsq : (u ^ 2 / 8) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hsub.trans hexp_half) 2
    rw [hexp_sq] at hsq
    have hu2_256 : 256 ≤ u ^ 2 := by nlinarith
    have hu4 : 4 * u ^ 2 ≤ (u ^ 2 / 8) ^ 2 := by
      have : (u ^ 2 / 8) ^ 2 = u ^ 2 * (u ^ 2 / 64) := by ring
      rw [this]
      nlinarith
    exact hu4.trans hsq
  have hdiv4 : 4 ≤ X / u ^ 2 := (le_div_iff₀ (by positivity)).mpr h4u2
  have hfl_le : (cutoff X : ℝ) ≤ X / u ^ 2 := Nat.floor_le (by positivity)
  have hfl_gt : X / u ^ 2 - 1 < (cutoff X : ℝ) := by
    have h1 : X / u ^ 2 < (cutoff X : ℝ) + 1 := by
      unfold cutoff
      rw [← hu_def]
      exact Nat.lt_floor_add_one (X / u ^ 2)
    linarith
  refine ⟨?_, ?_, hfl_le⟩
  · have : (2 : ℝ) < (cutoff X : ℝ) := by linarith
    exact_mod_cast (show 2 ≤ cutoff X by
      by_contra hlt
      have hle1 : (cutoff X : ℝ) ≤ 1 := by exact_mod_cast (show cutoff X ≤ 1 by omega)
      linarith)
  · have : X / (2 * u ^ 2) ≤ X / u ^ 2 - 1 := by
      have : X / u ^ 2 - X / (2 * u ^ 2) = (X / u ^ 2) / 2 := by field_simp; ring
      linarith
    linarith

lemma log_cutoff_isEquiv : (fun X : ℝ => Real.log (cutoff X : ℝ)) ~[atTop] Real.log := by
  refine Asymptotics.IsLittleO.isEquivalent ?_
  have h_const : (fun _ : ℝ => Real.log 2) =o[atTop] Real.log :=
    Asymptotics.isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  have h_ll : (fun X : ℝ => Real.log (Real.log X)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h_rhs : (fun X : ℝ => Real.log 2 + 2 * Real.log (Real.log X)) =o[atTop] Real.log :=
    h_const.add (h_ll.const_mul_left 2)
  refine Asymptotics.IsBigO.trans_isLittleO ?_ h_rhs
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  obtain ⟨hY2, hY_lo, hY_hi⟩ := cutoff_bounds hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  have hu16 : 16 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hu_pos : 0 < Real.log X := by linarith
  have hY_pos : (0 : ℝ) < (cutoff X : ℝ) := by
    have : (2 : ℝ) ≤ (cutoff X : ℝ) := by exact_mod_cast hY2
    linarith
  have hY_le_X : (cutoff X : ℝ) ≤ X :=
    hY_hi.trans (div_le_self hXpos.le (by nlinarith))
  have hlog_hi : Real.log (cutoff X : ℝ) ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  have hlog_lo : Real.log X - (Real.log 2 + 2 * Real.log (Real.log X)) ≤
      Real.log (cutoff X : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_lo
    rw [Real.log_div hXpos.ne' (by positivity),
      Real.log_mul two_ne_zero (pow_ne_zero 2 hu_pos.ne'), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hnn : 0 ≤ Real.log 2 + 2 * Real.log (Real.log X) := by
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs, one_mul, abs_of_nonneg hnn]
  rw [abs_le]
  constructor <;> linarith

lemma log_cutoff_pow4_isEquiv :
    (fun X : ℝ => Real.log (cutoff X : ℝ) ^ 4) ~[atTop] fun X : ℝ => Real.log X ^ 4 := by
  have h2 := log_cutoff_isEquiv.mul log_cutoff_isEquiv
  have h4 := h2.mul h2
  refine (h4.congr_left (Eventually.of_forall fun X => ?_)).congr_right
    (Eventually.of_forall fun X => ?_)
  · simp only [Pi.mul_apply]; ring
  · simp only [Pi.mul_apply]; ring

lemma isLittleO_log_pow3_pow4 :
    (fun X : ℝ => X * Real.log X ^ 3) =o[atTop] fun X : ℝ => X * Real.log X ^ 4 := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / ε + 1)] with X hX1 hL
  have hX0 : 0 ≤ X := by linarith
  have hLpos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hL
  have hεL : 1 ≤ ε * Real.log X := by
    have : 1 / ε ≤ Real.log X := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc X * Real.log X ^ 3 = 1 * (X * Real.log X ^ 3) := (one_mul _).symm
    _ ≤ (ε * Real.log X) * (X * Real.log X ^ 3) :=
        mul_le_mul_of_nonneg_right hεL (by positivity)
    _ = ε * (X * Real.log X ^ 4) := by ring

lemma mainApprox_dyadic_isEquiv
    (h_div : DivisorSqHarmonicAsymp)
    (h_mv : DivisorDirichletMeanValue)
    (h_cross : DivisorCrossTermBound) :
    (fun X : ℝ => ∫ t in X..(2 * X), ‖mainApprox X t‖ ^ 2) ~[atTop]
      fun X : ℝ => (1 / (2 * π ^ 2)) * (X * Real.log X ^ 4) := by
  obtain ⟨Cd, hCd0, hCd⟩ := h_div
  obtain ⟨Cm, hCm0, hCm⟩ := h_mv
  set c2 : ℝ := 1 / (2 * π ^ 2)
  have hc2_pos : 0 < c2 := by positivity
  have h_diag_sum : (fun X : ℝ => 2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
      ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n)) ~[atTop]
      fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
    have h_main : (fun X : ℝ => 2 * (X * ((1 / (4 * π ^ 2)) * Real.log (cutoff X : ℝ) ^ 4)))
        ~[atTop] fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
      have h1 := (Asymptotics.IsEquivalent.refl (u := fun X : ℝ => c2 * X) (l := atTop)).mul
        log_cutoff_pow4_isEquiv
      refine (h1.congr_left (Eventually.of_forall fun X => ?_)).congr_right
        (Eventually.of_forall fun X => ?_)
      · simp only [Pi.mul_apply, c2]; ring
      · simp only [Pi.mul_apply]; ring
    have h_err : (fun X : ℝ =>
        2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X), ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
          2 * (X * ((1 / (4 * π ^ 2)) * Real.log (cutoff X : ℝ) ^ 4))) =o[atTop]
        fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
      have h_b : (fun X : ℝ =>
          2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X), ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
            2 * (X * ((1 / (4 * π ^ 2)) * Real.log (cutoff X : ℝ) ^ 4))) =O[atTop]
          fun X : ℝ => X * Real.log X ^ 3 := by
        refine Asymptotics.IsBigO.of_bound (2 * Cd) ?_
        filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
        obtain ⟨hY2, -, hY_hi⟩ := cutoff_bounds hX
        have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
        have hu16 : 16 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr hX
        have hY_pos : (0 : ℝ) < (cutoff X : ℝ) := by
          have : (2 : ℝ) ≤ (cutoff X : ℝ) := by exact_mod_cast hY2
          linarith
        have hY_le_X : (cutoff X : ℝ) ≤ X :=
          hY_hi.trans (div_le_self hXpos.le (by nlinarith))
        have hlogY : Real.log (cutoff X : ℝ) ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
        have hlogY0 : 0 ≤ Real.log (cutoff X : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ cutoff X by omega))
        have hd := hCd (cutoff X) hY2
        have hpow : Real.log (cutoff X : ℝ) ^ 3 ≤ Real.log X ^ 3 :=
          pow_le_pow_left₀ hlogY0 hlogY 3
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        have heq : 2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
            2 * (X * ((1 / (4 * π ^ 2)) * Real.log (cutoff X : ℝ) ^ 4)) =
            2 * X * ((∑ n ∈ Finset.Icc 1 (cutoff X),
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) -
              (1 / (4 * π ^ 2)) * Real.log (cutoff X : ℝ) ^ 4) := by ring
        rw [heq, abs_mul, abs_of_pos (by positivity)]
        calc 2 * X * |_ - _| ≤ 2 * X * (Cd * Real.log (cutoff X : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ 2 * X * (Cd * Real.log X ^ 3) := by gcongr
          _ = 2 * Cd * (X * Real.log X ^ 3) := by ring
      exact (h_b.trans_isLittleO isLittleO_log_pow3_pow4).const_mul_right hc2_pos.ne'
    exact (Asymptotics.IsLittleO.isEquivalent (h_err.trans_isEquivalent h_main.symm)).trans h_main
  have h_mv_err : (fun X : ℝ => 2 * (∫ t in X..(2 * X), ‖divPoly (cutoff X) t‖ ^ 2) -
      2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n)) =o[atTop]
      fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
    have h_b : (fun X : ℝ => 2 * (∫ t in X..(2 * X), ‖divPoly (cutoff X) t‖ ^ 2) -
        2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
          ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n)) =O[atTop]
        fun X : ℝ => X * Real.log X ^ 3 := by
      refine Asymptotics.IsBigO.of_bound (16 * Cm) ?_
      filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
      obtain ⟨hY2, -, hY_hi⟩ := cutoff_bounds hX
      have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
      have hu16 : 16 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr hX
      have hY1 : 1 ≤ cutoff X := by omega
      have hY_pos : (0 : ℝ) < (cutoff X : ℝ) := by exact_mod_cast hY1
      have hY_le_X : (cutoff X : ℝ) ≤ X :=
        hY_hi.trans (div_le_self hXpos.le (by nlinarith))
      have hlogY : 1 + Real.log (cutoff X : ℝ) ≤ 2 * Real.log X := by
        have := Real.log_le_log hY_pos hY_le_X
        linarith
      have h1logY0 : 0 ≤ 1 + Real.log (cutoff X : ℝ) := by
        have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ cutoff X)
        linarith
      have hm := hCm (cutoff X) X (2 * X) hY1 (by linarith)
      rw [show 2 * X - X = X by ring] at hm
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have heq : 2 * (∫ t in X..(2 * X), ‖divPoly (cutoff X) t‖ ^ 2) -
          2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
            ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) =
          2 * ((∫ t in X..(2 * X), ‖divPoly (cutoff X) t‖ ^ 2) -
            X * ∑ n ∈ Finset.Icc 1 (cutoff X),
              ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpow : (1 + Real.log (cutoff X : ℝ)) ^ 3 ≤ (2 * Real.log X) ^ 3 :=
        pow_le_pow_left₀ h1logY0 hlogY 3
      calc 2 * |_ - _| ≤ 2 * (Cm * (cutoff X : ℝ) * (1 + Real.log (cutoff X : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hm (by norm_num)
        _ ≤ 2 * (Cm * (X / Real.log X ^ 2) * (2 * Real.log X) ^ 3) := by
            gcongr
        _ = 16 * Cm * X * Real.log X := by
            have : Real.log X ≠ 0 := by linarith
            field_simp; ring
        _ = (16 * Cm * X) * Real.log X := by ring
        _ ≤ (16 * Cm * X) * Real.log X ^ 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : 1 ≤ Real.log X ^ 2 := by nlinarith
            nlinarith
        _ = 16 * Cm * (X * Real.log X ^ 3) := by ring
    exact (h_b.trans_isLittleO isLittleO_log_pow3_pow4).const_mul_right hc2_pos.ne'
  have h_cross2 : (fun X : ℝ => 2 * ∫ t in X..(2 * X),
      (chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (divPoly (cutoff X) t)) ^ 2).re) =o[atTop]
      fun X : ℝ => c2 * (X * Real.log X ^ 4) :=
    (h_cross.const_mul_left 2).const_mul_right hc2_pos.ne'
  have h_comb : ((fun X : ℝ => ∫ t in X..(2 * X), ‖mainApprox X t‖ ^ 2) -
      fun X : ℝ => 2 * (X * ∑ n ∈ Finset.Icc 1 (cutoff X),
        ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n)) =o[atTop]
      fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
    refine (h_mv_err.add h_cross2).congr' ?_ EventuallyEq.rfl
    filter_upwards with X
    simp only [Pi.sub_apply]
    have hi1 : IntervalIntegrable (fun t => ‖divPoly (cutoff X) t‖ ^ 2) volume X (2 * X) :=
      ((continuous_divPoly _).norm.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t => (chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (divPoly (cutoff X) t)) ^ 2).re)
        volume X (2 * X) := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Complex.continuous_re.comp
        ((continuous_chi_half.pow 2).mul ((Complex.continuous_conj.comp (continuous_divPoly _)).pow 2))
    have h_int : (∫ t in X..(2 * X), ‖mainApprox X t‖ ^ 2) =
        2 * (∫ t in X..(2 * X), ‖divPoly (cutoff X) t‖ ^ 2) +
          2 * ∫ t in X..(2 * X),
            (chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (divPoly (cutoff X) t)) ^ 2).re := by
      simp_rw [norm_mainApprox_sq]
      rw [intervalIntegral.integral_add (hi1.const_mul 2) (hi2.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h_int]
    ring
  exact (Asymptotics.IsLittleO.isEquivalent
    (h_comb.trans_isEquivalent h_diag_sum.symm)).trans h_diag_sum

/-- On `[X, 2X]`, `∫_X^{2X} ‖ζ(1/2 + i t)‖⁴ dt ~ (1 / (2 π²)) X (log X)⁴` under the four hypotheses. -/
theorem dyadic_zeta_fourth_isEquiv
    (h_div : DivisorSqHarmonicAsymp)
    (h_mv : DivisorDirichletMeanValue)
    (h_cross : DivisorCrossTermBound)
    (h_afe : SmoothedZetaSqL2) :
    (fun X : ℝ => ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) ~[atTop]
      fun X : ℝ => (1 / (2 * π ^ 2)) * (X * Real.log X ^ 4) := by
  have hM := mainApprox_dyadic_isEquiv h_div h_mv h_cross
  set c2 : ℝ := 1 / (2 * π ^ 2)
  have hc2_pos : 0 < c2 := by positivity
  have h_afe' : (fun X : ℝ => ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2)
      =o[atTop] fun X : ℝ => c2 * (X * Real.log X ^ 4) :=
    h_afe.const_mul_right hc2_pos.ne'
  refine Asymptotics.IsLittleO.isEquivalent ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set δ : ℝ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le : δ ≤ ε / 4 := min_le_left _ _
  have h_err_bound := h_afe'.bound (show 0 < δ / (1 + 1 / δ) by positivity)
  have hM_bound := hM.isLittleO.bound hδ_pos
  filter_upwards [eventually_ge_atTop (2 : ℝ), h_err_bound, hM_bound] with X hX2 hE hMb
  have hXpos : 0 < X := by linarith
  have hXX : X ≤ 2 * X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  set G : ℝ := c2 * (X * Real.log X ^ 4)
  have hG_pos : 0 < G := by positivity
  set IM : ℝ := ∫ t in X..(2 * X), ‖mainApprox X t‖ ^ 2
  set IE : ℝ := ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2
  set IZ : ℝ := ∫ t in X..(2 * X), ‖riemannZeta (1 / 2 + I * t)‖ ^ 4
  have hIE_nn : 0 ≤ IE := intervalIntegral.integral_nonneg hXX fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hIE_nn, Real.norm_of_nonneg hG_pos.le] at hE
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hG_pos.le] at hMb
  change |IM - G| ≤ δ * G at hMb
  have hiM : IntervalIntegrable (fun t => ‖mainApprox X t‖ ^ 2) volume X (2 * X) :=
    ((continuous_mainApprox X).norm.pow 2).intervalIntegrable _ _
  have hiE : IntervalIntegrable
      (fun t => ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2) volume X (2 * X) :=
    (((continuous_zeta_half.pow 2).sub (continuous_mainApprox X)).norm.pow 2).intervalIntegrable _ _
  have hiZ : IntervalIntegrable (fun t => ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) volume X (2 * X) :=
    (continuous_zeta_half.norm.pow 4).intervalIntegrable _ _
  have hpt : ∀ t : ℝ, (1 - δ) * ‖mainApprox X t‖ ^ 2 -
      (1 + 1 / δ) * ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2 ≤
        ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ∧
      ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ≤ (1 + δ) * ‖mainApprox X t‖ ^ 2 +
        (1 + 1 / δ) * ‖riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t‖ ^ 2 := by
    intro t
    have hb := LeanClassics.ZetaSecondMoment.norm_add_sq_bounds (mainApprox X t)
      (riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t) hδ_pos
    have hsum : mainApprox X t + (riemannZeta (1 / 2 + I * t) ^ 2 - mainApprox X t) =
        riemannZeta (1 / 2 + I * t) ^ 2 := by ring
    have h4 : ‖riemannZeta (1 / 2 + I * t) ^ 2‖ ^ 2 = ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 := by
      rw [norm_pow, ← pow_mul]
    rwa [hsum, h4] at hb
  have hlo : (1 - δ) * IM - (1 + 1 / δ) * IE ≤ IZ := by
    have hmono := intervalIntegral.integral_mono_on hXX
      ((hiM.const_mul (1 - δ)).sub (hiE.const_mul (1 + 1 / δ))) hiZ fun t _ => (hpt t).1
    rwa [intervalIntegral.integral_sub (hiM.const_mul _) (hiE.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hhi : IZ ≤ (1 + δ) * IM + (1 + 1 / δ) * IE := by
    have hmono := intervalIntegral.integral_mono_on hXX hiZ
      ((hiM.const_mul (1 + δ)).add (hiE.const_mul (1 + 1 / δ))) fun t _ => (hpt t).2
    rwa [intervalIntegral.integral_add (hiM.const_mul _) (hiE.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hIE_small : (1 + 1 / δ) * IE ≤ δ * G := by
    have hpos1 : 0 < 1 + 1 / δ := by positivity
    calc (1 + 1 / δ) * IE ≤ (1 + 1 / δ) * (δ / (1 + 1 / δ) * G) :=
          mul_le_mul_of_nonneg_left hE hpos1.le
      _ = δ * G := by field_simp
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hG_pos.le]
  change |IZ - G| ≤ ε * G
  rw [abs_le] at hMb ⊢
  have hIM_hi : IM ≤ 2 * G := by nlinarith [hMb.2]
  have hδIM : δ * IM ≤ 2 * δ * G := by nlinarith
  constructor <;> nlinarith

/-! ### Dyadic telescoping from `[X, 2X]` to `[0, T]` -/

/-- Antiderivative of `(log t)⁴` on `(0, ∞)`. -/
def log4Prim (t : ℝ) : ℝ :=
  t * (Real.log t ^ 4 - 4 * Real.log t ^ 3 + 12 * Real.log t ^ 2 - 24 * Real.log t + 24)

lemma hasDerivAt_log4Prim {t : ℝ} (ht : 0 < t) :
    HasDerivAt log4Prim (Real.log t ^ 4) t := by
  have hl : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hpoly : HasDerivAt
      (fun x : ℝ => Real.log x ^ 4 - 4 * Real.log x ^ 3 + 12 * Real.log x ^ 2 -
        24 * Real.log x + 24)
      ((4 : ℕ) * Real.log t ^ (4 - 1) * t⁻¹ -
        4 * ((3 : ℕ) * Real.log t ^ (3 - 1) * t⁻¹) +
        12 * ((2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹) - 24 * t⁻¹) t := by
    have hp4 := hl.pow 4
    have hp3 := (hl.pow 3).const_mul 4
    have hp2 := (hl.pow 2).const_mul 12
    have hp1 := hl.const_mul 24
    convert (((hp4.sub hp3).add hp2).sub hp1).add_const 24 using 1
  convert (hasDerivAt_id t).mul hpoly using 1
  · funext x
    simp only [log4Prim, id, Pi.mul_apply]
  · simp only [id, Nat.cast_ofNat]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    ring

lemma integral_log_pow4 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, Real.log t ^ 4 = log4Prim b - log4Prim a := by
  have hcont : ContinuousOn (fun t : ℝ => Real.log t ^ 4) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha hx.1).ne').pow 4
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) hcont.intervalIntegrable
  rw [uIcc_of_le hab] at hx
  exact hasDerivAt_log4Prim (lt_of_lt_of_le ha hx.1)

lemma dyadic_log_pow4_sub_isLittleO :
    (fun X : ℝ => (∫ t in X..(2 * X), Real.log t ^ 4) - X * Real.log X ^ 4) =o[atTop]
      fun X : ℝ => X * Real.log X ^ 4 := by
  refine Asymptotics.IsBigO.trans_isLittleO ?_ isLittleO_log_pow3_pow4
  refine Asymptotics.IsBigO.of_bound 64 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hL1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hXX : X ≤ 2 * X := by linarith
  have hcont : IntervalIntegrable (fun t : ℝ => Real.log t ^ 4) volume X (2 * X) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hXX]
    exact (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hXpos ht.1).ne').pow 4
  have hlo : X * Real.log X ^ 4 ≤ ∫ t in X..(2 * X), Real.log t ^ 4 := by
    have hm := intervalIntegral.integral_mono_on hXX intervalIntegrable_const hcont fun t ht =>
      pow_le_pow_left₀ (by linarith) (Real.log_le_log hXpos ht.1) 4
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * X - X = X by ring] at hm
    exact hm
  have hhi : (∫ t in X..(2 * X), Real.log t ^ 4) ≤ X * (Real.log X + 1) ^ 4 := by
    have hm := intervalIntegral.integral_mono_on hXX hcont intervalIntegrable_const fun t ht => by
      have hlt : Real.log t ≤ Real.log X + 1 := by
        calc Real.log t ≤ Real.log (2 * X) := Real.log_le_log (lt_of_lt_of_le hXpos ht.1) ht.2
          _ = Real.log 2 + Real.log X := Real.log_mul two_ne_zero hXpos.ne'
          _ ≤ Real.log X + 1 := by linarith [Real.log_two_lt_d9]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.exp_one_gt_d9, ht.1])) hlt 4
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * X - X = X by ring] at hm
    exact hm
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
  have hexp4 : (Real.log X + 1) ^ 4 - Real.log X ^ 4 =
      4 * Real.log X ^ 3 + 6 * Real.log X ^ 2 + 4 * Real.log X + 1 := by ring
  have h1L2 : 1 ≤ Real.log X ^ 2 := one_le_pow₀ hL1
  have hLL2 : Real.log X ≤ Real.log X ^ 2 := by nlinarith
  have hL2 : Real.log X ^ 2 ≤ Real.log X ^ 3 := by nlinarith
  have hdiff : (Real.log X + 1) ^ 4 - Real.log X ^ 4 ≤ 64 * Real.log X ^ 3 := by
    rw [hexp4]; linarith
  nlinarith

lemma exists_dyadic_halving_nat :
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, (n : ℝ) ≤ r → r < (n : ℝ) + 1 →
      ∃ K : ℕ, 1 ≤ r / (2 : ℝ) ^ K ∧ r / (2 : ℝ) ^ K < 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 r hlo hhi
    rcases lt_or_ge n 2 with hn2 | hn2
    · have hneq : n = 1 := by omega
      subst hneq
      refine ⟨0, ?_, ?_⟩ <;> simp at hlo hhi ⊢ <;> linarith
    · set m : ℕ := n / 2
      have hm_lt : m < n := Nat.div_lt_self (by omega) (by norm_num)
      have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by norm_num)).mpr hn2
      have hmr_lo : (m : ℝ) ≤ r / 2 := by
        have : 2 * (m : ℝ) ≤ (n : ℝ) := by
          have : 2 * m ≤ n := by omega
          exact_mod_cast this
        linarith
      have hmr_hi : r / 2 < (m : ℝ) + 1 := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by
          have : n ≤ 2 * m + 1 := by omega
          exact_mod_cast this
        linarith
      obtain ⟨K', hK1, hK2⟩ := ih m hm_lt hm1 (r / 2) hmr_lo hmr_hi
      refine ⟨K' + 1, ?_, ?_⟩
      · rwa [pow_succ', ← div_div]
      · rwa [pow_succ', ← div_div]

lemma exists_dyadic_halving {X₀ T : ℝ} (hX₀ : 0 < X₀) (hT : X₀ ≤ T) :
    ∃ K : ℕ, X₀ ≤ T / (2 : ℝ) ^ K ∧ T / (2 : ℝ) ^ K < 2 * X₀ := by
  set r : ℝ := T / X₀
  have hr1 : 1 ≤ r := (one_le_div hX₀).mpr hT
  set n : ℕ := ⌊r⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hr1)
  obtain ⟨K, h1, h2⟩ := exists_dyadic_halving_nat n hn1 r (Nat.floor_le (by positivity))
    (Nat.lt_floor_add_one r)
  refine ⟨K, ?_, ?_⟩
  · have : 1 ≤ (T / (2 : ℝ) ^ K) / X₀ := by
      simpa [r, div_right_comm] using h1
    exact (one_le_div hX₀).mp this
  · have : (T / (2 : ℝ) ^ K) / X₀ < 2 := by
      simpa [r, div_right_comm] using h2
    exact (div_lt_iff₀ hX₀).mp this

lemma sum_half_pow_eq (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma dyadic_telescope {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b) (m : ℕ) :
    ∫ t in (T / (2 : ℝ) ^ m)..T, g t =
      ∑ k ∈ Finset.range m,
        ∫ t in (T / (2 : ℝ) ^ (k + 1))..(2 * (T / (2 : ℝ) ^ (k + 1))), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha_pos : 0 < T / (2 : ℝ) ^ (m + 1) := by positivity
    have hb_eq : 2 * (T / (2 : ℝ) ^ (m + 1)) = T / (2 : ℝ) ^ m := by
      rw [pow_succ']
      field_simp
    have hab1 : T / (2 : ℝ) ^ (m + 1) ≤ T / (2 : ℝ) ^ m := by linarith
    have hab2 : T / (2 : ℝ) ^ m ≤ T := div_le_self hT.le (one_le_pow₀ (by norm_num))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hg _ _ ha_pos hab1) (hg _ _ (by positivity) hab2)).symm
    rw [hsplit, Finset.sum_range_succ, ← ih, hb_eq]
    ring

/-- Full `[0, T]` integral asymptotic under the four hypotheses. -/
theorem integral_zero_zeta_fourth_isEquiv
    (h_div : DivisorSqHarmonicAsymp)
    (h_mv : DivisorDirichletMeanValue)
    (h_cross : DivisorCrossTermBound)
    (h_afe : SmoothedZetaSqL2) :
    (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) ~[atTop]
      fun T : ℝ => (1 / (2 * π ^ 2)) * (T * Real.log T ^ 4) := by
  set c2 : ℝ := 1 / (2 * π ^ 2)
  have hc2_pos : 0 < c2 := by positivity
  set f : ℝ → ℝ := fun t => ‖riemannZeta (1 / 2 + I * t)‖ ^ 4
  have hf_cont : Continuous f := continuous_zeta_half.norm.pow 4
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => by positivity
  have h_dyadic_f := dyadic_zeta_fourth_isEquiv h_div h_mv h_cross h_afe
  have h_block_diff : (fun X : ℝ =>
      (∫ t in X..(2 * X), f t) - ∫ t in X..(2 * X), c2 * Real.log t ^ 4) =o[atTop]
      fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
    have h1 : (fun X : ℝ => (∫ t in X..(2 * X), f t) - c2 * (X * Real.log X ^ 4)) =o[atTop]
        fun X : ℝ => c2 * (X * Real.log X ^ 4) := h_dyadic_f.isLittleO
    have h2 : (fun X : ℝ => (∫ t in X..(2 * X), c2 * Real.log t ^ 4) -
        c2 * (X * Real.log X ^ 4)) =o[atTop] fun X : ℝ => c2 * (X * Real.log X ^ 4) := by
      refine ((dyadic_log_pow4_sub_isLittleO.const_mul_left c2).const_mul_right hc2_pos.ne').congr'
        ?_ EventuallyEq.rfl
      filter_upwards with X
      rw [intervalIntegral.integral_const_mul]
      ring
    refine (h1.sub h2).congr' ?_ EventuallyEq.rfl
    filter_upwards with X
    change (((∫ t in X..(2 * X), f t) - c2 * (X * Real.log X ^ 4)) -
        ((∫ t in X..(2 * X), c2 * Real.log t ^ 4) - c2 * (X * Real.log X ^ 4))) =
      (∫ t in X..(2 * X), f t) - ∫ t in X..(2 * X), c2 * Real.log t ^ 4
    ring
  refine Asymptotics.IsLittleO.isEquivalent ?_
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (h_block_diff.bound (by positivity : 0 < ε / 2))
  set X₀ : ℝ := max X₁ 3
  have hX₀_ge3 : 3 ≤ X₀ := le_max_right _ _
  have hX₀_pos : 0 < X₀ := by linarith
  have hX₀_ge1 : X₁ ≤ X₀ := le_max_left _ _
  set B₀ : ℝ := ∫ t in (0 : ℝ)..(2 * X₀), f t
  have hB₀_nn : 0 ≤ B₀ := intervalIntegral.integral_nonneg (by linarith) fun t _ => hf_nn t
  set L₀ : ℝ := Real.log (2 * X₀)
  have hL₀_nn : 0 ≤ L₀ := Real.log_nonneg (by linarith)
  set B₁ : ℝ := 2 * X₀ * (L₀ ^ 4 + 4 * L₀ ^ 3 + 12 * L₀ ^ 2 + 24 * L₀ + 24)
  set C_rem : ℝ := B₀ + c2 * B₁
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  set M_log : ℝ := max (300 / ε + 2) (4 * C_rem / (ε * c2) + 2)
  filter_upwards [eventually_ge_atTop (max (2 * X₀) 3),
    Real.tendsto_log_atTop.eventually_ge_atTop M_log] with T hT_lo hT_log
  have hT_2X₀ : 2 * X₀ ≤ T := le_trans (le_max_left _ _) hT_lo
  have hT_pos : 0 < T := by linarith
  have hX₀_le_T : X₀ ≤ T := by linarith
  set L : ℝ := Real.log T
  have hL_ge_M : M_log ≤ L := hT_log
  have h300_pos : 0 < 300 / ε := div_pos (by norm_num) hε
  have hL_ge2 : 2 ≤ L := le_trans (le_trans (by linarith) (le_max_left _ _)) hL_ge_M
  have hL_pos : 0 < L := by linarith
  set G_T : ℝ := c2 * (T * L ^ 4)
  have hGT_pos : 0 < G_T := by positivity
  obtain ⟨K, hK_lo, hK_hi⟩ := exists_dyadic_halving hX₀_pos hX₀_le_T
  set aK : ℝ := T / (2 : ℝ) ^ K
  have haK_pos : 0 < aK := lt_of_lt_of_le hX₀_pos hK_lo
  have haK_le_T : aK ≤ T := div_le_self hT_pos.le (one_le_pow₀ (by norm_num))
  have h_split_f : (∫ t in (0 : ℝ)..T, f t) =
      (∫ t in (0 : ℝ)..aK, f t) + ∫ t in aK..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 aK) (hf_cont.intervalIntegrable aK T)).symm
  have h_head_nn : 0 ≤ ∫ t in (0 : ℝ)..aK, f t :=
    intervalIntegral.integral_nonneg haK_pos.le fun t _ => hf_nn t
  have h_head_le : (∫ t in (0 : ℝ)..aK, f t) ≤ B₀ := by
    have h2 : (∫ t in (0 : ℝ)..(2 * X₀), f t) =
        (∫ t in (0 : ℝ)..aK, f t) + ∫ t in aK..(2 * X₀), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 aK) (hf_cont.intervalIntegrable aK (2 * X₀))).symm
    have hrem_nn : 0 ≤ ∫ t in aK..(2 * X₀), f t :=
      intervalIntegral.integral_nonneg hK_hi.le fun t _ => hf_nn t
    linarith
  have hg_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun t => c2 * Real.log t ^ 4) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul
      ((Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha hx.1).ne').pow 4)
  have h_tel_f := dyadic_telescope hT_pos (fun a b _ _ => hf_cont.intervalIntegrable a b) K
  have h_tel_g := dyadic_telescope hT_pos hg_int K
  have h_tel_diff : |(∫ t in aK..T, f t) - ∫ t in aK..T, c2 * Real.log t ^ 4| ≤ (ε / 2) * G_T := by
    rw [show aK = T / (2 : ℝ) ^ K from rfl, h_tel_f, h_tel_g, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range K,
          |(∫ t in (T / (2 : ℝ) ^ (k + 1))..(2 * (T / (2 : ℝ) ^ (k + 1))), f t) -
            ∫ t in (T / (2 : ℝ) ^ (k + 1))..(2 * (T / (2 : ℝ) ^ (k + 1))), c2 * Real.log t ^ 4|
        ≤ ∑ k ∈ Finset.range K, (ε / 2) * G_T * (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
          set Xk : ℝ := T / (2 : ℝ) ^ (k + 1)
          have hXk_ge : aK ≤ Xk := by
            show T / (2 : ℝ) ^ K ≤ T / (2 : ℝ) ^ (k + 1)
            exact div_le_div_of_nonneg_left hT_pos.le (by positivity)
              (pow_le_pow_right₀ (by norm_num) hkK)
          have hXk_X₀ : X₀ ≤ Xk := hK_lo.trans hXk_ge
          have hXk_X₁ : X₁ ≤ Xk := hX₀_ge1.trans hXk_X₀
          have hXk_pos : 0 < Xk := lt_of_lt_of_le hX₀_pos hXk_X₀
          have hXk_le_T : Xk ≤ T := div_le_self hT_pos.le (one_le_pow₀ (by norm_num))
          have hLk_nn : 0 ≤ Real.log Xk := Real.log_nonneg (by linarith)
          have hLk_le : Real.log Xk ≤ L := Real.log_le_log hXk_pos hXk_le_T
          have hb := hX₁ Xk hXk_X₁
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
          have hXk_eq : Xk = T * (1 / 2 : ℝ) ^ (k + 1) := by
            show T / (2 : ℝ) ^ (k + 1) = T * (1 / 2 : ℝ) ^ (k + 1)
            rw [one_div, inv_pow, div_eq_mul_inv]
          calc |(∫ t in Xk..(2 * Xk), f t) - ∫ t in Xk..(2 * Xk), c2 * Real.log t ^ 4|
              ≤ (ε / 2) * (c2 * (Xk * Real.log Xk ^ 4)) := hb
            _ ≤ (ε / 2) * (c2 * (Xk * L ^ 4)) := by
                gcongr
            _ = (ε / 2) * G_T * (1 / 2 : ℝ) ^ (k + 1) := by
                simp only [G_T, hXk_eq]; ring
      _ = (ε / 2) * G_T * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * G_T * 1 := by
          rw [sum_half_pow_eq]
          exact mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K])
            (by positivity)
      _ = (ε / 2) * G_T := mul_one _
  have h_eval_g : (∫ t in aK..T, c2 * Real.log t ^ 4) = c2 * (log4Prim T - log4Prim aK) := by
    rw [intervalIntegral.integral_const_mul, integral_log_pow4 haK_pos haK_le_T]
  have haK_log_nn : 0 ≤ Real.log aK := Real.log_nonneg (by linarith)
  have haK_log_le : Real.log aK ≤ L₀ := Real.log_le_log haK_pos hK_hi.le
  have h_prim_aK : |log4Prim aK| ≤ B₁ := by
    unfold log4Prim
    rw [abs_mul, abs_of_pos haK_pos]
    have htri : |Real.log aK ^ 4 - 4 * Real.log aK ^ 3 + 12 * Real.log aK ^ 2 -
        24 * Real.log aK + 24| ≤ L₀ ^ 4 + 4 * L₀ ^ 3 + 12 * L₀ ^ 2 + 24 * L₀ + 24 := by
      have hp4 : Real.log aK ^ 4 ≤ L₀ ^ 4 := pow_le_pow_left₀ haK_log_nn haK_log_le 4
      have hp3 : Real.log aK ^ 3 ≤ L₀ ^ 3 := pow_le_pow_left₀ haK_log_nn haK_log_le 3
      have hp2 : Real.log aK ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ haK_log_nn haK_log_le 2
      rw [abs_le]
      constructor <;> nlinarith
    exact mul_le_mul hK_hi.le htri (abs_nonneg _) (by positivity)
  have h_prim_T : |c2 * log4Prim T - G_T| ≤ (ε / 4) * G_T := by
    have heq : c2 * log4Prim T - G_T =
        c2 * T * (-4 * L ^ 3 + 12 * L ^ 2 - 24 * L + 24) := by
      simp only [log4Prim, G_T, L]; ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < c2 * T)]
    have hL2 : L ^ 2 ≤ L ^ 3 := by
      have : 1 * L ^ 2 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
      linarith
    have hL1 : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have hL_le3 : L ≤ L ^ 3 := by
      have : L * 1 ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hL_pos.le
      linarith
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    have hpoly : |-4 * L ^ 3 + 12 * L ^ 2 - 24 * L + 24| ≤ 50 * L ^ 3 := by
      rw [abs_le]
      constructor <;> linarith only [hL2, hL1, hL_le3, hL_pos, hL2_nn]
    have h50 : 50 * L ^ 3 ≤ (ε / 4) * L ^ 4 := by
      have h300 : 300 / ε ≤ L := le_trans (by linarith) (le_trans (le_max_left _ _) hL_ge_M)
      have hεL : 300 ≤ L * ε := (div_le_iff₀ hε).mp h300
      have hL3_pos : 0 < L ^ 3 := by positivity
      have h50' : (50 : ℝ) ≤ ε * L / 4 := by linarith only [hεL]
      calc 50 * L ^ 3 ≤ (ε * L / 4) * L ^ 3 :=
            mul_le_mul_of_nonneg_right h50' hL3_pos.le
        _ = (ε / 4) * L ^ 4 := by ring
    calc c2 * T * |-4 * L ^ 3 + 12 * L ^ 2 - 24 * L + 24|
        ≤ c2 * T * (50 * L ^ 3) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ c2 * T * ((ε / 4) * L ^ 4) := mul_le_mul_of_nonneg_left h50 (by positivity)
      _ = (ε / 4) * G_T := by simp only [G_T]; ring
  have h_Crem_le : C_rem ≤ (ε / 4) * G_T := by
    have hM2 : 4 * C_rem / (ε * c2) ≤ L :=
      le_trans (by linarith) (le_trans (le_max_right _ _) hL_ge_M)
    have h1 : 4 * C_rem ≤ L * (ε * c2) := (div_le_iff₀ (mul_pos hε hc2_pos)).mp hM2
    have h1' : C_rem ≤ (ε / 4) * c2 * L := by
      have : L * (ε * c2) = 4 * ((ε / 4) * c2 * L) := by ring
      linarith only [h1, this]
    have hTL3 : 1 ≤ T * L ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
    calc C_rem ≤ (ε / 4) * c2 * L := h1'
      _ ≤ (ε / 4) * c2 * L * (T * L ^ 3) :=
          le_mul_of_one_le_right (by positivity) hTL3
      _ = (ε / 4) * G_T := by simp only [G_T]; ring
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hGT_pos.le]
  change |(∫ t in (0 : ℝ)..T, f t) - G_T| ≤ ε * G_T
  have h_decomp : (∫ t in (0 : ℝ)..T, f t) - G_T =
      (∫ t in (0 : ℝ)..aK, f t) +
        ((∫ t in aK..T, f t) - ∫ t in aK..T, c2 * Real.log t ^ 4) +
        (c2 * log4Prim T - G_T) - c2 * log4Prim aK := by
    rw [h_split_f, h_eval_g]
    ring
  rw [h_decomp]
  have hc2_aK : |c2 * log4Prim aK| ≤ c2 * B₁ := by
    rw [abs_mul, abs_of_pos hc2_pos]
    exact mul_le_mul_of_nonneg_left h_prim_aK hc2_pos.le
  have h_head_abs : |∫ t in (0 : ℝ)..aK, f t| ≤ B₀ := by
    rwa [abs_of_nonneg h_head_nn]
  rw [abs_le] at h_tel_diff h_prim_T hc2_aK h_head_abs
  have h_crem_def : B₀ + c2 * B₁ = C_rem := rfl
  rw [abs_le]
  constructor <;> linarith only [h_tel_diff.1, h_tel_diff.2, h_prim_T.1, h_prim_T.2,
    hc2_aK.1, hc2_aK.2, h_head_abs.1, h_head_abs.2, h_crem_def, h_Crem_le]

/-- **Rung 1 reduction**: `moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4` from the four `Prop`s. -/
theorem moment_isEquiv₂_of_hypotheses_aux
    (h_div : DivisorSqHarmonicAsymp)
    (h_mv : DivisorDirichletMeanValue)
    (h_cross : DivisorCrossTermBound)
    (h_afe : SmoothedZetaSqL2) :
    RiemannZetaMoments.moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := by
  have h_int := integral_zero_zeta_fourth_isEquiv h_div h_mv h_cross h_afe
  have h_mul := (Asymptotics.IsEquivalent.refl (u := fun T : ℝ => 1 / T) (l := atTop)).mul h_int
  have h_lhs : ((fun T : ℝ => 1 / T) *
      fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4) =
      RiemannZetaMoments.moment 2 := by
    funext T
    simp only [Pi.mul_apply, RiemannZetaMoments.moment, show 2 * 2 = 4 by rfl]
  have h_rhs : ((fun T : ℝ => 1 / T) *
      fun T : ℝ => (1 / (2 * π ^ 2)) * (T * Real.log T ^ 4)) =ᶠ[atTop]
      fun T : ℝ ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [Pi.mul_apply]
    field_simp
  rw [← h_lhs]
  exact h_mul.congr_right h_rhs

end InghamR1
