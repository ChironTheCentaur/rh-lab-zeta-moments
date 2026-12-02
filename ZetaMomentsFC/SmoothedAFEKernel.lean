/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/SmoothedAFEKernel.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.InghamReduction
public import ZetaMomentsFC.Vendor.HeatFlowStirling
public import Zeta23.FromPNTPlus.ResidueCalcOnRectangles
public import Zeta23.RvM.ZetaGrowth
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals



/-!
# Rung 4b (Part 1): Entire Completed-Zeta Mellin Identity & Vertical Stirling Kernel Bound

Proves two unconditional core results for `InghamR1.SmoothedZetaSqL2`:
1. `zeta_sq_eq_B_add_conj`: for every `t : ℝ`,
   `riemannZeta (1 / 2 + I * t) ^ 2 = B t + InghamR1.chi (1 / 2 + I * t) ^ 2 * starRingEnd ℂ (B t)`,
   obtained by shifting `w ↦ (Xi (1/2 + I * t + w) / archFactor (1/2 + I * t)) ^ 2 * exp (w ^ 2) / w`
   from `Re w = 1` to `Re w = -1` across the single simple pole at `w = 0`.
2. `norm_B_sub_B_main_le`: uniformly for `t ≥ 256`, `‖B t - B_main t‖ ≤ C` (`O(1)` pointwise in `t`),
   where `B_main t` replaces the archimedean ratio on `Re w = 1` by its leading Stirling power
   `((t / (2 * π)) ^ w) * exp (I * (π / 2) * w)` and expands `ζ(s + w)²` into the smoothed
   divisor series `∑' n, d(n + 1) (n + 1)^{-1/2 - i t} afeW (2 * π * (n + 1) / t)`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter Topology intervalIntegral
open scoped Asymptotics Nat ComplexConjugate

noncomputable section

namespace InghamR4b

/-- Gaussian Mellin line integral matching `InghamR4a.mellinGaussLine` definitionally (`rfl`). -/
def mellinGaussLine (c : ℂ) (σ x : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
    Complex.exp (((σ : ℂ) + v * I) ^ 2 + c * ((σ : ℂ) + v * I)) *
      (x : ℂ) ^ (-((σ : ℂ) + v * I)) / ((σ : ℂ) + v * I)

/-- Smoothed approximate-functional-equation weight `W(x)`, matching `InghamR4a.W` by `rfl`. -/
def afeW (x : ℝ) : ℂ := mellinGaussLine (I * (π / 2)) 1 x

/-- Entire completed Riemann zeta `Ξ(z) = z (1 - z) Λ₀(z) - 1 = z (1 - z) Λ(z)`. -/
def Xi (z : ℂ) : ℂ := z * (1 - z) * completedRiemannZeta₀ z - 1

/-- Archimedean prefactor `z (1 - z) Γ_ℝ(z)` so `Xi z = archFactor z * riemannZeta z`. -/
def archFactor (z : ℂ) : ℂ := z * (1 - z) * Gammaℝ z

/-- Integrand of the Gaussian Mellin identity for `ζ(1/2 + i t)²`. -/
def afeIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  (Xi ((1 / 2 : ℂ) + I * t + w) / archFactor ((1 / 2 : ℂ) + I * t)) ^ 2 *
    Complex.exp (w ^ 2) / w

/-- Half-sum `B(t)` on the line `Re w = 1` (`Re (s + w) = 3/2`). -/
def B (t : ℝ) : ℂ := VerticalIntegral' (afeIntegrand t) 1

/-- Leading Stirling approximation to `B(t)` expanded in the divisor Dirichlet series. -/
def B_main (t : ℝ) : ℂ :=
  ∑' n : ℕ,
    (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) /
      ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
    afeW (2 * π * ((n : ℝ) + 1) / t)

/-! ### Section 1: Basic functional, conjugation, and polynomial strip bounds for `Xi` -/

lemma differentiable_Xi : Differentiable ℂ Xi := by
  unfold Xi
  exact ((differentiable_id.mul (differentiable_const (1 : ℂ) |>.sub differentiable_id)).mul
    differentiable_completedZeta₀).sub_const 1

lemma Xi_one_sub (z : ℂ) : Xi (1 - z) = Xi z := by
  unfold Xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma Xi_eq_completed {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    Xi z = z * (1 - z) * completedRiemannZeta z := by
  unfold Xi
  rw [completedRiemannZeta_eq]
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  field_simp
  ring

lemma Xi_zero : Xi 0 = -1 := by simp [Xi]

lemma Xi_one : Xi 1 = -1 := by simp [Xi]

lemma Xi_conj (z : ℂ) : Xi (conj z) = conj (Xi z) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Xi_zero]
  by_cases hz1 : z = 1
  · subst hz1; simp [Xi_one]
  have hcz0 : conj z ≠ 0 := fun h => hz0 (by simpa using congrArg conj h)
  have hcz1 : conj z ≠ 1 := fun h => hz1 (by simpa using congrArg conj h)
  rw [Xi_eq_completed hcz0 hcz1, Xi_eq_completed hz0 hz1, completedRiemannZeta_conj]
  simp

lemma Xi_eq_arch_mul_zeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    Xi z = archFactor z * riemannZeta z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hG : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos hz
  rw [Xi_eq_completed hz0 hz1, riemannZeta_def_of_ne_zero hz0, archFactor]
  field_simp

lemma half_add_I_mul_ne_zero (t : ℝ) : (1 / 2 : ℂ) + I * t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

lemma half_add_I_mul_ne_one (t : ℝ) : (1 / 2 : ℂ) + I * t ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

lemma archFactor_half_ne_zero (t : ℝ) : archFactor ((1 / 2 : ℂ) + I * t) ≠ 0 := by
  unfold archFactor
  have hs0 := half_add_I_mul_ne_zero t
  have hs1 : (1 : ℂ) - ((1 / 2 : ℂ) + I * t) ≠ 0 :=
    sub_ne_zero.mpr (half_add_I_mul_ne_one t).symm
  have hG : Gammaℝ ((1 / 2 : ℂ) + I * t) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by simp)
  exact mul_ne_zero (mul_ne_zero hs0 hs1) hG

lemma Xi_div_archFactor_half (t : ℝ) :
    Xi ((1 / 2 : ℂ) + I * t) / archFactor ((1 / 2 : ℂ) + I * t) =
      riemannZeta ((1 / 2 : ℂ) + I * t) := by
  rw [Xi_eq_arch_mul_zeta (by simp) (half_add_I_mul_ne_one t),
    mul_div_cancel_left₀ _ (archFactor_half_ne_zero t)]

/-- Reflection identity `conj (archFactor (1/2 + i t)) / archFactor (1/2 + i t) = χ(1/2 + i t)`. -/
lemma conj_archFactor_div_half (t : ℝ) :
    conj (archFactor ((1 / 2 : ℂ) + I * t)) / archFactor ((1 / 2 : ℂ) + I * t) =
      InghamR1.chi ((1 / 2 : ℂ) + I * t) := by
  set s : ℂ := (1 / 2 : ℂ) + I * t
  have hconj_s : conj s = 1 - s := by
    simp only [s, map_add, map_div₀, map_one, map_ofNat, map_mul, conj_I, conj_ofReal]
    ring
  have hs0 : s ≠ 0 := half_add_I_mul_ne_zero t
  have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (half_add_I_mul_ne_one t).symm
  have hca : conj (archFactor s) = s * (1 - s) * Gammaℝ (1 - s) := by
    unfold archFactor
    rw [map_mul, map_mul, map_sub, map_one, ← Gammaℝ_conj, hconj_s]
    ring
  have hrat : conj (archFactor s) / archFactor s = Gammaℝ (1 - s) / Gammaℝ s := by
    rw [hca]
    unfold archFactor
    have hss : s * (1 - s) ≠ 0 := mul_ne_zero hs0 h1s0
    exact mul_div_mul_left (Gammaℝ (1 - s)) (Gammaℝ s) hss
  rw [hrat]
  have hnotneg : ∀ n : ℕ, (1 : ℂ) - s ≠ -(2 * (n : ℂ) + 1) := by
    intro n h
    have hre := congrArg Complex.re h
    simp [s] at hre
    linarith
  have hdel := Complex.Gammaℝ_div_Gammaℝ_one_sub (s := 1 - s) hnotneg
  have h11 : (1 : ℂ) - (1 - s) = s := by ring
  rw [h11, Complex.Gammaℂ_def] at hdel
  rw [hdel]
  unfold InghamR1.chi
  have hneg : -(1 - s) = s - 1 := by ring
  rw [hneg]

private lemma norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  calc ‖∫ x in Ioi (0 : ℝ), ((-x).exp : ℂ) * (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖((-x).exp : ℂ) * (x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hx0 : (0 : ℝ) < x := hx
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        simp

private lemma Real_Gamma_le_seven {x : ℝ} (hx1 : 1 / 4 ≤ x) (hx2 : x ≤ 1) :
    Real.Gamma x ≤ 7 := by
  have hx0 : 0 < x := by linarith
  have hrec : Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hx0.ne']
    ring
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hmono : Real.Gamma (x + 2) ≤ 2 := by
    calc Real.Gamma (x + 2) ≤ Real.Gamma 3 :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr (by norm_num)) (by linarith)
      _ = 2 := hG3
  have hGpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hprod : (5 / 16 : ℝ) * Real.Gamma x ≤ (x + 1) * x * Real.Gamma x := by
    refine mul_le_mul_of_nonneg_right ?_ hGpos.le
    nlinarith
  linarith

private lemma norm_Xi_le_right {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖Xi z‖ ≤ 200 * (1 + |z.im|) ^ 3 := by
  have him0 : 0 ≤ |z.im| := abs_nonneg _
  by_cases hz1 : z = 1
  · subst hz1
    rw [Xi_one]
    simp only [norm_neg, norm_one, one_im, abs_zero, add_zero, one_pow]
    norm_num
  have hzpos : 0 < z.re := by linarith
  rw [Xi_eq_arch_mul_zeta hzpos hz1]
  have hζ := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hzpos hz1
  have hGnorm : ‖Gammaℝ z‖ ≤ 7 := by
    rw [Gammaℝ_def, norm_mul]
    have hp : ‖(π : ℂ) ^ (-z / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre : (-z / 2).re = -(z.re / 2) := by
        rw [neg_div, neg_re, Complex.div_ofNat_re]
      rw [hre, Real.rpow_neg Real.pi_pos.le, inv_le_one_iff₀]
      right
      exact Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by linarith)
    have hg : ‖Complex.Gamma (z / 2)‖ ≤ 7 := by
      have hre2 : (z / 2).re = z.re / 2 := Complex.div_ofNat_re z 2
      have hpos2 : 0 < (z / 2).re := by rw [hre2]; linarith
      exact (norm_Gamma_le_Gamma_re hpos2).trans
        (Real_Gamma_le_seven (by rw [hre2]; linarith) (by rw [hre2]; linarith))
    nlinarith [norm_nonneg ((π : ℂ) ^ (-z / 2)), norm_nonneg (Complex.Gamma (z / 2))]
  have hnz : ‖z‖ ≤ 2 * (1 + |z.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hzpos] at h
    linarith
  have hn1z : ‖1 - z‖ ≤ 1 + |z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (1 - z)
    have hre1 : |(1 - z).re| ≤ 1 := by
      simp only [sub_re, one_re]
      rw [abs_le]
      constructor <;> linarith
    have him1 : |(1 - z).im| = |z.im| := by simp
    linarith
  have hprod1 : ‖(1 - z) * riemannZeta z‖ ≤ 10 * (1 + |z.im|) ^ 2 := by
    rw [norm_mul]
    have hmul := mul_le_mul_of_nonneg_left hζ (norm_nonneg (1 - z))
    have hcancel : ‖1 - z‖ * (1 / ‖1 - z‖) ≤ 1 := by
      by_cases h0 : ‖1 - z‖ = 0
      · simp [h0]
      · rw [mul_one_div, div_self h0]
    have hdiv : ‖z‖ / z.re ≤ 2 * ‖z‖ := by
      rw [div_le_iff₀ hzpos]
      nlinarith [norm_nonneg z]
    nlinarith [norm_nonneg (1 - z), norm_nonneg z, sq_nonneg |z.im|]
  have heq : archFactor z * riemannZeta z = z * Gammaℝ z * ((1 - z) * riemannZeta z) := by
    unfold archFactor; ring
  rw [heq, norm_mul, norm_mul]
  have hzg : ‖z‖ * ‖Gammaℝ z‖ ≤ 14 * (1 + |z.im|) := by
    nlinarith [norm_nonneg z, norm_nonneg (Gammaℝ z)]
  nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg (Gammaℝ z)),
    norm_nonneg ((1 - z) * riemannZeta z), pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |z.im|) 2]

/-- Uniform cubic growth bound on `Xi` throughout the vertical strip `-1 ≤ Re z ≤ 2`. -/
lemma norm_Xi_le_strip {z : ℂ} (h1 : -1 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖Xi z‖ ≤ 200 * (1 + |z.im|) ^ 3 := by
  by_cases hre : 1 / 2 ≤ z.re
  · exact norm_Xi_le_right hre h2
  · rw [← Xi_one_sub z]
    have h1' : 1 / 2 ≤ (1 - z).re := by simp; linarith
    have h2' : (1 - z).re ≤ 2 := by simp; linarith
    simpa using norm_Xi_le_right h1' h2'

/-! ### Section 2: Exact Smoothed Functional Equation `ζ(1/2 + i t)² = B t + χ(1/2 + i t)² conj (B t)` -/

private lemma norm_exp_sq_add_mul_I (u v : ℝ) :
    ‖Complex.exp (((u : ℂ) + v * I) ^ 2)‖ = Real.exp (u ^ 2 - v ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have hsq : ((u : ℂ) + v * I) ^ 2 = ((u ^ 2 - v ^ 2 : ℝ) : ℂ) + ((2 * u * v : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [hsq]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]

private lemma norm_afeIntegrand_le (t : ℝ) {u v : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ ‖(u : ℂ) + v * I‖) :
    ‖afeIntegrand t ((u : ℂ) + v * I)‖ ≤
      (40000 / (δ * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2)) *
        ((1 + |t| + |v|) ^ 6 * Real.exp (1 - v ^ 2)) := by
  set s : ℂ := (1 / 2 : ℂ) + I * t
  set w : ℂ := (u : ℂ) + v * I
  have hre1 : -1 ≤ (s + w).re := by simp [s, w]; linarith
  have hre2 : (s + w).re ≤ 2 := by simp [s, w]; linarith
  have hXi := norm_Xi_le_strip hre1 hre2
  have him : |(s + w).im| ≤ |t| + |v| := by
    have : (s + w).im = t + v := by simp [s, w]
    rw [this]
    exact abs_add_le t v
  have hXi2 : ‖Xi (s + w)‖ ^ 2 ≤ 40000 * (1 + |t| + |v|) ^ 6 := by
    have hmon : 1 + |(s + w).im| ≤ 1 + |t| + |v| := by linarith
    have hp : (1 + |(s + w).im|) ^ 3 ≤ (1 + |t| + |v|) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hmon 3
    have hXi' : ‖Xi (s + w)‖ ≤ 200 * (1 + |t| + |v|) ^ 3 := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hXi' 2
    linarith [show (200 * (1 + |t| + |v|) ^ 3) ^ 2 = 40000 * (1 + |t| + |v|) ^ 6 by ring]
  have hexp : ‖Complex.exp (w ^ 2)‖ ≤ Real.exp (1 - v ^ 2) := by
    rw [norm_exp_sq_add_mul_I]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have ha0 : 0 < ‖archFactor s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (archFactor_half_ne_zero t))
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hδ hw
  unfold afeIntegrand
  rw [norm_div, norm_mul, norm_pow, norm_div, div_pow]
  calc ‖Xi (s + w)‖ ^ 2 / ‖archFactor s‖ ^ 2 * ‖Complex.exp (w ^ 2)‖ / ‖w‖
      ≤ 40000 * (1 + |t| + |v|) ^ 6 / ‖archFactor s‖ ^ 2 * Real.exp (1 - v ^ 2) / δ := by
        have hnum : ‖Xi (s + w)‖ ^ 2 / ‖archFactor s‖ ^ 2 * ‖Complex.exp (w ^ 2)‖ ≤
            40000 * (1 + |t| + |v|) ^ 6 / ‖archFactor s‖ ^ 2 * Real.exp (1 - v ^ 2) := by
          refine mul_le_mul ?_ hexp (norm_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right hXi2 ha0.le
        rw [div_eq_mul_inv (_ * Real.exp _), div_eq_mul_inv (_ * ‖Complex.exp _‖)]
        exact mul_le_mul hnum (inv_anti₀ hδ hw) (inv_nonneg.mpr hw0.le) (by positivity)
    _ = (40000 / (δ * ‖archFactor s‖ ^ 2)) * ((1 + |t| + |v|) ^ 6 * Real.exp (1 - v ^ 2)) := by
        ring

private lemma integrable_poly_six_gauss (t : ℝ) :
    Integrable fun v : ℝ => (1 + |t| + |v|) ^ 6 * Real.exp (1 - v ^ 2) := by
  have hg : Integrable fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hg.const_mul (Real.exp 1 * (24 + (1 + |t|)) ^ 6)).mono' ?_ ?_
  · exact ((continuous_const.add continuous_abs).pow 6 |>.mul
      (Real.continuous_exp.comp (continuous_const.sub (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_dom : 1 + |t| + |v| ≤ (24 + (1 + |t|)) * Real.exp (v ^ 2 / 12) := by
      have h1 : |v| / 12 ≤ v ^ 2 / 12 + 1 := by
        nlinarith [sq_nonneg (|v| - 1), sq_abs v, abs_nonneg v]
      have h2 : |v| + 12 ≤ 24 * Real.exp (v ^ 2 / 12) := by
        have he := Real.add_one_le_exp (v ^ 2 / 12)
        have he1 : 1 ≤ Real.exp (v ^ 2 / 12) := Real.one_le_exp (by positivity)
        linarith
      have he1 : 1 ≤ Real.exp (v ^ 2 / 12) := Real.one_le_exp (by positivity)
      nlinarith [abs_nonneg t]
    have hp6 : (1 + |t| + |v|) ^ 6 ≤ (24 + (1 + |t|)) ^ 6 * Real.exp (v ^ 2 / 2) := by
      calc (1 + |t| + |v|) ^ 6 ≤ ((24 + (1 + |t|)) * Real.exp (v ^ 2 / 12)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hexp_dom 6
        _ = (24 + (1 + |t|)) ^ 6 * (Real.exp (v ^ 2 / 12)) ^ 6 := mul_pow _ _ 6
        _ = (24 + (1 + |t|)) ^ 6 * Real.exp (v ^ 2 / 2) := by
            rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc (1 + |t| + |v|) ^ 6 * Real.exp (1 - v ^ 2)
        ≤ ((24 + (1 + |t|)) ^ 6 * Real.exp (v ^ 2 / 2)) * Real.exp (1 - v ^ 2) :=
          mul_le_mul_of_nonneg_right hp6 (Real.exp_pos _).le
      _ = Real.exp 1 * (24 + (1 + |t|)) ^ 6 * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
          rw [mul_assoc ((24 + (1 + |t|)) ^ 6), ← Real.exp_add,
            mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
          congr 2; ring

private lemma integrable_afeIntegrand_vert (t : ℝ) {u : ℝ} (hu0 : u ≠ 0)
    (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    Integrable fun v : ℝ => afeIntegrand t ((u : ℂ) + v * I) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu0
  have hcont : Continuous fun v : ℝ => afeIntegrand t ((u : ℂ) + v * I) := by
    unfold afeIntegrand
    refine Continuous.div ?_ (by fun_prop) fun v h => hu0 ?_
    · refine Continuous.mul ?_ (by fun_prop)
      refine Continuous.pow (Continuous.div ?_ continuous_const fun _ => archFactor_half_ne_zero t) 2
      exact differentiable_Xi.continuous.comp (by fun_prop)
    · have hre := congrArg Complex.re h
      simpa using hre
  refine ((integrable_poly_six_gauss t).const_mul
    (40000 / (|u| * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  refine norm_afeIntegrand_le t hu1 hu2 hu_pos ?_
  simpa using Complex.abs_re_le_norm ((u : ℂ) + v * I)

private lemma tendsto_setIntegral_Ici_zero {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ y in Ici R, g y) atTop (𝓝 0) := by
  have h_ind : ∀ R : ℝ, ∫ y in Ici R, g y = ∫ y : ℝ, (Ici R).indicator g y :=
    fun R => (MeasureTheory.integral_indicator measurableSet_Ici).symm
  simp_rw [h_ind]
  have hzero : (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun R => hg.aestronglyMeasurable.indicator measurableSet_Ici
  · exact Eventually.of_forall fun R => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop y] with R hR
    simp [Set.indicator_of_notMem (show y ∉ Ici R from not_le.mpr hR)]

private lemma tendsto_setIntegral_Iic_neg_zero {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ y in Iic (-R), g y) atTop (𝓝 0) := by
  have h_ind : ∀ R : ℝ, ∫ y in Iic (-R), g y = ∫ y : ℝ, (Iic (-R)).indicator g y :=
    fun R => (MeasureTheory.integral_indicator measurableSet_Iic).symm
  simp_rw [h_ind]
  have hzero : (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun R => hg.aestronglyMeasurable.indicator measurableSet_Iic
  · exact Eventually.of_forall fun R => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun y => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (-y)] with R hR
    have hy : ¬ y ≤ -R := by linarith
    simp [Set.indicator_of_notMem (show y ∉ Iic (-R) from hy)]

private lemma tendsto_HIntegral_afeIntegrand (t : ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun R : ℝ => HIntegral (afeIntegrand t) (-1) 1 (sgn * R)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun R : ℝ =>
    2 * (40000 / (1 * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2)) *
      ((1 + |t| + |R|) ^ 6 * Real.exp (1 - R ^ 2))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    unfold HIntegral
    calc ‖∫ x in (-1 : ℝ)..1, afeIntegrand t ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖
        ≤ ∫ x in (-1 : ℝ)..1, ‖afeIntegrand t ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _x in (-1 : ℝ)..1,
            (40000 / (1 * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2)) *
              ((1 + |t| + |R|) ^ 6 * Real.exp (1 - R ^ 2)) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ (intervalIntegrable_const) ?_
          · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ?_)
            unfold afeIntegrand
            refine ContinuousOn.div ?_ (by fun_prop) fun x _ h => ?_
            · refine ContinuousOn.mul ?_ (by fun_prop)
              refine ContinuousOn.pow (ContinuousOn.div ?_ continuousOn_const
                fun _ _ => archFactor_half_ne_zero t) 2
              exact differentiable_Xi.continuous.continuousOn.comp (by fun_prop)
                (mapsTo_univ _ _)
            · have him := congrArg Complex.im h
              simp at him
              rcases him with rfl | rfl
              · simp at hsgn
              · linarith
          · intro x hx
            have habs_v : |sgn * R| = |R| := by rw [abs_mul, hsgn, one_mul]
            have hsq_v : (sgn * R) ^ 2 = R ^ 2 := by
              rw [← sq_abs, habs_v, sq_abs]
            have hw1 : (1 : ℝ) ≤ ‖(x : ℂ) + ((sgn * R : ℝ) : ℂ) * I‖ := by
              have him := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)
              simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add] at him
              rw [habs_v, abs_of_pos (by linarith)] at him
              exact le_trans hR him
            have hb := norm_afeIntegrand_le t hx.1 hx.2 one_pos hw1
            simpa [habs_v, hsq_v] using hb
      _ = 2 * (40000 / (1 * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2)) *
            ((1 + |t| + |R|) ^ 6 * Real.exp (1 - R ^ 2)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · -- Polynomial * Gaussian -> 0 as R -> ∞
    have h0 : Tendsto (fun R : ℝ => (1 + |t| + |R|) ^ 6 * Real.exp (1 - R ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ =>
        Real.exp 1 * (24 + (1 + |t|)) ^ 6 * Real.exp (-(1 / 2 : ℝ) * R)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp_dom : 1 + |t| + |R| ≤ (24 + (1 + |t|)) * Real.exp (R ^ 2 / 12) := by
          have he := Real.add_one_le_exp (R ^ 2 / 12)
          have he1 : 1 ≤ Real.exp (R ^ 2 / 12) := Real.one_le_exp (by positivity)
          have h1 : |R| ≤ R ^ 2 := by rw [abs_of_pos (by linarith)]; nlinarith
          nlinarith [abs_nonneg t]
        have hp6 : (1 + |t| + |R|) ^ 6 ≤ (24 + (1 + |t|)) ^ 6 * Real.exp (R ^ 2 / 2) := by
          calc (1 + |t| + |R|) ^ 6 ≤ ((24 + (1 + |t|)) * Real.exp (R ^ 2 / 12)) ^ 6 :=
                pow_le_pow_left₀ (by positivity) hexp_dom 6
            _ = (24 + (1 + |t|)) ^ 6 * (Real.exp (R ^ 2 / 12)) ^ 6 := mul_pow _ _ 6
            _ = (24 + (1 + |t|)) ^ 6 * Real.exp (R ^ 2 / 2) := by
                rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
        have hR2 : -(R ^ 2 / 2) ≤ -(1 / 2 : ℝ) * R := by nlinarith
        calc (1 + |t| + |R|) ^ 6 * Real.exp (1 - R ^ 2)
            ≤ ((24 + (1 + |t|)) ^ 6 * Real.exp (R ^ 2 / 2)) * Real.exp (1 - R ^ 2) :=
              mul_le_mul_of_nonneg_right hp6 (Real.exp_pos _).le
          _ = Real.exp 1 * (24 + (1 + |t|)) ^ 6 * Real.exp (-(R ^ 2 / 2)) := by
              rw [mul_assoc ((24 + (1 + |t|)) ^ 6), ← Real.exp_add,
                mul_comm (Real.exp 1), mul_assoc, ← Real.exp_add]
              congr 2; ring
          _ ≤ Real.exp 1 * (24 + (1 + |t|)) ^ 6 * Real.exp (-(1 / 2 : ℝ) * R) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR2) (by positivity)
      · have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(1 / 2 : ℝ) * R)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        simpa using hexp0.const_mul (Real.exp 1 * (24 + (1 + |t|)) ^ 6)
    have hmul0 := h0.const_mul (2 * (40000 / (1 * ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2)))
    rwa [mul_zero] at hmul0

private lemma verticalIntegral'_sub_eq_zeta_sq (t : ℝ) :
    VerticalIntegral' (afeIntegrand t) 1 - VerticalIntegral' (afeIntegrand t) (-1) =
      riemannZeta ((1 / 2 : ℂ) + I * t) ^ 2 := by
  set f := afeIntegrand t
  set A : ℂ := riemannZeta ((1 / 2 : ℂ) + I * t) ^ 2
  set g : ℂ → ℂ := fun w =>
    (Xi ((1 / 2 : ℂ) + I * t + w) / archFactor ((1 / 2 : ℂ) + I * t)) ^ 2 * Complex.exp (w ^ 2)
  have hg_diff : Differentiable ℂ g := by
    refine ((differentiable_Xi.comp (differentiable_const _ |>.add differentiable_id)).div_const _
      |>.pow 2).mul (Complex.differentiable_exp.comp (differentiable_id.pow 2))
  have hg0 : g 0 = A := by
    simp only [g, add_zero, sq (0 : ℂ), mul_zero, Complex.exp_zero, mul_one, Xi_div_archFactor_half, A]
  have hnear : (f - fun w => A / (w - 0)) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
    have hd : ContinuousAt (dslope g 0) 0 := continuousAt_dslope_same.mpr hg_diff.differentiableAt
    have hb : dslope g 0 =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) :=
      (hd.norm.isBoundedUnder_le.isBigO_one ℂ).mono inf_le_left
    refine hb.congr' ?_ .rfl
    filter_upwards [dslope_eventuallyEq_slope_nhdsNE (f := g) (a := 0), self_mem_nhdsWithin] with w hw _hw0
    rw [hw, slope_def_field, hg0, sub_zero]
    dsimp only [Pi.sub_apply, f, afeIntegrand, g]
    rw [sub_zero, sub_div]
  have hint_pos : Integrable fun v : ℝ => f ((1 : ℝ) + v * I) :=
    integrable_afeIntegrand_vert t one_ne_zero (by norm_num) le_rfl
  have hint_neg : Integrable fun v : ℝ => f ((-1 : ℝ) + v * I) :=
    integrable_afeIntegrand_vert t (by norm_num) le_rfl (by norm_num)
  have hrect : ∀ R : ℝ, 1 ≤ R →
      VerticalIntegral' f 1 - VerticalIntegral' f (-1) - A =
        (1 / (2 * π * I)) * (UpperUIntegral f (-1) 1 R - LowerUIntegral f (-1) 1 R) := by
    intro R hR
    set z : ℂ := ((-1 : ℝ) : ℂ) - I * R
    set w : ℂ := ((1 : ℝ) : ℂ) + I * R
    have hzre : z.re ≤ w.re := by simp [z, w]
    have hzim : z.im ≤ w.im := by simp [z, w]; linarith
    have hp : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
      rw [rectangle_mem_nhds_iff, uIoo_of_le hzre, uIoo_of_le hzim]
      simp only [z, w, mem_reProdIm, zero_re, zero_im, sub_re, ofReal_re, mul_re, I_re, zero_mul,
        I_im, one_mul, sub_zero, add_re, add_zero, sub_im, ofReal_im, mul_im, add_im, zero_add,
        mem_Ioo]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
    have hf_holo : HolomorphicOn f (Rectangle z w \ {0}) := by
      intro u hu
      exact (hg_diff u |>.div differentiableAt_id hu.2).differentiableWithinAt
    have hres := ResidueTheoremOnRectangleWithSimplePole' hzre hzim hp hf_holo hnear
    have hdiff := DiffVertRect_eq_UpperLowerUs (f := f) (σ := -1) (σ' := 1) (T := R) hint_neg hint_pos
    unfold VerticalIntegral' at hres ⊢
    dsimp only [RectangleIntegral'] at hres
    simp only [smul_eq_mul] at hres ⊢
    have hmul := congrArg ((1 / (2 * (π : ℂ) * I)) * ·) hdiff
    linear_combination hmul + hres
  have hU : Tendsto (fun R : ℝ => UpperUIntegral f (-1) 1 R) atTop (𝓝 0) := by
    unfold UpperUIntegral
    have hH : Tendsto (fun R : ℝ => HIntegral f (-1) 1 R) atTop (𝓝 0) := by
      simpa using tendsto_HIntegral_afeIntegrand t 1 (by simp)
    have h1 := (tendsto_setIntegral_Ici_zero hint_pos).const_smul I
    have h2 := (tendsto_setIntegral_Ici_zero hint_neg).const_smul I
    simpa using (hH.add h1).sub h2
  have hL : Tendsto (fun R : ℝ => LowerUIntegral f (-1) 1 R) atTop (𝓝 0) := by
    unfold LowerUIntegral
    have hH : Tendsto (fun R : ℝ => HIntegral f (-1) 1 (-R)) atTop (𝓝 0) := by
      simpa using tendsto_HIntegral_afeIntegrand t (-1) (by simp)
    have h1 := (tendsto_setIntegral_Iic_neg_zero hint_pos).const_smul I
    have h2 := (tendsto_setIntegral_Iic_neg_zero hint_neg).const_smul I
    simpa using (hH.sub h1).add h2
  have hrhs : Tendsto (fun R : ℝ =>
      (1 / (2 * (π : ℂ) * I)) * (UpperUIntegral f (-1) 1 R - LowerUIntegral f (-1) 1 R))
      atTop (𝓝 0) := by
    simpa using (hU.sub hL).const_mul (1 / (2 * (π : ℂ) * I))
  have hconst : Tendsto (fun _ : ℝ => VerticalIntegral' f 1 - VerticalIntegral' f (-1) - A)
      atTop (𝓝 0) :=
    hrhs.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hrect R hR).symm)
  have hzero := tendsto_nhds_unique hconst tendsto_const_nhds
  exact sub_eq_zero.mp hzero.symm

private lemma verticalIntegral'_eq_two_pi_inv (g : ℂ → ℂ) (σ : ℝ) :
    VerticalIntegral' g σ = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, g ((σ : ℂ) + v * I) := by
  unfold VerticalIntegral' VerticalIntegral
  simp only [smul_eq_mul, ← mul_assoc]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  push_cast
  field_simp

/-- **Exact smoothed functional equation** on the critical line (`Re s = 1/2`):
`ζ(1/2 + i t)² = B t + χ(1/2 + i t)² conj (B t)`. -/
theorem zeta_sq_eq_B_add_conj (t : ℝ) :
    riemannZeta ((1 / 2 : ℂ) + I * t) ^ 2 =
      B t + InghamR1.chi ((1 / 2 : ℂ) + I * t) ^ 2 * starRingEnd ℂ (B t) := by
  rw [← verticalIntegral'_sub_eq_zeta_sq t, sub_eq_add_neg]
  unfold B
  congr 1
  rw [verticalIntegral'_eq_two_pi_inv, verticalIntegral'_eq_two_pi_inv]
  set s : ℂ := (1 / 2 : ℂ) + I * t
  have hpt : ∀ v : ℝ, afeIntegrand t (((-1 : ℝ) : ℂ) + v * I) =
      -InghamR1.chi s ^ 2 * conj (afeIntegrand t (((1 : ℝ) : ℂ) + v * I)) := by
    intro v
    set u : ℂ := ((1 : ℝ) : ℂ) + v * I
    have hw_eq : ((-1 : ℝ) : ℂ) + v * I = -conj u := by
      simp [u, map_add, map_mul, conj_I, conj_ofReal]; ring
    have h1sub : 1 - (s + (-conj u)) = conj (s + u) := by
      simp only [s, u, map_add, map_mul, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal]
      ring
    have hXi_eq : Xi (s + (-conj u)) = conj (Xi (s + u)) := by
      rw [← Xi_one_sub (s + (-conj u)), h1sub, Xi_conj]
    have harch : (1 : ℂ) / archFactor s = InghamR1.chi s / conj (archFactor s) := by
      have ha : archFactor s ≠ 0 := archFactor_half_ne_zero t
      have hca : conj (archFactor s) ≠ 0 :=
        fun h => ha (by simpa using congrArg conj h)
      have hchi := conj_archFactor_div_half t
      change conj (archFactor s) / archFactor s = InghamR1.chi s at hchi
      rw [← hchi]
      field_simp
    have hexp_eq : Complex.exp ((-conj u) ^ 2) = conj (Complex.exp (u ^ 2)) := by
      rw [neg_sq, ← Complex.exp_conj, map_pow]
    unfold afeIntegrand
    change (Xi (s + (((-1 : ℝ) : ℂ) + v * I)) / archFactor s) ^ 2 *
        Complex.exp ((((-1 : ℝ) : ℂ) + v * I) ^ 2) / (((-1 : ℝ) : ℂ) + v * I) =
      -InghamR1.chi s ^ 2 * conj ((Xi (s + u) / archFactor s) ^ 2 * Complex.exp (u ^ 2) / u)
    rw [hw_eq, hXi_eq, hexp_eq, div_eq_mul_one_div (conj (Xi (s + u))), harch]
    simp only [map_div₀, map_mul, map_pow]
    ring
  simp_rw [hpt, MeasureTheory.integral_const_mul, integral_conj]
  have h2pi_conj : conj (((2 * π : ℝ) : ℂ)⁻¹) = ((2 * π : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, conj_ofReal]
  rw [map_mul, h2pi_conj]
  ring

/-! ### Section 3: Stirling Kernel Error `‖B t - B_main t‖ ≤ C` Uniformly for `t ≥ 256` -/

/-- Exact archimedean ratio squared `(archFactor (s + w) / archFactor s)²` on `w = 1 + i v`. -/
private def R_arch (t v : ℝ) : ℂ :=
  (archFactor ((1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I)) /
    archFactor ((1 / 2 : ℂ) + I * t)) ^ 2

/-- Leading Stirling power `((t / (2 * π)) ^ w) * exp (I * (π / 2) * w)` on `w = 1 + i v`. -/
private def R_main (t v : ℝ) : ℂ :=
  ((t / (2 * π) : ℝ) : ℂ) ^ ((1 : ℂ) + v * I) *
    Complex.exp ((I * (π / 2)) * ((1 : ℂ) + v * I))

private lemma norm_R_main_eq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    ‖R_main t v‖ = (t / (2 * π)) * Real.exp (-(π / 2) * v) := by
  unfold R_main
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.norm_exp]
  have hre1 : ((1 : ℂ) + v * I).re = 1 := by simp
  have hre2 : ((I * (π / 2)) * ((1 : ℂ) + v * I)).re = -(π / 2) * v := by
    have hmul : (I * (π / 2)) * ((1 : ℂ) + v * I) = (-(π / 2 * v : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [hmul]
    simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    ring
  rw [hre1, Real.rpow_one, hre2]

private lemma B_main_eq_integral {t : ℝ} (ht : 0 < t) :
    B_main t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
      R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
        Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) := by
  unfold B_main afeW mellinGaussLine
  set F : ℕ → ℝ → ℂ := fun n v =>
    (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) / ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
      (Complex.exp ((((1 : ℝ) : ℂ) + v * I) ^ 2 + (I * (π / 2)) * (((1 : ℝ) : ℂ) + v * I)) *
        ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + v * I)) /
        (((1 : ℝ) : ℂ) + v * I))
  have hpull : (∑' n : ℕ, (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) /
        ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
        (((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
          Complex.exp ((((1 : ℝ) : ℂ) + v * I) ^ 2 + (I * (π / 2)) * (((1 : ℝ) : ℂ) + v * I)) *
            ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + v * I)) /
            (((1 : ℝ) : ℂ) + v * I))) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ v : ℝ, F n v := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← mul_assoc, mul_comm _ (((2 * π : ℝ) : ℂ)⁻¹), mul_assoc, ← MeasureTheory.integral_const_mul]
  rw [hpull]
  congr 1
  have hg_int : Integrable fun v : ℝ => Real.exp (1 - v ^ 2 - (π / 2) * v) := by
    have hfun : (fun v : ℝ => Real.exp (1 - v ^ 2 - (π / 2) * v)) =
        fun v : ℝ => Real.exp (1 + π ^ 2 / 16) * Real.exp (-1 * (v + π / 4) ^ 2) := by
      funext v; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    exact ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).comp_add_right (π / 4)).const_mul
      (Real.exp (1 + π ^ 2 / 16))
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_const.mul (Continuous.div ?_ (by fun_prop) fun v h => ?_)
    · refine (by fun_prop : Continuous _).mul ?_
      have hxpos : (2 * π * ((n : ℝ) + 1) / t : ℝ) ≠ 0 := by positivity
      have heq : ∀ v : ℝ, ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + v * I)) =
          Complex.exp (-(((1 : ℝ) : ℂ) + v * I) * Complex.log ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ)) := by
        intro v
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxpos), mul_comm]
      simp_rw [heq]
      fun_prop
    · have := congrArg Complex.re h; simp at this
  have hnorm_F : ∀ (n : ℕ) (v : ℝ), ‖F n v‖ ≤
      ((t / (2 * π)) * (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) *
        ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) * Real.exp (1 - v ^ 2 - (π / 2) * v) := by
    intro n v
    simp only [F, norm_mul, norm_div, Complex.norm_natCast]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast_n : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hpow1 : ‖((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)‖ = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [hcast_n, Complex.norm_cpow_eq_rpow_re_of_pos hn1_pos]
      congr 1; simp
    have hpow2 : ‖((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-(((1 : ℝ) : ℂ) + v * I))‖ =
        (t / (2 * π)) * ((n : ℝ) + 1) ^ (-1 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hre : (-(((1 : ℝ) : ℂ) + v * I)).re = -1 := by simp
      rw [hre, Real.rpow_neg_one, Real.rpow_neg_one]
      field_simp
    have hexp : ‖Complex.exp ((((1 : ℝ) : ℂ) + v * I) ^ 2 + (I * (π / 2)) * (((1 : ℝ) : ℂ) + v * I))‖ =
        Real.exp (1 - v ^ 2 - (π / 2) * v) := by
      rw [Complex.norm_exp]
      congr 1
      have harg : (((1 : ℝ) : ℂ) + v * I) ^ 2 + (I * (π / 2)) * (((1 : ℝ) : ℂ) + v * I) =
          ((1 - v ^ 2 - (π / 2) * v : ℝ) : ℂ) + ((2 * v + π / 2 : ℝ) : ℂ) * I := by
        push_cast; ring_nf; rw [I_sq]; ring
      rw [harg]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
        add_zero]
    have hw1 : (1 : ℝ) ≤ ‖(((1 : ℝ) : ℂ) + v * I)‖ := by
      simpa using Complex.abs_re_le_norm (((1 : ℝ) : ℂ) + v * I)
    rw [hpow1, hpow2, hexp]
    have hnum_le :
        Real.exp (1 - v ^ 2 - π / 2 * v) * (t / (2 * π) * ((n : ℝ) + 1) ^ (-1 : ℝ)) /
          ‖(((1 : ℝ) : ℂ) + v * I)‖ ≤
        Real.exp (1 - v ^ 2 - π / 2 * v) * (t / (2 * π) * ((n : ℝ) + 1) ^ (-1 : ℝ)) :=
      div_le_self (by positivity) hw1
    have hrpow_combine : ((n : ℝ) + 1) ^ (-1 : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) =
        ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hn1_pos]; norm_num
    calc ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
          (Real.exp (1 - v ^ 2 - π / 2 * v) * (t / (2 * π) * ((n : ℝ) + 1) ^ (-1 : ℝ)) /
            ‖(((1 : ℝ) : ℂ) + v * I)‖)
        ≤ ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ) *
            (Real.exp (1 - v ^ 2 - π / 2 * v) * (t / (2 * π) * ((n : ℝ) + 1) ^ (-1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = (t / (2 * π)) * (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) *
            (((n : ℝ) + 1) ^ (-1 : ℝ) / ((n : ℝ) + 1) ^ (1 / 2 : ℝ))) *
            Real.exp (1 - v ^ 2 - π / 2 * v) := by ring
      _ = (t / (2 * π)) * (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) *
            ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) * Real.exp (1 - v ^ 2 - π / 2 * v) := by
          rw [hrpow_combine]
  have hsum_d : Summable fun n : ℕ =>
      ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    LeanClassics.ZetaFourthMoment.summable_sigma_zero (by norm_num)
  have hsum_int : Summable fun n : ℕ => ∫ v : ℝ, ‖F n v‖ := by
    refine ((hsum_d.mul_left (t / (2 * π))).mul_right (∫ v : ℝ, Real.exp (1 - v ^ 2 - (π / 2) * v))).of_nonneg_of_le
      (fun n => integral_nonneg fun v => norm_nonneg _) fun n => ?_
    calc ∫ v : ℝ, ‖F n v‖
        ≤ ∫ v : ℝ, ((t / (2 * π)) * (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) *
            ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) * Real.exp (1 - v ^ 2 - (π / 2) * v) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hg_int.const_mul _) (Eventually.of_forall (hnorm_F n))
      _ = ((t / (2 * π)) * (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) *
            ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) * ∫ v : ℝ, Real.exp (1 - v ^ 2 - (π / 2) * v) :=
          MeasureTheory.integral_const_mul _ _
  have htsum_top : (∑' n : ℕ, ∫⁻ v : ℝ, ‖F n v‖ₑ) ≠ ⊤ := by
    have heq_n : ∀ n : ℕ, ∫⁻ v : ℝ, ‖F n v‖ₑ = ENNReal.ofReal (∫ v : ℝ, ‖F n v‖) := fun n => by
      have hint_n : Integrable (F n) volume :=
        (hg_int.const_mul _).mono' (hmeas n) (Eventually.of_forall (hnorm_F n))
      exact (ofReal_integral_norm_eq_lintegral_enorm hint_n).symm
    simp_rw [heq_n, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_ne_top
  rw [← MeasureTheory.integral_tsum hmeas htsum_top]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  set w : ℂ := ((1 : ℝ) : ℂ) + v * I
  have hzeta := LeanClassics.ZetaFourthMoment.sq_zeta_eq_tsum
    (s := (3 / 2 : ℂ) + (t + v) * I) (by simp; norm_num)
  have hterm : ∀ n : ℕ, F n v =
      (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) *
        (1 / ((n : ℂ) + 1) ^ ((3 / 2 : ℂ) + (t + v) * I))) *
        (R_main t v * Complex.exp (w ^ 2) / w) := by
    intro n
    simp only [F, R_main]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ht2pi_pos : (0 : ℝ) < t / (2 * π) := by positivity
    have hx_pos : (0 : ℝ) < 2 * π * ((n : ℝ) + 1) / t := by positivity
    have hcast_n : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    have hcpow_split :
        ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-w) / ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t) =
          ((t / (2 * π) : ℝ) : ℂ) ^ w / ((n : ℂ) + 1) ^ ((3 / 2 : ℂ) + (t + v) * I) := by
      rw [hcast_n,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn1_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn1_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht2pi_pos.ne'),
        ← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_log hn1_pos.le,
        ← Complex.ofReal_log ht2pi_pos.le, ← Complex.exp_sub, ← Complex.exp_sub]
      congr 1
      have hlog : Real.log (2 * π * ((n : ℝ) + 1) / t) =
          Real.log ((n : ℝ) + 1) - Real.log (t / (2 * π)) := by
        rw [Real.log_div (by positivity) ht.ne', Real.log_mul (by positivity) hn1_pos.ne',
          Real.log_div ht.ne' (by positivity)]
        ring
      rw [hlog]
      simp only [w]
      push_cast
      ring
    have hexp_split : Complex.exp (w ^ 2 + (I * (π / 2)) * w) =
        Complex.exp ((I * (π / 2)) * w) * Complex.exp (w ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    change (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) /
        ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
        (Complex.exp (w ^ 2 + (I * (π / 2)) * w) *
          ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-w) / w) =
      (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) *
        (1 / ((n : ℂ) + 1) ^ ((3 / 2 : ℂ) + (t + v) * I))) *
        (((t / (2 * π) : ℝ) : ℂ) ^ w * Complex.exp ((I * (π / 2)) * w) * Complex.exp (w ^ 2) / w)
    rw [hexp_split]
    calc (((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) /
          ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
          (Complex.exp ((I * (π / 2)) * w) * Complex.exp (w ^ 2) *
            ((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-w) / w)
        = ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) *
            (((2 * π * ((n : ℝ) + 1) / t : ℝ) : ℂ) ^ (-w) /
              ((n : ℂ) + 1) ^ ((1 / 2 : ℂ) + I * t)) *
            (Complex.exp ((I * (π / 2)) * w) * Complex.exp (w ^ 2) / w) := by ring
      _ = _ := by rw [hcpow_split]; ring
  dsimp only
  simp_rw [hterm, tsum_mul_right, ← hzeta]
  change _ = R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 * Complex.exp (w ^ 2) / w
  ring

private lemma norm_cexp_sub_one_le_exp (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => Complex.exp ((τ : ℂ) * z)) (z * Complex.exp ((u : ℂ) * z)) u := by
    intro u _
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * z) z u := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const z).comp_ofReal
    simpa [mul_comm] using h1.cexp
  have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  calc ‖∫ u in (0 : ℝ)..1, z * Complex.exp ((u : ℂ) * z)‖
      ≤ ∫ u in (0 : ℝ)..1, ‖z * Complex.exp ((u : ℂ) * z)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _u in (0 : ℝ)..1, ‖z‖ * Real.exp ‖z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hint.norm intervalIntegrable_const ?_
        intro u hu
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
        calc ((u : ℂ) * z).re ≤ ‖(u : ℂ) * z‖ := Complex.re_le_norm _
          _ = |u| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hu.1]; exact hu.2) (norm_nonneg z)
          _ = ‖z‖ := one_mul _
    _ = ‖z‖ * Real.exp ‖z‖ := by simp

private lemma norm_log_one_add_sub_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ 2 * ‖u‖ ^ 2 := by
  have hslit : ∀ τ ∈ Icc (0 : ℝ) 1, 1 + (τ : ℂ) * u ∈ Complex.slitPlane := by
    intro τ hτ
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 : ‖(τ : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg u]
    have hre : -‖(τ : ℂ) * u‖ ≤ ((τ : ℂ) * u).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    simp only [add_re, one_re]
    linarith
  have hnorm_ge : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖1 + (τ : ℂ) * u‖ := by
    intro τ hτ
    have h1 : ‖(τ : ℂ) * u‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg u]
    have hre := Complex.re_le_norm (1 + (τ : ℂ) * u)
    have hre2 : -‖(τ : ℂ) * u‖ ≤ ((τ : ℂ) * u).re := neg_le_of_abs_le (Complex.abs_re_le_norm _)
    simp only [add_re, one_re] at hre
    linarith
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (1 + (x : ℂ) * u) - (x : ℂ) * u)
        (-(τ : ℂ) * u ^ 2 / (1 + (τ : ℂ) * u)) τ := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    have hlin : HasDerivAt (fun z : ℂ => 1 + z * u) u (τ : ℂ) := by
      simpa using ((hasDerivAt_id (τ : ℂ)).mul_const u).const_add 1
    have hlog := (hlin.clog (hslit τ hτ)).comp_ofReal
    have hid : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u τ := by
      simpa using ((hasDerivAt_id (τ : ℂ)).mul_const u).comp_ofReal
    convert hlog.sub hid using 1
    have hne : 1 + (τ : ℂ) * u ≠ 0 := Complex.slitPlane_ne_zero (hslit τ hτ)
    field_simp
    ring
  have hcont : ContinuousOn (fun τ : ℝ => -(τ : ℂ) * u ^ 2 / (1 + (τ : ℂ) * u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ =>
      Complex.slitPlane_ne_zero (hslit τ hτ)
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, Complex.log_one, sub_self,
    sub_zero] at hftc
  rw [← hftc]
  calc ‖∫ τ in (0 : ℝ)..1, -(τ : ℂ) * u ^ 2 / (1 + (τ : ℂ) * u)‖
      ≤ ∫ τ in (0 : ℝ)..1, ‖-(τ : ℂ) * u ^ 2 / (1 + (τ : ℂ) * u)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _τ in (0 : ℝ)..1, 2 * ‖u‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable.norm
          intervalIntegrable_const fun τ hτ => ?_
        rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hτ.1, norm_pow]
        have hge := hnorm_ge τ hτ
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hτ.2, sq_nonneg ‖u‖]
    _ = 2 * ‖u‖ ^ 2 := by simp

private lemma log_mul_I_pos_one_add {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    Complex.log (((r : ℂ) * I) * (1 + u)) =
      (Real.log r : ℂ) + (π / 2 : ℝ) * I + Complex.log (1 + u) := by
  have ha0 : (r : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') I_ne_zero
  have hre : 0 < (1 + u).re := by
    have h1 : -‖u‖ ≤ u.re := neg_le_of_abs_le (Complex.abs_re_le_norm u)
    simp only [add_re, one_re]; linarith
  have h1u0 : 1 + u ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have harg_a : Complex.arg ((r : ℂ) * I) = π / 2 := by
    rw [Complex.arg_eq_pi_div_two_iff]
    simp [hr]
  have harg_u : |Complex.arg (1 + u)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at harg_u
  rw [Complex.log_mul ha0 h1u0, Complex.log_ofReal_mul hr I_ne_zero, Complex.log_I]
  · push_cast; ring
  · rw [harg_a]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Lower bound `‖archFactor (1/2 + I * t)‖ ^ 2 ≥ c * t ^ (7/2) * exp (-π * t / 2)` for `t ≥ 256`,
yielding `1 / ‖archFactor (1/2 + I * t)‖ ^ 2 ≤ C_inv * exp (π * t / 2)`. -/
private lemma inv_norm_archFactor_half_sq_le {t : ℝ} (ht : 256 ≤ t) :
    1 / ‖archFactor ((1 / 2 : ℂ) + I * t)‖ ^ 2 ≤ Real.exp 4 * Real.exp (π * t / 2) := by
  set s : ℂ := (1 / 2 : ℂ) + I * t
  set z₀ : ℂ := s / 2
  set a : ℂ := ((t / 2 : ℝ) : ℂ) * I
  set u₀ : ℂ := -(1 / (2 * t) : ℝ) * I
  have ht0 : 0 < t := by linarith
  have hz₀_eq : z₀ = a * (1 + u₀) := by
    simp only [z₀, s, a, u₀]
    push_cast
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hu₀_norm : ‖u₀‖ ≤ 1 / 2 := by
    simp only [u₀, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hz₀_im : z₀.im = t / 2 := by
    have : z₀ = (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by simp [z₀, s]; ring
    rw [this]; simp
  have hz₀_im_ne : z₀.im ≠ 0 := by rw [hz₀_im]; positivity
  have hG := ZetaMomentsFC.Vendor.Stirling.Gamma_eq_exp hz₀_im_ne
  have hlog := log_mul_I_pos_one_add (r := t / 2) (by positivity) hu₀_norm
  rw [← hz₀_eq] at hlog
  have htheta : ‖ZetaMomentsFC.Vendor.Stirling.theta z₀‖ ≤ 1 / 2 := by
    have hth := ZetaMomentsFC.Vendor.Stirling.norm_theta_le hz₀_im_ne
    rw [hz₀_im, abs_of_pos (by positivity)] at hth
    have h1 : 1 / (12 * (t / 2)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 1 / (24 * (t / 2) ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hlog_u₀ : ‖Complex.log (1 + u₀)‖ ≤ 1 := by
    have h := norm_log_one_add_sub_le hu₀_norm
    have htri : ‖Complex.log (1 + u₀)‖ ≤ ‖Complex.log (1 + u₀) - u₀‖ + ‖u₀‖ := by
      simpa using norm_add_le (Complex.log (1 + u₀) - u₀) u₀
    nlinarith [norm_nonneg u₀]
  -- Lower bound Re of Stirling exponent of Gamma (s / 2)
  have hre_exp : -(1 / 4 : ℝ) * Real.log (t / 2) - π * t / 4 - 2 ≤
      ((z₀ - 1 / 2) * Complex.log z₀ - z₀ + (Real.log (2 * π) / 2 : ℝ) +
        ZetaMomentsFC.Vendor.Stirling.theta z₀).re := by
    have hz₀_sub : z₀ - 1 / 2 = -(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      simp [z₀, s]; ring
    have hz₀_val : z₀ = (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by simp [z₀, s]; ring
    have hr₀ := norm_log_one_add_sub_le hu₀_norm
    have hu₀_norm_exact : ‖u₀‖ = 1 / (2 * t) := by
      simp only [u₀, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      exact abs_of_pos (by positivity)
    rw [hu₀_norm_exact] at hr₀
    set r₀ : ℂ := Complex.log (1 + u₀) - u₀
    have hlog_split : Complex.log (1 + u₀) = u₀ + r₀ := by simp [r₀]
    have hmain_u₀ : (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) * u₀ =
        (1 / 4 : ℂ) + ((1 / (8 * t) : ℝ) : ℂ) * I := by
      simp only [u₀]
      push_cast
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      field_simp
      ring_nf
      rw [I_sq]
      ring
    have hr₀_term : ‖(-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) * r₀‖ ≤ 1 / 2 := by
      rw [norm_mul]
      have hn1 : ‖-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I‖ ≤ t := by
        have h := Complex.norm_le_abs_re_add_abs_im (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
        have hre_c : (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I).re = -(1 / 4 : ℝ) := by
          simp only [add_re, neg_re, one_div, inv_re, re_ofNat, normSq_ofNat, ofReal_re, mul_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          norm_num
        have him_c : (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I).im = t / 2 := by
          simp only [add_im, neg_im, one_div, inv_im, im_ofNat, neg_zero, zero_div, mul_im,
            ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add]
        rw [hre_c, him_c, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_pos (by positivity)] at h
        linarith only [h, ht]
      calc ‖-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I‖ * ‖r₀‖
          ≤ t * (2 * (1 / (2 * t)) ^ 2) := mul_le_mul hn1 hr₀ (norm_nonneg _) (by positivity)
        _ = 1 / (2 * t) := by field_simp
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ht]
    have hcore_eq :
        (z₀ - 1 / 2) * Complex.log z₀ - z₀ =
          ((-(1 / 4 : ℝ) * Real.log (t / 2) - π * t / 4 : ℝ) : ℂ) +
            ((t / 2 * Real.log (t / 2) - π / 8 - t / 2 + 1 / (8 * t) : ℝ) : ℂ) * I +
            (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) * r₀ := by
      rw [hlog, hz₀_sub, hlog_split, hz₀_val]
      rw [mul_add (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
        ((Real.log (t / 2) : ℂ) + (π / 2 : ℝ) * I) (u₀ + r₀),
        mul_add (-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) u₀ r₀, hmain_u₀]
      push_cast; ring_nf; rw [I_sq]; ring
    rw [hcore_eq]
    have hre_r₀ : -(1 / 2 : ℝ) ≤ ((-(1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) * r₀).re :=
      le_trans (by norm_num) (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hr₀_term))
    have hre_th : -(1 / 2 : ℝ) ≤ (ZetaMomentsFC.Vendor.Stirling.theta z₀).re :=
      le_trans (by norm_num) (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans htheta))
    have hlog2pi : 0 ≤ Real.log (2 * π) / 2 := by
      have h2pi : 1 ≤ 2 * π := by have := Real.pi_gt_three; linarith only [this]
      exact div_nonneg (Real.log_nonneg h2pi) (by norm_num)
    have him_re : (((t / 2 * Real.log (t / 2) - π / 8 - t / 2 + 1 / (8 * t) : ℝ) : ℂ) * I).re = 0 := by
      simp
    rw [add_re, add_re, add_re, add_re, ofReal_re, him_re, ofReal_re]
    linarith only [hre_r₀, hre_th, hlog2pi]
  have hG_norm : Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2) - π * t / 4 - 2) ≤ ‖Complex.Gamma z₀‖ := by
    rw [hG, Complex.norm_exp]
    exact Real.exp_le_exp.mpr hre_exp
  have hpi_norm : ‖(π : ℂ) ^ (-s / 2)‖ = π ^ (-(1 / 4 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1; simp [s]; ring
  have hss_norm : t ^ 2 ≤ ‖s * (1 - s)‖ := by
    have hss : s * (1 - s) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
      simp only [s]; push_cast; ring_nf; rw [I_sq]; ring
    rw [hss, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith only
  have harch_ge : Real.exp (-2) * Real.exp (-(π * t / 4)) ≤ ‖archFactor s‖ := by
    unfold archFactor Gammaℝ
    rw [← mul_assoc, norm_mul, norm_mul, hpi_norm]
    have ht_dom : 1 ≤ t ^ 2 * π ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2)) := by
      have hexp_log : Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2)) = (t / 2) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      rw [hexp_log]
      have ht_pow : 4 ≤ t ^ 2 * (t / 2) ^ (-(1 / 4 : ℝ)) := by
        have ht2 : (t / 2) ^ (-(1 / 4 : ℝ)) ≥ (t / 2) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [ht]) (by norm_num)
        rw [Real.rpow_neg_one] at ht2
        have hmul_t : t ^ 2 * (t / 2)⁻¹ = 2 * t := by field_simp
        have hprod_t := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
        linarith only [hmul_t, hprod_t, ht]
      have hpi_ge : (1 / 4 : ℝ) ≤ π ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg Real.pi_pos.le, le_inv_comm₀ (by norm_num) (by positivity)]
        have h4inv : ((1 / 4 : ℝ)⁻¹) = (4 : ℝ) := by norm_num
        rw [h4inv]
        calc π ^ (1 / 4 : ℝ) ≤ 4 ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow Real.pi_pos.le Real.pi_le_four (by norm_num)
          _ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      have hprod := mul_le_mul_of_nonneg_right ht_pow (by positivity : (0 : ℝ) ≤ π ^ (-(1 / 4 : ℝ)))
      have h4 : 1 ≤ 4 * π ^ (-(1 / 4 : ℝ)) := by linarith only [hpi_ge]
      calc (1 : ℝ) ≤ 4 * π ^ (-(1 / 4 : ℝ)) := h4
        _ ≤ t ^ 2 * (t / 2) ^ (-(1 / 4 : ℝ)) * π ^ (-(1 / 4 : ℝ)) := hprod
        _ = t ^ 2 * π ^ (-(1 / 4 : ℝ)) * (t / 2) ^ (-(1 / 4 : ℝ)) := by ring
    have hexp_split : Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2) - π * t / 4 - 2) =
        Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2)) * (Real.exp (-2) * Real.exp (-(π * t / 4))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_split] at hG_norm
    calc Real.exp (-2) * Real.exp (-(π * t / 4))
        ≤ (t ^ 2 * π ^ (-(1 / 4 : ℝ)) * Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2))) *
            (Real.exp (-2) * Real.exp (-(π * t / 4))) :=
          le_mul_of_one_le_left (by positivity) ht_dom
      _ = t ^ 2 * π ^ (-(1 / 4 : ℝ)) *
            (Real.exp (-(1 / 4 : ℝ) * Real.log (t / 2)) *
              (Real.exp (-2) * Real.exp (-(π * t / 4)))) := by ring
      _ ≤ ‖s * (1 - s)‖ * π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (s / 2)‖ := by
          refine mul_le_mul ?_ hG_norm (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hss_norm (by positivity)
  have hsq_ge : Real.exp (-4) * Real.exp (-(π * t / 2)) ≤ ‖archFactor s‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) harch_ge 2
    calc Real.exp (-4) * Real.exp (-(π * t / 2))
        = (Real.exp (-2) * Real.exp (-(π * t / 4))) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ ‖archFactor s‖ ^ 2 := hsq
  rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (archFactor_half_ne_zero t)))]
  calc (1 : ℝ) = (Real.exp 4 * Real.exp (π * t / 2)) *
        (Real.exp (-4) * Real.exp (-(π * t / 2))) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]; simp
    _ ≤ Real.exp 4 * Real.exp (π * t / 2) * ‖archFactor s‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)

/-- Central-zone (`|v| ≤ t / 4`) Stirling kernel bound for `t ≥ 256`. -/
private lemma norm_stirling_kernel_central_le {t v : ℝ} (ht : 256 ≤ t) (hv : |v| ≤ t / 4) :
    ‖(R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖ ≤
      (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
  have ht0 : 0 < t := by linarith only [ht]
  set s : ℂ := (1 / 2 : ℂ) + I * t
  set w : ℂ := (1 : ℂ) + v * I
  have hw_ge1 : (1 : ℝ) ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
  have hexp_w2 : ‖Complex.exp (w ^ 2)‖ = Real.exp (1 - v ^ 2) := by
    simpa [w] using norm_exp_sq_add_mul_I 1 v
  let z₁ : ℂ := (s + w) / 2
  let z₀ : ℂ := s / 2
  let a : ℂ := ((t / 2 : ℝ) : ℂ) * I
  let u₁ : ℂ := (z₁ - a) / a
  let u₀ : ℂ := (z₀ - a) / a
  have ha_ne : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  have ha_norm : ‖a‖ = t / 2 := by
    simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact abs_of_pos (by positivity)
  have hz₁a : z₁ - a = (3 / 4 : ℂ) + ((v / 2 : ℝ) : ℂ) * I := by
    simp only [z₁, s, w, a]; push_cast; ring
  have hz₀a : z₀ - a = (1 / 4 : ℂ) := by
    simp only [z₀, s, a]; push_cast; ring
  have hz₁a_norm : ‖z₁ - a‖ ≤ 1 + |v| / 2 := by
    rw [hz₁a]
    have h := Complex.norm_le_abs_re_add_abs_im ((3 / 4 : ℂ) + ((v / 2 : ℝ) : ℂ) * I)
    have hre_z : ((3 / 4 : ℂ) + ((v / 2 : ℝ) : ℂ) * I).re = 3 / 4 := by
      simp only [add_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      norm_num
    have him_z : ((3 / 4 : ℂ) + ((v / 2 : ℝ) : ℂ) * I).im = v / 2 := by
      simp only [add_im, div_ofNat_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero]
      norm_num
    rw [hre_z, him_z, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith only [h]
  have hu₁_norm : ‖u₁‖ ≤ 1 / 2 := by
    simp only [u₁, norm_div, ha_norm]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hz₁a_norm, hv, ht]
  have hu₀_norm : ‖u₀‖ ≤ 1 / 2 := by
    simp only [u₀, hz₀a, norm_div, ha_norm]
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [ht]
  have hz₁_eq : z₁ = a * (1 + u₁) := by
    simp only [u₁]
    rw [one_add_div ha_ne, mul_div_cancel₀ _ ha_ne]
    ring
  have hz₀_eq : z₀ = a * (1 + u₀) := by
    simp only [u₀]
    rw [one_add_div ha_ne, mul_div_cancel₀ _ ha_ne]
    ring
  have hz₁_im : z₁.im = (t + v) / 2 := by
    have : z₁ = (3 / 4 : ℂ) + (((t + v) / 2 : ℝ) : ℂ) * I := by simp [z₁, s, w]; push_cast; ring
    rw [this]; simp
  have hz₀_im : z₀.im = t / 2 := by
    have : z₀ = (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by simp [z₀, s]; ring
    rw [this]; simp
  have htv_pos : 3 * t / 4 ≤ t + v := by
    have h := neg_le_of_abs_le hv
    linarith only [h]
  have hz₁_im_ne : z₁.im ≠ 0 := by rw [hz₁_im]; linarith only [htv_pos, ht0]
  have hz₀_im_ne : z₀.im ≠ 0 := by rw [hz₀_im]; positivity
  let stirlingErr : ℂ :=
    2 * ((z₁ - 1 / 2) * (Complex.log z₁ - Complex.log a) -
      (z₀ - 1 / 2) * (Complex.log z₀ - Complex.log a) - w / 2 +
      ZetaMomentsFC.Vendor.Stirling.theta z₁ - ZetaMomentsFC.Vendor.Stirling.theta z₀)
  have hGamma_ratio :
      (Gammaℝ (s + w) / Gammaℝ s) ^ 2 = R_main t v * Complex.exp stirlingErr := by
    rw [Gammaℝ_def, Gammaℝ_def, ZetaMomentsFC.Vendor.Stirling.Gamma_eq_exp hz₁_im_ne,
      ZetaMomentsFC.Vendor.Stirling.Gamma_eq_exp hz₀_im_ne]
    have hpi1 : (π : ℂ) ^ (-(s + w) / 2) = Complex.exp (-(s + w) / 2 * (Real.log π : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        ← Complex.ofReal_log Real.pi_pos.le, mul_comm]
    have hpi0 : (π : ℂ) ^ (-s / 2) = Complex.exp (-s / 2 * (Real.log π : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        ← Complex.ofReal_log Real.pi_pos.le, mul_comm]
    have hRmain : R_main t v = Complex.exp (w * (Complex.log a - (Real.log π : ℂ))) := by
      unfold R_main
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
        ← Complex.ofReal_log (by positivity), ← Complex.exp_add]
      congr 1
      have hloga : Complex.log a = (Real.log (t / 2) : ℂ) + (π / 2 : ℝ) * I := by
        simp only [a]
        rw [Complex.log_ofReal_mul (by positivity) I_ne_zero, Complex.log_I]
        push_cast; ring
      have hlog_div : Real.log (t / (2 * π)) = Real.log (t / 2) - Real.log π := by
        rw [show t / (2 * π) = (t / 2) / π by ring,
          Real.log_div (by positivity) Real.pi_ne_zero]
      rw [hloga, hlog_div]
      push_cast; ring
    change ((π : ℂ) ^ (-(s + w) / 2) *
        Complex.exp ((z₁ - 1 / 2) * Complex.log z₁ - z₁ + (Real.log (2 * π) / 2 : ℝ) +
          ZetaMomentsFC.Vendor.Stirling.theta z₁) /
        ((π : ℂ) ^ (-s / 2) *
          Complex.exp ((z₀ - 1 / 2) * Complex.log z₀ - z₀ + (Real.log (2 * π) / 2 : ℝ) +
            ZetaMomentsFC.Vendor.Stirling.theta z₀))) ^ 2 =
      R_main t v * Complex.exp stirlingErr
    rw [hpi1, hpi0, hRmain, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [stirlingErr, z₁, z₀]
    push_cast; ring
  have hlog1 : Complex.log z₁ - Complex.log a = Complex.log (1 + u₁) := by
    have hl := log_mul_I_pos_one_add (r := t / 2) (by positivity) hu₁_norm
    have hl_a : Complex.log a = (Real.log (t / 2) : ℂ) + (π / 2 : ℝ) * I := by
      simp only [a]; rw [Complex.log_ofReal_mul (by positivity) I_ne_zero, Complex.log_I]
      push_cast; ring
    rw [← hz₁_eq, ← hl_a] at hl
    linear_combination hl
  have hlog0 : Complex.log z₀ - Complex.log a = Complex.log (1 + u₀) := by
    have hl := log_mul_I_pos_one_add (r := t / 2) (by positivity) hu₀_norm
    have hl_a : Complex.log a = (Real.log (t / 2) : ℂ) + (π / 2 : ℝ) * I := by
      simp only [a]; rw [Complex.log_ofReal_mul (by positivity) I_ne_zero, Complex.log_I]
      push_cast; ring
    rw [← hz₀_eq, ← hl_a] at hl
    linear_combination hl
  have hst_norm : ‖stirlingErr‖ ≤ 60 * (1 + v ^ 2) / t := by
    let r₁ : ℂ := Complex.log (1 + u₁) - u₁
    let r₀ : ℂ := Complex.log (1 + u₀) - u₀
    have hr₁ : ‖r₁‖ ≤ 2 * ‖u₁‖ ^ 2 := norm_log_one_add_sub_le hu₁_norm
    have hr₀ : ‖r₀‖ ≤ 2 * ‖u₀‖ ^ 2 := norm_log_one_add_sub_le hu₀_norm
    have halg : (z₁ - 1 / 2) * (Complex.log z₁ - Complex.log a) -
          (z₀ - 1 / 2) * (Complex.log z₀ - Complex.log a) - w / 2 =
        ((z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)) / a +
          (z₁ - 1 / 2) * r₁ - (z₀ - 1 / 2) * r₀ := by
      rw [hlog1, hlog0]
      have h1 : Complex.log (1 + u₁) = u₁ + r₁ := by simp [r₁]
      have h0 : Complex.log (1 + u₀) = u₀ + r₀ := by simp [r₀]
      have hw2 : z₁ - z₀ = w / 2 := by simp [z₁, z₀]; ring
      rw [h1, h0, ← hw2]
      simp only [u₁, u₀]
      field_simp [ha_ne]
      ring
    have hb_quad : ‖((z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)) / a‖ ≤
        8 * (1 + v ^ 2) / t := by
      rw [norm_div, ha_norm]
      have hw_norm : ‖w‖ ≤ 1 + |v| := by
        have h := Complex.norm_le_abs_re_add_abs_im w; simpa [w] using h
      have hnum : ‖(z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)‖ ≤ 4 * (1 + v ^ 2) := by
        calc ‖(z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)‖
            ≤ ‖(z₁ - a) ^ 2‖ + ‖(z₀ - a) ^ 2‖ + ‖(1 / 2 : ℂ) * (w / 2)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ (1 + |v| / 2) ^ 2 + (1 / 4) ^ 2 + (1 + |v|) / 4 := by
              rw [norm_pow, norm_pow, hz₀a, norm_mul, norm_div]
              have h1 : ‖z₁ - a‖ ^ 2 ≤ (1 + |v| / 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hz₁a_norm 2
              norm_num at h1 ⊢
              linarith only [h1, hw_norm]
          _ ≤ 4 * (1 + v ^ 2) := by
              have hsqv := sq_abs v
              have hsq1 := sq_nonneg (|v| - 1)
              have habsv := abs_nonneg v
              nlinarith only [hsqv, hsq1, habsv]
      calc ‖(z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)‖ / (t / 2)
          ≤ 4 * (1 + v ^ 2) / (t / 2) := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 8 * (1 + v ^ 2) / t := by ring
    have hb_r₁ : ‖(z₁ - 1 / 2) * r₁‖ ≤ 16 * (1 + v ^ 2) / t := by
      rw [norm_mul]
      have hz₁_norm : ‖z₁ - 1 / 2‖ ≤ t := by
        have hrew : z₁ - 1 / 2 = (z₁ - a) + a - 1 / 2 := by ring
        rw [hrew]
        calc ‖(z₁ - a) + a - 1 / 2‖ ≤ ‖z₁ - a‖ + ‖a‖ + ‖(1 / 2 : ℂ)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ (1 + |v| / 2) + t / 2 + 1 / 2 := by
              rw [ha_norm]; norm_num; linarith only [hz₁a_norm]
          _ ≤ t := by linarith only [hv, ht]
      have hu₁_bound : ‖u₁‖ ≤ (1 + |v|) / (t / 2) := by
        simp only [u₁, norm_div, ha_norm]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have habsv := abs_nonneg v
        linarith only [hz₁a_norm, habsv]
      have hr₁' : ‖r₁‖ ≤ 2 * ((1 + |v|) / (t / 2)) ^ 2 :=
        hr₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu₁_bound 2) (by norm_num))
      calc ‖z₁ - 1 / 2‖ * ‖r₁‖
          ≤ t * (2 * ((1 + |v|) / (t / 2)) ^ 2) :=
            mul_le_mul hz₁_norm hr₁' (norm_nonneg _) (by positivity)
        _ = 8 * (1 + |v|) ^ 2 / t := by field_simp; ring
        _ ≤ 16 * (1 + v ^ 2) / t := by
            refine div_le_div_of_nonneg_right ?_ ht0.le
            have hsqv := sq_abs v
            have hsq1 := sq_nonneg (|v| - 1)
            nlinarith only [hsqv, hsq1]
    have hb_r₀ : ‖(z₀ - 1 / 2) * r₀‖ ≤ (1 + v ^ 2) / t := by
      rw [norm_mul]
      have hz₀_norm : ‖z₀ - 1 / 2‖ ≤ t := by
        have hrew : z₀ - 1 / 2 = (z₀ - a) + a - 1 / 2 := by ring
        rw [hrew]
        calc ‖(z₀ - a) + a - 1 / 2‖ ≤ ‖z₀ - a‖ + ‖a‖ + ‖(1 / 2 : ℂ)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ = 1 / 4 + t / 2 + 1 / 2 := by rw [hz₀a, ha_norm]; norm_num
          _ ≤ t := by linarith only [ht]
      have hu₀_eq : ‖u₀‖ = 1 / (2 * t) := by
        simp only [u₀, hz₀a, norm_div, ha_norm]; norm_num; ring
      rw [hu₀_eq] at hr₀
      calc ‖z₀ - 1 / 2‖ * ‖r₀‖ ≤ t * (2 * (1 / (2 * t)) ^ 2) :=
            mul_le_mul hz₀_norm hr₀ (norm_nonneg _) (by positivity)
        _ = (1 / 2) / t := by field_simp
        _ ≤ (1 + v ^ 2) / t := by
            refine div_le_div_of_nonneg_right ?_ ht0.le
            have hsq := sq_nonneg v
            linarith only [hsq]
    have hb_th₁ : ‖ZetaMomentsFC.Vendor.Stirling.theta z₁‖ ≤ (1 + v ^ 2) / t := by
      have h := ZetaMomentsFC.Vendor.Stirling.norm_theta_le hz₁_im_ne
      have him_ge : 3 * t / 8 ≤ |z₁.im| := by
        rw [hz₁_im, abs_of_pos (by linarith only [htv_pos, ht0])]
        linarith only [htv_pos]
      have h1 : 1 / (12 * |z₁.im|) ≤ 1 / (2 * t) := by
        rw [div_le_div_iff₀ (by linarith only [him_ge, ht0]) (by positivity)]
        linarith only [him_ge, ht0]
      have h2 : 1 / (24 * z₁.im ^ 2) ≤ 1 / (2 * t) := by
        rw [← sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq_im := mul_le_mul him_ge him_ge (by positivity) (by linarith only [him_ge, ht0])
        nlinarith only [hsq_im, ht]
      have hsum_half : 1 / (2 * t) + 1 / (2 * t) = 1 / t := by ring
      calc ‖ZetaMomentsFC.Vendor.Stirling.theta z₁‖
          ≤ 1 / (2 * t) + 1 / (2 * t) := h.trans (add_le_add h1 h2)
        _ = 1 / t := hsum_half
        _ ≤ (1 + v ^ 2) / t := div_le_div_of_nonneg_right (by have := sq_nonneg v; linarith only [this]) ht0.le
    have hb_th₀ : ‖ZetaMomentsFC.Vendor.Stirling.theta z₀‖ ≤ (1 + v ^ 2) / t := by
      have h := ZetaMomentsFC.Vendor.Stirling.norm_theta_le hz₀_im_ne
      rw [hz₀_im, abs_of_pos (by positivity)] at h
      have h1 : 1 / (12 * (t / 2)) ≤ 1 / (2 * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [ht]
      have h2 : 1 / (24 * (t / 2) ^ 2) ≤ 1 / (2 * t) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [ht]
      have hsum_half : 1 / (2 * t) + 1 / (2 * t) = 1 / t := by ring
      calc ‖ZetaMomentsFC.Vendor.Stirling.theta z₀‖
          ≤ 1 / (2 * t) + 1 / (2 * t) := h.trans (add_le_add h1 h2)
        _ = 1 / t := hsum_half
        _ ≤ (1 + v ^ 2) / t := div_le_div_of_nonneg_right (by have := sq_nonneg v; linarith only [this]) ht0.le
    change ‖2 * (((z₁ - 1 / 2) * (Complex.log z₁ - Complex.log a) -
        (z₀ - 1 / 2) * (Complex.log z₀ - Complex.log a) - w / 2) +
      ZetaMomentsFC.Vendor.Stirling.theta z₁ - ZetaMomentsFC.Vendor.Stirling.theta z₀)‖ ≤
      60 * (1 + v ^ 2) / t
    rw [halg, norm_mul, Complex.norm_ofNat]
    set qA : ℂ := ((z₁ - a) ^ 2 - (z₀ - a) ^ 2 - (1 / 2 : ℂ) * (w / 2)) / a
    set qB : ℂ := (z₁ - 1 / 2) * r₁
    set qC : ℂ := (z₀ - 1 / 2) * r₀
    set qD : ℂ := ZetaMomentsFC.Vendor.Stirling.theta z₁
    set qE : ℂ := ZetaMomentsFC.Vendor.Stirling.theta z₀
    have ht1 := norm_sub_le (qA + qB - qC + qD) qE
    have ht2 := norm_add_le (qA + qB - qC) qD
    have ht3 := norm_sub_le (qA + qB) qC
    have ht4 := norm_add_le qA qB
    have hsum30 : 8 * (1 + v ^ 2) / t + 16 * (1 + v ^ 2) / t + (1 + v ^ 2) / t +
        (1 + v ^ 2) / t + (1 + v ^ 2) / t ≤ 30 * (1 + v ^ 2) / t := by
      have hv2_pos : 0 ≤ (1 + v ^ 2) / t := div_nonneg (by positivity) ht0.le
      have hring : 8 * (1 + v ^ 2) / t + 16 * (1 + v ^ 2) / t + (1 + v ^ 2) / t +
          (1 + v ^ 2) / t + (1 + v ^ 2) / t = 27 * ((1 + v ^ 2) / t) := by ring
      have h30 : 30 * (1 + v ^ 2) / t = 30 * ((1 + v ^ 2) / t) := by ring
      rw [hring, h30]
      linarith only [hv2_pos]
    have h2_30 : 2 * (30 * (1 + v ^ 2) / t) = 60 * (1 + v ^ 2) / t := by ring
    linarith only [ht1, ht2, ht3, ht4, hb_quad, hb_r₁, hb_r₀, hb_th₁, hb_th₀, hsum30, h2_30]
  -- Combine polynomial ratio `P_rat ^ 2` and `exp stirlingErr`
  let P_rat : ℂ := ((s + w) * (1 - (s + w))) / (s * (1 - s))
  have hRarch_eq : R_arch t v = R_main t v * (P_rat ^ 2 * Complex.exp stirlingErr) := by
    unfold R_arch archFactor
    change (((s + w) * (1 - (s + w)) * Gammaℝ (s + w)) / (s * (1 - s) * Gammaℝ s)) ^ 2 =
      R_main t v * (P_rat ^ 2 * Complex.exp stirlingErr)
    have hsplit : ((s + w) * (1 - (s + w)) * Gammaℝ (s + w)) / (s * (1 - s) * Gammaℝ s) =
        P_rat * (Gammaℝ (s + w) / Gammaℝ s) := mul_div_mul_comm _ _ _ _
    rw [hsplit, mul_pow, hGamma_ratio]
    ring
  have hPrat_sub : ‖P_rat ^ 2 - 1‖ ≤ 18 * (1 + v ^ 2) / t := by
    have hss : s * (1 - s) = ((1 / 4 + t ^ 2 : ℝ) : ℂ) := by
      simp only [s]; push_cast; ring_nf; rw [I_sq]; ring
    have hss_ne : s * (1 - s) ≠ 0 := by
      rw [hss]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hdiff : P_rat - 1 = w * (-2 * I * t - w) / (s * (1 - s)) := by
      dsimp only [P_rat]
      rw [div_sub_one hss_ne]
      congr 1; simp only [s]; ring
    have hw_norm : ‖w‖ ≤ 1 + |v| := by
      have h := Complex.norm_le_abs_re_add_abs_im w; simpa [w] using h
    have h2t_norm : ‖-2 * I * t - w‖ ≤ 3 * t := by
      calc ‖-2 * I * t - w‖ ≤ ‖-2 * I * t‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 2 * t + (1 + |v|) := by
            have h2i : ‖-2 * I * (t : ℂ)‖ = 2 * t := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
              ring
            linarith only [h2i, hw_norm]
        _ ≤ 3 * t := by linarith only [hv, ht]
    have hP1 : ‖P_rat - 1‖ ≤ 3 * (1 + |v|) / t := by
      rw [hdiff, norm_div, norm_mul, hss, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      calc ‖w‖ * ‖-2 * I * t - w‖ / (1 / 4 + t ^ 2)
          ≤ (1 + |v|) * (3 * t) / t ^ 2 := by
            rw [div_eq_mul_inv (_ * _), div_eq_mul_inv (_ * _)]
            exact mul_le_mul (mul_le_mul hw_norm h2t_norm (norm_nonneg _) (by positivity))
              (inv_anti₀ (sq_pos_of_pos ht0) (by linarith only [sq_nonneg t]))
              (by positivity) (by positivity)
        _ = 3 * (1 + |v|) / t := by field_simp
    have hP1_le1 : ‖P_rat - 1‖ ≤ 1 := by
      calc ‖P_rat - 1‖ ≤ 3 * (1 + |v|) / t := hP1
        _ ≤ 1 := by rw [div_le_one ht0]; linarith only [hv, ht]
    have hP_plus : ‖P_rat + 1‖ ≤ 3 := by
      calc ‖P_rat + 1‖ = ‖(P_rat - 1) + 2‖ := by ring_nf
        _ ≤ ‖P_rat - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 := by rw [Complex.norm_ofNat]; linarith only [hP1_le1]
    calc ‖P_rat ^ 2 - 1‖ = ‖(P_rat - 1) * (P_rat + 1)‖ := by ring_nf
      _ = ‖P_rat - 1‖ * ‖P_rat + 1‖ := norm_mul _ _
      _ ≤ (3 * (1 + |v|) / t) * 3 := mul_le_mul hP1 hP_plus (norm_nonneg _) (by positivity)
      _ = 9 * (1 + |v|) / t := by ring
      _ ≤ 18 * (1 + v ^ 2) / t := by
          refine div_le_div_of_nonneg_right ?_ ht0.le
          have hsqv := sq_abs v
          have hsq1 := sq_nonneg (|v| - 1)
          have habsv := abs_nonneg v
          nlinarith only [hsqv, hsq1, habsv]
  have hst_lin : ‖stirlingErr‖ ≤ 1 + 15 * |v| := by
    have hv2 : v ^ 2 / t ≤ |v| / 4 := by
      rw [← sq_abs, sq, mul_div_assoc]
      have hvt : |v| / t ≤ 1 / 4 := (div_le_iff₀ ht0).mpr (by linarith only [hv])
      have habsv := abs_nonneg v
      nlinarith only [hvt, habsv]
    have h1t : 60 / t ≤ 1 := by rw [div_le_one ht0]; linarith only [ht]
    calc ‖stirlingErr‖ ≤ 60 * (1 + v ^ 2) / t := hst_norm
      _ = 60 / t + 60 * (v ^ 2 / t) := by ring
      _ ≤ 1 + 60 * (|v| / 4) := by linarith only [h1t, hv2]
      _ = 1 + 15 * |v| := by ring
  have hcomb : ‖P_rat ^ 2 * Complex.exp stirlingErr - 1‖ ≤
      78 * ((1 + v ^ 2) / t) * Real.exp (1 + 15 * |v|) := by
    have hdecomp : P_rat ^ 2 * Complex.exp stirlingErr - 1 =
        (P_rat ^ 2 - 1) * Complex.exp stirlingErr + (Complex.exp stirlingErr - 1) := by ring
    rw [hdecomp]
    have hexp_le : ‖Complex.exp stirlingErr‖ ≤ Real.exp ‖stirlingErr‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (Complex.re_le_norm _)
    have hexp_mon : Real.exp ‖stirlingErr‖ ≤ Real.exp (1 + 15 * |v|) :=
      Real.exp_le_exp.mpr hst_lin
    calc ‖(P_rat ^ 2 - 1) * Complex.exp stirlingErr + (Complex.exp stirlingErr - 1)‖
        ≤ ‖P_rat ^ 2 - 1‖ * ‖Complex.exp stirlingErr‖ + ‖Complex.exp stirlingErr - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (18 * (1 + v ^ 2) / t) * Real.exp ‖stirlingErr‖ +
            ‖stirlingErr‖ * Real.exp ‖stirlingErr‖ :=
          add_le_add (mul_le_mul hPrat_sub hexp_le (norm_nonneg _) (by positivity))
            (norm_cexp_sub_one_le_exp stirlingErr)
      _ ≤ (78 * (1 + v ^ 2) / t) * Real.exp (1 + 15 * |v|) := by
          have hsum : 18 * (1 + v ^ 2) / t + ‖stirlingErr‖ ≤ 78 * (1 + v ^ 2) / t := by
            have h60 : 18 * (1 + v ^ 2) / t + 60 * (1 + v ^ 2) / t = 78 * (1 + v ^ 2) / t := by ring
            linarith only [hst_norm, h60]
          rw [← add_mul]
          exact mul_le_mul hsum hexp_mon (Real.exp_pos _).le (by positivity)
      _ = 78 * ((1 + v ^ 2) / t) * Real.exp (1 + 15 * |v|) := by ring
  have hdiff_R : R_arch t v - R_main t v = R_main t v * (P_rat ^ 2 * Complex.exp stirlingErr - 1) := by
    rw [hRarch_eq]; ring
  rw [hdiff_R, norm_div, norm_mul, norm_mul, norm_R_main_eq ht0, hexp_w2]
  refine ((div_le_self (by positivity) hw_ge1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity))).trans ?_
  have hquad_exp : Real.exp (-(π / 2) * v) * Real.exp (1 + 15 * |v|) * Real.exp (1 - v ^ 2) ≤
      Real.exp 120 * Real.exp (-(v ^ 2 / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpiv : -(π / 2) * v ≤ 2 * |v| := by
      have h1 : -v ≤ |v| := neg_le_abs v
      have hpi : π / 2 ≤ 2 := by have := Real.pi_le_four; linarith only [this]
      have habsv := abs_nonneg v
      have hpipos := Real.pi_pos
      nlinarith only [h1, hpi, habsv, hpipos]
    have hsq_comp : 17 * |v| ≤ (3 / 4 : ℝ) * v ^ 2 + 118 := by
      have hsq : 0 ≤ (3 / 4 : ℝ) * (|v| - 34 / 3) ^ 2 := by positivity
      have hsqv := sq_abs v
      nlinarith only [hsq, hsqv]
    linarith only [hpiv, hsq_comp]
  have hv24 : 1 + v ^ 2 ≤ 2 * (1 + v ^ 4) := by
    have h := sq_nonneg (v ^ 2 - 1)
    nlinarith only [h]
  have h78' : 78 / (2 * π) ≤ 20000 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.pi_gt_three
    linarith only [this]
  calc (t / (2 * π)) * Real.exp (-(π / 2) * v) *
        (78 * ((1 + v ^ 2) / t) * Real.exp (1 + 15 * |v|)) * Real.exp (1 - v ^ 2)
      = (78 / (2 * π)) * (1 + v ^ 2) *
          (Real.exp (-(π / 2) * v) * Real.exp (1 + 15 * |v|) * Real.exp (1 - v ^ 2)) := by
        field_simp
    _ ≤ 20000 * (2 * (1 + v ^ 4)) * (Real.exp 120 * Real.exp (-(v ^ 2 / 4))) :=
        mul_le_mul (mul_le_mul h78' hv24 (by positivity) (by norm_num))
          hquad_exp (by positivity) (by positivity)
    _ = (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring

/-- Tail-zone (`|v| > t / 4`) Stirling kernel bound for `t ≥ 256`. -/
private lemma norm_stirling_kernel_tail_le {t v : ℝ} (ht : 256 ≤ t) (hv : t / 4 < |v|) :
    ‖(R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖ ≤
      (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
  have ht0 : 0 < t := by linarith only [ht]
  set s : ℂ := (1 / 2 : ℂ) + I * t
  set w : ℂ := (1 : ℂ) + v * I
  have hw_ge1 : (1 : ℝ) ≤ ‖w‖ := by simpa [w] using Complex.abs_re_le_norm w
  have hexp_w2 : ‖Complex.exp (w ^ 2)‖ = Real.exp (1 - v ^ 2) := by
    simpa [w] using norm_exp_sq_add_mul_I 1 v
  have hv_ge64 : 64 ≤ |v| := by linarith only [ht, hv]
  have htv_sq : t ≤ v ^ 2 / 16 := by
    have h1 : (t / 4) ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (by positivity) hv.le 2
    nlinarith only [h1, ht]
  have harch_num : ‖archFactor (s + w)‖ ^ 2 ≤ 196 * (4 + t + |v|) ^ 4 := by
    unfold archFactor Gammaℝ
    have hre_sw : (s + w).re = 3 / 2 := by simp [s, w]; norm_num
    have hG : ‖Complex.Gamma ((s + w) / 2)‖ ≤ 7 := by
      have hre2 : ((s + w) / 2).re = 3 / 4 := by rw [Complex.div_ofNat_re, hre_sw]; norm_num
      exact (norm_Gamma_le_Gamma_re (by rw [hre2]; norm_num)).trans
        (Real_Gamma_le_seven (by rw [hre2]; norm_num) (by rw [hre2]; norm_num))
    have hpi : ‖(π : ℂ) ^ (-(s + w) / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      have hre2 : (-(s + w) / 2).re = -(3 / 4 : ℝ) := by
        rw [neg_div, neg_re, Complex.div_ofNat_re, hre_sw]; norm_num
      rw [hre2, Real.rpow_neg Real.pi_pos.le, inv_le_one_iff₀]
      right
      exact Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have hsw_norm : ‖s + w‖ ≤ 2 + t + |v| := by
      have h := Complex.norm_le_abs_re_add_abs_im (s + w)
      have him : |(s + w).im| ≤ t + |v| := by
        have him_eq : (s + w).im = t + v := by simp [s, w]
        rw [him_eq]
        exact (abs_add_le t v).trans (by rw [abs_of_pos ht0])
      rw [hre_sw, abs_of_pos (by norm_num)] at h
      linarith only [h, him]
    have h1sw_norm : ‖1 - (s + w)‖ ≤ 2 + t + |v| := by
      have h := Complex.norm_le_abs_re_add_abs_im (1 - (s + w))
      have hre1 : |(1 - (s + w)).re| = 1 / 2 := by simp [hre_sw]; norm_num
      have him1 : |(1 - (s + w)).im| ≤ t + |v| := by
        have him_eq : (1 - (s + w)).im = -(t + v) := by simp [s, w]
        rw [him_eq, abs_neg]
        exact (abs_add_le t v).trans (by rw [abs_of_pos ht0])
      linarith only [h, hre1, him1]
    have hprod : ‖(s + w) * (1 - (s + w)) * ((π : ℂ) ^ (-(s + w) / 2) * Complex.Gamma ((s + w) / 2))‖ ≤
        14 * (4 + t + |v|) ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul]
      have hp1 : ‖s + w‖ * ‖1 - (s + w)‖ ≤ (4 + t + |v|) ^ 2 := by
        calc ‖s + w‖ * ‖1 - (s + w)‖ ≤ (2 + t + |v|) * (2 + t + |v|) :=
              mul_le_mul hsw_norm h1sw_norm (norm_nonneg _) (by positivity)
          _ ≤ (4 + t + |v|) ^ 2 := by
              have habsv := abs_nonneg v
              nlinarith only [habsv, ht0]
      have hp2 : ‖(π : ℂ) ^ (-(s + w) / 2)‖ * ‖Complex.Gamma ((s + w) / 2)‖ ≤ 7 :=
        (mul_le_mul hpi hG (norm_nonneg _) zero_le_one).trans (by norm_num)
      calc ‖s + w‖ * ‖1 - (s + w)‖ * (‖(π : ℂ) ^ (-(s + w) / 2)‖ * ‖Complex.Gamma ((s + w) / 2)‖)
          ≤ (4 + t + |v|) ^ 2 * 7 :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ ≤ 14 * (4 + t + |v|) ^ 2 := by
            have hsq_nn := sq_nonneg (4 + t + |v|)
            linarith only [hsq_nn]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
    have hring : (14 * (4 + t + |v|) ^ 2) ^ 2 = 196 * (4 + t + |v|) ^ 4 := by ring
    linarith only [hsq, hring]
  have harch_part : ‖R_arch t v‖ * Real.exp (1 - v ^ 2) ≤
      20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
    unfold R_arch
    rw [norm_pow, norm_div, div_pow, div_eq_mul_one_div]
    change ‖archFactor (s + w)‖ ^ 2 * (1 / ‖archFactor s‖ ^ 2) * Real.exp (1 - v ^ 2) ≤ _
    have hinv := inv_norm_archFactor_half_sq_le ht
    have h4tv : (4 + t + |v|) ^ 4 ≤ (6 * |v|) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hv, hv_ge64]) 4
    have hexp_tail : Real.exp 4 * Real.exp (π * t / 2) * Real.exp (1 - v ^ 2) ≤
        Real.exp 5 * Real.exp (-(v ^ 2 / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpit : π * t / 2 ≤ 2 * t := by
        have hpi4 := Real.pi_le_four
        nlinarith only [hpi4, ht0]
      nlinarith only [hpit, htv_sq]
    have h64 : 196 * (6 : ℝ) ^ 4 * Real.exp 5 ≤ 20000 * Real.exp 120 := by
      have he115 : (100 : ℝ) ≤ Real.exp 115 := by
        have h := Real.add_one_le_exp 115; linarith only [h]
      have hsplit : Real.exp 120 = Real.exp 5 * Real.exp 115 := by rw [← Real.exp_add]; norm_num
      rw [hsplit]
      have he5_pos := Real.exp_pos 5
      nlinarith only [he115, he5_pos]
    calc ‖archFactor (s + w)‖ ^ 2 * (1 / ‖archFactor s‖ ^ 2) * Real.exp (1 - v ^ 2)
        ≤ (196 * (6 * |v|) ^ 4) * (Real.exp 4 * Real.exp (π * t / 2)) * Real.exp (1 - v ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (harch_num.trans (mul_le_mul_of_nonneg_left h4tv (by norm_num)))
            hinv (by positivity) (by positivity)
      _ = 196 * (6 : ℝ) ^ 4 * v ^ 4 *
            (Real.exp 4 * Real.exp (π * t / 2) * Real.exp (1 - v ^ 2)) := by
          have hv4 : |v| ^ 4 = v ^ 4 := by
            calc |v| ^ 4 = (|v| ^ 2) ^ 2 := by ring
              _ = (v ^ 2) ^ 2 := by rw [sq_abs]
              _ = v ^ 4 := by ring
          rw [mul_pow, hv4]; ring
      _ ≤ 196 * (6 : ℝ) ^ 4 * (1 + v ^ 4) * (Real.exp 5 * Real.exp (-(v ^ 2 / 4))) := by
          refine mul_le_mul ?_ hexp_tail (by positivity) (by positivity)
          have hv4_nn : 0 ≤ v ^ 4 := by positivity
          linarith only [hv4_nn]
      _ ≤ 20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
          calc 196 * (6 : ℝ) ^ 4 * (1 + v ^ 4) * (Real.exp 5 * Real.exp (-(v ^ 2 / 4)))
              = (196 * (6 : ℝ) ^ 4 * Real.exp 5) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring
            _ ≤ (20000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) :=
                mul_le_mul_of_nonneg_right h64 (by positivity)
  have hmain_part : ‖R_main t v‖ * Real.exp (1 - v ^ 2) ≤
      20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
    rw [norm_R_main_eq ht0]
    have ht_le : t / (2 * π) ≤ 1 + v ^ 4 := by
      have hv2_le : v ^ 2 / 16 ≤ 1 + v ^ 4 := by
        have h := sq_nonneg (v ^ 2 - 1)
        have hv2 := sq_nonneg v
        nlinarith only [h, hv2]
      have hpi1 : 1 ≤ 2 * π := by have := Real.pi_gt_three; linarith only [this]
      have ht_div : t / (2 * π) ≤ t := div_le_self ht0.le hpi1
      linarith only [ht_div, htv_sq, hv2_le]
    have hexp_tail2 : Real.exp (-(π / 2) * v) * Real.exp (1 - v ^ 2) ≤
        Real.exp 5 * Real.exp (-(v ^ 2 / 4)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hpiv : -(π / 2) * v ≤ 2 * |v| := by
        have h1 : -v ≤ |v| := neg_le_abs v
        have hpi4 := Real.pi_le_four
        have hpipos := Real.pi_pos
        have habsv := abs_nonneg v
        nlinarith only [h1, hpi4, hpipos, habsv]
      have hsq : 2 * |v| ≤ (3 / 4 : ℝ) * v ^ 2 + 4 := by
        have h0 : 0 ≤ (3 / 4 : ℝ) * (|v| - 4 / 3) ^ 2 := by positivity
        have hsqv := sq_abs v
        nlinarith only [h0, hsqv]
      linarith only [hpiv, hsq]
    have he5 : Real.exp 5 ≤ 20000 * Real.exp 120 := by
      have h1 : Real.exp 5 ≤ Real.exp 120 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_pos 120
      linarith only [h1, h2]
    calc (t / (2 * π)) * Real.exp (-(π / 2) * v) * Real.exp (1 - v ^ 2)
        ≤ (1 + v ^ 4) * (Real.exp 5 * Real.exp (-(v ^ 2 / 4))) := by
          rw [mul_assoc]
          exact mul_le_mul ht_le hexp_tail2 (by positivity) (by positivity)
      _ = Real.exp 5 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring
      _ ≤ 20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) :=
          mul_le_mul_of_nonneg_right he5 (by positivity)
  rw [norm_div, norm_mul, hexp_w2]
  refine (div_le_self (by positivity) hw_ge1).trans ?_
  calc ‖R_arch t v - R_main t v‖ * Real.exp (1 - v ^ 2)
      ≤ (‖R_arch t v‖ + ‖R_main t v‖) * Real.exp (1 - v ^ 2) :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
    _ = ‖R_arch t v‖ * Real.exp (1 - v ^ 2) + ‖R_main t v‖ * Real.exp (1 - v ^ 2) := add_mul _ _ _
    _ ≤ (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
        have hsum : 20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) +
            20000 * Real.exp 120 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) =
            (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring
        linarith only [harch_part, hmain_part, hsum]

/-- Pointwise bound on the Stirling kernel error for all `v : ℝ` and `t ≥ 256`:
`‖(R_arch t v - R_main t v) * exp ((1 + i v)²) / (1 + i v)‖ ≤ C_K * (1 + v ^ 4) * exp (-v ^ 2 / 4)`. -/
private lemma norm_stirling_kernel_le {t : ℝ} (ht : 256 ≤ t) (v : ℝ) :
    ‖(R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖ ≤
      (40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
  by_cases hv : |v| ≤ t / 4
  · exact norm_stirling_kernel_central_le ht hv
  · exact norm_stirling_kernel_tail_le ht (lt_of_not_ge hv)

/-- **Uniform `O(1)` bound on `B t - B_main t` for `t ≥ 256`**. -/
theorem norm_B_sub_B_main_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 256 ≤ t → ‖B t - B_main t‖ ≤ C := by
  have hg_int : Integrable fun v : ℝ => (1 + v ^ 4) * Real.exp (-(v ^ 2 / 4)) := by
    have hgauss : Integrable fun v : ℝ => Real.exp (-(1 / 8 : ℝ) * v ^ 2) :=
      integrable_exp_neg_mul_sq (by norm_num)
    refine (hgauss.const_mul 256).mono' ?_ ?_
    · exact ((continuous_const.add (continuous_pow 4)).mul
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 4 |>.neg))).aestronglyMeasurable
    · filter_upwards with v
      rw [Real.norm_of_nonneg (by positivity)]
      have hv4 : 1 + v ^ 4 ≤ 256 * Real.exp (v ^ 2 / 8) := by
        have h1 := Real.add_one_le_exp (v ^ 2 / 16)
        have h2 : (1 + v ^ 2 / 16) ^ 2 ≤ (Real.exp (v ^ 2 / 16)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
        have h3 : (Real.exp (v ^ 2 / 16)) ^ 2 = Real.exp (v ^ 2 / 8) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h3] at h2
        have h4 : 1 + v ^ 4 ≤ 256 * (1 + v ^ 2 / 16) ^ 2 := by
          have hv2_nn := sq_nonneg v
          nlinarith only [hv2_nn]
        linarith only [h4, mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 256)]
      calc (1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))
          ≤ 256 * Real.exp (v ^ 2 / 8) * Real.exp (-(v ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right hv4 (by positivity)
        _ = 256 * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set S_32 : ℝ := ∑' n : ℕ,
    ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hS_nonneg : 0 ≤ S_32 :=
    tsum_nonneg fun n => by positivity
  set C_final : ℝ := (2 * π)⁻¹ * (40000 * Real.exp 120 * S_32) *
    ∫ v : ℝ, (1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))
  have hC_nonneg : 0 ≤ C_final := by
    refine mul_nonneg (mul_nonneg (by positivity) (by positivity)) ?_
    exact integral_nonneg fun v => by positivity
  refine ⟨C_final, hC_nonneg, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith only [ht]
  have hB_eq : B t = ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
      R_arch t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
        Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) := by
    unfold B
    rw [verticalIntegral'_eq_two_pi_inv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    unfold afeIntegrand R_arch
    have hsw_eq : (1 / 2 : ℂ) + I * t + (((1 : ℝ) : ℂ) + v * I) = (3 / 2 : ℂ) + (t + v) * I := by
      push_cast; ring
    have hsw_eq' : (1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I) = (3 / 2 : ℂ) + (t + v) * I := by
      ring
    have hre : 0 < ((3 / 2 : ℂ) + (t + v) * I).re := by simp
    have hne1 : (3 / 2 : ℂ) + (t + v) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    rw [hsw_eq, hsw_eq', Xi_eq_arch_mul_zeta hre hne1]
    push_cast; ring
  have hzeta_32 : ∀ v : ℝ, ‖riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2‖ ≤ S_32 := by
    intro v
    have htsum := LeanClassics.ZetaFourthMoment.sq_zeta_eq_tsum
      (s := (3 / 2 : ℂ) + (t + v) * I) (by simp; norm_num)
    rw [htsum]
    have hsum_d : Summable fun n : ℕ =>
        ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      LeanClassics.ZetaFourthMoment.summable_sigma_zero (by norm_num)
    have hterm_norm : ∀ n : ℕ,
        ‖((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℂ) *
          (1 / ((n : ℂ) + 1) ^ ((3 / 2 : ℂ) + (t + v) * I))‖ =
        ((ArithmeticFunction.sigma 0 (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      intro n
      rw [norm_mul, norm_div, Complex.norm_natCast, norm_one]
      have hn1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hn1, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have hre : ((3 / 2 : ℂ) + (t + v) * I).re = 3 / 2 := by simp
      rw [hre, Real.rpow_neg (by positivity), one_div]
    refine (norm_tsum_le_tsum_norm (by simp_rw [hterm_norm]; exact hsum_d)).trans ?_
    simp_rw [hterm_norm]; rfl
  rw [hB_eq, B_main_eq_integral ht0, ← mul_sub]
  have hint_B : Integrable fun v : ℝ =>
      R_arch t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
        Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) := by
    have h := integrable_afeIntegrand_vert t one_ne_zero (by norm_num) le_rfl
    refine h.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    unfold afeIntegrand R_arch
    have hsw_eq : (1 / 2 : ℂ) + I * t + (((1 : ℝ) : ℂ) + v * I) = (3 / 2 : ℂ) + (t + v) * I := by
      push_cast; ring
    have hsw_eq' : (1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I) = (3 / 2 : ℂ) + (t + v) * I := by
      ring
    have hre : 0 < ((3 / 2 : ℂ) + (t + v) * I).re := by simp
    have hne1 : (3 / 2 : ℂ) + (t + v) * I ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
    rw [hsw_eq, hsw_eq', Xi_eq_arch_mul_zeta hre hne1]
    push_cast; ring
  have hint_M : Integrable fun v : ℝ =>
      R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
        Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) := by
    have hdiff_int : Integrable fun v : ℝ =>
        (R_arch t v - R_main t v) * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
          Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) := by
      refine (hg_int.const_mul (40000 * Real.exp 120 * S_32)).mono' ?_ ?_
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.div (Continuous.mul (Continuous.mul ?_ ?_) (by fun_prop)) (by fun_prop)
          fun v hv0 => by have := congrArg Complex.re hv0; simp at this
        · refine Continuous.sub ?_ ?_
          · unfold R_arch archFactor Gammaℝ
            refine Continuous.pow (Continuous.div ?_ continuous_const (fun _ => archFactor_half_ne_zero t)) 2
            refine Continuous.mul (Continuous.mul (by fun_prop) (by fun_prop)) ?_
            refine Continuous.mul ?_ ?_
            · have heq : ∀ v : ℝ, (π : ℂ) ^ (-((1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I)) / 2) =
                  Complex.exp (-((1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I)) / 2 * Complex.log π) := by
                intro v
                rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), mul_comm]
              simp_rw [heq]; fun_prop
            · rw [continuous_iff_continuousAt]
              intro v
              have hne : ∀ m : ℕ, ((1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I)) / 2 ≠ -(m : ℂ) := by
                intro m hm; have := congrArg Complex.re hm; simp [Complex.div_ofNat_re] at this; linarith
              exact ContinuousAt.comp (g := Complex.Gamma)
                (f := fun v : ℝ => ((1 / 2 : ℂ) + I * t + ((1 : ℂ) + v * I)) / 2)
                (Complex.continuousAt_Gamma _ hne) (by fun_prop)
          · unfold R_main
            refine Continuous.mul ?_ (by fun_prop)
            have heq : ∀ v : ℝ, ((t / (2 * π) : ℝ) : ℂ) ^ ((1 : ℂ) + v * I) =
                Complex.exp (((1 : ℂ) + v * I) * Complex.log ((t / (2 * π) : ℝ) : ℂ)) := by
              intro v
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)), mul_comm]
            simp_rw [heq]; fun_prop
        · rw [continuous_iff_continuousAt]
          intro v
          have hne1 : (3 / 2 : ℂ) + (t + v) * I ≠ 1 := by
            intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
          exact (ContinuousAt.comp (g := riemannZeta) (f := fun v : ℝ => (3 / 2 : ℂ) + (t + v) * I)
            (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).pow 2
      · filter_upwards with v
        have hrew : (R_arch t v - R_main t v) * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
            Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) =
          riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
            ((R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)) := by
          ring
        rw [hrew, norm_mul]
        calc ‖riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2‖ *
              ‖(R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖
            ≤ S_32 * ((40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4)))) :=
              mul_le_mul (hzeta_32 v) (norm_stirling_kernel_le ht v) (norm_nonneg _) (by positivity)
          _ = 40000 * Real.exp 120 * S_32 * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring
    refine (hint_B.sub hdiff_int).congr (Eventually.of_forall fun v => ?_)
    dsimp only [Pi.sub_apply]
    ring
  rw [← MeasureTheory.integral_sub hint_B hint_M, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ v : ℝ,
        (R_arch t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
            Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) -
          R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
            Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I))‖
      ≤ (2 * π)⁻¹ * ∫ v : ℝ,
          ‖R_arch t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
              Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) -
            R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
              Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * π)⁻¹ * ∫ v : ℝ,
          (40000 * Real.exp 120 * S_32) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun _ => norm_nonneg _) (hg_int.const_mul _)
          (Eventually.of_forall fun v => ?_)) (by positivity)
        dsimp only
        have hrew : R_arch t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
              Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) -
            R_main t v * riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
              Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I) =
          riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2 *
            ((R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)) := by
          ring
        rw [hrew, norm_mul]
        calc ‖riemannZeta ((3 / 2 : ℂ) + (t + v) * I) ^ 2‖ *
              ‖(R_arch t v - R_main t v) * Complex.exp (((1 : ℂ) + v * I) ^ 2) / ((1 : ℂ) + v * I)‖
            ≤ S_32 * ((40000 * Real.exp 120) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4)))) :=
              mul_le_mul (hzeta_32 v) (norm_stirling_kernel_le ht v) (norm_nonneg _) (by positivity)
          _ = (40000 * Real.exp 120 * S_32) * ((1 + v ^ 4) * Real.exp (-(v ^ 2 / 4))) := by ring
    _ = C_final := by
        rw [MeasureTheory.integral_const_mul]; simp only [C_final]; ring

end InghamR4b
