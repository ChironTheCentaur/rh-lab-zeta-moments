/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/zeta_moments_fc/ZetaMomentsFC/CrossTerm.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import ZetaMomentsFC.InghamReduction
public import ZetaMomentsFC.Vendor.HeatFlowStirling
public import LeanClassics.CarlsonMean
public import Zeta23.FromPNTPlus.ResidueCalcOnRectangles



/-!
# Rung 3b: Oscillatory Cross-Term Bound (`InghamR3b.divisorCrossTermBound`)

Proves `InghamR1.DivisorCrossTermBound`:
`∫_X^{2X} Re(χ(1/2 + i t)² conj(A_{Y(X)}(t))²) dt = o(X (log X)⁴)`
for `Y(X) = ⌊X / (log X)²⌋₊`, via a Cauchy rectangle shift from `σ = 1/2` to `σ = 3/2`
on `[X, 2X]`, uniform vertical Stirling bounds on `χ`, and the Montgomery–Vaughan mean value
theorem on `σ = 3/2`.
-/

@[expose] public section

open Complex Filter Real Set MeasureTheory
open scoped Asymptotics Nat

noncomputable section

namespace InghamR3b

/-- Analytic continuation of `conj (divPoly N t)` from `s = 1/2 + t * I`:
`poly N s = ∑_{1 ≤ n ≤ N} d(n) n^{s - 1}`. -/
def poly (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (s - 1)

/-- Analytic integrand `F N s = χ(s)² (poly N s)²` for the Cauchy rectangle shift. -/
def F (N : ℕ) (s : ℂ) : ℂ :=
  InghamR1.chi s ^ 2 * poly N s ^ 2

/-- Explicit constant in the uniform vertical Stirling upper bound for `χ`. -/
def C_chi : ℝ := 4 * π * Real.exp (Real.log 2 + Real.log (2 * π) + 1)

lemma C_chi_pos : 0 < C_chi := by
  unfold C_chi
  positivity

/-! ### Algebraic identification on vertical lines -/

lemma conj_div_cpow_eq {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    starRingEnd ℂ (1 / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
      (n : ℂ) ^ ((((-σ : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [one_div, cpow_def_of_ne_zero hnc, cpow_def_of_ne_zero hnc, hlog, ← Complex.exp_neg,
    ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma conj_divPoly_eq_poly (N : ℕ) (t : ℝ) :
    starRingEnd ℂ (InghamR1.divPoly N t) = poly N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
  unfold InghamR1.divPoly poly
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [div_eq_mul_one_div, map_mul, Complex.conj_natCast]
  congr 1
  have h1 : (1 / 2 : ℂ) + I * (t : ℂ) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  have h2 : (((-(1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) =
      (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1 := by
    push_cast; ring
  rw [h1, conj_div_cpow_eq hn1 (1 / 2) t, h2]

lemma cross_integrand_eq_re_F (N : ℕ) (t : ℝ) :
    (InghamR1.chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (InghamR1.divPoly N t)) ^ 2).re =
      (F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  unfold F
  rw [conj_divPoly_eq_poly]
  have h : (1 / 2 : ℂ) + I * (t : ℂ) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast; ring
  rw [h]

/-! ### Holomorphicity of `F N` on the upper half-plane `{s : ℂ | 0 < s.im}` -/

lemma differentiableAt_chi {s : ℂ} (hs : 0 < s.im) : DifferentiableAt ℂ InghamR1.chi s := by
  unfold InghamR1.chi
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (2 * (π : ℂ)) ^ (z - 1)) s :=
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).const_cpow (Or.inl h2pi)
  have h_ne : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := by
    intro m hm
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have hd_gam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) s :=
    (Complex.differentiableAt_Gamma _ h_ne).comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hd_cos : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (π * (1 - z) / 2)) s := by
    fun_prop
  exact (((differentiableAt_const (2 : ℂ)).mul hd_pow).mul hd_gam).mul hd_cos

lemma differentiable_poly (N : ℕ) : Differentiable ℂ (poly N) := by
  intro s
  unfold poly
  refine DifferentiableAt.fun_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (differentiableAt_const _).mul
    ((differentiableAt_id.sub (differentiableAt_const (1 : ℂ))).const_cpow (Or.inl hnc))

lemma holomorphicOn_F (N : ℕ) : HolomorphicOn (F N) {s : ℂ | 0 < s.im} := by
  intro s hs
  unfold F
  exact (((differentiableAt_chi hs).pow 2).mul ((differentiable_poly N s).pow 2)).differentiableWithinAt

/-! ### Uniform vertical Stirling bound on `χ(σ + i t)` for `σ ∈ [1/2, 3/2]`, `t ≥ 4` -/

lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  set g : ℝ → ℝ := fun x => x - Real.arctan x
  have hg_diff : Differentiable ℝ g := differentiable_id.sub Real.differentiable_arctan
  have hg_deriv : ∀ x : ℝ, 0 ≤ deriv g x := by
    intro x
    have hd : HasDerivAt g (1 - 1 / (1 + x ^ 2)) x :=
      (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
    rw [hd.deriv]
    have h1 : 1 / (1 + x ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  have hmono : Monotone g := monotone_of_deriv_nonneg hg_diff hg_deriv
  have h0 : g 0 ≤ g u := hmono hu
  simp only [g, Real.arctan_zero, sub_zero] at h0
  linarith

lemma norm_cos_half_one_sub_le (σ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.cos (π * (1 - ((σ : ℂ) + (t : ℂ) * I)) / 2)‖ ≤ Real.exp (π * t / 2) := by
  set w : ℂ := π * (1 - ((σ : ℂ) + (t : ℂ) * I)) / 2
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have hw1 : (w * I).re = π * t / 2 := by
    simp only [w]
    have : π * (1 - ((σ : ℂ) + (t : ℂ) * I)) / 2 * I =
        ((π * t / 2 : ℝ) : ℂ) + ((π * (1 - σ) / 2 : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this]
    simp
  have hw2 : (-w * I).re = -(π * t / 2) := by
    have : -w * I = -(w * I) := by ring
    rw [this, Complex.neg_re, hw1]
  have hexp_le : Real.exp (-(π * t / 2)) ≤ Real.exp (π * t / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  calc ‖cexp (w * I) + cexp (-w * I)‖ / 2
      ≤ (‖cexp (w * I)‖ + ‖cexp (-w * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ = (Real.exp (π * t / 2) + Real.exp (-(π * t / 2))) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, hw1, hw2]
    _ ≤ (Real.exp (π * t / 2) + Real.exp (π * t / 2)) / 2 := by gcongr
    _ = Real.exp (π * t / 2) := by ring

lemma norm_Gamma_one_sub_le {σ t : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) (ht : 4 ≤ t) :
    ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * I))‖ ≤
      Real.exp (Real.log 2 + Real.log (2 * π) + 1) * t ^ (1 / 2 - σ) * Real.exp (-(π * t / 2)) := by
  obtain ⟨hσ_lo, hσ_hi⟩ := hσ
  have ht_pos : 0 < t := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set z : ℂ := ((2 - σ : ℝ) : ℂ) - (t : ℂ) * I
  have hz_re : z.re = 2 - σ := by simp [z]
  have hz_im : z.im = -t := by simp [z]
  have hz_re_pos : 0 < z.re := by rw [hz_re]; linarith
  have hz_im_ne : z.im ≠ 0 := by rw [hz_im]; linarith
  have h1s_ne : 1 - s ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    linarith
  have hz_eq : (1 - s) + 1 = z := by simp only [s, z]; push_cast; ring
  have hgam_shift : Complex.Gamma (1 - s) = Complex.Gamma z / (1 - s) := by
    have h := Complex.Gamma_add_one (1 - s) h1s_ne
    rw [hz_eq] at h
    exact (eq_div_iff h1s_ne).mpr (by linear_combination -h)
  have h1s_norm : t ≤ ‖1 - s‖ := by
    have h := Complex.abs_im_le_norm (1 - s)
    simp [s] at h
    rwa [abs_of_pos ht_pos] at h
  have hz_norm_lo : t ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hz_im, abs_neg, abs_of_pos ht_pos] at h
    exact h
  have hz_norm_pos : 0 < ‖z‖ := lt_of_lt_of_le ht_pos hz_norm_lo
  have hz_norm_hi : ‖z‖ ≤ 2 * t := by
    have h1 : ‖z‖ ≤ ‖((2 - σ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := by
      simpa [z] using norm_sub_le (((2 - σ : ℝ) : ℂ)) ((t : ℂ) * I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one] at h1
    rw [abs_of_pos (by linarith : 0 < 2 - σ), abs_of_pos ht_pos] at h1
    linarith
  -- Bound the Stirling exponent of `Gamma z`
  have h_arg : t * z.arg - z.re ≤ -(π * t / 2) := by
    have habs_arg : |z.arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re_pos)
    have hz_arg : z.arg = Real.arctan (z.im / z.re) := by
      rw [← Complex.tan_arg, Real.arctan_tan (abs_lt.mp habs_arg).1 (abs_lt.mp habs_arg).2]
    rw [hz_arg, hz_im, hz_re]
    have hneg : (-t) / (2 - σ) = -(t / (2 - σ)) := neg_div _ _
    set u : ℝ := (2 - σ) / t
    have hu_pos : 0 < u := div_pos (by linarith) ht_pos
    have hu_inv : u⁻¹ = t / (2 - σ) := inv_div _ _
    rw [hneg, Real.arctan_neg, ← hu_inv, Real.arctan_inv_of_pos hu_pos]
    have harc : Real.arctan u ≤ (2 - σ) / t := arctan_le_self_of_nonneg hu_pos.le
    have hmul : t * Real.arctan u ≤ 2 - σ := by
      have := mul_le_mul_of_nonneg_left harc ht_pos.le
      rwa [mul_div_cancel₀ _ ht_pos.ne'] at this
    linarith
  have h_logz : (3 / 2 - σ) * Real.log ‖z‖ ≤ Real.log 2 + (3 / 2 - σ) * Real.log t := by
    have hll : Real.log ‖z‖ ≤ Real.log 2 + Real.log t := by
      calc Real.log ‖z‖ ≤ Real.log (2 * t) := Real.log_le_log hz_norm_pos hz_norm_hi
        _ = Real.log 2 + Real.log t := Real.log_mul two_ne_zero ht_pos.ne'
    have hcoef0 : 0 ≤ 3 / 2 - σ := by linarith
    have hcoef1 : 3 / 2 - σ ≤ 1 := by linarith
    have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc (3 / 2 - σ) * Real.log ‖z‖
        ≤ (3 / 2 - σ) * (Real.log 2 + Real.log t) := mul_le_mul_of_nonneg_left hll hcoef0
      _ = (3 / 2 - σ) * Real.log 2 + (3 / 2 - σ) * Real.log t := by ring
      _ ≤ 1 * Real.log 2 + (3 / 2 - σ) * Real.log t := by gcongr
      _ = Real.log 2 + (3 / 2 - σ) * Real.log t := by ring
  have h_theta : (ZetaMomentsFC.Vendor.Stirling.theta z).re ≤ 1 := by
    have habs : 1 < |z.im| := by rw [hz_im, abs_neg, abs_of_pos ht_pos]; linarith
    have hlt := ZetaMomentsFC.Vendor.Stirling.norm_theta_lt habs
    rw [hz_im, abs_neg, abs_of_pos ht_pos] at hlt
    have h12 : 1 / (12 * (t - 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hlt.le.trans h12)
  have h_2pi : Real.log (2 * π) / 2 ≤ Real.log (2 * π) := by
    have : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have h_exp_re : (((z - 1 / 2) * Complex.log z - z +
      ((Real.log (2 * π) / 2 : ℝ) : ℂ) + ZetaMomentsFC.Vendor.Stirling.theta z).re) ≤
      Real.log 2 + Real.log (2 * π) + 1 + (3 / 2 - σ) * Real.log t - π * t / 2 := by
    have hmul_re : ((z - 1 / 2) * Complex.log z).re =
        (3 / 2 - σ) * Real.log ‖z‖ + t * z.arg := by
      rw [Complex.mul_re, Complex.log_re, Complex.log_im]
      have hre1 : (z - 1 / 2).re = 3 / 2 - σ := by
        simp only [Complex.sub_re, hz_re]; norm_num; ring
      have him1 : (z - 1 / 2).im = -t := by
        simp only [Complex.sub_im, hz_im]; norm_num
      rw [hre1, him1]
      ring
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, hmul_re]
    linarith
  have h_gam_z : ‖Complex.Gamma z‖ ≤
      Real.exp (Real.log 2 + Real.log (2 * π) + 1) * t ^ (3 / 2 - σ) * Real.exp (-(π * t / 2)) := by
    rw [ZetaMomentsFC.Vendor.Stirling.Gamma_eq_exp hz_im_ne, Complex.norm_exp]
    calc Real.exp (((z - 1 / 2) * Complex.log z - z +
            ((Real.log (2 * π) / 2 : ℝ) : ℂ) + ZetaMomentsFC.Vendor.Stirling.theta z).re)
        ≤ Real.exp (Real.log 2 + Real.log (2 * π) + 1 + (3 / 2 - σ) * Real.log t - π * t / 2) :=
          Real.exp_le_exp.mpr h_exp_re
      _ = Real.exp (Real.log 2 + Real.log (2 * π) + 1) *
            Real.exp (Real.log t * (3 / 2 - σ)) * Real.exp (-(π * t / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ = Real.exp (Real.log 2 + Real.log (2 * π) + 1) *
            t ^ (3 / 2 - σ) * Real.exp (-(π * t / 2)) := by
          rw [← Real.rpow_def_of_pos ht_pos]
  rw [hgam_shift, norm_div]
  calc ‖Complex.Gamma z‖ / ‖1 - s‖
      ≤ ‖Complex.Gamma z‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht_pos h1s_norm
    _ ≤ (Real.exp (Real.log 2 + Real.log (2 * π) + 1) *
          t ^ (3 / 2 - σ) * Real.exp (-(π * t / 2))) / t :=
        div_le_div_of_nonneg_right h_gam_z ht_pos.le
    _ = Real.exp (Real.log 2 + Real.log (2 * π) + 1) *
          (t ^ (3 / 2 - σ) * t ^ (-1 : ℝ)) * Real.exp (-(π * t / 2)) := by
        rw [Real.rpow_neg_one]; ring
    _ = Real.exp (Real.log 2 + Real.log (2 * π) + 1) *
          t ^ (1 / 2 - σ) * Real.exp (-(π * t / 2)) := by
        rw [← Real.rpow_add ht_pos, show (3 / 2 - σ) + (-1 : ℝ) = 1 / 2 - σ by ring]

/-- Uniform vertical Stirling bound: for `σ ∈ [1/2, 3/2]` and `t ≥ 4`,
`‖χ(σ + i t)‖ ≤ C_chi * t ^ (1/2 - σ)`. -/
theorem norm_chi_le {σ t : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) (ht : 4 ≤ t) :
    ‖InghamR1.chi ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_chi * t ^ (1 / 2 - σ) := by
  unfold InghamR1.chi C_chi
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have h2pi_pow : ‖(2 * (π : ℂ)) ^ (((σ : ℂ) + (t : ℂ) * I) - 1)‖ ≤ 2 * π := by
    have h2pi : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (((σ : ℂ) + (t : ℂ) * I) - 1).re = σ - 1 := by simp
    rw [hre]
    calc (2 * π) ^ (σ - 1) ≤ (2 * π) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith [hσ.2])
      _ = 2 * π := Real.rpow_one _
  have hgam := norm_Gamma_one_sub_le hσ ht
  have hcos := norm_cos_half_one_sub_le σ (by linarith : 0 ≤ t)
  calc 2 * ‖(2 * (π : ℂ)) ^ (((σ : ℂ) + (t : ℂ) * I) - 1)‖ *
        ‖Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * I))‖ *
        ‖Complex.cos (π * (1 - ((σ : ℂ) + (t : ℂ) * I)) / 2)‖
      ≤ 2 * (2 * π) *
        (Real.exp (Real.log 2 + Real.log (2 * π) + 1) * t ^ (1 / 2 - σ) * Real.exp (-(π * t / 2))) *
        Real.exp (π * t / 2) := by
        gcongr
    _ = 4 * π * Real.exp (Real.log 2 + Real.log (2 * π) + 1) * t ^ (1 / 2 - σ) *
        (Real.exp (-(π * t / 2)) * Real.exp (π * t / 2)) := by ring
    _ = 4 * π * Real.exp (Real.log 2 + Real.log (2 * π) + 1) * t ^ (1 / 2 - σ) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-! ### Horizontal and vertical edge bounds on `[1/2, 3/2] × [X, 2X]` -/

lemma norm_poly_le {X : ℝ} (hX : Real.exp 16 ≤ X) {σ : ℝ}
    (hσ : σ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) (y : ℝ) :
    ‖poly (InghamR1.cutoff X) ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      4 * Real.exp 1 * (InghamR1.cutoff X : ℝ) ^ σ * Real.log X ^ 2 := by
  set N := InghamR1.cutoff X
  obtain ⟨hN2, -, hN_hi⟩ := InghamR1.cutoff_bounds hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  set L := Real.log X
  have hL16 : 16 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hLpos : 0 < L := by linarith
  have hN_le_X : (N : ℝ) ≤ X := hN_hi.trans (div_le_self hXpos.le (by nlinarith))
  set p : ℝ := 1 + 1 / L
  have hp1 : 1 < p := by simp only [p]; linarith [div_pos one_pos hLpos]
  have hp_div : p / (p - 1) = L + 1 := by
    simp only [p]
    field_simp
    ring
  unfold poly
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 N,
      ‖((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
        (n : ℂ) ^ (((σ : ℂ) + (y : ℂ) * I) - 1)‖ ≤
      Real.exp 1 * (N : ℝ) ^ σ * ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-p)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    have hn_le_X : (n : ℝ) ≤ X := hn_le_N.trans hN_le_X
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn1]
    have hre : (((σ : ℂ) + (y : ℂ) * I) - 1).re = σ - 1 := by simp
    rw [hre]
    have hexp_split : σ - 1 = σ + 1 / L + -p := by simp only [p]; ring
    rw [hexp_split, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
    have h1 : (n : ℝ) ^ σ ≤ (N : ℝ) ^ σ := Real.rpow_le_rpow hn_pos.le hn_le_N (by linarith [hσ.1])
    have h2 : (n : ℝ) ^ (1 / L) ≤ Real.exp 1 := by
      calc (n : ℝ) ^ (1 / L) ≤ X ^ (1 / L) :=
            Real.rpow_le_rpow hn_pos.le hn_le_X (by positivity)
        _ = Real.exp (L * (1 / L)) := Real.rpow_def_of_pos hXpos _
        _ = Real.exp 1 := by rw [mul_one_div_cancel hLpos.ne']
    calc (ArithmeticFunction.sigma 0 n : ℝ) * ((n : ℝ) ^ σ * (n : ℝ) ^ (1 / L) * (n : ℝ) ^ (-p))
        = ((n : ℝ) ^ (1 / L) * (n : ℝ) ^ σ) *
            ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-p)) := by ring
      _ ≤ (Real.exp 1 * (N : ℝ) ^ σ) *
            ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-p)) := by
          gcongr
  calc ∑ n ∈ Finset.Icc 1 N, ‖((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) *
          (n : ℂ) ^ (((σ : ℂ) + (y : ℂ) * I) - 1)‖
      ≤ ∑ n ∈ Finset.Icc 1 N,
          Real.exp 1 * (N : ℝ) ^ σ * ((ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-p)) :=
        Finset.sum_le_sum hpt
    _ = Real.exp 1 * (N : ℝ) ^ σ *
          ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-p) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp 1 * (N : ℝ) ^ σ * (p / (p - 1)) ^ 2 := by
        gcongr
        exact LeanClassics.CarlsonMean.sum_sigma_rpow_le hp1 N
    _ = Real.exp 1 * (N : ℝ) ^ σ * (L + 1) ^ 2 := by rw [hp_div]
    _ ≤ Real.exp 1 * (N : ℝ) ^ σ * (2 * L) ^ 2 := by
        gcongr; linarith
    _ = 4 * Real.exp 1 * (N : ℝ) ^ σ * L ^ 2 := by ring

lemma norm_HIntegral_F_le {X y : ℝ} (hX : Real.exp 16 ≤ X) (hy : X ≤ y) :
    ‖HIntegral (F (InghamR1.cutoff X)) (1 / 2) (3 / 2) y‖ ≤
      16 * Real.exp 1 ^ 2 * C_chi ^ 2 * (X * Real.log X ^ 2) := by
  set N := InghamR1.cutoff X
  obtain ⟨hN2, -, hN_hi⟩ := InghamR1.cutoff_bounds hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  set L := Real.log X
  have hL16 : 16 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hLpos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hN_le_X : (N : ℝ) ≤ X := hN_hi.trans (div_le_self hXpos.le (by nlinarith))
  have hy4 : 4 ≤ y := by
    have : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith
  have hpt : ∀ σ ∈ uIoc (1 / 2 : ℝ) (3 / 2 : ℝ),
      ‖F N ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        16 * Real.exp 1 ^ 2 * C_chi ^ 2 * (X * L ^ 2) := by
    intro σ hσ_mem
    rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)] at hσ_mem
    have hσ : σ ∈ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨hσ_mem.1.le, hσ_mem.2⟩
    unfold F
    rw [norm_mul, norm_pow, norm_pow]
    have hchi : ‖InghamR1.chi ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_chi * X ^ (1 / 2 - σ) := by
      refine (norm_chi_le hσ hy4).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hXpos hy (by linarith [hσ.1])) C_chi_pos.le
    have hpoly := norm_poly_le hX hσ y
    have hchi2 : ‖InghamR1.chi ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ C_chi ^ 2 * X ^ (1 - 2 * σ) := by
      calc ‖InghamR1.chi ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2
          ≤ (C_chi * X ^ (1 / 2 - σ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hchi 2
        _ = C_chi ^ 2 * (X ^ (1 / 2 - σ)) ^ 2 := mul_pow _ _ 2
        _ = C_chi ^ 2 * X ^ (1 - 2 * σ) := by
            rw [← Real.rpow_natCast (X ^ (1 / 2 - σ)), ← Real.rpow_mul hXpos.le,
              show (1 / 2 - σ) * ((2 : ℕ) : ℝ) = 1 - 2 * σ by push_cast; ring]
    have hpoly2 : ‖poly N ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤
        16 * Real.exp 1 ^ 2 * (N : ℝ) ^ (2 * σ) * L ^ 4 := by
      calc ‖poly N ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2
          ≤ (4 * Real.exp 1 * (N : ℝ) ^ σ * L ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpoly 2
        _ = 16 * Real.exp 1 ^ 2 * ((N : ℝ) ^ σ) ^ 2 * L ^ 4 := by ring
        _ = 16 * Real.exp 1 ^ 2 * (N : ℝ) ^ (2 * σ) * L ^ 4 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ σ), ← Real.rpow_mul hN_pos.le]
            congr 3; push_cast; ring
    have hXN : X ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ) ≤ (N : ℝ) := by
      have hNsplit : (N : ℝ) ^ (2 * σ) = (N : ℝ) * (N : ℝ) ^ (2 * σ - 1) := by
        conv_lhs => rw [show 2 * σ = 1 + (2 * σ - 1) by ring]
        rw [Real.rpow_add hN_pos, Real.rpow_one]
      have hNpow : (N : ℝ) ^ (2 * σ - 1) ≤ X ^ (2 * σ - 1) :=
        Real.rpow_le_rpow hN_pos.le hN_le_X (by linarith [hσ.1])
      calc X ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ)
          = (N : ℝ) * (X ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ - 1)) := by rw [hNsplit]; ring
        _ ≤ (N : ℝ) * (X ^ (1 - 2 * σ) * X ^ (2 * σ - 1)) := by gcongr
        _ = (N : ℝ) * X ^ ((1 - 2 * σ) + (2 * σ - 1)) := by rw [← Real.rpow_add hXpos]
        _ = (N : ℝ) := by simp
    have hNL : (N : ℝ) * L ^ 4 ≤ X * L ^ 2 := by
      calc (N : ℝ) * L ^ 4 ≤ (X / L ^ 2) * L ^ 4 := by gcongr
        _ = X * L ^ 2 := by field_simp
    calc ‖InghamR1.chi ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2 * ‖poly N ((σ : ℂ) + (y : ℂ) * I)‖ ^ 2
        ≤ (C_chi ^ 2 * X ^ (1 - 2 * σ)) * (16 * Real.exp 1 ^ 2 * (N : ℝ) ^ (2 * σ) * L ^ 4) :=
          mul_le_mul hchi2 hpoly2 (by positivity) (by positivity)
      _ = 16 * Real.exp 1 ^ 2 * C_chi ^ 2 * ((X ^ (1 - 2 * σ) * (N : ℝ) ^ (2 * σ)) * L ^ 4) := by
          ring
      _ ≤ 16 * Real.exp 1 ^ 2 * C_chi ^ 2 * ((N : ℝ) * L ^ 4) := by gcongr
      _ ≤ 16 * Real.exp 1 ^ 2 * C_chi ^ 2 * (X * L ^ 2) := by gcongr
  unfold HIntegral
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hlen : |(3 / 2 : ℝ) - 1 / 2| = 1 := by norm_num
  rwa [hlen, mul_one] at hb

lemma sum_sigma_sq_le {X : ℝ} (hX : Real.exp 16 ≤ X) :
    ∑ m ∈ Finset.Icc 1 (InghamR1.cutoff X), (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 ≤
      16 * Real.exp 1 * (InghamR1.cutoff X : ℝ) * Real.log X ^ 4 := by
  set N := InghamR1.cutoff X
  obtain ⟨-, -, hN_hi⟩ := InghamR1.cutoff_bounds hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  set L := Real.log X
  have hL16 : 16 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hLpos : 0 < L := by linarith
  have hN_le_X : (N : ℝ) ≤ X := hN_hi.trans (div_le_self hXpos.le (by nlinarith))
  set p : ℝ := 1 + 1 / L
  have hp1 : 1 < p := by simp only [p]; linarith [div_pos one_pos hLpos]
  have hp_div : p / (p - 1) = L + 1 := by
    simp only [p]; field_simp; ring
  have hpt : ∀ m ∈ Finset.Icc 1 N,
      (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 ≤
        Real.exp 1 * (N : ℝ) * ((ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-p)) := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hm_le_X : (m : ℝ) ≤ X := hm_le_N.trans hN_le_X
    have h1 : 1 = (m : ℝ) * (m : ℝ) ^ (1 / L) * (m : ℝ) ^ (-p) := by
      have : (m : ℝ) * (m : ℝ) ^ (1 / L) * (m : ℝ) ^ (-p) =
          (m : ℝ) ^ ((1 : ℝ) + 1 / L + -p) := by
        rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos, Real.rpow_one]
      rw [this, show (1 : ℝ) + 1 / L + -p = 0 by simp only [p]; ring, Real.rpow_zero]
    have h2 : (m : ℝ) ^ (1 / L) ≤ Real.exp 1 := by
      calc (m : ℝ) ^ (1 / L) ≤ X ^ (1 / L) :=
            Real.rpow_le_rpow hm_pos.le hm_le_X (by positivity)
        _ = Real.exp (L * (1 / L)) := Real.rpow_def_of_pos hXpos _
        _ = Real.exp 1 := by rw [mul_one_div_cancel hLpos.ne']
    calc (ArithmeticFunction.sigma 0 m : ℝ) ^ 2
        = 1 * (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 := (one_mul _).symm
      _ = ((m : ℝ) ^ (1 / L) * (m : ℝ)) *
            ((ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-p)) := by
          conv_lhs => rw [h1]
          ring
      _ ≤ (Real.exp 1 * (N : ℝ)) *
            ((ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-p)) := by
          gcongr
  calc ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 m : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 N,
          Real.exp 1 * (N : ℝ) * ((ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-p)) :=
        Finset.sum_le_sum hpt
    _ = Real.exp 1 * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-p) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp 1 * (N : ℝ) * (p / (p - 1)) ^ 4 := by
        gcongr
        exact LeanClassics.CarlsonMean.sum_sigma_sq_rpow_le hp1 N
    _ = Real.exp 1 * (N : ℝ) * (L + 1) ^ 4 := by rw [hp_div]
    _ ≤ Real.exp 1 * (N : ℝ) * (2 * L) ^ 4 := by
        gcongr; linarith
    _ = 16 * Real.exp 1 * (N : ℝ) * L ^ 4 := by ring

lemma norm_poly_three_halves_eq (N : ℕ) (t : ℝ) :
    ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ =
      ‖∑ k ∈ Finset.range N,
        ((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℂ) /
          ((k : ℂ) + 1) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
  have hsum : ∑ k ∈ Finset.range N,
      ((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℂ) *
        (((k + 1 : ℕ) : ℂ)) ^ ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1) =
      poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by
    unfold poly
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
  rw [← hsum]
  symm
  rw [← Complex.norm_conj, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk1 : 1 ≤ k + 1 := by omega
  rw [div_eq_mul_one_div, map_mul, Complex.conj_natCast]
  congr 1
  have hcast : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hexp : (((-(-1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) =
      ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - 1) := by push_cast; ring
  rw [hcast, conj_div_cpow_eq hk1 (-1 / 2) t, hexp]

lemma norm_VIntegral_F_right_le {X : ℝ} (hX : Real.exp 16 ≤ X) :
    ‖VIntegral (F (InghamR1.cutoff X)) (3 / 2) X (2 * X)‖ ≤
      848 * Real.exp 1 * C_chi ^ 2 * (X * Real.log X ^ 2) := by
  set N := InghamR1.cutoff X
  obtain ⟨hN2, -, hN_hi⟩ := InghamR1.cutoff_bounds hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  have hXX : X ≤ 2 * X := by linarith
  set L := Real.log X
  have hL16 : 16 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hX
  have hLpos : 0 < L := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN_le_X : (N : ℝ) ≤ X := hN_hi.trans (div_le_self hXpos.le (by nlinarith))
  have hX4 : 4 ≤ X := by
    have : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith
  unfold VIntegral
  rw [norm_smul, Complex.norm_I, one_mul]
  have hcont_F : ContinuousOn (fun t : ℝ => ‖F N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖)
      (uIcc X (2 * X)) := by
    rw [uIcc_of_le hXX]
    refine ContinuousOn.norm ?_
    refine (holomorphicOn_F N).continuousOn.comp (by fun_prop) fun t ht => ?_
    simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    linarith [ht.1]
  have hcont_P : Continuous (fun t : ℝ => ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
    (((differentiable_poly N).continuous.comp (by fun_prop)).norm.pow 2)
  have hpt : ∀ t ∈ Icc X (2 * X),
      ‖F N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (C_chi ^ 2 / X ^ 2) * ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    intro t ht
    unfold F
    rw [norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hchi : ‖InghamR1.chi (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_chi / X := by
      have hb := norm_chi_le (show (3 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 2) by norm_num)
        (hX4.trans ht.1)
      rw [show (1 / 2 : ℝ) - 3 / 2 = -1 by norm_num, Real.rpow_neg_one] at hb
      refine hb.trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hXpos ht.1) C_chi_pos.le
    calc ‖InghamR1.chi (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ (C_chi / X) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hchi 2
      _ = C_chi ^ 2 / X ^ 2 := div_pow _ _ 2
  have h_int_F : ‖∫ t in X..(2 * X), F N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (C_chi ^ 2 / X ^ 2) * ∫ t in X..(2 * X), ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hXX).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hXX hcont_F.intervalIntegrable
      ((hcont_P.const_mul _).intervalIntegrable _ _) hpt
  -- Bound the mean square of `poly N` on `σ = 3/2` via Montgomery–Vaughan
  set c : ℕ → ℂ := fun k => ((ArithmeticFunction.sigma 0 (k + 1) : ℕ) : ℂ)
  have hmv := LeanClassics.Carlson.integral_norm_sq_coeff_le' (-1 / 2) N c (a := X) (b := 2 * X)
  have h_eq_int : (∫ t in X..(2 * X), ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) =
      ∫ t in X..(2 * X),
        ‖∑ k ∈ Finset.range N, c k / ((k : ℂ) + 1) ^ (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    simp_rw [norm_poly_three_halves_eq]
    rfl
  rw [show -(2 * (-1 / 2 : ℝ)) = (1 : ℝ) by norm_num, show 2 * X - X = X by ring] at hmv
  set S₂ : ℝ := ∑ m ∈ Finset.Icc 1 N, (ArithmeticFunction.sigma 0 m : ℝ) ^ 2
  have hS₂_eq : ∑ k ∈ Finset.range N, (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 = S₂ :=
    LeanClassics.CarlsonMean.sum_range_succ_eq_Icc
      (fun m => (ArithmeticFunction.sigma 0 m : ℝ) ^ 2) N
  have hsum1 : ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * ((k : ℝ) + 1) ^ (1 : ℝ) ≤ (N : ℝ) * S₂ := by
    rw [← hS₂_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    simp only [c, Complex.norm_natCast, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hkN (sq_nonneg (ArithmeticFunction.sigma 0 (k + 1) : ℝ))]
  have hsum2 : ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 2) ≤
      2 * (N : ℝ) ^ 2 * S₂ := by
    rw [← hS₂_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hk2 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * (N : ℝ) ^ 2 := by
      have : (k : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [c, Complex.norm_natCast, Real.rpow_one]
    have hsq0 : 0 ≤ (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 := sq_nonneg _
    calc (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 * ((k : ℝ) + 1) * ((k : ℝ) + 2)
        = (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          ring
      _ ≤ (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 * (2 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hk2 hsq0
      _ = 2 * (N : ℝ) ^ 2 * (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 := by ring
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_mv_bound : (∫ t in X..(2 * X), ‖poly N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      848 * Real.exp 1 * X * (N : ℝ) ^ 2 * L ^ 4 := by
    rw [h_eq_int]
    have h1 : X * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * ((k : ℝ) + 1) ^ (1 : ℝ) +
        26 * ∑ k ∈ Finset.range N, ‖c k‖ ^ 2 * ((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 2) ≤
        53 * X * (N : ℝ) * S₂ := by
      have ha := mul_le_mul_of_nonneg_left hsum1 hXpos.le
      have hb := mul_le_mul_of_nonneg_left hsum2 (by norm_num : (0 : ℝ) ≤ 26)
      have hc : (N : ℝ) ^ 2 * S₂ ≤ X * (N : ℝ) * S₂ := by
        have : (N : ℝ) ^ 2 ≤ X * (N : ℝ) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hS₂_nn
      linarith
    have hS₂_le : S₂ ≤ 16 * Real.exp 1 * (N : ℝ) * L ^ 4 := sum_sigma_sq_le hX
    calc _ ≤ 53 * X * (N : ℝ) * S₂ := hmv.trans h1
      _ ≤ 53 * X * (N : ℝ) * (16 * Real.exp 1 * (N : ℝ) * L ^ 4) :=
          mul_le_mul_of_nonneg_left hS₂_le (by positivity)
      _ = 848 * Real.exp 1 * X * (N : ℝ) ^ 2 * L ^ 4 := by ring
  have hN2L4 : (N : ℝ) ^ 2 * L ^ 4 ≤ X ^ 2 := by
    calc (N : ℝ) ^ 2 * L ^ 4 ≤ (X / L ^ 2) ^ 2 * L ^ 4 := by gcongr
      _ = X ^ 2 := by field_simp
  have h1L2 : 1 ≤ L ^ 2 := by nlinarith
  calc ‖∫ t in X..(2 * X), F N (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ (C_chi ^ 2 / X ^ 2) * (848 * Real.exp 1 * X * (N : ℝ) ^ 2 * L ^ 4) :=
        h_int_F.trans (mul_le_mul_of_nonneg_left h_mv_bound (by positivity))
    _ = 848 * Real.exp 1 * C_chi ^ 2 * X * (((N : ℝ) ^ 2 * L ^ 4) / X ^ 2) := by ring
    _ ≤ 848 * Real.exp 1 * C_chi ^ 2 * X * (X ^ 2 / X ^ 2) := by gcongr
    _ = 848 * Real.exp 1 * C_chi ^ 2 * X * 1 := by rw [div_self (by positivity)]
    _ ≤ 848 * Real.exp 1 * C_chi ^ 2 * X * L ^ 2 := by gcongr
    _ = 848 * Real.exp 1 * C_chi ^ 2 * (X * L ^ 2) := by ring

/-! ### Main theorem: `divisorCrossTermBound` -/

/-- **Rung 3b**: the oscillatory cross-term integral on `[X, 2X]` is `o(X (log X)⁴)`. -/
theorem divisorCrossTermBound : InghamR1.DivisorCrossTermBound := by
  unfold InghamR1.DivisorCrossTermBound
  refine Asymptotics.IsBigO.trans_isLittleO ?_ InghamR1.isLittleO_log_pow3_pow4
  set C_tot : ℝ := (32 * Real.exp 1 ^ 2 + 848 * Real.exp 1) * C_chi ^ 2
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX
  set L := Real.log X
  have hL16 : 16 ≤ L := (Real.le_log_iff_exp_le hXpos).mpr hX
  set N := InghamR1.cutoff X
  set z : ℂ := ((1 / 2 : ℝ) : ℂ) + (X : ℂ) * I
  set w : ℂ := ((3 / 2 : ℝ) : ℂ) + ((2 * X : ℝ) : ℂ) * I
  have hz_re : z.re = 1 / 2 := by simp [z]
  have hz_im : z.im = X := by simp [z]
  have hw_re : w.re = 3 / 2 := by simp [w]
  have hw_im : w.im = 2 * X := by simp [w]
  have hrect_sub : Rectangle z w ⊆ {s : ℂ | 0 < s.im} := by
    intro p hp
    rw [mem_Rect (by rw [hz_re, hw_re]; norm_num) (by rw [hz_im, hw_im]; linarith)] at hp
    simp only [mem_ofPred_eq]
    linarith [hp.2.2.1, hz_im]
  have hvan := (holomorphicOn_F N).vanishesOnRectangle hrect_sub
  unfold RectangleIntegral at hvan
  rw [hz_re, hz_im, hw_re, hw_im] at hvan
  have hv_eq : VIntegral (F N) (1 / 2) X (2 * X) =
      HIntegral (F N) (1 / 2) (3 / 2) X - HIntegral (F N) (1 / 2) (3 / 2) (2 * X) +
        VIntegral (F N) (3 / 2) X (2 * X) := by
    linear_combination -hvan
  have hcont_left : ContinuousOn (fun t : ℝ => F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I))
      (uIcc X (2 * X)) := by
    rw [uIcc_of_le (by linarith : X ≤ 2 * X)]
    refine (holomorphicOn_F N).continuousOn.comp (by fun_prop) fun t ht => ?_
    simp only [mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    linarith [ht.1]
  have hre_int : (∫ t in X..(2 * X),
      (InghamR1.chi (1 / 2 + I * t) ^ 2 * (starRingEnd ℂ (InghamR1.divPoly N t)) ^ 2).re) =
      (∫ t in X..(2 * X), F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re := by
    simp_rw [cross_integrand_eq_re_F]
    exact Complex.reCLM.intervalIntegral_comp_comm
      (hcont_left.intervalIntegrable (μ := volume))
  have h_left_norm : ‖∫ t in X..(2 * X), F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ =
      ‖VIntegral (F N) (1 / 2) X (2 * X)‖ := by
    unfold VIntegral
    rw [norm_smul, Complex.norm_I, one_mul]
  have hH1 := norm_HIntegral_F_le hX le_rfl
  have hH2 := norm_HIntegral_F_le hX (by linarith : X ≤ 2 * X)
  have hV := norm_VIntegral_F_right_le hX
  have hL2_L3 : X * L ^ 2 ≤ X * L ^ 3 := by
    refine mul_le_mul_of_nonneg_left ?_ hXpos.le
    have : 1 ≤ L := by linarith
    have : 0 ≤ L ^ 2 := by positivity
    nlinarith
  rw [hre_int, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |(∫ t in X..(2 * X), F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).re|
      ≤ ‖∫ t in X..(2 * X), F N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ := Complex.abs_re_le_norm _
    _ = ‖VIntegral (F N) (1 / 2) X (2 * X)‖ := h_left_norm
    _ = ‖HIntegral (F N) (1 / 2) (3 / 2) X - HIntegral (F N) (1 / 2) (3 / 2) (2 * X) +
          VIntegral (F N) (3 / 2) X (2 * X)‖ := by rw [hv_eq]
    _ ≤ ‖HIntegral (F N) (1 / 2) (3 / 2) X - HIntegral (F N) (1 / 2) (3 / 2) (2 * X)‖ +
          ‖VIntegral (F N) (3 / 2) X (2 * X)‖ := norm_add_le _ _
    _ ≤ ‖HIntegral (F N) (1 / 2) (3 / 2) X‖ + ‖HIntegral (F N) (1 / 2) (3 / 2) (2 * X)‖ +
          ‖VIntegral (F N) (3 / 2) X (2 * X)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 16 * Real.exp 1 ^ 2 * C_chi ^ 2 * (X * L ^ 2) +
          16 * Real.exp 1 ^ 2 * C_chi ^ 2 * (X * L ^ 2) +
          848 * Real.exp 1 * C_chi ^ 2 * (X * L ^ 2) := add_le_add (add_le_add hH1 hH2) hV
    _ = C_tot * (X * L ^ 2) := by simp only [C_tot]; ring
    _ ≤ C_tot * (X * L ^ 3) := mul_le_mul_of_nonneg_left hL2_L3 (by positivity)

end InghamR3b
