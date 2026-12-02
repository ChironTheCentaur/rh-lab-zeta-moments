/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityTail.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.NymanPlancherel
public import LeanClassics.RealZeros



/-!
# Mean square of the Euler–Maclaurin remainder of `ζ` on a vertical line

`integral_norm_sq_tail_le`: for `σ ≥ 1/2`, real `N > 0` and any `a ≤ b`,
`∫_a^b |∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−(σ+it)−1} dx|² dt ≤ (π/2) N^{−2σ}`; the integrand `tailFn`
is integrable over the whole line (`integrable_norm_sq_tailFn`).

Proof. Substituting `x = N/w`, the inner integral is `N^{−s}` times the Mellin transform on `(0, 1]`
of `g(w) = (⌊N/w⌋ + 1/2 − N/w) w^{σ − 1/2}` (for `w < 1`; `0` at `w = 1`) at `1/2 + it`
(`mellin_comp_inv`, `mellin_comp_mul_left`). `|g| ≤ 1/2` on `(0, 1]`, so Plancherel in Mellin form
(`Nyman.Plancherel.integral_norm_sq_mellin`) bounds the integral over the whole line by
`2π N^{−2σ} ∫_0^1 |g|² ≤ (π/2) N^{−2σ}`.
-/

@[expose] public section

open Complex Real Set MeasureTheory Filter

noncomputable section

namespace LeanClassics.Density

open LeanClassics.Nyman.Plancherel

/-- `(⌊x⌋ + 1/2 − x)` cut off to `x > N`. -/
def psiN (N : ℝ) : ℝ → ℂ := (Ioi N).indicator fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))

lemma measurable_psiN (N : ℝ) : Measurable (psiN N) := by
  refine Measurable.indicator ?_ measurableSet_Ioi
  have h1 : Measurable fun x : ℝ => ((⌊x⌋ : ℤ) : ℂ) :=
    (measurable_of_countable fun n : ℤ => (n : ℂ)).comp Int.measurable_floor
  exact (h1.add measurable_const).sub Complex.measurable_ofReal

lemma norm_psiN_le (N x : ℝ) : ‖psiN N x‖ ≤ 1 / 2 := by
  unfold psiN
  by_cases hx : x ∈ Ioi N
  · rw [indicator_of_mem hx]; exact LeanClassics.RealZeros.frac_bound x
  · rw [indicator_of_notMem hx, norm_zero]; norm_num

lemma tail_eq_mellin {N : ℝ} (hN : 0 < N) (s : ℂ) :
    ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1) = mellin (psiN N) (-s) := by
  rw [mellin, psiN]
  have e : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • (Ioi N).indicator
      (fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))) x =
      (Ioi N).indicator (fun x => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s + 1)) x := by
    intro x
    by_cases hx : x ∈ Ioi N
    · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul,
        show -s - 1 = -(s + 1) by ring, cpow_neg]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hN.le]

/-- The function whose Mellin transform on `(0, 1]` gives the tail. -/
def gTail (N σ : ℝ) (w : ℝ) : ℂ := psiN N (N * w⁻¹) * (w : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)

lemma measurable_gTail (N σ : ℝ) : Measurable (gTail N σ) := by
  unfold gTail
  refine ((measurable_psiN N).comp (measurable_const.mul measurable_inv)).mul ?_
  exact Complex.measurable_ofReal.pow_const _

lemma norm_gTail_le {N σ : ℝ} (hσ : 1 / 2 ≤ σ) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) :
    ‖gTail N σ w‖ ≤ 1 / 2 := by
  unfold gTail
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, Complex.ofReal_re]
  have h1 : w ^ (σ - 1 / 2) ≤ 1 := Real.rpow_le_one hw.1.le hw.2 (by linarith)
  have h2 := norm_psiN_le N (N * w⁻¹)
  calc ‖psiN N (N * w⁻¹)‖ * w ^ (σ - 1 / 2) ≤ 1 / 2 * 1 :=
        mul_le_mul h2 h1 (Real.rpow_nonneg hw.1.le _) (by norm_num)
    _ = 1 / 2 := by ring

/-- The tail at `σ + 2πiξ` is `N^{−s}` times the Mellin transform of `gTail` at `sLine ξ`. -/
lemma tail_eq {N : ℝ} (hN : 0 < N) (σ ξ : ℝ) :
    ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (((σ : ℂ) + 2 * π * ξ * I) + 1) =
      (N : ℂ) ^ (-((σ : ℂ) + 2 * π * ξ * I)) *
        ∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1) := by
  set s : ℂ := (σ : ℂ) + 2 * π * ξ * I with hs
  set k : ℝ → ℂ := fun w => psiN N (N * w⁻¹) with hk
  rw [tail_eq_mellin hN, ← mellin_comp_inv]
  have hfun : (fun t : ℝ => psiN N t⁻¹) = fun t => k (N * t) := by
    funext t
    simp only [hk]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  rw [hfun, mellin_comp_mul_left k s hN, smul_eq_mul]
  congr 1
  rw [mellin]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun w hw => hw.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub ?_]
  · refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    simp only [hk, gTail, smul_eq_mul]
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast hw.1.ne'
    rw [mul_assoc, ← cpow_add _ _ hw0]
    rw [mul_comm]
    congr 2
    simp only [hs, sLine]; push_cast; ring
  · intro w hw
    have hw1 : 1 < w := by
      rcases hw with ⟨h0, h1⟩
      simp only [mem_Ioc, not_and, not_le] at h1
      exact h1 h0
    have hw0 : 0 < w := lt_trans one_pos hw1
    have : N * w⁻¹ ∉ Ioi N := by
      simp only [mem_Ioi, not_lt]
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      nlinarith
    simp only [hk, psiN, indicator_of_notMem this, smul_zero]

/-- The Mellin side, `ξ ↦ |∫_0^1 g(w) w^{sLine ξ − 1} dw|²`, is integrable, with integral
`∫_0^1 |g|² ≤ 1/4`. -/
lemma mellin_side {N σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Integrable (fun ξ : ℝ => ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2) ∧
    ∫ ξ : ℝ, ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2 ≤ 1 / 4 := by
  have hB : ∀ w ∈ Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ≤ 1 / 2 := fun w hw => norm_gTail_le hσ hw
  have hP := integral_norm_sq_mellin (measurable_gTail N σ) hB
  have hgi : IntegrableOn (fun w => ‖gTail N σ w‖ ^ 2) (Ioc (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded (M := 1 / 4) (by simp)
      ((measurable_gTail N σ).norm.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun w hw => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := hB w hw
    nlinarith [norm_nonneg (gTail N σ w)]
  have hle : ∫ w in Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ^ 2 ≤ 1 / 4 := by
    calc ∫ w in Ioc (0 : ℝ) 1, ‖gTail N σ w‖ ^ 2 ≤ ∫ _w in Ioc (0 : ℝ) 1, (1 / 4 : ℝ) := by
          refine setIntegral_mono_on hgi (integrableOn_const (by simp)) measurableSet_Ioc
            fun w hw => ?_
          have := hB w hw
          nlinarith [norm_nonneg (gTail N σ w)]
      _ = 1 / 4 := by simp
  refine ⟨?_, hP ▸ hle⟩
  by_contra hni
  rw [integral_undef hni] at hP
  -- then `∫_0^1 |g|² = 0`, so `g = 0` a.e. on `(0, 1]` and the Mellin side vanishes identically
  have hz : (fun w => ‖gTail N σ w‖ ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w => by positivity) hgi).mp hP
  apply hni
  have h0 : ∀ ξ : ℝ, ∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1) = 0 := by
    intro ξ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with w hw
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      norm_eq_zero] at hw
    simp [hw]
  simp_rw [h0]
  simp

/-- The tail on `Re s = σ`, as a function of `t`. -/
def tailFn (N σ t : ℝ) : ℂ :=
  ∫ x in Ioi N, ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (((σ : ℂ) + t * I) + 1)

lemma norm_sq_tailFn_eq {σ N : ℝ} (hN : 0 < N) (t : ℝ) :
    ‖tailFn N σ t‖ ^ 2 = N ^ (-(2 * σ)) *
      ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine (t / (2 * π)) - 1)‖ ^ 2 := by
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have ht : (t : ℂ) = 2 * π * ((t / (2 * π) : ℝ) : ℂ) := by
    push_cast; field_simp
  have hre : ∀ u : ℝ, (-((σ : ℂ) + 2 * π * (u : ℂ) * I)).re = -σ := fun u => by simp
  rw [tailFn, ht, tail_eq hN, norm_mul, mul_pow, Complex.norm_cpow_eq_rpow_re_of_pos hN, hre]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1
  push_cast; ring

lemma integrable_norm_sq_tailFn {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) :
    Integrable fun t => ‖tailFn N σ t‖ ^ 2 := by
  obtain ⟨hint, -⟩ := mellin_side (N := N) hσ
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp_rw [norm_sq_tailFn_eq hN]
  exact (hint.comp_div hpi).const_mul _

/-- **Mean square of the Euler–Maclaurin remainder.** -/
theorem integral_norm_sq_tail_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) {N : ℝ} (hN : 0 < N) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ t in a..b, ‖tailFn N σ t‖ ^ 2 ≤ π / 2 * N ^ (-(2 * σ)) := by
  obtain ⟨hint, hval⟩ := mellin_side (N := N) hσ
  set M : ℝ → ℝ := fun ξ => ‖∫ w in Ioc (0 : ℝ) 1, gTail N σ w * (w : ℂ) ^ (sLine ξ - 1)‖ ^ 2
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  simp_rw [norm_sq_tailFn_eq hN]
  have hint' : Integrable fun t : ℝ => N ^ (-(2 * σ)) * M (t / (2 * π)) :=
    (hint.comp_div hpi).const_mul _
  have hnn : ∀ t, 0 ≤ N ^ (-(2 * σ)) * M (t / (2 * π)) := fun t => by positivity
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Ioc a b, N ^ (-(2 * σ)) * M (t / (2 * π))
      ≤ ∫ t, N ^ (-(2 * σ)) * M (t / (2 * π)) :=
        setIntegral_le_integral hint' (Eventually.of_forall hnn)
    _ = N ^ (-(2 * σ)) * (|2 * π| * ∫ ξ, M ξ) := by
        rw [integral_const_mul, Measure.integral_comp_div (fun ξ => M ξ) (2 * π), smul_eq_mul]
    _ ≤ N ^ (-(2 * σ)) * (|2 * π| * (1 / 4)) := by gcongr
    _ = π / 2 * N ^ (-(2 * σ)) := by
        rw [abs_of_pos (by positivity)]; ring

end LeanClassics.Density
