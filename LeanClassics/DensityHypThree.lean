/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypThree.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import Mathlib



/-!
# Hadamard's three-lines theorem for mean squares over a window

`integral_sq_le_interp`: let `F` be entire and bounded on the strip `l ≤ Re z ≤ u`, and let
`a ≤ b`. If every window `∫_a^b |F(l + i(t + τ))|² dt` (all shifts `τ`) is at most `J₁ > 0` and every
window `∫_a^b |F(u + i(t + τ))|² dt` is at most `J₂ > 0`, then for `l ≤ σ ≤ u`
`∫_a^b |F(σ + it)|² dt ≤ J₁^{1−λ} J₂^λ`, `λ = (σ − l)/(u − l)`.

Proof. Put `g(t) = conj F(σ + it)` and `ψ(z) = ∫_a^b F(z + it) g(t) dt`. `ψ` is entire (differentiation
under the integral sign) and bounded on the strip; by Cauchy–Schwarz `|ψ| ≤ √(J₁ S)` on `Re z = l` and
`|ψ| ≤ √(J₂ S)` on `Re z = u`, `S = ψ(σ) = ∫_a^b |F(σ + it)|²`. Mathlib's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`) at `z = σ` gives
`S ≤ √(J₁^{1−λ} J₂^λ) √S`. This is the windowed form of the Hardy–Ingham–Pólya convexity of mean values.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric

noncomputable section

namespace LeanClassics.DensityHyp

/-- **Cauchy–Schwarz on an interval**, for continuous real functions. -/
lemma integral_mul_sq_le {φ ψ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : Continuous φ)
    (hψ : Continuous ψ) :
    (∫ t in a..b, φ t * ψ t) ^ 2 ≤ (∫ t in a..b, φ t ^ 2) * ∫ t in a..b, ψ t ^ 2 := by
  set A := ∫ t in a..b, φ t ^ 2
  set P := ∫ t in a..b, φ t * ψ t
  set B := ∫ t in a..b, ψ t ^ 2
  have hq : ∀ x : ℝ, 0 ≤ A * (x * x) + (-2 * P) * x + B := by
    intro x
    have h0 : 0 ≤ ∫ t in a..b, (x * φ t - ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have e : ∫ t in a..b, (x * φ t - ψ t) ^ 2 = A * (x * x) + (-2 * P) * x + B := by
      have h1 : ∀ t, (x * φ t - ψ t) ^ 2 = (x * x) * φ t ^ 2 + (-2 * x) * (φ t * ψ t) + ψ t ^ 2 :=
        fun t => by ring
      simp_rw [h1]
      have i1 : IntervalIntegrable (fun t => (x * x) * φ t ^ 2) volume a b :=
        ((hφ.pow 2).const_mul _).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t => (-2 * x) * (φ t * ψ t)) volume a b :=
        ((hφ.mul hψ).const_mul _).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun t => ψ t ^ 2) volume a b := (hψ.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

/-- The pairing `ψ(z) = ∫_a^b F(z + it) g(t) dt`. -/
def pairing (F : ℂ → ℂ) (g : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ := ∫ t in a..b, F (z + t * I) * g t

lemma continuous_shift (F : ℂ → ℂ) (hF : Continuous F) (z : ℂ) :
    Continuous fun t : ℝ => F (z + t * I) := by
  fun_prop

/-- `ψ` is entire when `F` is entire and `g` is continuous. -/
lemma differentiable_pairing {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℂ}
    (hg : Continuous g) (a b : ℝ) : Differentiable ℂ (pairing F g a b) := by
  intro z₀
  have hF' : Differentiable ℂ (deriv F) := hF.deriv
  -- a bound for `deriv F (x + t i) * g t` on `closedBall z₀ 1 × [a, b]`
  have hK : IsCompact (closedBall z₀ 1 ×ˢ uIcc a b) := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hc : ContinuousOn (fun p : ℂ × ℝ => ‖deriv F (p.1 + p.2 * I) * g p.2‖)
      (closedBall z₀ 1 ×ˢ uIcc a b) := by
    have : Continuous (fun p : ℂ × ℝ => ‖deriv F (p.1 + p.2 * I) * g p.2‖) := by
      have h1 : Continuous fun p : ℂ × ℝ => deriv F (p.1 + p.2 * I) :=
        hF'.continuous.comp (by fun_prop)
      exact (h1.mul (hg.comp continuous_snd)).norm
    exact this.continuousOn
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn hc
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => F (z + t * I) * g t)
      (volume.restrict (Set.uIoc a b)) := fun z =>
    ((continuous_shift F hF.continuous z).mul hg).aestronglyMeasurable
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => F (z + t * I) * g t) (F' := fun z t => deriv F (z + t * I) * g t)
    (x₀ := z₀) (bound := fun _ => K) (a := a) (b := b) (μ := volume)
    (s := ball z₀ 1) (ball_mem_nhds _ one_pos)
    (Eventually.of_forall hmeas)
    (((continuous_shift F hF.continuous z₀).mul hg).intervalIntegrable _ _)
    (((continuous_shift (deriv F) hF'.continuous z₀).mul hg).aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have := hKb (x, t) ⟨ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
      simpa using this)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun t _ x _ => ?_
      have h1 : HasDerivAt (fun x : ℂ => x + t * I) 1 x := (hasDerivAt_id x).add_const _
      have h2 := (hF (x + t * I)).hasDerivAt.comp x h1
      simpa using h2.mul_const (g t))
  exact hres.2.differentiableAt

/-- **Hadamard three-lines for window mean squares.** -/
theorem integral_sq_le_interp {F : ℂ → ℂ} (hF : Differentiable ℂ F) {l u B : ℝ} (hlu : l < u)
    (hB : ∀ z : ℂ, l ≤ z.re → z.re ≤ u → ‖F z‖ ≤ B) {a b : ℝ} (hab : a ≤ b) {J₁ J₂ : ℝ}
    (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (h₁ : ∀ τ : ℝ, ∫ t in a..b, ‖F (l + (t + τ) * I)‖ ^ 2 ≤ J₁)
    (h₂ : ∀ τ : ℝ, ∫ t in a..b, ‖F (u + (t + τ) * I)‖ ^ 2 ≤ J₂)
    {σ : ℝ} (hσ : l ≤ σ) (hσ' : σ ≤ u) :
    ∫ t in a..b, ‖F (σ + t * I)‖ ^ 2 ≤
      J₁ ^ (1 - (σ - l) / (u - l)) * J₂ ^ ((σ - l) / (u - l)) := by
  set g : ℝ → ℂ := fun t => (starRingEnd ℂ) (F (σ + t * I)) with hg
  have hgc : Continuous g := (continuous_shift F hF.continuous σ).star
  set S := ∫ t in a..b, ‖F (σ + t * I)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
  set ψ := pairing F g a b
  have hψ : Differentiable ℂ ψ := differentiable_pairing hF hgc a b
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB l (by simp) (by simp [hlu.le]))
  have hgB : ∀ t, ‖g t‖ ≤ B := fun t => by
    simp only [hg, Complex.norm_conj]; exact hB _ (by simp [hσ]) (by simp [hσ'])
  -- `ψ` is bounded on the strip
  have hbdd : BddAbove ((norm ∘ ψ) '' Complex.HadamardThreeLines.verticalClosedStrip l u) := by
    refine ⟨B * B * |b - a|, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    show ‖pairing F g a b z‖ ≤ _
    have hz' : z.re ∈ Icc l u := hz
    have hpt : ∀ t ∈ Set.uIoc a b, ‖F (z + t * I) * g t‖ ≤ B * B := fun t _ => by
      rw [norm_mul]
      exact mul_le_mul (hB _ (by simpa using hz'.1) (by simpa using hz'.2)) (hgB t)
        (norm_nonneg _) hB0
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  -- the edge bounds, by Cauchy–Schwarz
  have hedge : ∀ (c J : ℝ), 0 < J → (∀ τ : ℝ, ∫ t in a..b, ‖F (c + (t + τ) * I)‖ ^ 2 ≤ J) →
      ∀ z : ℂ, z.re = c → ‖ψ z‖ ≤ Real.sqrt (J * S) := by
    intro c J hJ hJb z hz
    have hzc : ∀ t : ℝ, z + t * I = (c : ℂ) + ((t + z.im : ℝ) : ℂ) * I := fun t => by
      apply Complex.ext <;> simp [hz]; ring
    have hφ : Continuous fun t : ℝ => ‖F (z + t * I)‖ :=
      (continuous_shift F hF.continuous z).norm
    have hψ' : Continuous fun t : ℝ => ‖g t‖ := hgc.norm
    have h1 : ‖ψ z‖ ≤ ∫ t in a..b, ‖F (z + t * I)‖ * ‖g t‖ := by
      simp only [ψ, pairing]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
      simp_rw [norm_mul]
    have hcs := integral_mul_sq_le hab hφ hψ'
    have hA : ∫ t in a..b, ‖F (z + t * I)‖ ^ 2 ≤ J := by
      simp_rw [hzc]; exact_mod_cast hJb z.im
    have hG : ∫ t in a..b, ‖g t‖ ^ 2 = S := by
      simp only [hg, Complex.norm_conj, hS]
    have hP0 : 0 ≤ ∫ t in a..b, ‖F (z + t * I)‖ * ‖g t‖ :=
      intervalIntegral.integral_nonneg hab fun t _ => by positivity
    rw [hG] at hcs
    have hsq : (∫ t in a..b, ‖F (z + t * I)‖ * ‖g t‖) ^ 2 ≤ J * S :=
      hcs.trans (mul_le_mul_of_nonneg_right hA hS0)
    exact h1.trans (Real.le_sqrt_of_sq_le hsq)
  have hσmem : (σ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
    show (σ : ℂ).re ∈ Icc l u; simp [hσ, hσ']
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hσmem
    hψ.diffContOnCl hbdd (fun z hz => hedge l J₁ hJ₁ h₁ z hz) (fun z hz => hedge u J₂ hJ₂ h₂ z hz)
  -- `ψ(σ) = S`
  have hψσ : ψ σ = (S : ℂ) := by
    simp only [ψ, pairing, hg, hS]
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hψσ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] at h3
  simp only [Complex.ofReal_re] at h3
  set lam := (σ - l) / (u - l) with hlam
  set K := J₁ ^ (1 - lam) * J₂ ^ lam with hK
  have hK0 : 0 ≤ K := by positivity
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; exact hK0
  -- `√(J₁S)^{1−λ} √(J₂S)^λ = √K √S`
  have hrhs : Real.sqrt (J₁ * S) ^ (1 - lam) * Real.sqrt (J₂ * S) ^ lam =
      Real.sqrt K * Real.sqrt S := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow hJ₁.le hS0, Real.mul_rpow hJ₂.le hS0, hK,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hJ₁.le, ← Real.rpow_mul hJ₂.le]
    have e1 : S ^ ((1 - lam) * (1 / 2)) * S ^ (lam * (1 / 2)) = S ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add h]; ring_nf
    rw [← e1]; ring_nf
  rw [hrhs] at h3
  have hs := Real.sqrt_pos.mpr h
  have hss : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have h5 : Real.sqrt S ≤ Real.sqrt K := by
    have h4 : Real.sqrt S * Real.sqrt S ≤ Real.sqrt K * Real.sqrt S := by rw [hss]; exact h3
    exact le_of_mul_le_mul_right h4 hs
  exact (Real.sqrt_le_sqrt_iff hK0).mp h5

end LeanClassics.DensityHyp
