/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Convexity.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.RHLindelof



/-!
# Lindelöf's convexity theorem for `ζ` on `0 ≤ σ ≤ 1`

`zeta_convexity`: let `0 ≤ σ₁ < σ₂ ≤ 1` and `0 ≤ a₁, a₂ ≤ 1`, and suppose
`|ζ(σᵢ + it)| ≤ Cᵢ |t|^{aᵢ}` for `|t| ≥ 3`, `i = 1, 2`. Then for every `ε > 0` there is `C` with
`|ζ(σ + it)| ≤ C |t|^{a(σ) + ε}` for all `σ₁ ≤ σ ≤ σ₂` and `|t| ≥ 3`, where `a(σ)` is the linear
interpolation `a₁ + (a₂ − a₁)(σ − σ₁)/(σ₂ − σ₁)`. In terms of the Lindelöf function
`μ(σ) = inf {a : ζ(σ + it) = O(|t|^a)}`, this says that `μ` is convex on `[0, 1]`.

`zeta_bound_of_lindelof`: the Lindelöf hypothesis `|ζ(1/2 + it)| ≪_ε |t|^ε` gives
`|ζ(σ + it)| ≪_ε |t|^ε` uniformly for `1/2 ≤ σ ≤ 1` (convexity between `σ = 1/2` and `σ = 1`, where
`|ζ(1 + it)| ≪ log |t|`, `Lindelof.F_line_bounds`).

Proof. `RHLindelof`'s Phragmén–Lindelöf argument, now on the strip `σ₁ ≤ Re s ≤ σ₂`: for each `t₀`,
`h(s) = F(s) e^{(s − it₀)²} (1 + |t₀|)^{−(α − βs)}` with `F(s) = (s − 1)ζ(s)`
(`RHLindelof.hg`) is bounded on both lines by `RHLindelof.hg_line_bound`, and grows at most
doubly exponentially in the strip (`Lindelof.norm_zeta_le_strip`), so Mathlib's
`PhragmenLindelof.vertical_strip` bounds it inside. The line bounds for `F` come from the
hypotheses for `|t| ≥ 3` and from continuity for `|t| ≤ 3`; `log(|t| + 3) ≤ (|t| + 3)^ε/ε` absorbs
the logarithm.
-/

@[expose] public section

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.Convexity

open LeanClassics.RHLindelof (hg hg_differentiable norm_hg hg_line_bound)

/-- The growth hypothesis of Phragmén–Lindelöf on `a < Re s < b`, `0 ≤ a < b ≤ 1`. -/
lemma hg_growth_ab {α β a b : ℝ} (t₀ : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (he : ∀ σ : ℝ, a < σ → σ < b → 0 ≤ α - β * σ) :
    ∃ c < Real.pi / (b - a), ∃ B,
    hg α β t₀ =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
      fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
  refine ⟨2, ?_, 5, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith [Real.pi_gt_three]
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have h1 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b),
      2 ≤ |z.im| :=
    (tendsto_comap.eventually (eventually_ge_atTop 2)).filter_mono inf_le_left
  have h2 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b),
      z ∈ Complex.re ⁻¹' Ioo a b :=
    (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
  filter_upwards [h1, h2] with z hz hU
  obtain ⟨hrea, hreb⟩ := hU
  have hre0 : 0 < z.re := lt_of_le_of_lt ha0 hrea
  have hre1 : z.re < 1 := lt_of_lt_of_le hreb hb1
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_hg]
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hz; norm_num at hz
  have hF : ‖Lindelof.F z‖ ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) := by
    rw [Lindelof.F_eq hz1, norm_mul]
    gcongr
    · calc ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 1 + |z.im| := by
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
          rw [abs_of_neg (by linarith)]; linarith
    · exact Lindelof.norm_zeta_le_strip hre0.le hre1.le hz
  have hE : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (z.im - t₀)]
  have hA : (1 + |t₀|) ^ (-(α - β * z.re)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _))
      (by linarith [he z.re hrea hreb])
  calc ‖Lindelof.F z‖ * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) * (1 + |t₀|) ^ (-(α - β * z.re))
      ≤ (1 + |z.im|) * (4 * (2 + 4 * |z.im|) * Real.exp (2 * |z.im|)) * Real.exp 1 * 1 := by
        gcongr
    _ ≤ Real.exp (5 * Real.exp (2 * |z.im|)) := by
        rw [mul_one]; exact Lindelof.growth_aux (abs_nonneg _)

/-- Phragmén–Lindelöf on `a ≤ Re s ≤ b` with the linear exponent `α − βσ`. -/
lemma F_strip_bound_ab {α β a b K : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hK : 0 ≤ K)
    (he : ∀ σ : ℝ, a ≤ σ → σ ≤ b → 0 ≤ α - β * σ ∧ α - β * σ ≤ 2)
    (ha : ∀ t : ℝ, ‖Lindelof.F (a + t * I)‖ ≤ K * (1 + |t|) ^ (α - β * a) * Real.log (|t| + 3))
    (hb : ∀ t : ℝ, ‖Lindelof.F (b + t * I)‖ ≤ K * (1 + |t|) ^ (α - β * b) * Real.log (|t| + 3))
    {σ t₀ : ℝ} (hσ0 : a ≤ σ) (hσ1 : σ ≤ b) :
    ‖Lindelof.F (σ + t₀ * I)‖ ≤
      K * Real.exp (13 / 4) * (1 + |t₀|) ^ (α - β * σ) * Real.log (|t₀| + 3) := by
  have hPL := PhragmenLindelof.vertical_strip (f := hg α β t₀) (a := a) (b := b)
    (C := K * Real.exp (13 / 4) * Real.log (|t₀| + 3)) (z := (σ : ℂ) + t₀ * I)
    (hg_differentiable α β t₀).diffContOnCl
    (hg_growth_ab t₀ ha0 hab hb1 (fun σ h0 h1 => (he σ h0.le h1.le).1))
    (fun z hz => by
      have hz' : z = ((a : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      have haa := he a le_rfl hab.le
      exact hg_line_bound ha0 (by linarith) hK haa.1 haa.2 (ha z.im))
    (fun z hz => by
      have hz' : z = ((b : ℝ) : ℂ) + z.im * I := by
        apply Complex.ext <;> simp [hz]
      rw [hz']
      have hbb := he b hab.le le_rfl
      exact hg_line_bound (by linarith) hb1 hK hbb.1 hbb.2 (hb z.im))
    (by simpa using hσ0) (by simpa using hσ1)
  rw [norm_hg] at hPL
  have hre : ((σ : ℂ) + t₀ * I).re = σ := by simp
  have him : ((σ : ℂ) + t₀ * I).im = t₀ := by simp
  rw [hre, him, sub_self] at hPL
  set e : ℝ := α - β * σ with he'
  have hpos : 0 < (1 + |t₀|) ^ (-e) := by positivity
  have hae : (1 + |t₀|) ^ e * (1 + |t₀|) ^ (-e) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  have hexp : 1 ≤ Real.exp (σ ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
  have hF0 : 0 ≤ ‖Lindelof.F (σ + t₀ * I)‖ := norm_nonneg _
  have key : ‖Lindelof.F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-e)
      ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) := by
    refine le_trans ?_ hPL
    have := mul_le_mul_of_nonneg_left hexp (mul_nonneg hF0 hpos.le)
    nlinarith
  calc ‖Lindelof.F (σ + t₀ * I)‖
      = ‖Lindelof.F (σ + t₀ * I)‖ * (1 + |t₀|) ^ (-e) * (1 + |t₀|) ^ e := by
        rw [mul_assoc, mul_comm ((1 + |t₀|) ^ (-e)), hae, mul_one]
    _ ≤ K * Real.exp (13 / 4) * Real.log (|t₀| + 3) * (1 + |t₀|) ^ e := by gcongr
    _ = _ := by ring

/-- A bound `|ζ(σ' + it)| ≤ C |t|^{a'}` for `|t| ≥ 3` gives a bound for `F` on the whole line. -/
lemma F_line_of_zeta {σ' a' C : ℝ} (h0 : 0 ≤ σ') (h1 : σ' ≤ 1) (ha0 : 0 ≤ a')
    (hζ : ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (σ' + t * I)‖ ≤ C * |t| ^ a') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      ‖Lindelof.F (σ' + t * I)‖ ≤ K * (1 + |t|) ^ (1 + a') * Real.log (|t| + 3) := by
  -- the compact part
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (f := fun t : ℝ => Lindelof.F (σ' + t * I))
    ((Lindelof.F_continuous.comp (by fun_prop)).continuousOn)
  have hC0 : 0 ≤ C := by
    have h := hζ 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ a' := by positivity
    by_contra hc
    push Not at hc
    have : C * |(3 : ℝ)| ^ a' < 0 := mul_neg_of_neg_of_pos hc h3
    linarith [norm_nonneg (riemannZeta (σ' + (3 : ℝ) * I))]
  refine ⟨max C M, le_max_of_le_left hC0, fun t => ?_⟩
  have hlog := Lindelof.log_ge_one (t := t)
  have hpow1 : 1 ≤ (1 + |t|) ^ (1 + a') :=
    Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg t)) (by linarith)
  rcases le_or_gt |t| 3 with ht | ht
  · have hmem : t ∈ Icc (-3 : ℝ) 3 := abs_le.mp ht
    have h := hM t hmem
    have hM0 : 0 ≤ M := (norm_nonneg _).trans h
    calc ‖Lindelof.F (σ' + t * I)‖ ≤ M := h
      _ ≤ max C M := le_max_right _ _
      _ = max C M * 1 * 1 := by ring
      _ ≤ max C M * (1 + |t|) ^ (1 + a') * Real.log (|t| + 3) := by
          gcongr
  · have hne : (σ' : ℂ) + t * I ≠ 1 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      rw [this] at ht; norm_num at ht
    rw [Lindelof.F_eq hne, norm_mul]
    have hn1 : ‖(σ' : ℂ) + t * I - 1‖ ≤ 1 + |t| := by
      calc ‖(σ' : ℂ) + t * I - 1‖ ≤ |((σ' : ℂ) + t * I - 1).re| + |((σ' : ℂ) + t * I - 1).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |σ' - 1| + |t| := by simp
        _ ≤ 1 + |t| := by
            have : |σ' - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
    have hz := hζ t ht.le
    have htpow : |t| ^ a' ≤ (1 + |t|) ^ a' :=
      Real.rpow_le_rpow (abs_nonneg t) (by linarith) ha0
    calc ‖(σ' : ℂ) + t * I - 1‖ * ‖riemannZeta (σ' + t * I)‖
        ≤ (1 + |t|) * (C * (1 + |t|) ^ a') :=
          mul_le_mul hn1 (hz.trans (by gcongr)) (norm_nonneg _) (by positivity)
      _ = C * (1 + |t|) ^ (1 + a') := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
      _ = C * (1 + |t|) ^ (1 + a') * 1 := by ring
      _ ≤ max C M * (1 + |t|) ^ (1 + a') * Real.log (|t| + 3) := by
          gcongr
          exact le_max_left _ _

/-- The convexity theorem from bounds for `F(s) = (s − 1)ζ(s)` on the two lines. -/
lemma convexity_of_F_lines {σ₁ σ₂ a₁ a₂ K₁ K₂ : ℝ} (h0 : 0 ≤ σ₁) (h12 : σ₁ < σ₂) (h1 : σ₂ ≤ 1)
    (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ 1) (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ 1) (hK₁ : 0 ≤ K₁)
    (hF₁ : ∀ t : ℝ,
      ‖Lindelof.F (σ₁ + t * I)‖ ≤ K₁ * (1 + |t|) ^ (1 + a₁) * Real.log (|t| + 3))
    (hF₂ : ∀ t : ℝ,
      ‖Lindelof.F (σ₂ + t * I)‖ ≤ K₂ * (1 + |t|) ^ (1 + a₂) * Real.log (|t| + 3))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤
        C * |t| ^ (a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) + ε) := by
  set K := max K₁ K₂ with hK
  have hK0 : 0 ≤ K := le_max_of_le_left hK₁
  have hd : 0 < σ₂ - σ₁ := by linarith
  set β : ℝ := (a₁ - a₂) / (σ₂ - σ₁) with hβ
  set α : ℝ := 1 + a₁ + β * σ₁ with hα
  have hlin : ∀ σ : ℝ, α - β * σ = 1 + (a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁)) := by
    intro σ; rw [hα, hβ]; field_simp; ring
  -- the interpolated exponent lies in [0, 1]
  have hmid : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ →
      0 ≤ a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) ∧ a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) ≤ 1 := by
    intro σ hσ1 hσ2
    set w : ℝ := (σ - σ₁) / (σ₂ - σ₁) with hw
    have hw0 : 0 ≤ w := div_nonneg (by linarith) hd.le
    have hw1 : w ≤ 1 := (div_le_one hd).mpr (by linarith)
    have e : a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) = (1 - w) * a₁ + w * a₂ := by
      rw [hw]; field_simp; ring
    rw [e]
    constructor
    · have := mul_nonneg (sub_nonneg.mpr hw1) ha₁
      have := mul_nonneg hw0 ha₂
      linarith
    · have := mul_le_mul_of_nonneg_left ha₁' (sub_nonneg.mpr hw1)
      have := mul_le_mul_of_nonneg_left ha₂' hw0
      linarith
  have he : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → 0 ≤ α - β * σ ∧ α - β * σ ≤ 2 := by
    intro σ hσ1 hσ2
    rw [hlin]
    have := hmid σ hσ1 hσ2
    constructor <;> linarith [this.1, this.2]
  have hlinE : ∀ σ : ℝ, α - β * σ = 1 + (a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁)) := hlin
  have hA : ∀ t : ℝ, ‖Lindelof.F (σ₁ + t * I)‖ ≤
      K * (1 + |t|) ^ (α - β * σ₁) * Real.log (|t| + 3) := by
    intro t
    have e : α - β * σ₁ = 1 + a₁ := by rw [hlinE]; simp
    rw [e]
    exact (hF₁ t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)]))
  have hB : ∀ t : ℝ, ‖Lindelof.F (σ₂ + t * I)‖ ≤
      K * (1 + |t|) ^ (α - β * σ₂) * Real.log (|t| + 3) := by
    intro t
    have e : α - β * σ₂ = 1 + a₂ := by rw [hlinE]; field_simp; ring
    rw [e]
    exact (hF₂ t).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)]))
  refine ⟨K * Real.exp (13 / 4) * 4 * (2 ^ ε / ε), fun σ hσ1 hσ2 t ht => ?_⟩
  have hFb := F_strip_bound_ab h0 h12 h1 hK0 he hA hB (t₀ := t) hσ1 hσ2
  rw [hlinE] at hFb
  set A : ℝ := a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) with hAdef
  have hA01 := hmid σ hσ1 hσ2
  clear_value A
  have ht0 : 0 < |t| := by linarith
  have hne : (σ : ℂ) + t * I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [this] at ht; norm_num at ht
  rw [Lindelof.F_eq hne, norm_mul] at hFb
  have hn : |t| ≤ ‖(σ : ℂ) + t * I - 1‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + t * I - 1)
    simpa using this
  -- `(1 + |t|)^{1+A} ≤ 4 |t| · |t|^A`
  have hp1 : (1 + |t|) ^ (1 + A) ≤ 4 * (|t| * |t| ^ A) := by
    have h2t : 1 + |t| ≤ 2 * |t| := by linarith
    calc (1 + |t|) ^ (1 + A) ≤ (2 * |t|) ^ (1 + A) :=
          Real.rpow_le_rpow (by positivity) h2t (by linarith)
      _ = 2 ^ (1 + A) * (|t| * |t| ^ A) := by
          rw [Real.mul_rpow (by norm_num) ht0.le, Real.rpow_add ht0, Real.rpow_one]
      _ ≤ 4 * (|t| * |t| ^ A) := by
          gcongr
          calc (2 : ℝ) ^ (1 + A) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
  -- `log(|t| + 3) ≤ 2^ε |t|^ε / ε`
  have hlog : Real.log (|t| + 3) ≤ 2 ^ ε / ε * |t| ^ ε := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ |t| + 3) hε
    have h2 : (|t| + 3) ^ ε ≤ (2 * |t|) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith) hε.le
    rw [Real.mul_rpow (by norm_num) ht0.le] at h2
    calc Real.log (|t| + 3) ≤ (|t| + 3) ^ ε / ε := h
      _ ≤ 2 ^ ε * |t| ^ ε / ε := by gcongr
      _ = 2 ^ ε / ε * |t| ^ ε := by ring
  have hζ0 := norm_nonneg (riemannZeta ((σ : ℂ) + t * I))
  have hlog0 : 0 ≤ Real.log (|t| + 3) := by linarith [Lindelof.log_ge_one (t := t)]
  have hmain : |t| * ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤
      |t| * (K * Real.exp (13 / 4) * 4 * (2 ^ ε / ε) * |t| ^ (A + ε)) := by
    have hKe : 0 ≤ K * Real.exp (13 / 4) := by positivity
    calc |t| * ‖riemannZeta ((σ : ℂ) + t * I)‖
        ≤ ‖(σ : ℂ) + t * I - 1‖ * ‖riemannZeta ((σ : ℂ) + t * I)‖ :=
          mul_le_mul_of_nonneg_right hn hζ0
      _ ≤ K * Real.exp (13 / 4) * (1 + |t|) ^ (1 + A) * Real.log (|t| + 3) := hFb
      _ ≤ K * Real.exp (13 / 4) * (4 * (|t| * |t| ^ A)) * (2 ^ ε / ε * |t| ^ ε) := by
          gcongr
      _ = |t| * (K * Real.exp (13 / 4) * 4 * (2 ^ ε / ε) * |t| ^ (A + ε)) := by
          rw [Real.rpow_add ht0]; ring
  exact le_of_mul_le_mul_left hmain ht0

/-- **Lindelöf's convexity theorem: bounds `|ζ(σᵢ + it)| ≪ |t|^{aᵢ}` on two lines
`0 ≤ σ₁ < σ₂ ≤ 1` give `|ζ(σ + it)| ≪_ε |t|^{a(σ) + ε}` between them, `a` linear.** -/
theorem zeta_convexity {σ₁ σ₂ a₁ a₂ C₁ C₂ : ℝ} (h0 : 0 ≤ σ₁) (h12 : σ₁ < σ₂) (h1 : σ₂ ≤ 1)
    (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ 1) (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ 1)
    (hζ₁ : ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (σ₁ + t * I)‖ ≤ C₁ * |t| ^ a₁)
    (hζ₂ : ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (σ₂ + t * I)‖ ≤ C₂ * |t| ^ a₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤
        C * |t| ^ (a₁ + (a₂ - a₁) * (σ - σ₁) / (σ₂ - σ₁) + ε) := by
  obtain ⟨K₁, hK₁, hF₁⟩ := F_line_of_zeta h0 (by linarith) ha₁ hζ₁
  obtain ⟨K₂, -, hF₂⟩ := F_line_of_zeta (by linarith) h1 ha₂ hζ₂
  exact convexity_of_F_lines h0 h12 h1 ha₁ ha₁' ha₂ ha₂' hK₁ hF₁ hF₂ hε

/-- **The Lindelöf hypothesis on `Re s = 1/2` gives `|ζ(σ + it)| ≪_ε |t|^ε` uniformly for
`1/2 ≤ σ ≤ 1`.** -/
theorem zeta_bound_of_lindelof
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ε := by
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have := min_le_right ε 1; linarith
  have hδε : 2 * δ ≤ ε := by
    have := min_le_left ε 1; linarith
  obtain ⟨C₁, hC₁⟩ := hLH δ hδ0
  obtain ⟨K₁, hK₁, hF₁⟩ := F_line_of_zeta (σ' := 1 / 2) (by norm_num) (by norm_num) hδ0.le
    (fun t ht => by simpa using hC₁ t ht)
  obtain ⟨K₂, -, hF₂⟩ := Lindelof.F_line_bounds
  obtain ⟨C, hC⟩ := convexity_of_F_lines (σ₁ := 1 / 2) (σ₂ := 1) (a₁ := δ) (a₂ := 0)
    (by norm_num) (by norm_num) le_rfl hδ0.le hδ1 le_rfl zero_le_one hK₁
    (fun t => by simpa using hF₁ t) (fun t => by simpa using (hF₂ t).1) hδ0
  have hC0 : 0 ≤ C := by
    have h := hC 1 (by norm_num) le_rfl 3 (by norm_num)
    have h3 : 0 < |(3 : ℝ)| ^ (δ + (0 - δ) * (1 - 1 / 2) / (1 - 1 / 2) + δ) := by positivity
    by_contra hc
    have : C * |(3 : ℝ)| ^ (δ + (0 - δ) * (1 - 1 / 2) / (1 - 1 / 2) + δ) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hc) h3
    linarith [norm_nonneg (riemannZeta ((1 : ℝ) + (3 : ℝ) * I))]
  refine ⟨C, fun σ hσ1 hσ2 t ht => (hC σ hσ1 hσ2 t ht).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have hw0 : 0 ≤ (σ - 1 / 2) / (1 - 1 / 2) := div_nonneg (by linarith) (by norm_num)
  have e : δ + (0 - δ) * (σ - 1 / 2) / (1 - 1 / 2) + δ =
      2 * δ - δ * ((σ - 1 / 2) / (1 - 1 / 2)) := by ring
  rw [e]
  nlinarith

end LeanClassics.Convexity
