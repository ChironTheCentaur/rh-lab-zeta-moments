/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypLines.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.Convexity
public import LeanClassics.DensityHypThree
public import LeanClassics.DensityHypMV
public import LeanClassics.DensityHypJensen



/-!
# The Gaussian-weighted mollified zeta function on two vertical lines

`Fw N T₀ W s = ((s − 1)ζ(s) M_N(s) − (s − 1)) · exp(((s − iT₀)/W)²)` is entire (`riemannZeta₁` is
Mathlib's `(s − 1)ζ(s)`), equals `(s − 1) f_N(s) G(s)` for `s ≠ 1`, and is bounded on every strip
`1/2 ≤ Re s ≤ A` (`norm_Fw_strip_le`).

* `norm_Fw_left_sq_le`: on `Re s = σ₁ ∈ [1/2, 1]`, if `|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+η}` there, then
  `|Fw|² ≤ P |M_N|² + Q` with `P = 2K²e² e^{(2+2η)²/8}(T₀ + 3 + W)^{2+2η}`, `Q = 2e² e^{1/2}(T₀ + 3 + W)²`.
* `norm_Fw_right_sq_le`: on `Re s = A ≥ 3`,
  `|Fw|² ≤ (2N^{3−A})² e^{2A²} e^{1/2} (T₀ + A + 1 + W)²` (`norm_zeta_mul_moll_sub_one_le`).
* `norm_Z1_line_of_lindelof`: Lindelöf gives `|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+η}` on `Re s = σ₁ ∈ [1/2, 1]`
  (`Convexity.zeta_bound_of_lindelof`).

The Gaussian absorbs polynomial growth through `gauss_poly_le`:
`(B + |v|)^k e^{−cv²/W²} ≤ e^{k²/(4c)} (B + W)^k`.
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory

noncomputable section

namespace LeanClassics.DensityHyp

/-! ### Gaussian bounds -/

lemma one_add_rpow_mul_exp_le {x k c : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) (hc : 0 < c) :
    (1 + x) ^ k * Real.exp (-(c * x ^ 2)) ≤ Real.exp (k ^ 2 / (4 * c)) := by
  have h1 : (1 + x) ^ k ≤ Real.exp (k * x) := by
    calc (1 + x) ^ k ≤ (Real.exp x) ^ k :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp x]) hk
      _ = Real.exp (k * x) := by rw [← Real.exp_mul]; ring_nf
  calc (1 + x) ^ k * Real.exp (-(c * x ^ 2))
      ≤ Real.exp (k * x) * Real.exp (-(c * x ^ 2)) := by gcongr
    _ = Real.exp (k * x - c * x ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (k ^ 2 / (4 * c)) := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * c * x - k)]

/-- `(B + |v|)^k e^{−cv²/W²} ≤ e^{k²/(4c)} (B + W)^k`. -/
lemma gauss_poly_le {B W k c : ℝ} (v : ℝ) (hB : 0 ≤ B) (hW : 0 < W) (hk : 0 ≤ k) (hc : 0 < c) :
    (B + |v|) ^ k * Real.exp (-(c * v ^ 2 / W ^ 2)) ≤
      Real.exp (k ^ 2 / (4 * c)) * (B + W) ^ k := by
  set x := |v| / W with hxdef
  have hx : 0 ≤ x := by positivity
  have hv : |v| = x * W := by rw [hxdef]; field_simp
  have h1 : B + |v| ≤ (B + W) * (1 + x) := by rw [hv]; nlinarith
  have h2 : (B + |v|) ^ k ≤ (B + W) ^ k * (1 + x) ^ k := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 hk
  have h3 : c * v ^ 2 / W ^ 2 = c * x ^ 2 := by
    rw [← sq_abs v, hv]; field_simp
  rw [h3]
  calc (B + |v|) ^ k * Real.exp (-(c * x ^ 2))
      ≤ (B + W) ^ k * (1 + x) ^ k * Real.exp (-(c * x ^ 2)) := by gcongr
    _ = (B + W) ^ k * ((1 + x) ^ k * Real.exp (-(c * x ^ 2))) := by ring
    _ ≤ (B + W) ^ k * Real.exp (k ^ 2 / (4 * c)) := by
        gcongr; exact one_add_rpow_mul_exp_le hx hk hc
    _ = _ := by ring

/-! ### The weighted function -/

/-- The Gaussian `G(s) = exp(((s − iT₀)/W)²)`. -/
def gW (T₀ W : ℝ) (s : ℂ) : ℂ := cexp (((s - T₀ * I) / W) ^ 2)

lemma norm_gW (T₀ W σ u : ℝ) (hW : W ≠ 0) :
    ‖gW T₀ W ((σ : ℂ) + u * I)‖ = Real.exp ((σ ^ 2 - (u - T₀) ^ 2) / W ^ 2) := by
  rw [gW, Complex.norm_exp]
  congr 1
  have e : ((σ : ℂ) + u * I - T₀ * I) / W = ((σ / W : ℝ) : ℂ) + (((u - T₀) / W : ℝ) : ℂ) * I := by
    push_cast; field_simp; ring
  rw [e, sq]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- `Fw N T₀ W s = ((s − 1)ζ(s) M_N(s) − (s − 1)) G(s)`. -/
def Fw (N : ℕ) (T₀ W : ℝ) (s : ℂ) : ℂ := (riemannZeta₁ s * moll N s - (s - 1)) * gW T₀ W s

lemma Fw_eq {N : ℕ} {T₀ W : ℝ} {s : ℂ} (hs : s ≠ 1) :
    Fw N T₀ W s = (s - 1) * fN N s * gW T₀ W s := by
  rw [Fw, show riemannZeta₁ s = Lindelof.F s from rfl, Lindelof.F_eq hs, fN]; ring

lemma differentiable_Fw (N : ℕ) (T₀ W : ℝ) : Differentiable ℂ (Fw N T₀ W) := by
  unfold Fw gW
  exact ((differentiable_riemannZeta₁.mul (differentiable_moll N)).sub (by fun_prop)).mul
    (by fun_prop)

/-! ### Growth of `(s − 1)ζ(s)` -/

/-- `|(s − 1)ζ(s)| ≤ K(|t| + 3)²` on `1/2 ≤ Re s ≤ A`. -/
lemma norm_Z1_strip {A : ℝ} (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ A →
      ‖riemannZeta₁ s‖ ≤ K * (|s.im| + 3) ^ 2 := by
  obtain ⟨K₁, hK₁, hlin⟩ := RHLindelof.norm_zeta_le_lin
  have hcont : Continuous fun p : ℝ × ℝ => riemannZeta₁ ((p.1 : ℂ) + p.2 * I) :=
    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := A) |>.prod
    (isCompact_Icc (a := (-4 : ℝ)) (b := 4))).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K₀ 0 + A * K₁, by positivity, fun s h0 h1 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
  have h9 : (1 : ℝ) ≤ (|s.im| + 3) ^ 2 := by nlinarith [abs_nonneg s.im]
  rcases le_or_gt |s.im| 4 with ht | ht
  · have hb := hK₀ (s.re, s.im) ⟨⟨h0, h1⟩, abs_le.mp ht⟩
    simp only [hs] at hb
    have : ‖riemannZeta₁ s‖ ≤ max K₀ 0 * (|s.im| + 3) ^ 2 :=
      (hb.trans (le_max_left _ _)).trans (le_mul_of_one_le_right (le_max_right _ _) h9)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ K₁),
      sq_nonneg (|s.im| + 3)]
  · have hne : s ≠ 1 := by
      intro h; rw [h] at ht; simp at ht; linarith
    rw [show riemannZeta₁ s = Lindelof.F s from rfl, Lindelof.F_eq hne, norm_mul]
    have hz := hlin s h0 ht.le
    have hs1 : ‖s - 1‖ ≤ A + |s.im| := by
      calc ‖s - 1‖ = ‖((s.re - 1 : ℝ) : ℂ) + s.im * I‖ := by
            congr 1; apply Complex.ext <;> simp
        _ ≤ ‖((s.re - 1 : ℝ) : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
        _ = |s.re - 1| + |s.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ A + |s.im| := by
            have : |s.re - 1| ≤ A := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
    have hA0 : 0 ≤ A := by linarith
    calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ (A + |s.im|) * (K₁ * |s.im|) :=
          mul_le_mul hs1 hz (norm_nonneg _) (by positivity)
      _ ≤ A * K₁ * (|s.im| + 3) ^ 2 := by
          have h1' : A + |s.im| ≤ A * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
          have h2' : |s.im| ≤ |s.im| + 3 := by linarith
          calc (A + |s.im|) * (K₁ * |s.im|) ≤ (A * (|s.im| + 3)) * (K₁ * (|s.im| + 3)) := by
                gcongr
            _ = A * K₁ * (|s.im| + 3) ^ 2 := by ring
      _ ≤ (max K₀ 0 + A * K₁) * (|s.im| + 3) ^ 2 := by
          gcongr; linarith [le_max_right K₀ 0]

/-- **Lindelöf on `Re s = σ₁ ∈ [1/2, 1]`: `|(s − 1)ζ(s)| ≤ K(|t| + 3)^{1+η}`.** -/
lemma norm_Z1_line_of_lindelof
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {σ₁ : ℝ} (h1 : 1 / 2 ≤ σ₁) (h2 : σ₁ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + η) := by
  obtain ⟨C, hC⟩ := Convexity.zeta_bound_of_lindelof hLH hη
  have hcont : Continuous fun u : ℝ => riemannZeta₁ ((σ₁ : ℂ) + u * I) :=
    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max K₀ 0 + max C 0, by positivity, fun u => ?_⟩
  have hge1 : (1 : ℝ) ≤ (|u| + 3) ^ (1 + η) :=
    Real.one_le_rpow (by linarith [abs_nonneg u]) (by linarith)
  have hpos : 0 ≤ (|u| + 3) ^ (1 + η) := by positivity
  rcases le_or_gt |u| 3 with hu | hu
  · have hb := hK₀ u (abs_le.mp hu)
    calc ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ max K₀ 0 := hb.trans (le_max_left _ _)
      _ ≤ max K₀ 0 * (|u| + 3) ^ (1 + η) := le_mul_of_one_le_right (le_max_right _ _) hge1
      _ ≤ _ := by nlinarith [le_max_right C 0]
  · have hne : (σ₁ : ℂ) + u * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this] at hu; simp at hu; linarith
    rw [show riemannZeta₁ ((σ₁ : ℂ) + u * I) = Lindelof.F ((σ₁ : ℂ) + u * I) from rfl,
      Lindelof.F_eq hne, norm_mul]
    have hz := hC σ₁ h1 h2 u hu.le
    have hs1 : ‖(σ₁ : ℂ) + u * I - 1‖ ≤ |u| + 3 := by
      calc ‖(σ₁ : ℂ) + u * I - 1‖ = ‖((σ₁ - 1 : ℝ) : ℂ) + u * I‖ := by congr 1; push_cast; ring
        _ ≤ ‖((σ₁ - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
        _ = |σ₁ - 1| + |u| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |u| + 3 := by
            have : |σ₁ - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hz' : ‖riemannZeta ((σ₁ : ℂ) + u * I)‖ ≤ max C 0 * (|u| + 3) ^ η := by
      refine hz.trans ?_
      have : |u| ^ η ≤ (|u| + 3) ^ η :=
        Real.rpow_le_rpow (abs_nonneg u) (by linarith) hη.le
      calc C * |u| ^ η ≤ max C 0 * |u| ^ η := by gcongr; exact le_max_left _ _
        _ ≤ max C 0 * (|u| + 3) ^ η := by gcongr
    have hsplit : (|u| + 3) ^ (1 + η) = (|u| + 3) * (|u| + 3) ^ η := by
      rw [Real.rpow_add (by linarith [abs_nonneg u]), Real.rpow_one]
    calc ‖(σ₁ : ℂ) + u * I - 1‖ * ‖riemannZeta ((σ₁ : ℂ) + u * I)‖
        ≤ (|u| + 3) * (max C 0 * (|u| + 3) ^ η) := mul_le_mul hs1 hz' (norm_nonneg _) (by positivity)
      _ = max C 0 * (|u| + 3) ^ (1 + η) := by rw [hsplit]; ring
      _ ≤ _ := by nlinarith [le_max_right K₀ 0]

/-! ### `Fw` on the two lines -/

lemma norm_sq_mul_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 2 * c ^ 2 ≤
    2 * (a ^ 2 * c ^ 2) + 2 * (b ^ 2 * c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg c, mul_nonneg (sq_nonneg (a - b)) (sq_nonneg c)]

/-- **`|Fw|² ≤ P|M_N|² + Q` on the left line.** -/
theorem norm_Fw_left_sq_le {N : ℕ} {T₀ W σ₁ K η : ℝ} (hT₀ : 0 ≤ T₀) (hW : 1 ≤ W)
    (h1 : 1 / 2 ≤ σ₁) (h2 : σ₁ ≤ 1) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hZ : ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + η)) (u : ℝ) :
    ‖Fw N T₀ W ((σ₁ : ℂ) + u * I)‖ ^ 2 ≤
      2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * (T₀ + 3 + W) ^ (2 + 2 * η) *
          ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2 +
        2 * Real.exp 2 * Real.exp (1 / 2) * (T₀ + 3 + W) ^ (2 : ℝ) := by
  set s : ℂ := (σ₁ : ℂ) + u * I
  set v : ℝ := u - T₀
  have hW0 : 0 < W := by linarith
  have hG : ‖gW T₀ W s‖ ^ 2 ≤ Real.exp 2 * Real.exp (-(2 * v ^ 2 / W ^ 2)) := by
    rw [norm_gW T₀ W σ₁ u hW0.ne', ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hW2 : 1 ≤ W ^ 2 := by nlinarith
    have hσ2 : σ₁ ^ 2 ≤ 1 := by nlinarith
    have : 2 * σ₁ ^ 2 / W ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e : (↑(2 : ℕ) : ℝ) * ((σ₁ ^ 2 - (u - T₀) ^ 2) / W ^ 2) =
        2 * σ₁ ^ 2 / W ^ 2 + -(2 * v ^ 2 / W ^ 2) := by
      simp only [v]; push_cast; ring
    rw [e]; linarith
  have hu3 : |u| + 3 ≤ (T₀ + 3) + |v| := by
    have : |u| ≤ |T₀| + |u - T₀| := by
      calc |u| = |T₀ + (u - T₀)| := by ring_nf
        _ ≤ |T₀| + |u - T₀| := abs_add_le _ _
    rw [abs_of_nonneg hT₀] at this
    simp only [v]; linarith
  have hgp (k : ℝ) (hk : 0 ≤ k) : (|u| + 3) ^ k * Real.exp (-(2 * v ^ 2 / W ^ 2)) ≤
      Real.exp (k ^ 2 / (4 * 2)) * (T₀ + 3 + W) ^ k := by
    calc (|u| + 3) ^ k * Real.exp (-(2 * v ^ 2 / W ^ 2))
        ≤ ((T₀ + 3) + |v|) ^ k * Real.exp (-(2 * v ^ 2 / W ^ 2)) := by
          gcongr
      _ ≤ _ := gauss_poly_le v (by linarith) hW0 hk (by norm_num)
  have hs1 : ‖s - 1‖ ≤ |u| + 3 := by
    calc ‖s - 1‖ = ‖((σ₁ - 1 : ℝ) : ℂ) + u * I‖ := by congr 1; simp only [s]; push_cast; ring
      _ ≤ ‖((σ₁ - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
      _ = |σ₁ - 1| + |u| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |u| + 3 := by
          have : |σ₁ - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
  have hF : ‖Fw N T₀ W s‖ ≤ (‖riemannZeta₁ s‖ * ‖moll N s‖ + ‖s - 1‖) * ‖gW T₀ W s‖ := by
    rw [Fw, norm_mul]
    gcongr
    calc ‖riemannZeta₁ s * moll N s - (s - 1)‖ ≤ ‖riemannZeta₁ s * moll N s‖ + ‖s - 1‖ :=
          norm_sub_le _ _
      _ = _ := by rw [norm_mul]
  set a := ‖riemannZeta₁ s‖ * ‖moll N s‖
  set b := ‖s - 1‖
  set c := ‖gW T₀ W s‖
  have hsq : ‖Fw N T₀ W s‖ ^ 2 ≤ 2 * (a ^ 2 * c ^ 2) + 2 * (b ^ 2 * c ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hF 2
    rw [mul_pow] at this
    exact this.trans (norm_sq_mul_le a b c (by positivity) (norm_nonneg _))
  set E := Real.exp (-(2 * v ^ 2 / W ^ 2))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- first term
  have ha : a ^ 2 * c ^ 2 ≤ K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) *
      (T₀ + 3 + W) ^ (2 + 2 * η) * ‖moll N s‖ ^ 2 := by
    have hZs : ‖riemannZeta₁ s‖ ^ 2 ≤ K ^ 2 * (|u| + 3) ^ (2 + 2 * η) := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hZ u) 2
      refine this.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((|u| + 3) ^ (1 + η)), ← Real.rpow_mul (by positivity)]
      norm_num; left; ring_nf
    have hk := hgp (2 + 2 * η) (by linarith)
    rw [show (2 + 2 * η) ^ 2 / (4 * 2) = (2 + 2 * η) ^ 2 / 8 by ring] at hk
    calc a ^ 2 * c ^ 2 = ‖riemannZeta₁ s‖ ^ 2 * c ^ 2 * ‖moll N s‖ ^ 2 := by simp only [a]; ring
      _ ≤ (K ^ 2 * (|u| + 3) ^ (2 + 2 * η)) * (Real.exp 2 * E) * ‖moll N s‖ ^ 2 := by gcongr
      _ = K ^ 2 * Real.exp 2 * ((|u| + 3) ^ (2 + 2 * η) * E) * ‖moll N s‖ ^ 2 := by ring
      _ ≤ K ^ 2 * Real.exp 2 * (Real.exp ((2 + 2 * η) ^ 2 / 8) * (T₀ + 3 + W) ^ (2 + 2 * η)) *
            ‖moll N s‖ ^ 2 := by gcongr
      _ = _ := by ring
  -- second term
  have hb : b ^ 2 * c ^ 2 ≤ Real.exp 2 * Real.exp (1 / 2) * (T₀ + 3 + W) ^ (2 : ℝ) := by
    have hk := hgp 2 (by norm_num)
    rw [show (2 : ℝ) ^ 2 / (4 * 2) = 1 / 2 by norm_num] at hk
    have hb2 : b ^ 2 ≤ (|u| + 3) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) hs1 2
    calc b ^ 2 * c ^ 2 ≤ (|u| + 3) ^ (2 : ℝ) * (Real.exp 2 * E) := by gcongr
      _ = Real.exp 2 * ((|u| + 3) ^ (2 : ℝ) * E) := by ring
      _ ≤ Real.exp 2 * (Real.exp (1 / 2) * (T₀ + 3 + W) ^ (2 : ℝ)) := by gcongr
      _ = _ := by ring
  linarith

/-- **`|Fw|²` on the right line `Re s = A ≥ 3`.** -/
theorem norm_Fw_right_sq_le {N : ℕ} (hN : 1 ≤ N) {T₀ W A : ℝ} (hT₀ : 0 ≤ T₀) (hW : 1 ≤ W)
    (hA : 3 ≤ A) (u : ℝ) :
    ‖Fw N T₀ W ((A : ℂ) + u * I)‖ ^ 2 ≤
      (2 * (N : ℝ) ^ (3 - A)) ^ 2 * Real.exp (2 * A ^ 2) * Real.exp (1 / 2) *
        (T₀ + A + 1 + W) ^ (2 : ℝ) := by
  set s : ℂ := (A : ℂ) + u * I
  set v : ℝ := u - T₀
  have hW0 : 0 < W := by linarith
  have hne : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  rw [Fw_eq hne, norm_mul, norm_mul]
  have hf : ‖fN N s‖ ≤ 2 * (N : ℝ) ^ (3 - A) := by
    have := norm_zeta_mul_moll_sub_one_le hN (s := s) (by simp [s]; linarith)
    simpa [fN, s] using this
  have hG : ‖gW T₀ W s‖ ^ 2 ≤ Real.exp (2 * A ^ 2) * Real.exp (-(2 * v ^ 2 / W ^ 2)) := by
    rw [norm_gW T₀ W A u hW0.ne', ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hW2 : 1 ≤ W ^ 2 := by nlinarith
    have : 2 * A ^ 2 / W ^ 2 ≤ 2 * A ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg A]
    have e : (↑(2 : ℕ) : ℝ) * ((A ^ 2 - (u - T₀) ^ 2) / W ^ 2) =
        2 * A ^ 2 / W ^ 2 + -(2 * v ^ 2 / W ^ 2) := by
      simp only [v]; push_cast; ring
    rw [e]; linarith
  have hs1 : ‖s - 1‖ ≤ (T₀ + A + 1) + |v| := by
    calc ‖s - 1‖ = ‖((A - 1 : ℝ) : ℂ) + u * I‖ := by congr 1; simp only [s]; push_cast; ring
      _ ≤ ‖((A - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
      _ = |A - 1| + |u| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (T₀ + A + 1) + |v| := by
          have h1 : |A - 1| ≤ A := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |u| ≤ T₀ + |v| := by
            calc |u| = |T₀ + (u - T₀)| := by ring_nf
              _ ≤ |T₀| + |u - T₀| := abs_add_le _ _
              _ = T₀ + |v| := by rw [abs_of_nonneg hT₀]
          linarith
  have hk := gauss_poly_le (B := T₀ + A + 1) (k := 2) (c := 2) v (by linarith) hW0 (by norm_num)
    (by norm_num)
  rw [show (2 : ℝ) ^ 2 / (4 * 2) = 1 / 2 by norm_num] at hk
  have hb2 : ‖s - 1‖ ^ 2 ≤ (T₀ + A + 1 + |v|) ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) hs1 2
  set E := Real.exp (-(2 * v ^ 2 / W ^ 2))
  calc (‖s - 1‖ * ‖fN N s‖ * ‖gW T₀ W s‖) ^ 2
      = ‖fN N s‖ ^ 2 * (‖s - 1‖ ^ 2 * ‖gW T₀ W s‖ ^ 2) := by ring
    _ ≤ (2 * (N : ℝ) ^ (3 - A)) ^ 2 *
          ((T₀ + A + 1 + |v|) ^ (2 : ℝ) * (Real.exp (2 * A ^ 2) * E)) := by
        gcongr
    _ = (2 * (N : ℝ) ^ (3 - A)) ^ 2 * Real.exp (2 * A ^ 2) *
          ((T₀ + A + 1 + |v|) ^ (2 : ℝ) * E) := by ring
    _ ≤ (2 * (N : ℝ) ^ (3 - A)) ^ 2 * Real.exp (2 * A ^ 2) *
          (Real.exp (1 / 2) * (T₀ + A + 1 + W) ^ (2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **`Fw` is bounded on the strip `1/2 ≤ Re s ≤ A`.** -/
theorem norm_Fw_strip_le (N : ℕ) {T₀ W A : ℝ} (hT₀ : 0 ≤ T₀) (hW : 1 ≤ W) (hA : 1 ≤ A) :
    ∃ B : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ A → ‖Fw N T₀ W s‖ ≤ B := by
  obtain ⟨K, hK, hZ⟩ := norm_Z1_strip hA
  have hW0 : 0 < W := by linarith
  refine ⟨(K * N + A + 1) * Real.exp (A ^ 2) * (Real.exp (3 ^ 2 / (4 * 1)) *
    (T₀ + 3 + W) ^ (3 : ℝ)), fun s h0 h1 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
  set u := s.im
  set v := u - T₀
  have hM : ‖moll N s‖ ≤ N := by
    unfold moll
    calc ‖∑ n ∈ Finset.range N, (ArithmeticFunction.moebius (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s‖
        ≤ ∑ n ∈ Finset.range N, ‖(ArithmeticFunction.moebius (n + 1) : ℂ) / ((n : ℂ) + 1) ^ s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_div, Complex.norm_intCast]
          have hb : 1 ≤ ‖((n : ℂ) + 1) ^ s‖ := by
            have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [hc, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
              (by linarith)
          rw [div_le_one (by linarith)]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hb
      _ = N := by simp
  have hG : ‖gW T₀ W s‖ ≤ Real.exp (A ^ 2) * Real.exp (-(1 * v ^ 2 / W ^ 2)) := by
    rw [← hs, norm_gW T₀ W s.re u hW0.ne', ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hW2 : 1 ≤ W ^ 2 := by nlinarith
    have hre2 : s.re ^ 2 ≤ A ^ 2 := by nlinarith
    have : s.re ^ 2 / W ^ 2 ≤ A ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg A]
    have e : (s.re ^ 2 - (u - T₀) ^ 2) / W ^ 2 = s.re ^ 2 / W ^ 2 + -(1 * v ^ 2 / W ^ 2) := by
      simp only [v]; ring
    rw [e]; linarith
  have hs1 : ‖s - 1‖ ≤ A + |u| := by
    calc ‖s - 1‖ = ‖((s.re - 1 : ℝ) : ℂ) + u * I‖ := by
          congr 1; apply Complex.ext <;> simp [u]
      _ ≤ ‖((s.re - 1 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖ := norm_add_le _ _
      _ = |s.re - 1| + |u| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ A + |u| := by
          have : |s.re - 1| ≤ A := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
  have hu3 : |u| + 3 ≤ (T₀ + 3) + |v| := by
    have : |u| ≤ T₀ + |v| := by
      calc |u| = |T₀ + (u - T₀)| := by ring_nf
        _ ≤ |T₀| + |u - T₀| := abs_add_le _ _
        _ = T₀ + |v| := by rw [abs_of_nonneg hT₀]
    linarith
  have h1u : 1 ≤ |u| + 3 := by linarith [abs_nonneg u]
  -- `|Z₁ M − (s − 1)| ≤ (KN + A + 1)(|u| + 3)³`
  have hinner : ‖riemannZeta₁ s * moll N s - (s - 1)‖ ≤ (K * N + A + 1) * (|u| + 3) ^ (3 : ℝ) := by
    have h3 : (|u| + 3) ^ (3 : ℝ) = (|u| + 3) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h3]
    calc ‖riemannZeta₁ s * moll N s - (s - 1)‖ ≤ ‖riemannZeta₁ s‖ * ‖moll N s‖ + ‖s - 1‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ (K * (|u| + 3) ^ 2) * N + (A + |u|) := by
          gcongr
          · exact hZ s h0 h1
      _ ≤ (K * N + A + 1) * (|u| + 3) ^ 3 := by
          have hp2 : (|u| + 3) ^ 2 ≤ (|u| + 3) ^ 3 := by
            nlinarith [pow_le_pow_right₀ h1u (show 2 ≤ 3 by norm_num)]
          have hp1 : A + |u| ≤ (A + 1) * (|u| + 3) ^ 3 := by
            have : |u| + 3 ≤ (|u| + 3) ^ 3 := by nlinarith [sq_nonneg (|u| + 3)]
            nlinarith [abs_nonneg u]
          have hKN : 0 ≤ K * N := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hp2 hKN]
  have hgp := gauss_poly_le (B := T₀ + 3) (k := 3) (c := 1) v (by linarith) hW0 (by norm_num)
    (by norm_num)
  have hmono : (|u| + 3) ^ (3 : ℝ) ≤ (T₀ + 3 + |v|) ^ (3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hu3 (by norm_num)
  rw [Fw, norm_mul]
  have hKA : 0 ≤ K * N + A + 1 := by positivity
  calc ‖riemannZeta₁ s * moll N s - (s - 1)‖ * ‖gW T₀ W s‖
      ≤ ((K * N + A + 1) * (|u| + 3) ^ (3 : ℝ)) *
          (Real.exp (A ^ 2) * Real.exp (-(1 * v ^ 2 / W ^ 2))) := by gcongr
    _ = (K * N + A + 1) * Real.exp (A ^ 2) *
          ((|u| + 3) ^ (3 : ℝ) * Real.exp (-(1 * v ^ 2 / W ^ 2))) := by ring
    _ ≤ (K * N + A + 1) * Real.exp (A ^ 2) *
          ((T₀ + 3 + |v|) ^ (3 : ℝ) * Real.exp (-(1 * v ^ 2 / W ^ 2))) := by gcongr
    _ ≤ _ := by gcongr

end LeanClassics.DensityHyp
