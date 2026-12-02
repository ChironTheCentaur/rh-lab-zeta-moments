/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHypWindow.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityHypLines



/-!
# Lindelöf bounds the mollified mean square in every window

With `N = ⌈T⌉₊`, `T₀ = 3T/2`, `W = T` and the window `[T − 7, 2T + 7]`:

* `J1_le`: on `Re s = σ₁`, Lindelöf (`|(s − 1)ζ| ≤ K(|t| + 3)^{1+η}`) and the mollifier mean square
  give `∫ |Fw|² ≤ C₁ T^{3+2η}` over every translate of the window.
* `J2_le`: on `Re s = A ≥ 3`, `∫ |Fw|² ≤ C₂ T^{9−2A}` over every translate (`N ≥ T`).
* `norm_fN_sq_le_Fw`: on the window `|f_N|² ≤ 4e² T^{−2} |Fw|²` (`|s − 1| ≥ T/2`, `|G| ≥ e^{−1}`).
* `fN_window_le`: under Lindelöf, for `ε ∈ (0, 1]` and `1/2 + ε/4 ≤ σ ≤ 1` there are `C`, `T₁` with
  `∫_{T−7}^{2T+7} |f_N(σ' + iu)|² du ≤ C T^{2(1−σ)+ε}` for every `σ' ∈ [σ − ε/8, 11]` and `T ≥ T₁`.
  This is the L² three-lines lemma (`integral_sq_le_interp`) on `[σ₁, A]`, `σ₁ = 1/2 + ε/16`,
  `η = ε/16`, `A = 4 + 240/ε`, followed by exponent bookkeeping.
* `Nsigma_dyadic_le`: the same hypotheses give `N(σ; T, 2T) ≤ C T^{2(1−σ)+ε}` for `T ≥ T₁`
  (`Nsigma_window_le` with `κ = ε/16`).
-/

@[expose] public section

open Complex Real Set Filter MeasureTheory

noncomputable section

namespace LeanClassics.DensityHyp

open LeanClassics.Density

/-- **Left line.** -/
theorem J1_le {K η Cm σ₁ : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hCm : 0 ≤ Cm) (h1 : 1 / 2 ≤ σ₁)
    (h2 : σ₁ ≤ 1)
    (hZ : ∀ u : ℝ, ‖riemannZeta₁ ((σ₁ : ℂ) + u * I)‖ ≤ K * (|u| + 3) ^ (1 + η))
    (hM : ∀ (N : ℕ) (a b : ℝ), a ≤ b →
      ∫ t in a..b, ‖moll N ((σ₁ : ℂ) + t * I)‖ ^ 2 ≤ Cm * (b - a) + 52 * N)
    {T : ℝ} (hT : 14 ≤ T) (τ : ℝ) :
    ∫ t in (T - 7)..(2 * T + 7), ‖Fw ⌈T⌉₊ (3 * T / 2) T ((σ₁ : ℂ) + ((t : ℂ) + τ) * I)‖ ^ 2 ≤
      (2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * 3 ^ (2 + 2 * η) * (2 * Cm + 104) +
        4 * Real.exp 2 * Real.exp (1 / 2) * 9) * T ^ (3 + 2 * η) := by
  set N := ⌈T⌉₊
  set P := 2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) *
    (3 * T / 2 + 3 + T) ^ (2 + 2 * η) with hPdef
  set Q := 2 * Real.exp 2 * Real.exp (1 / 2) * (3 * T / 2 + 3 + T) ^ (2 : ℝ) with hQdef
  have hT0 : (0 : ℝ) ≤ 3 * T / 2 := by linarith
  have hW : (1 : ℝ) ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hpt : ∀ u : ℝ, ‖Fw N (3 * T / 2) T ((σ₁ : ℂ) + u * I)‖ ^ 2 ≤
      P * ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2 + Q := fun u =>
    norm_Fw_left_sq_le (N := N) hT0 hW h1 h2 hK hη hZ u
  have e : ∀ t : ℝ, (σ₁ : ℂ) + ((t : ℂ) + τ) * I = (σ₁ : ℂ) + ((t + τ : ℝ) : ℂ) * I :=
    fun t => by push_cast; ring
  simp_rw [e]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun u : ℝ => ‖Fw N (3 * T / 2) T ((σ₁ : ℂ) + (u : ℂ) * I)‖ ^ 2) τ
    (a := T - 7) (b := 2 * T + 7)
  rw [hshift]
  have hint_moll : ∀ c d : ℝ,
      IntervalIntegrable (fun u : ℝ => ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2) volume c d :=
    fun c d => (((differentiable_moll N).continuous.comp (by fun_prop)).norm.pow 2).intervalIntegrable c d
  have hint_F : IntervalIntegrable (fun u : ℝ => ‖Fw N (3 * T / 2) T ((σ₁ : ℂ) + u * I)‖ ^ 2)
      volume (T - 7 + τ) (2 * T + 7 + τ) :=
    (((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).intervalIntegrable _ _
  have hab : T - 7 + τ ≤ 2 * T + 7 + τ := by linarith
  have hmono := intervalIntegral.integral_mono_on hab hint_F
    (g := fun u => P * ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2 + Q)
    (((hint_moll _ _).const_mul P).add intervalIntegrable_const) (fun u _ => hpt u)
  have hsplit : ∫ u in (T - 7 + τ)..(2 * T + 7 + τ), (P * ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2 + Q) =
      P * (∫ u in (T - 7 + τ)..(2 * T + 7 + τ), ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2) + (T + 14) * Q := by
    rw [intervalIntegral.integral_add ((hint_moll _ _).const_mul P) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit] at hmono
  set IM := ∫ u in (T - 7 + τ)..(2 * T + 7 + τ), ‖moll N ((σ₁ : ℂ) + u * I)‖ ^ 2
  have hIM0 : 0 ≤ IM := intervalIntegral.integral_nonneg hab fun u _ => sq_nonneg _
  have hN1 : (N : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hIM : IM ≤ (2 * Cm + 104) * T := by
    have hMb := hM N _ _ hab
    rw [show 2 * T + 7 + τ - (T - 7 + τ) = T + 14 by ring] at hMb
    have : Cm * (T + 14) ≤ Cm * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) hCm
    nlinarith
  set X := T ^ (2 + 2 * η) with hX
  have hX0 : 0 ≤ X := by positivity
  have hT2X : T ^ 2 ≤ X := by
    rw [hX, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW (by push_cast; linarith)
  have hT3 : T ^ (3 + 2 * η) = X * T := by
    rw [hX, show 3 + 2 * η = (2 + 2 * η) + 1 by ring, Real.rpow_add hTpos, Real.rpow_one]
  have hbase : 3 * T / 2 + 3 + T ≤ 3 * T := by linarith
  set P₀ := 2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * 3 ^ (2 + 2 * η)
  have hP0 : 0 ≤ P₀ := by positivity
  have hPle : P ≤ P₀ * X := by
    have : (3 * T / 2 + 3 + T) ^ (2 + 2 * η) ≤ 3 ^ (2 + 2 * η) * X := by
      rw [hX, ← Real.mul_rpow (by norm_num) hTpos.le]
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    calc P = (2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8)) *
          (3 * T / 2 + 3 + T) ^ (2 + 2 * η) := by rw [hPdef]
      _ ≤ (2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8)) * (3 ^ (2 + 2 * η) * X) := by
          gcongr
      _ = P₀ * X := by ring
  have hQ0 : 0 ≤ Q := by rw [hQdef]; positivity
  have hQle : Q ≤ 2 * Real.exp 2 * Real.exp (1 / 2) * 9 * X := by
    have h9 : (3 * T / 2 + 3 + T) ^ (2 : ℝ) ≤ 9 * T ^ 2 := by
      rw [Real.rpow_two]; nlinarith
    calc Q ≤ 2 * Real.exp 2 * Real.exp (1 / 2) * (9 * T ^ 2) := by rw [hQdef]; gcongr
      _ = (2 * Real.exp 2 * Real.exp (1 / 2) * 9) * T ^ 2 := by ring
      _ ≤ (2 * Real.exp 2 * Real.exp (1 / 2) * 9) * X := by gcongr
  have hPI : P * IM ≤ P₀ * X * ((2 * Cm + 104) * T) :=
    mul_le_mul hPle hIM hIM0 (by positivity)
  have hQI : (T + 14) * Q ≤ (2 * T) * (2 * Real.exp 2 * Real.exp (1 / 2) * 9 * X) :=
    mul_le_mul (by linarith) hQle hQ0 (by linarith)
  have hR : (P₀ * (2 * Cm + 104) + 4 * Real.exp 2 * Real.exp (1 / 2) * 9) * (X * T) =
      P₀ * X * ((2 * Cm + 104) * T) + (2 * T) * (2 * Real.exp 2 * Real.exp (1 / 2) * 9 * X) := by
    ring
  rw [hT3, hR]
  linarith

/-- **Right line.** -/
theorem J2_le {A : ℝ} (hA : 3 ≤ A) {T : ℝ} (hT : 14 ≤ T) (hTA : 2 * A + 2 ≤ T) (τ : ℝ) :
    ∫ t in (T - 7)..(2 * T + 7), ‖Fw ⌈T⌉₊ (3 * T / 2) T ((A : ℂ) + ((t : ℂ) + τ) * I)‖ ^ 2 ≤
      (72 * Real.exp (2 * A ^ 2) * Real.exp (1 / 2)) * T ^ (9 - 2 * A) := by
  set N := ⌈T⌉₊
  have hTpos : 0 < T := by linarith
  have hN1 : 1 ≤ N := Nat.ceil_pos.mpr hTpos
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  set E := Real.exp (2 * A ^ 2) * Real.exp (1 / 2)
  have hE : 0 ≤ E := by positivity
  set c := 36 * E * T ^ (8 - 2 * A)
  have hpt : ∀ u : ℝ, ‖Fw N (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2 ≤ c := by
    intro u
    have h := norm_Fw_right_sq_le hN1 (T₀ := 3 * T / 2) (W := T) (by linarith) (by linarith) hA u
    have hNA : (N : ℝ) ^ (3 - A) ≤ T ^ (3 - A) :=
      Real.rpow_le_rpow_of_nonpos hTpos hTN (by linarith)
    have h1 : (2 * (N : ℝ) ^ (3 - A)) ^ 2 ≤ 4 * T ^ (6 - 2 * A) := by
      have : T ^ (6 - 2 * A) = (T ^ (3 - A)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]; congr 1; push_cast; ring
      rw [this]
      have := pow_le_pow_left₀ (by positivity) hNA 2
      nlinarith
    have h2 : (3 * T / 2 + A + 1 + T) ^ (2 : ℝ) ≤ 9 * T ^ 2 := by
      rw [Real.rpow_two]
      have : 0 ≤ 3 * T / 2 + A + 1 + T := by linarith
      nlinarith
    have h3 : T ^ (6 - 2 * A) * T ^ 2 = T ^ (8 - 2 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hTpos]; congr 1; push_cast; ring
    calc _ ≤ (2 * (N : ℝ) ^ (3 - A)) ^ 2 * Real.exp (2 * A ^ 2) * Real.exp (1 / 2) *
          (3 * T / 2 + A + 1 + T) ^ (2 : ℝ) := h
      _ = (2 * (N : ℝ) ^ (3 - A)) ^ 2 * E * (3 * T / 2 + A + 1 + T) ^ (2 : ℝ) := by ring
      _ ≤ (4 * T ^ (6 - 2 * A)) * E * (9 * T ^ 2) := by gcongr
      _ = 36 * E * (T ^ (6 - 2 * A) * T ^ 2) := by ring
      _ = c := by rw [h3]
  have e : ∀ t : ℝ, (A : ℂ) + ((t : ℂ) + τ) * I = (A : ℂ) + ((t + τ : ℝ) : ℂ) * I :=
    fun t => by push_cast; ring
  simp_rw [e]
  have hab : T - 7 ≤ 2 * T + 7 := by linarith
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖Fw N (3 * T / 2) T ((A : ℂ) + ((t + τ : ℝ) : ℂ) * I)‖ ^ 2) volume
      (T - 7) (2 * T + 7) :=
    (((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint (g := fun _ => c)
    intervalIntegrable_const (fun t _ => hpt (t + τ))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  refine hmono.trans ?_
  have h9 : T ^ (9 - 2 * A) = T ^ (8 - 2 * A) * T := by
    rw [show 9 - 2 * A = (8 - 2 * A) + 1 by ring, Real.rpow_add hTpos, Real.rpow_one]
  rw [h9]
  have hc0 : 0 ≤ T ^ (8 - 2 * A) := by positivity
  have : 2 * T + 7 - (T - 7) ≤ 2 * T := by linarith
  calc (2 * T + 7 - (T - 7)) * c ≤ (2 * T) * c := by
        gcongr
    _ = _ := by simp only [c, E]; ring

/-- On the window, `|f_N|² ≤ 4e² T^{−2} |Fw|²`. -/
lemma norm_fN_sq_le_Fw {N : ℕ} {T σ' u : ℝ} (hT : 14 ≤ T) (hu1 : T - 7 ≤ u)
    (hu2 : u ≤ 2 * T + 7) :
    ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      4 * Real.exp 2 / T ^ 2 * ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := by
  set s : ℂ := (σ' : ℂ) + u * I
  have hTpos : 0 < T := by linarith
  have hne : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  rw [Fw_eq hne, norm_mul, norm_mul]
  have hs1 : T / 2 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    have him : (s - 1).im = u := by simp [s]
    rw [him, abs_of_pos (by linarith)] at h
    linarith
  have hg : Real.exp (-1) ≤ ‖gW (3 * T / 2) T s‖ := by
    rw [norm_gW _ _ σ' u hTpos.ne']
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    have := mul_nonneg (by linarith : 0 ≤ T - (u - 3 * T / 2))
      (by linarith : 0 ≤ T + (u - 3 * T / 2))
    nlinarith [sq_nonneg σ']
  set g := ‖gW (3 * T / 2) T s‖
  have hprod : T / 2 * Real.exp (-1) ≤ ‖s - 1‖ * g :=
    mul_le_mul hs1 hg (Real.exp_pos _).le (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) hprod 2
  have he : Real.exp 2 * Real.exp (-1) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hk : 1 ≤ 4 * Real.exp 2 / T ^ 2 * (‖s - 1‖ * g) ^ 2 := by
    calc (1 : ℝ) = 4 * Real.exp 2 / T ^ 2 * (T / 2 * Real.exp (-1)) ^ 2 := by
          rw [show 4 * Real.exp 2 / T ^ 2 * (T / 2 * Real.exp (-1)) ^ 2 =
            (Real.exp 2 * Real.exp (-1) ^ 2) * (T ^ 2 / T ^ 2) by ring, he,
            div_self (by positivity), one_mul]
      _ ≤ 4 * Real.exp 2 / T ^ 2 * (‖s - 1‖ * g) ^ 2 := by gcongr
  calc ‖fN N s‖ ^ 2 = 1 * ‖fN N s‖ ^ 2 := by ring
    _ ≤ (4 * Real.exp 2 / T ^ 2 * (‖s - 1‖ * g) ^ 2) * ‖fN N s‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Under Lindelöf, the mollified mean square is `O(T^{2(1−σ)+ε})` on `[σ − ε/8, 11]`.** -/
theorem fN_window_le
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ σ' ∈ Icc (σ - 2 * (ε / 16)) 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN ⌈T⌉₊ ((σ' : ℂ) + u * I)‖ ^ 2 ≤
        C * T ^ (2 * (1 - σ) + ε) := by
  set η := ε / 16 with hηdef
  set σ₁ := 1 / 2 + ε / 16 with hσ₁def
  set A := 4 + 240 / ε with hAdef
  have hη : 0 < η := by positivity
  have h240 : 240 ≤ 240 / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hA : 244 ≤ A := by rw [hAdef]; linarith
  obtain ⟨K, hK, hZ⟩ := norm_Z1_line_of_lindelof hLH (σ₁ := σ₁) (by rw [hσ₁def]; linarith)
    (by rw [hσ₁def]; linarith) hη
  obtain ⟨Cm, hCm, hM⟩ := integral_norm_sq_moll_le (σ := σ₁) (by rw [hσ₁def]; linarith)
  set C₁ := 2 * K ^ 2 * Real.exp 2 * Real.exp ((2 + 2 * η) ^ 2 / 8) * 3 ^ (2 + 2 * η) *
    (2 * Cm + 104) + 4 * Real.exp 2 * Real.exp (1 / 2) * 9 with hC₁def
  set C₂ := 72 * Real.exp (2 * A ^ 2) * Real.exp (1 / 2) with hC₂def
  have hC₁ : 0 < C₁ := by rw [hC₁def]; positivity
  have hC₂ : 0 < C₂ := by rw [hC₂def]; positivity
  refine ⟨4 * Real.exp 2 * (C₁ + C₂), 2 * A + 2, by positivity, fun T hT σ' hσ' => ?_⟩
  have hT14 : 14 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set N := ⌈T⌉₊
  obtain ⟨B, hB⟩ := norm_Fw_strip_le N (T₀ := 3 * T / 2) (W := T) (A := A) (by linarith)
    (by linarith) (by linarith)
  have hB' : ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ A → ‖Fw N (3 * T / 2) T z‖ ≤ B :=
    fun z h1 h2 => hB z (by rw [hσ₁def] at h1; linarith) h2
  have hlu : σ₁ < A := by rw [hσ₁def]; linarith
  have hab : T - 7 ≤ 2 * T + 7 := by linarith
  have hσ'l : σ₁ ≤ σ' := by have := hσ'.1; rw [hσ₁def]; linarith
  have hσ'u : σ' ≤ A := by have := hσ'.2; linarith
  have hthree := integral_sq_le_interp (differentiable_Fw N (3 * T / 2) T) hlu hB' hab
    (J₁ := C₁ * T ^ (3 + 2 * η)) (J₂ := C₂ * T ^ (9 - 2 * A)) (by positivity) (by positivity)
    (fun τ => J1_le hK hη.le hCm (by rw [hσ₁def]; linarith) (by rw [hσ₁def]; linarith) hZ hM
      hT14 τ)
    (fun τ => J2_le (by linarith) hT14 hT τ) hσ'l hσ'u
  set lam := (σ' - σ₁) / (A - σ₁) with hlamdef
  have hD : 0 < A - σ₁ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hD.le
  have hlam1 : lam ≤ 1 := by rw [hlamdef, div_le_one hD]; linarith
  -- convert to `f_N`
  have hint : ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      4 * Real.exp 2 / T ^ 2 *
        ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu => norm_fN_sq_le_Fw hT14 hu.1 hu.2
    · exact (continuousOn_fN_line N σ' (by linarith : (0 : ℝ) < T - 7)).intervalIntegrable_of_Icc hab
    · exact ((((differentiable_Fw N _ _).continuous.comp (by fun_prop)).norm.pow 2).const_mul
        _).intervalIntegrable _ _
  -- interpolate the constants and the powers
  set a := 3 + 2 * η
  set b := 9 - 2 * A
  have hJ : (C₁ * T ^ a) ^ (1 - lam) * (C₂ * T ^ b) ^ lam ≤
      (C₁ + C₂) * T ^ (a * (1 - lam) + b * lam) := by
    rw [Real.mul_rpow hC₁.le (by positivity), Real.mul_rpow hC₂.le (by positivity),
      ← Real.rpow_mul hTpos.le, ← Real.rpow_mul hTpos.le]
    have hc : C₁ ^ (1 - lam) * C₂ ^ lam ≤ C₁ + C₂ := by
      calc C₁ ^ (1 - lam) * C₂ ^ lam ≤ (C₁ + C₂) ^ (1 - lam) * (C₁ + C₂) ^ lam := by
            apply mul_le_mul
            · exact Real.rpow_le_rpow hC₁.le (by linarith) (by linarith)
            · exact Real.rpow_le_rpow hC₂.le (by linarith) hlam0
            · positivity
            · positivity
        _ = C₁ + C₂ := by
            rw [← Real.rpow_add (by positivity)]; simp
    calc C₁ ^ (1 - lam) * T ^ (a * (1 - lam)) * (C₂ ^ lam * T ^ (b * lam)) =
          (C₁ ^ (1 - lam) * C₂ ^ lam) * (T ^ (a * (1 - lam)) * T ^ (b * lam)) := by ring
      _ ≤ (C₁ + C₂) * (T ^ (a * (1 - lam)) * T ^ (b * lam)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hTpos]
  -- exponent bookkeeping
  have hlamD : lam * (A - σ₁) = σ' - σ₁ := div_mul_cancel₀ _ hD.ne'
  have hDε : 240 ≤ (A - σ₁) * ε := by
    have : 240 / ε ≤ A - σ₁ := by rw [hAdef, hσ₁def]; linarith
    rwa [div_le_iff₀ hε] at this
  have hlamle : lam ≤ 11 * ε / 240 := by
    rw [hlamdef, div_le_iff₀ hD]
    have := hσ'.2
    nlinarith
  have hlamε : 0 ≤ lam * ε := mul_nonneg hlam0 hε.le
  have hexp : a * (1 - lam) + b * lam - 2 ≤ 2 * (1 - σ) + ε := by
    have h1 := hσ'.1
    simp only [a, b, hηdef] at *
    rw [hσ₁def] at hlamD
    nlinarith
  -- assemble
  have hT2 : T ^ (a * (1 - lam) + b * lam) / T ^ 2 =
      T ^ (a * (1 - lam) + b * lam - 2) := by
    rw [Real.rpow_sub hTpos, Real.rpow_two]
  have hmono : T ^ (a * (1 - lam) + b * lam - 2) ≤ T ^ (2 * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hexp
  calc ∫ u in (T - 7)..(2 * T + 7), ‖fN N ((σ' : ℂ) + u * I)‖ ^ 2
      ≤ 4 * Real.exp 2 / T ^ 2 *
        ∫ u in (T - 7)..(2 * T + 7), ‖Fw N (3 * T / 2) T ((σ' : ℂ) + u * I)‖ ^ 2 := hint
    _ ≤ 4 * Real.exp 2 / T ^ 2 * ((C₁ + C₂) * T ^ (a * (1 - lam) + b * lam)) := by
        gcongr; exact hthree.trans hJ
    _ = 4 * Real.exp 2 * (C₁ + C₂) * (T ^ (a * (1 - lam) + b * lam) / T ^ 2) := by ring
    _ = 4 * Real.exp 2 * (C₁ + C₂) * T ^ (a * (1 - lam) + b * lam - 2) := by rw [hT2]
    _ ≤ 4 * Real.exp 2 * (C₁ + C₂) * T ^ (2 * (1 - σ) + ε) := by gcongr

/-- **Under Lindelöf, `N(σ; T, 2T) = O(T^{2(1−σ)+ε})` for `1/2 + ε/4 ≤ σ ≤ 1`.** -/
theorem Nsigma_dyadic_le
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {σ : ℝ} (hσ : 1 / 2 + ε / 4 ≤ σ) (hσ1 : σ ≤ 1) :
    ∃ C T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ (2 * (1 - σ) + ε) := by
  obtain ⟨C, T₁, hC, h⟩ := fN_window_le hLH hε hε1 hσ hσ1
  set κ := ε / 16 with hκdef
  have hκ : 0 < κ := by positivity
  have hκ' : κ ≤ 1 / 4 := by rw [hκdef]; linarith
  refine ⟨3 / κ ^ 2 * (C + 1), max T₁ 20, le_trans (by norm_num) (le_max_right _ _),
    fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_right _ _) hT
  have hT₁ : T₁ ≤ T := le_trans (le_max_left _ _) hT
  set N := ⌈T⌉₊
  have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  set e := 2 * (1 - σ) + ε
  have hw := Nsigma_window_le hN2 (κ := κ) (σ := σ) (T := T) (Λ := C * T ^ e) hκ hκ'
    (by linarith) hσ1 hT20 (fun σ' hσ' => h T hT₁ σ' hσ')
  have hsmall : (T + 1) * (2 * (2 * (N : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) ≤ 1 := by
    set y : ℝ := (N : ℝ)
    have hy : 20 ≤ y := by linarith
    rw [show (3 : ℝ) - 5 = -2 by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    rw [show (T + 1) * (2 * (2 * (y ^ 2)⁻¹) ^ 2) = 8 * (T + 1) / y ^ 4 by field_simp; ring]
    rw [div_le_one (by positivity)]
    have h1 : 8 * (T + 1) ≤ 9 * y := by linarith
    have h3 : (9 : ℝ) ≤ y ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hy 3
      norm_num at this; linarith
    have h2 : 9 * y ≤ y ^ 4 := by
      rw [show y ^ 4 = y * y ^ 3 by ring]; nlinarith
    linarith
  have hTe : 1 ≤ T ^ e := Real.one_le_rpow (by linarith) (by simp only [e]; linarith)
  have hNs : 0 ≤ (Nsigma σ T (2 * T) : ℝ) := Nat.cast_nonneg _
  have key : κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ) ≤ (C + 1) * T ^ e := by
    have : κ / 6 * (2 * κ) = κ ^ 2 / 3 := by ring
    rw [this] at hw
    have e2 : (C + 1) * T ^ e = C * T ^ e + T ^ e := by ring
    have h3 := add_le_add (le_refl (C * T ^ e)) hsmall
    have h4 : C * T ^ e + 1 ≤ (C + 1) * T ^ e := by rw [e2]; linarith
    exact (hw.trans h3).trans h4
  calc (Nsigma σ T (2 * T) : ℝ) = 3 / κ ^ 2 * (κ ^ 2 / 3 * (Nsigma σ T (2 * T) : ℝ)) := by
        field_simp
    _ ≤ 3 / κ ^ 2 * ((C + 1) * T ^ e) := by gcongr
    _ = 3 / κ ^ 2 * (C + 1) * T ^ e := by ring

end LeanClassics.DensityHyp
