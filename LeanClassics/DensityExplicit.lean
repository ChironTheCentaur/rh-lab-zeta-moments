/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityExplicit.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZeroDensityAlmostAll
public import LeanClassics.RvMExplicit
public import LeanClassics.ZetaRealBounds



/-!
# An explicit zero-density bound on a box `[1/2 + δ, 1) × (T, 2T]`

Every constant below is a numeral or a closed form in `δ`.

`Nsigma_three_le_explicit`: for `0 < δ ≤ 1/2` and `T ≥ 3`,
`N(1/2 + δ; 3, T) ≤ K(δ) · T` with `K(δ) = 27 (540 + 6/δ) / (4 δ²)` (Bohr–Landau, explicit).

`Nsigma_box_le`: for `σ ≥ 1/2 + δ` and `T ≥ 3`, `N(σ; T, 2T) ≤ 2 K(δ) T`.

`Ncount_dyadic_ge`: for `T ≥ e¹⁰`, `N(T, 2T) ≥ T log T / (4π)` (from the explicit Riemann–von Mangoldt
difference formula `RvMExplicit.Ncount_sub_F`).

`Nsigma_box_le_frac`: for `σ ≥ 1/2 + δ` and `T ≥ e¹⁰`, the zeros of the window `(T, 2T]` with `Re ρ ≥ σ`
are at most a fraction `8π K(δ) / log T` of all zeros of the window, counted with multiplicity.

`Nsigma_box_le_half`: if moreover `log T ≥ 16π K(δ)`, at most half of them.

Proof. The Bohr–Landau proof in `ZeroDensity` is explicit in all but its statement: the mean square
`integral_norm_sq_zeta_le_explicit` has constant `4ζ(2σ₁) + 416 + 9 + 2π(σ₂² + 1)`, which
`integral_circleAverage_le_of` and `Nsigma_three_le_of` carry through the Jensen discs. Here
`σ₁ = 1/2 + δ/3`, `σ₂ = 4`, `ζ(1 + 2δ/3) ≤ 1 + 3/(2δ)` (`ZetaRealBounds.norm_zeta_le_div_sub_one`),
`π < 3.15` and `log 6 < 2`.

The constants are crude: Kadiri–Lumley–Ng (2018) and Chourasiya (2024) have far smaller explicit bounds
with Ingham's and Carlson's exponents (see `explicit-density-2026-10-28/PLAN.md`). What is new is that
this one is checked by the Lean kernel.
-/

@[expose] public section

open Complex Real Set MeasureTheory
open Zeta23 LeanClassics.RvM

noncomputable section

namespace LeanClassics.DensityExplicit

open LeanClassics.Density

/-- The explicit Bohr–Landau constant `K(δ) = 27 (540 + 6/δ) / (4 δ²)`. -/
def Kdens (δ : ℝ) : ℝ := 27 * (540 + 6 / δ) / (4 * δ ^ 2)

lemma Kdens_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ Kdens δ := by
  unfold Kdens; positivity

/-- `∑_{n ≥ 1} n^{−s} ≤ s/(s − 1)` for real `s > 1`. -/
lemma tsum_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) ≤ s / (s - 1) := by
  have h := LeanClassics.ZetaRealBounds.norm_zeta_le_div_sub_one hs
  rw [LeanClassics.ZetaRealBounds.zeta_eq_real hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun n => by positivity)] at h
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) h
  rw [Real.rpow_neg (by positivity), one_div]

lemma log_six_lt_two : Real.log 6 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith [Real.exp_one_gt_d9]

/-- **Explicit Bohr–Landau.** For `0 < δ ≤ 1/2` and `T ≥ 3`, `N(1/2 + δ; 3, T) ≤ K(δ) · T`. -/
theorem Nsigma_three_le_explicit {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {T : ℝ} (hT : 3 ≤ T) :
    (Nsigma (1 / 2 + δ) 3 T : ℝ) ≤ Kdens δ * T := by
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 * (1 / 2 + δ / 3))) with hSdef
  set C₀ : ℝ := 4 * S + 416 + 9 + 2 * π * ((4 : ℝ) ^ 2 + 1) with hC₀def
  have hC₀ : ∀ σ ∈ Icc (1 / 2 + δ / 3) 4, ∀ X : ℝ, 1 ≤ X →
      ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≤ C₀ * X :=
    fun σ hσ X hX => integral_norm_sq_zeta_le_explicit (by linarith) hσ hX
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀def]; positivity
  have hN := Nsigma_three_le_of hδ hδ' (C₁ := max C₀ 0 / 2) (by positivity)
    (fun A B hA hAB => integral_circleAverage_le_of hδ hδ' hC₀ hA hAB) hT
  rw [max_eq_left hC₀0] at hN
  have hS : S ≤ 3 / (2 * δ) + 1 := by
    have h := tsum_rpow_neg_le (s := 2 * (1 / 2 + δ / 3)) (by linarith)
    have e : 2 * (1 / 2 + δ / 3) / (2 * (1 / 2 + δ / 3) - 1) = 3 / (2 * δ) + 1 := by
      field_simp; ring
    rw [e] at h
    exact h
  have h4 : 3 / (2 * δ) * 4 = 6 / δ := by field_simp; ring
  have hπ := Real.pi_lt_d2
  have h6 := log_six_lt_two
  have key : C₀ + Real.log 6 ≤ 540 + 6 / δ := by
    rw [hC₀def]; nlinarith
  refine hN.trans ?_
  have hT0 : 0 ≤ T := by linarith
  refine mul_le_mul_of_nonneg_right ?_ hT0
  have e1 : (2 * (C₀ / 2) + Real.log 6) / (2 * (δ / 3) * (2 * δ / 9)) =
      27 * (C₀ + Real.log 6) / (4 * δ ^ 2) := by
    field_simp; ring
  rw [e1, Kdens]
  gcongr

/-- `N(σ; T₁, T₂)` is monotone: smaller `σ` and a larger window count more. -/
lemma Nsigma_mono {σ σ' T₁ T₁' T₂ T₂' : ℝ} (hσ : σ' ≤ σ) (h1 : T₁' ≤ T₁) (h2 : T₂ ≤ T₂') :
    Nsigma σ T₁ T₂ ≤ Nsigma σ' T₁' T₂' := by
  have hs : (zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  have hs' : (zerosIn T₁' T₂' ∩ {ρ | σ' ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁' T₂').subset inter_subset_left
  unfold Nsigma
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs']
  refine Finset.sum_le_sum_of_subset ?_
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  obtain ⟨⟨hz, ha, hb⟩, hr⟩ := hρ
  exact ⟨⟨hz, lt_of_le_of_lt h1 ha, le_trans hb h2⟩, le_trans hσ hr⟩

/-- **Explicit zero density on the box `[σ, 1) × (T, 2T]`.** For `0 < δ ≤ 1/2`, `σ ≥ 1/2 + δ`
and `T ≥ 3`, `N(σ; T, 2T) ≤ 2 K(δ) T`. -/
theorem Nsigma_box_le {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : 3 ≤ T) : (Nsigma σ T (2 * T) : ℝ) ≤ 2 * Kdens δ * T := by
  have h1 : (Nsigma σ T (2 * T) : ℝ) ≤ Nsigma (1 / 2 + δ) 3 (2 * T) := by
    exact_mod_cast Nsigma_mono hσ hT le_rfl
  have h2 := Nsigma_three_le_explicit hδ hδ' (T := 2 * T) (by linarith)
  linarith

/-- **The zero count of a dyadic window, from below.** For `T ≥ e¹⁰`,
`T log T / (4π) ≤ N(T, 2T)`. -/
theorem Ncount_dyadic_ge {T : ℝ} (hT : Real.exp 10 ≤ T) :
    T * Real.log T / (4 * π) ≤ (Ncount T (2 * T) : ℝ) := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have he1 := Real.exp_one_gt_d9
  -- `T ≥ 2.7^10 > 4122` and `log T ≥ 10`
  have hT10 : (2.7 : ℝ) ^ 10 ≤ T := by
    have e : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e] at hT
    refine le_trans ?_ hT
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 10
  have hTbig : (4122 : ℝ) ≤ T := le_trans (by norm_num) hT10
  have hT0 : 0 < T := by linarith
  have hL : 10 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; exact hT
  set L := Real.log T with hLdef
  -- `log π − log 2 ≤ 1/2`, since `(π/2)² < e`
  have ha : Real.log π - Real.log 2 ≤ 1 / 2 := by
    rw [← Real.log_div hπ.ne' (by norm_num), Real.log_le_iff_le_exp (by positivity)]
    have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos := Real.exp_pos (1 / 2)
    nlinarith
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the explicit Riemann–von Mangoldt difference formula
  have hR := RvMExplicit.Ncount_sub_F (t₁ := T) (t₂ := 2 * T) (by linarith) (by linarith)
  rw [F_two_mul_sub hT0] at hR
  have hlog2T : Real.log (2 * T) = Real.log 2 + L := Real.log_mul (by norm_num) hT0.ne'
  have hell : ell1 T = L + Real.log 2 - Real.log π - 1 := by
    simp only [ell1, l]
    rw [Real.log_div hT0.ne' (by positivity), Real.log_mul (by norm_num) hπ.ne']
    ring
  rw [hlog2T, hell] at hR
  have hlow := (abs_le.mp hR).1
  set N : ℝ := (Ncount T (2 * T) : ℝ)
  -- main inequality, cleared of denominators
  have hmain : 4 * π * (220 * L + 110 * Real.log 2 + 2) ≤ T * (L - 2 * (Real.log π - Real.log 2) - 2) := by
    have h1 : 0.7 * L ≤ L - 2 * (Real.log π - Real.log 2) - 2 := by linarith
    have h2 : 4 * π * (220 * L + 110 * Real.log 2 + 2) ≤ 12.6 * (229 * L) := by nlinarith
    have h3 : 12.6 * (229 * L) ≤ T * (0.7 * L) := by nlinarith
    nlinarith
  have e : T * L / (4 * π) =
      T * (L + Real.log 2 - Real.log π - 1) / (2 * π) -
        T * (L - 2 * (Real.log π - Real.log 2) - 2) / (4 * π) := by
    field_simp; ring
  rw [e]
  have h4 : 220 * L + 110 * Real.log 2 + 2 ≤
      T * (L - 2 * (Real.log π - Real.log 2) - 2) / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Explicit fraction of off-line zeros in a dyadic window.** For `0 < δ ≤ 1/2`, `σ ≥ 1/2 + δ`
and `T ≥ e¹⁰`, `N(σ; T, 2T) ≤ (8π K(δ) / log T) · N(T, 2T)`. -/
theorem Nsigma_box_le_frac {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ 8 * π * Kdens δ / Real.log T * (Ncount T (2 * T) : ℝ) := by
  have hπ := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT
  have hL : 10 ≤ Real.log T := by rw [Real.le_log_iff_exp_le hT0]; exact hT
  have hL0 : 0 < Real.log T := by linarith
  have hK := Kdens_nonneg hδ
  have hT3 : 3 ≤ T := by
    have := Real.add_one_le_exp 10; linarith
  have h1 := Nsigma_box_le hδ hδ' hσ hT3
  have h2 := Ncount_dyadic_ge hT
  have e : 2 * Kdens δ * T = 8 * π * Kdens δ / Real.log T * (T * Real.log T / (4 * π)) := by
    field_simp; ring
  rw [e] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **At most half of the zeros of a dyadic window lie right of `1/2 + δ`** once
`log T ≥ 16π K(δ)` (and `T ≥ e¹⁰`). -/
theorem Nsigma_box_le_half {δ σ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : 1 / 2 + δ ≤ σ) {T : ℝ}
    (hT : Real.exp 10 ≤ T) (hTK : 16 * π * Kdens δ ≤ Real.log T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ (Ncount T (2 * T) : ℝ) / 2 := by
  have hπ := Real.pi_pos
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT
  have hL : 10 ≤ Real.log T := by rw [Real.le_log_iff_exp_le hT0]; exact hT
  have hL0 : 0 < Real.log T := by linarith
  have h := Nsigma_box_le_frac hδ hδ' hσ hT
  have hN : (0 : ℝ) ≤ Ncount T (2 * T) := Nat.cast_nonneg _
  have hc : 8 * π * Kdens δ / Real.log T ≤ 1 / 2 := by
    rw [div_le_iff₀ hL0]; linarith
  calc (Nsigma σ T (2 * T) : ℝ) ≤ 8 * π * Kdens δ / Real.log T * (Ncount T (2 * T) : ℝ) := h
    _ ≤ 1 / 2 * (Ncount T (2 * T) : ℝ) := mul_le_mul_of_nonneg_right hc hN
    _ = (Ncount T (2 * T) : ℝ) / 2 := by ring

end LeanClassics.DensityExplicit
