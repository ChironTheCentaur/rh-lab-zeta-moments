/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Carlson.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.CarlsonWindow
public import LeanClassics.DensityHyp



/-!
# `N(σ, T) = o(T)` for every `σ > 1/2`, unconditionally

`Nsigma_isLittleO`: for `σ > 1/2`, the number `N(σ; 0, T)` of zeros `ρ` of `ζ` with `0 < Re ρ < 1`,
`Re ρ ≥ σ` and `0 < Im ρ ≤ T`, counted with multiplicity (`Density.Nsigma`), is `o(T)`.

This is the qualitative form of Carlson's density theorem (F. Carlson, 1920:
`N(σ, T) = O(T^{4σ(1−σ)+ε})`); the library had only Bohr–Landau's `O(T)` (`Density.bohr_landau`).
It is what Bagchi's "strong recurrence implies RH" needs (`BagchiRecurrence`).

Proof (mollifier method). `Nsigma_window_le` (Jensen on discs centred at `5 + it` for
`h = 1 − (ζ M_X − 1)²`) bounds `(κ²/3) N(σ; T, 2T)` by `Λ + 8 (T + 1) X^{−4}`, where `Λ` bounds the mean
square of `ζ M_X − 1` over `[T − 7, 2T + 7]` on every line `Re s ∈ [σ − 2κ, 11]`. By `fN_window_small`,
`Λ = η T` for any `η > 0` once `X` and `T` are large. So `N(σ; T, 2T) ≤ ε T` for large `T`, and the
dyadic sum `DensityHyp.Nsigma_le_of_dyadic` gives `N(σ; 0, T) ≤ M + ε T`.
-/

@[expose] public section

open Complex Real Set Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.Carlson

open LeanClassics.Density LeanClassics.DensityHyp

/-- `N(σ; T, 2T) ≤ ε T` for all large `T`. -/
theorem Nsigma_dyadic_small {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T → (Nsigma σ T (2 * T) : ℝ) ≤ ε * T := by
  set κ : ℝ := min (1 / 4) ((σ - 1 / 2) / 4) with hκdef
  have hκ : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκ' : κ ≤ 1 / 4 := min_le_left _ _
  have hκσ : κ ≤ (σ - 1 / 2) / 4 := min_le_right _ _
  have hσ₁ : 1 / 2 < σ - 2 * κ := by linarith
  set c : ℝ := κ / 6 * (2 * κ) with hc
  have hc0 : 0 < c := by positivity
  set η : ℝ := c * ε / 2 with hη
  have hη0 : 0 < η := by positivity
  -- the mollifier length
  have hXlim : Tendsto (fun X : ℕ => (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ ((3 : ℝ) - 5)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
        tendsto_natCast_atTop_atTop
      refine this.congr fun X => ?_
      simp only [Function.comp]
      norm_num
    simpa using (h1.const_mul 2).pow 2
  have hXev : ∀ᶠ X : ℕ in atTop, 2 * 2 * (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 ≤ c * ε / 2 := by
    have : Tendsto (fun X : ℕ => 2 * 2 * (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) atTop (𝓝 0) := by
      simpa using hXlim.const_mul (2 * 2)
    exact this.eventually (ge_mem_nhds (by positivity))
  obtain ⟨X, hXw, hXe, hX2⟩ :=
    ((fN_window_small hσ₁ hη0).and (hXev.and (eventually_ge_atTop 2))).exists
  obtain ⟨T₂, hT₂⟩ := hXw
  refine ⟨max T₂ 20, by linarith [le_max_right T₂ 20], fun T hT => ?_⟩
  have hT20 : 20 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₂ : T₂ ≤ T := le_trans (le_max_left _ _) hT
  have hw := Nsigma_window_le hX2 hκ hκ' hσ.le hσ1 hT20 (Λ := η * T)
    (fun σ' hσ' => hT₂ T hTT₂ σ' hσ')
  set e : ℝ := 2 * (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2
  have he0 : 0 ≤ e := by positivity
  have hTe : (T + 1) * e ≤ c * ε / 2 * T := by
    have h1 : (T + 1) * e ≤ 2 * T * e := by nlinarith
    have h2e : 2 * e ≤ c * ε / 2 := by
      calc 2 * e = 2 * 2 * (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 := by simp only [e]; ring
        _ ≤ c * ε / 2 := hXe
    have h3 : T * (2 * e) ≤ T * (c * ε / 2) := mul_le_mul_of_nonneg_left h2e (by linarith)
    calc (T + 1) * e ≤ 2 * T * e := h1
      _ = T * (2 * e) := by ring
      _ ≤ T * (c * ε / 2) := h3
      _ = c * ε / 2 * T := by ring
  have hN0 : (0 : ℝ) ≤ Nsigma σ T (2 * T) := Nat.cast_nonneg _
  have : c * (Nsigma σ T (2 * T) : ℝ) ≤ c * (ε * T) := by
    have hw' : c * (Nsigma σ T (2 * T) : ℝ) ≤ η * T + (T + 1) * e := hw
    rw [hη] at hw'
    nlinarith
  exact le_of_mul_le_mul_left this hc0

/-- **Dyadic summation with a linear bound**: `N(σ; T, 2T) ≤ ε T` for `T ≥ T₁` gives
`N(σ; 0, T) ≤ N(σ; 0, 2T₁) + 2ε T` for `T ≥ T₁`. -/
theorem Nsigma_le_of_dyadic_lin {σ ε T₁ : ℝ} (hε : 0 ≤ ε) (hT₁ : 1 ≤ T₁)
    (h : ∀ T : ℝ, T₁ ≤ T → (Nsigma σ T (2 * T) : ℝ) ≤ ε * T) :
    ∀ T : ℝ, T₁ ≤ T → (Nsigma σ 0 T : ℝ) ≤ Nsigma σ 0 (2 * T₁) + 2 * ε * T := by
  set M : ℝ := (Nsigma σ 0 (2 * T₁) : ℝ)
  have hmono : ∀ T₂ T₃ : ℝ, 0 ≤ T₂ → T₂ ≤ T₃ → (Nsigma σ 0 T₂ : ℝ) ≤ Nsigma σ 0 T₃ := by
    intro T₂ T₃ h0 h1
    rw [Nsigma_split' h0 h1]; push_cast
    linarith [(Nat.cast_nonneg (Nsigma σ T₂ T₃) : (0 : ℝ) ≤ _)]
  have hind : ∀ n : ℕ, ∀ T : ℝ, T₁ ≤ T → T ≤ 2 ^ (n + 1) * T₁ →
      (Nsigma σ 0 T : ℝ) ≤ M + 2 * ε * T := by
    intro n
    induction n with
    | zero =>
      intro T hT1 hT2
      have : (Nsigma σ 0 T : ℝ) ≤ M := hmono T (2 * T₁) (by linarith) (by simpa using hT2)
      have : 0 ≤ 2 * ε * T := mul_nonneg (by positivity) (by linarith)
      linarith
    | succ n ih =>
      intro T hT1 hT2
      rcases le_or_gt T (2 * T₁) with hsmall | hbig
      · exact ih T hT1 (le_trans hsmall (by
          have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ]; nlinarith))
      · have hh1 : T₁ ≤ T / 2 := by linarith
        have hh2 : T / 2 ≤ 2 ^ (n + 1) * T₁ := by
          rw [pow_succ] at hT2
          linarith
        have hprev := ih (T / 2) hh1 hh2
        have hw := h (T / 2) hh1
        rw [show 2 * (T / 2) = T by ring] at hw
        have hsplit : (Nsigma σ 0 T : ℝ) = Nsigma σ 0 (T / 2) + Nsigma σ (T / 2) T := by
          rw [Nsigma_split' (a := 0) (b := T / 2) (c := T) (by linarith) (by linarith)]; push_cast; ring
        have hT0 : 0 ≤ ε * T := mul_nonneg hε (by linarith)
        linarith
  intro T hT
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / T₁) (by norm_num : (1 : ℝ) < 2)
  refine hind n T hT ?_
  have hT₁pos : 0 < T₁ := by linarith
  rw [div_lt_iff₀ hT₁pos] at hn
  rw [pow_succ]
  have : (0 : ℝ) ≤ 2 ^ n * T₁ := by positivity
  nlinarith

/-- **`N(σ, T) = o(T)` for every `σ > 1/2`** (unconditional). -/
theorem Nsigma_isLittleO {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =o[atTop] fun T : ℝ => T := by
  rcases le_or_gt 1 σ with hσ1 | hσ1
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_one_le hσ1]; simp
    rw [this]
    exact isLittleO_zero _ _
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨T₁, hT₁, h⟩ := Nsigma_dyadic_small hσ hσ1.le (ε := ε / 4) (by positivity)
  have hb := Nsigma_le_of_dyadic_lin (by positivity) hT₁ h
  set M : ℝ := (Nsigma σ 0 (2 * T₁) : ℝ)
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop (2 * M / ε)] with T hT hTM
  have hT0 : 0 ≤ T := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hT0]
  have h1 := hb T hT
  have h2 : M ≤ ε / 2 * T := by
    rw [div_le_iff₀ hε] at hTM; linarith
  linarith

end LeanClassics.Carlson
