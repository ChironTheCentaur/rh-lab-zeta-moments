/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZeroDensityAlmostAll.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.ZeroDensity
public import LeanClassics.Corollaries



/-!
# Bohr–Landau: `N(σ, T) = O(T)` for every `σ > 1/2`, and almost all zeros lie near the line

* `bohr_landau`: for `σ > 1/2` there is `C` with `N(σ; 0, T) ≤ C T` for every `T ≥ 3`, where
  `N(σ; 0, T)` counts with multiplicity the zeros `ρ` of `ζ` with `0 < Re ρ < 1`, `Re ρ ≥ σ` and
  `0 < Im ρ ≤ T` (Bohr and Landau, 1914).
* `nsigma_reflect`: the zeros with `Re ρ ≤ 1 − σ` have the same count (`ρ ↦ 1 − ρ̄`).
* `almost_all_zeros_near_line`: for every `ε > 0`, the proportion of zeros with `0 < Im ρ ≤ T` and
  `|Re ρ − 1/2| ≥ ε` tends to `0` as `T → ∞`: almost all zeros lie within `ε` of the critical line.

Proof. `bohr_landau` is `Nsigma_three_le` at `σ₀ = min σ 1` together with the finitely many zeros
of height at most `3`. The reflection `ρ ↦ 1 − ρ̄` preserves the zeros, their ordinates and their
multiplicities (zeta23's `zetaSeam`). Then `N(T) ∼ (T/2π) log T` (`RvM.zeroCount_isEquivalent`)
and `T = o(T log T)`.
-/

@[expose] public section

open Complex Real Set Filter Asymptotics
open Zeta23

noncomputable section

namespace LeanClassics.Density

lemma Nsigma_le_of_le {σ σ' : ℝ} (h : σ' ≤ σ) (T₁ T₂ : ℝ) :
    Nsigma σ T₁ T₂ ≤ Nsigma σ' T₁ T₂ := by
  have hs : (zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  have hs' : (zerosIn T₁ T₂ ∩ {ρ | σ' ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  unfold Nsigma
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs']
  refine Finset.sum_le_sum_of_subset ?_
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact ⟨hρ.1, le_trans h hρ.2⟩

lemma Nsigma_split {σ T : ℝ} (hT : 3 ≤ T) :
    Nsigma σ 0 T = Nsigma σ 0 3 + Nsigma σ 3 T := by
  unfold Nsigma
  have hset : zerosIn 0 T ∩ {ρ | σ ≤ ρ.re} =
      (zerosIn 0 3 ∩ {ρ | σ ≤ ρ.re}) ∪ (zerosIn 3 T ∩ {ρ | σ ≤ ρ.re}) := by
    ext ρ
    simp only [zerosIn, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, h0, hT'⟩, hσ⟩
      rcases le_or_gt ρ.im 3 with h3 | h3
      · exact Or.inl ⟨⟨hz, h0, h3⟩, hσ⟩
      · exact Or.inr ⟨⟨hz, h3, hT'⟩, hσ⟩
    · rintro (⟨⟨hz, h0, h3⟩, hσ⟩ | ⟨⟨hz, h3, hT'⟩, hσ⟩)
      · exact ⟨⟨hz, h0, by linarith⟩, hσ⟩
      · exact ⟨⟨hz, by linarith, hT'⟩, hσ⟩
  rw [hset, finsum_mem_union]
  · rw [Set.disjoint_left]
    rintro ρ ⟨⟨-, -, h3⟩, -⟩ ⟨⟨-, h3', -⟩, -⟩
    linarith
  · exact (zerosIn_finite 0 3).subset inter_subset_left
  · exact (zerosIn_finite 3 T).subset inter_subset_left

/-- **Bohr–Landau (1914).** For every `σ > 1/2`, `N(σ; 0, T) = O(T)`. -/
theorem bohr_landau {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ C : ℝ, ∀ T : ℝ, 3 ≤ T → (Nsigma σ 0 T : ℝ) ≤ C * T := by
  set δ : ℝ := min (σ - 1 / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hσ0 : 1 / 2 + δ ≤ σ := by have := min_le_left (σ - 1 / 2) (1 / 2); linarith
  obtain ⟨C, hC⟩ := Nsigma_three_le hδ0 hδ1
  set K : ℝ := (Nsigma (1 / 2 + δ) 0 3 : ℝ)
  refine ⟨K / 3 + C, fun T hT => ?_⟩
  have h1 : (Nsigma σ 0 T : ℝ) ≤ Nsigma (1 / 2 + δ) 0 T := by
    exact_mod_cast Nsigma_le_of_le hσ0 0 T
  have h2 : (Nsigma (1 / 2 + δ) 0 T : ℝ) = K + Nsigma (1 / 2 + δ) 3 T := by
    rw [Nsigma_split hT]; push_cast; rfl
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h3 : K ≤ K / 3 * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith
  have := hC T hT
  nlinarith

/-- The zeros with `Re ρ ≤ 1 − σ`, counted with multiplicity. -/
def NsigmaLeft (σ T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂ ∩ {ρ | ρ.re ≤ 1 - σ}, zeroMult ρ

/-- **Reflection.** `ρ ↦ 1 − ρ̄` matches the zeros with `Re ρ ≥ σ` and those with `Re ρ ≤ 1 − σ`. -/
theorem nsigma_reflect (σ T₁ T₂ : ℝ) : NsigmaLeft σ T₁ T₂ = Nsigma σ T₁ T₂ := by
  unfold NsigmaLeft Nsigma
  have hre : ∀ ρ : ℂ, (reflect ρ).re = 1 - ρ.re := fun ρ => by simp [reflect]
  have him : ∀ ρ : ℂ, (reflect ρ).im = ρ.im := fun ρ => by simp [reflect]
  have hinv : ∀ ρ : ℂ, reflect (reflect ρ) = ρ := fun ρ => by simp [reflect]
  symm
  refine finsum_mem_eq_of_bijOn reflect ⟨?_, ?_, ?_⟩ ?_
  · rintro ρ ⟨⟨hz, h1, h2⟩, hσ⟩
    refine ⟨⟨zetaSeam.reflect_zero ρ hz, by rw [him]; exact h1, by rw [him]; exact h2⟩, ?_⟩
    show (reflect ρ).re ≤ 1 - σ
    rw [hre]; simp only [mem_ofPred_eq] at hσ; linarith
  · intro a _ b _ hab
    rw [← hinv a, hab, hinv]
  · rintro ρ ⟨⟨hz, h1, h2⟩, hσ⟩
    refine ⟨reflect ρ, ⟨⟨zetaSeam.reflect_zero ρ hz, by rw [him]; exact h1, by rw [him]; exact h2⟩,
      ?_⟩, hinv ρ⟩
    show σ ≤ (reflect ρ).re
    rw [hre]; simp only [mem_ofPred_eq] at hσ; linarith
  · rintro ρ ⟨⟨hz, -, -⟩, -⟩
    exact (zetaSeam.mult_reflect ρ hz).symm

/-- Zeros with `0 < Im ρ ≤ T` and `|Re ρ − 1/2| ≥ ε`, counted with multiplicity. -/
def Noff (ε T : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn 0 T ∩ {ρ | ε ≤ |ρ.re - 1 / 2|}, zeroMult ρ

lemma Noff_eq {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    Noff ε T = Nsigma (1 / 2 + ε) 0 T + NsigmaLeft (1 / 2 + ε) 0 T := by
  unfold Noff Nsigma NsigmaLeft
  have hset : zerosIn 0 T ∩ {ρ | ε ≤ |ρ.re - 1 / 2|} =
      (zerosIn 0 T ∩ {ρ | 1 / 2 + ε ≤ ρ.re}) ∪ (zerosIn 0 T ∩ {ρ | ρ.re ≤ 1 - (1 / 2 + ε)}) := by
    ext ρ
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, h⟩
      rcases le_abs'.mp h with h' | h'
      · exact Or.inr ⟨hz, by linarith⟩
      · exact Or.inl ⟨hz, by linarith⟩
    · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
      · exact ⟨hz, le_abs.mpr (Or.inl (by linarith))⟩
      · exact ⟨hz, le_abs.mpr (Or.inr (by linarith))⟩
  rw [hset, finsum_mem_union]
  · rw [Set.disjoint_left]
    rintro ρ ⟨-, h1⟩ ⟨-, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  · exact (zerosIn_finite 0 T).subset inter_subset_left
  · exact (zerosIn_finite 0 T).subset inter_subset_left

/-- **Almost all zeros lie near the critical line** (Bohr–Landau, 1914). For every `ε > 0`, the
proportion of zeros `ρ` with `0 < Im ρ ≤ T` and `|Re ρ − 1/2| ≥ ε` tends to `0`. -/
theorem almost_all_zeros_near_line {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => (Noff ε T : ℝ) / (Ncount 0 T : ℝ)) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := bohr_landau (σ := 1 / 2 + ε) (by linarith)
  -- `Noff = O(T)`
  have hO : (fun T => (Noff ε T : ℝ)) =O[atTop] (fun T : ℝ => T) := by
    refine IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with T hT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by linarith), Noff_eq hε, nsigma_reflect]
    push_cast
    have := hC T hT
    linarith
  -- `T = o((T/2π) log T)`
  have hTG : (fun T : ℝ => T) =o[atTop] RvM.G := by
    have h := (isBigO_refl (fun T : ℝ => T) atTop).mul_isLittleO
      (Real.isLittleO_const_log_atTop (c := (1 : ℝ)))
    have h' := h.const_mul_right (c := 1 / (2 * Real.pi)) (by positivity)
    refine (h'.congr_left fun T => by ring).congr_right fun T => ?_
    rw [RvM.G_eq]
  -- `(T/2π) log T ∼ N(T)`
  have hset : ∀ T : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧
      ρ.im ≤ T}, (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
    intro T
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T} =
        zerosIn 0 T := by
      ext ρ; simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  have hE := RvM.zeroCount_isEquivalent
  simp only [hset] at hE
  have hGN : RvM.G =O[atTop] (fun T => (Ncount 0 T : ℝ)) := by
    have := hE.symm.isBigO
    exact this.congr_left fun T => by simp [RvM.G]
  exact (hO.trans_isLittleO (hTG.trans_isBigO hGN)).tendsto_div_nhds_zero

end LeanClassics.Density
