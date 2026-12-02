/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/DensityHyp.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.DensityHypWindow
public import LeanClassics.Corollaries



/-!
# The Lindelöf hypothesis implies the density hypothesis

`densityHypothesis_of_lindelof`: if `ζ(1/2 + it) = O(|t|^ε)` for every `ε > 0`, then for every
`σ` and `ε > 0`, `N(σ; 0, T) = O(T^{2(1−σ)+ε})` as `T → ∞`, where `N(σ; 0, T)` counts with
multiplicity the zeros `ρ` of `ζ` with `0 < Re ρ < 1`, `Re ρ ≥ σ` and `0 < Im ρ ≤ T`
(`Density.Nsigma`, i.e. zeta23's `zerosIn` and `zeroMult`). The bound is only of interest for
`1/2 ≤ σ ≤ 1`, but the theorem is stated for every real `σ`.

The hypothesis is stated as in `Convexity.zeta_bound_of_lindelof`.

Proof (Ingham 1940; Titchmarsh §9.19 in the mollified form). Write `ε₀ = min ε 1`.
* `σ ≥ 1`: there are no zeros.
* `σ ≤ 1/2 + ε₀/4`: `N(σ; 0, T) ≤ N(0, T) ~ (T/2π) log T = O(T^{1+ε₀/2})` and `1 + ε₀/2 ≤ 2(1−σ) + ε₀`.
* otherwise `Nsigma_dyadic_le` gives `N(σ; T, 2T) ≤ C T^{2(1−σ)+ε₀}` for `T ≥ T₁`, and the dyadic sum
  `Nsigma_le_of_dyadic` gives `N(σ; 0, T) ≤ M + D T^{2(1−σ)+ε₀}`.

The dyadic bound comes from Jensen's formula for `1 − (ζM_N − 1)²` on discs (`Nsigma_window_le`), the
mean square of the mollifier (Montgomery–Vaughan), the right-line bound `|ζM_N − 1| ≤ 2N^{3−σ}`, and an
L² form of Hadamard's three-lines theorem applied to `(s − 1)(ζM_N − 1) exp(((s − 3iT/2)/T)²)`.
-/

@[expose] public section

open Complex Real Set Filter Asymptotics
open Zeta23

noncomputable section

namespace LeanClassics.DensityHyp

open LeanClassics.Density

lemma Nsigma_split' {σ a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nsigma σ a c = Nsigma σ a b + Nsigma σ b c := by
  unfold Nsigma
  have hset : zerosIn a c ∩ {ρ | σ ≤ ρ.re} =
      (zerosIn a b ∩ {ρ | σ ≤ ρ.re}) ∪ (zerosIn b c ∩ {ρ | σ ≤ ρ.re}) := by
    ext ρ
    simp only [zerosIn, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, h0, hT'⟩, hσ⟩
      rcases le_or_gt ρ.im b with h3 | h3
      · exact Or.inl ⟨⟨hz, h0, h3⟩, hσ⟩
      · exact Or.inr ⟨⟨hz, h3, hT'⟩, hσ⟩
    · rintro (⟨⟨hz, h0, h3⟩, hσ⟩ | ⟨⟨hz, h3, hT'⟩, hσ⟩)
      · exact ⟨⟨hz, h0, by linarith⟩, hσ⟩
      · exact ⟨⟨hz, by linarith, hT'⟩, hσ⟩
  rw [hset, finsum_mem_union]
  · rw [Set.disjoint_left]
    rintro ρ ⟨⟨-, -, h3⟩, -⟩ ⟨⟨-, h3', -⟩, -⟩
    linarith
  · exact (zerosIn_finite a b).subset inter_subset_left
  · exact (zerosIn_finite b c).subset inter_subset_left

lemma Nsigma_eq_zero_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 := by
  have hempty : zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re} = ∅ := by
    ext ρ
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    intro hρ
    exact lt_of_lt_of_le hρ.1.2.2 hσ
  unfold Nsigma
  rw [hempty, finsum_mem_empty]

lemma Nsigma_le_Ncount (σ T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ ≤ Ncount T₁ T₂ := by
  have hs : (zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  unfold Nsigma Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ (zerosIn_finite T₁ T₂)]
  refine Finset.sum_le_sum_of_subset ?_
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact hρ.1

/-- `N(0, T) = O(T^{1+ε})` (from `N(0, T) ~ (T/2π) log T`). -/
lemma ncount_isBigO_rpow_aux {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Ncount 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 + ε) := by
  have hset : ∀ T : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
    intro T
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T} = zerosIn 0 T := by
      ext ρ; simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  have hN := RvM.zeroCount_isEquivalent.isBigO
  simp only [hset] at hN
  refine hN.trans ?_
  have hlog : Real.log =O[atTop] fun T : ℝ => T ^ ε := (isLittleO_log_rpow_atTop hε).isBigO
  have hprod := (isBigO_refl (fun T : ℝ => T / (2 * Real.pi)) atTop).mul hlog
  refine hprod.trans ?_
  have hT : (fun T : ℝ => T / (2 * Real.pi)) =O[atTop] fun T : ℝ => T :=
    (isBigO_refl (fun T : ℝ => T) atTop).const_mul_left (1 / (2 * Real.pi)) |>.congr_left
      fun T => by ring
  refine (hT.mul (isBigO_refl (fun T : ℝ => T ^ ε) atTop)).trans ?_
  refine (isBigO_refl (fun T : ℝ => T ^ (1 + ε)) atTop).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with T hT0
  rw [Real.rpow_add hT0, Real.rpow_one]

lemma rpow_isBigO_rpow {a b : ℝ} (h : a ≤ b) :
    (fun T : ℝ => T ^ a) =O[atTop] fun T : ℝ => T ^ b := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hT h

/-- **Dyadic summation.** -/
theorem Nsigma_le_of_dyadic {σ e C T₁ : ℝ} (he : 0 < e) (hT₁ : 1 ≤ T₁)
    (h : ∀ T : ℝ, T₁ ≤ T → (Nsigma σ T (2 * T) : ℝ) ≤ C * T ^ e) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ T : ℝ, T₁ ≤ T → (Nsigma σ 0 T : ℝ) ≤ M + D * T ^ e := by
  set C' := max C 0
  set q : ℝ := 2 ^ e
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) he
  set D := C' / (q - 1)
  have hD : 0 ≤ D := div_nonneg (le_max_right _ _) (by linarith)
  have hDq : D * (q - 1) = C' := div_mul_cancel₀ _ (by linarith)
  set M : ℝ := (Nsigma σ 0 (2 * T₁) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hmono : ∀ T₂ T₃ : ℝ, 0 ≤ T₂ → T₂ ≤ T₃ → (Nsigma σ 0 T₂ : ℝ) ≤ Nsigma σ 0 T₃ := by
    intro T₂ T₃ h0 h1
    rw [Nsigma_split' h0 h1]; push_cast
    linarith [(Nat.cast_nonneg (Nsigma σ T₂ T₃) : (0 : ℝ) ≤ _)]
  have hind : ∀ n : ℕ, ∀ T : ℝ, T₁ ≤ T → T ≤ 2 ^ (n + 1) * T₁ →
      (Nsigma σ 0 T : ℝ) ≤ M + D * T ^ e := by
    intro n
    induction n with
    | zero =>
      intro T hT1 hT2
      have : (Nsigma σ 0 T : ℝ) ≤ M := hmono T (2 * T₁) (by linarith) (by simpa using hT2)
      have : 0 ≤ D * T ^ e := mul_nonneg hD (Real.rpow_nonneg (by linarith) e)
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
        have hTpos : 0 < T := by linarith
        have hhalf : (T / 2) ^ e = T ^ e / q := Real.div_rpow hTpos.le (by norm_num) e
        rw [hhalf] at hprev hw
        have hC' : C * (T ^ e / q) ≤ C' * (T ^ e / q) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have hfin : D * (T ^ e / q) + C' * (T ^ e / q) = D * T ^ e := by
          rw [← hDq]; field_simp; ring
        linarith
  refine ⟨M, D, hM, hD, fun T hT => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / T₁) (by norm_num : (1 : ℝ) < 2)
  refine hind n T hT ?_
  have hT₁pos : 0 < T₁ := by linarith
  rw [div_lt_iff₀ hT₁pos] at hn
  rw [pow_succ]
  have : (0 : ℝ) ≤ 2 ^ n * T₁ := by positivity
  nlinarith

/-- **The Lindelöf hypothesis implies the density hypothesis**: if `ζ(1/2 + it) = O(|t|^ε)` for every
`ε > 0`, then `N(σ; 0, T) = O(T^{2(1−σ)+ε})` for every `σ` (the content is `1/2 ≤ σ ≤ 1`) and every
`ε > 0`. -/
theorem densityHypothesis_of_lindelof
    (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε)
    (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + ε) := by
  rcases le_or_gt 1 σ with hσ1 | hσ1
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_one_le hσ1]; simp
    rw [this]
    exact isBigO_zero _ _
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  refine IsBigO.trans ?_ (rpow_isBigO_rpow (by linarith : 2 * (1 - σ) + ε₀ ≤ 2 * (1 - σ) + ε))
  rcases le_or_gt σ (1 / 2 + ε₀ / 4) with hsmall | hbig
  · have h1 : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => (Ncount 0 T : ℝ) :=
      isBigO_of_le _ fun T => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nsigma_le_Ncount σ 0 T
    refine (h1.trans (ncount_isBigO_rpow_aux (ε := ε₀ / 2) (by positivity))).trans ?_
    exact rpow_isBigO_rpow (by linarith)
  · obtain ⟨C, T₁, hT₁, h⟩ := Nsigma_dyadic_le hLH hε₀ hε₀1 hbig.le hσ1.le
    have he : 0 < 2 * (1 - σ) + ε₀ := by linarith
    obtain ⟨M, D, hM, hD, hb⟩ := Nsigma_le_of_dyadic he hT₁ h
    refine Asymptotics.IsBigO.of_bound (M + D) ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := le_trans hT₁ hT
    have hTe : 1 ≤ T ^ (2 * (1 - σ) + ε₀) := Real.one_le_rpow hT1 he.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have := hb T hT
    nlinarith

end LeanClassics.DensityHyp
