/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/CarlsonMean.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.CarlsonPower
public import LeanClassics.DensityExplicit



/-!
# The power saving with a polynomial constant: the divisor bound replaced by `∑ d(n)² n^{−s} ≤ ζ(s)⁴`

`CarlsonPower.Nsigma_box_le_power` pays for the pointwise divisor bound `d(n) ≤ divC(ε) n^ε` with a constant
`divC(κ)²` that is astronomically large. Here the mollifier coefficients are controlled in mean instead:

* `sigma_zero_mul_le`: `d(mn) ≤ d(m) d(n)`.
* `sum_conv_le`: `∑_{n ≤ L} ∑_{ab = n} g(a) h(b) ≤ (∑_{a ≤ L} g(a)) (∑_{b ≤ L} h(b))` for `g, h ≥ 0`.
* `sum_sigma_sq_rpow_le`: `∑_{n ≤ L} d(n)² n^{−s} ≤ (s/(s − 1))⁴` for real `s > 1`
  (`d(n)² n^{−s} ≤ ∑_{ab = n} d(a) a^{−s} d(b) b^{−s}` and `∑ d(a) a^{−s} ≤ ζ(s)² ≤ (s/(s − 1))²`).
* `integral_dirMoll_le_mean`: `∫_a^b |D_N M_X − 1|²(σ' + iu) du ≤ (b − a) S X^{−θ} + 52 S (NX)^{1−θ}`,
  `S = ((1 + θ)/θ)⁴`, for `σ' ≥ 1/2 + θ` (Montgomery–Vaughan, `Carlson.integral_norm_sq_coeff_le'`).
* `Nsigma_box_le_mean`: for `0 < κ ≤ 1/4`, `1/2 + 4κ ≤ σ ≤ 1` and `T ≥ 4^{1/κ}`,
  `N(σ; T, 2T) ≤ Kmean κ · T^{1 − κ²}`, `Kmean κ = (3/κ²)(320 ((1 + 2κ)/(2κ))⁴ + 1585)`, a polynomial in `1/κ`.
* `Nsigma_box_le_mean_sigma`: the same at `κ = (σ − 1/2)/4`.

The exponent is unchanged (`1 − κ²`); only the constant improves. Published explicit bounds remain far sharper
(`explicit-carlson-2026-10-28/TABLE.md`).
-/

@[expose] public section

open Complex Real Set Filter Topology Asymptotics MeasureTheory
open scoped Pointwise

noncomputable section

namespace LeanClassics.CarlsonMean

open LeanClassics.Density LeanClassics.DensityHyp LeanClassics.Carlson LeanClassics.CarlsonPower

/-- `d(mn) ≤ d(m) d(n)`. -/
lemma sigma_zero_mul_le (m n : ℕ) :
    ArithmeticFunction.sigma 0 (m * n) ≤ ArithmeticFunction.sigma 0 m * ArithmeticFunction.sigma 0 n := by
  simp only [ArithmeticFunction.sigma_zero_apply]
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- **Dirichlet convolution of nonnegative sequences, truncated.** -/
lemma sum_conv_le {g h : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hh : ∀ n, 0 ≤ h n) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, ∑ x ∈ n.divisorsAntidiagonal, g x.1 * h x.2 ≤
      (∑ a ∈ Finset.Icc 1 L, g a) * ∑ b ∈ Finset.Icc 1 L, h b := by
  have hdisj : (↑(Finset.Icc 1 L) : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro m _ n _ hmn
    refine Finset.disjoint_left.mpr fun x hxm hxn => hmn ?_
    rw [Nat.mem_divisorsAntidiagonal] at hxm hxn
    rw [← hxm.1, ← hxn.1]
  rw [Finset.sum_mul_sum, ← Finset.sum_product' (f := fun a b => g a * h b),
    ← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (hg _) (hh _)
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨n, ⟨_, hL⟩, hxn, hn0⟩ := hx
  simp only [Finset.mem_product, Finset.mem_Icc]
  have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hxn, h, zero_mul])
  have hb : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hxn, h, mul_zero])
  have h1 : x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ hb
  have h2 : x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ ha
  omega

/-- `∑_{n < L} G(n + 1) = ∑_{1 ≤ m ≤ L} G(m)`. -/
lemma sum_range_succ_eq_Icc (G : ℕ → ℝ) (L : ℕ) :
    ∑ n ∈ Finset.range L, G (n + 1) = ∑ m ∈ Finset.Icc 1 L, G m := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- `∑_{1 ≤ a ≤ L} a^{−s} ≤ s/(s − 1)`. -/
lemma sum_rpow_Icc_le {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∑ a ∈ Finset.Icc 1 L, (a : ℝ) ^ (-s) ≤ s / (s - 1) := by
  rw [← sum_range_succ_eq_Icc (fun a => (a : ℝ) ^ (-s))]
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-s) := by
    have := (Real.summable_nat_rpow_inv.mpr hs)
    refine ((summable_nat_add_iff 1).mpr this).congr fun n => ?_
    push_cast
    rw [Real.rpow_neg (by positivity)]
  calc ∑ n ∈ Finset.range L, (((n + 1 : ℕ) : ℝ)) ^ (-s)
      = ∑ n ∈ Finset.range L, ((n : ℝ) + 1) ^ (-s) := by push_cast; rfl
    _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := hsum.sum_le_tsum _ fun n _ => by positivity
    _ ≤ s / (s - 1) := LeanClassics.DensityExplicit.tsum_rpow_neg_le hs

/-- `∑_{ab = n} a^{−s} b^{−s} = d(n) n^{−s}`. -/
lemma sum_anti_rpow {s : ℝ} (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (x.1 : ℝ) ^ (-s) * (x.2 : ℝ) ^ (-s) =
      (ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-s) := by
  rw [Finset.sum_congr rfl fun x hx => (show (x.1 : ℝ) ^ (-s) * (x.2 : ℝ) ^ (-s) = (n : ℝ) ^ (-s) by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul,
      (Nat.mem_divisorsAntidiagonal.mp hx).1])]
  rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply, ← Nat.map_div_right_divisors,
    Finset.card_map]

/-- `∑_{1 ≤ n ≤ L} d(n) n^{−s} ≤ (s/(s − 1))²`. -/
lemma sum_sigma_rpow_le {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ 2 := by
  have h := sum_conv_le (g := fun a => (a : ℝ) ^ (-s)) (h := fun a => (a : ℝ) ^ (-s))
    (fun n => by positivity) (fun n => by positivity) L
  simp only [sum_anti_rpow] at h
  have h1 := sum_rpow_Icc_le hs L
  have h0 : 0 ≤ ∑ a ∈ Finset.Icc 1 L, (a : ℝ) ^ (-s) := Finset.sum_nonneg fun a _ => by positivity
  calc _ ≤ _ := h
    _ ≤ (s / (s - 1)) * (s / (s - 1)) := mul_le_mul h1 h1 h0 (h0.trans h1)
    _ = (s / (s - 1)) ^ 2 := by ring

/-- **`∑_{1 ≤ n ≤ L} d(n)² n^{−s} ≤ (s/(s − 1))⁴`** for real `s > 1`. -/
theorem sum_sigma_sq_rpow_le {s : ℝ} (hs : 1 < s) (L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.sigma 0 n : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤ (s / (s - 1)) ^ 4 := by
  set f : ℕ → ℝ := fun a => (ArithmeticFunction.sigma 0 a : ℝ) * (a : ℝ) ^ (-s) with hf
  have hpt : ∀ n : ℕ, (ArithmeticFunction.sigma 0 n : ℝ) ^ 2 * (n : ℝ) ^ (-s) ≤
      ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 := by
    intro n
    rw [sq, mul_assoc, ← sum_anti_rpow, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxn := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hd : (ArithmeticFunction.sigma 0 n : ℝ) ≤
        (ArithmeticFunction.sigma 0 x.1 : ℝ) * (ArithmeticFunction.sigma 0 x.2 : ℝ) := by
      rw [← hxn]; exact_mod_cast sigma_zero_mul_le x.1 x.2
    have hp : 0 ≤ (x.1 : ℝ) ^ (-s) * (x.2 : ℝ) ^ (-s) := by positivity
    calc (ArithmeticFunction.sigma 0 n : ℝ) * ((x.1 : ℝ) ^ (-s) * (x.2 : ℝ) ^ (-s))
        ≤ (ArithmeticFunction.sigma 0 x.1 : ℝ) * (ArithmeticFunction.sigma 0 x.2 : ℝ) *
            ((x.1 : ℝ) ^ (-s) * (x.2 : ℝ) ^ (-s)) := mul_le_mul_of_nonneg_right hd hp
      _ = f x.1 * f x.2 := by simp only [hf]; ring
  have h := sum_conv_le (g := f) (h := f) (fun n => by positivity) (fun n => by positivity) L
  have h1 := sum_sigma_rpow_le hs L
  have h0 : 0 ≤ ∑ a ∈ Finset.Icc 1 L, f a := Finset.sum_nonneg fun a _ => by positivity
  calc _ ≤ ∑ n ∈ Finset.Icc 1 L, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 :=
        Finset.sum_le_sum fun n _ => hpt n
    _ ≤ _ := h
    _ ≤ (s / (s - 1)) ^ 2 * (s / (s - 1)) ^ 2 := mul_le_mul h1 h1 h0 (h0.trans h1)
    _ = (s / (s - 1)) ^ 4 := by ring

/-- **Mean square of `D_N M_X − 1` with the mean divisor bound.** For `0 < θ < 1`, `σ' ≥ 1/2 + θ` and
`1 ≤ X ≤ N`, `∫_a^b |D_N M_X − 1|² ≤ (b − a) S X^{−θ} + 52 S (NX)^{1−θ}`, `S = ((1 + θ)/θ)⁴`. -/
theorem integral_dirMoll_le_mean {θ σ' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 1 / 2 + θ ≤ σ')
    {N X : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N) {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
      (b - a) * (((1 + θ) / θ) ^ 4 * (X : ℝ) ^ (-θ)) +
        52 * ((1 + θ) / θ) ^ 4 * (((N * X : ℕ) : ℝ)) ^ (1 - θ) := by
  have hN : 1 ≤ N := hX.trans hXN
  have hfun : ∀ u : ℝ, dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1 =
      ∑ n ∈ Finset.range (N * X), cf N X n / ((n : ℂ) + 1) ^ ((σ' : ℂ) + u * I) :=
    fun u => dir_mul_moll_sub_one hN hX _
  simp_rw [hfun]
  refine (integral_norm_sq_coeff_le' σ' (N * X) (cf N X) (a := a) (b := b)).trans ?_
  set L := N * X
  set S : ℝ := ((1 + θ) / θ) ^ 4 with hSdef
  set w : ℕ → ℝ := fun n => (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 * ((n : ℝ) + 1) ^ (-(1 + θ))
    with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hS : ∑ n ∈ Finset.range L, w n ≤ S := by
    have h := sum_sigma_sq_rpow_le (s := 1 + θ) (by linarith) L
    rw [← sum_range_succ_eq_Icc (fun m => (ArithmeticFunction.sigma 0 m : ℝ) ^ 2 * (m : ℝ) ^ (-(1 + θ)))] at h
    have e : (1 + θ) / (1 + θ - 1) = (1 + θ) / θ := by ring_nf
    rw [e] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) h
    simp only [hw]; push_cast; ring_nf
  -- the coefficient bound, pointwise
  have hcf : ∀ n : ℕ, ‖cf N X n‖ ^ 2 ≤ (if X ≤ n then (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 else 0) := by
    intro n
    split_ifs with h
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_cf_le (by omega)) 2
    · rw [cf_eq_zero_of_lt hXN (by omega)]; simp
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hdiag : ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) ≤
      S * (X : ℝ) ^ (-θ) := by
    calc ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ'))
        ≤ ∑ n ∈ Finset.range L, (X : ℝ) ^ (-θ) * w n := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hp : 0 ≤ ((n : ℝ) + 1) ^ (-(2 * σ')) := by positivity
          by_cases h : X ≤ n
          · have h1 := hcf n
            rw [if_pos h] at h1
            have hXn : (X : ℝ) ≤ (n : ℝ) + 1 := by
              have : (X : ℝ) ≤ n := by exact_mod_cast h
              linarith
            have he : ((n : ℝ) + 1) ^ (-(2 * σ')) ≤ (X : ℝ) ^ (-θ) * ((n : ℝ) + 1) ^ (-(1 + θ)) := by
              have h2 : ((n : ℝ) + 1) ^ (-(2 * σ')) ≤ ((n : ℝ) + 1) ^ (-(1 + θ) + -θ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              rw [Real.rpow_add hx0] at h2
              have h3 : ((n : ℝ) + 1) ^ (-θ) ≤ (X : ℝ) ^ (-θ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hXn (by linarith)
              have h4 : 0 ≤ ((n : ℝ) + 1) ^ (-(1 + θ)) := by positivity
              nlinarith
            calc ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ'))
                ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 *
                    ((X : ℝ) ^ (-θ) * ((n : ℝ) + 1) ^ (-(1 + θ))) :=
                  mul_le_mul h1 he hp (by positivity)
              _ = (X : ℝ) ^ (-θ) * w n := by simp only [hw]; ring
          · have h1 := hcf n
            rw [if_neg h] at h1
            have : ‖cf N X n‖ ^ 2 = 0 := le_antisymm h1 (by positivity)
            rw [this, zero_mul]
            exact mul_nonneg (by positivity) (hw0 n)
      _ = (X : ℝ) ^ (-θ) * ∑ n ∈ Finset.range L, w n := by rw [Finset.mul_sum]
      _ ≤ (X : ℝ) ^ (-θ) * S := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = S * (X : ℝ) ^ (-θ) := by ring
  have hoff : ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2) ≤
      2 * S * (L : ℝ) ^ (1 - θ) := by
    calc ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2)
        ≤ ∑ n ∈ Finset.range L, 2 * (L : ℝ) ^ (1 - θ) * w n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnL : (n : ℝ) + 1 ≤ L := by
            have := Finset.mem_range.mp hn
            exact_mod_cast this
          have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hc : ‖cf N X n‖ ^ 2 ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 := by
            have := hcf n
            split_ifs at this
            · exact this
            · exact this.trans (by positivity)
          have he : ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2) ≤
              2 * (L : ℝ) ^ (1 - θ) * ((n : ℝ) + 1) ^ (-(1 + θ)) := by
            have h2 : ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
            have h3 : ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 1) ^ (1 : ℝ) ≤
                ((n : ℝ) + 1) ^ (-(1 + θ)) * ((n : ℝ) + 1) ^ (1 - θ) := by
              rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            have h4 : ((n : ℝ) + 1) ^ (1 - θ) ≤ (L : ℝ) ^ (1 - θ) :=
              Real.rpow_le_rpow hx0.le hnL (by linarith)
            have h5 : 0 ≤ ((n : ℝ) + 1) ^ (-(2 * σ')) := by positivity
            have h6 : 0 ≤ ((n : ℝ) + 1) ^ (-(1 + θ)) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 h5, mul_le_mul_of_nonneg_left h4 h6]
          calc ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2)
              = ‖cf N X n‖ ^ 2 * (((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2)) := by ring
            _ ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) ^ 2 *
                (2 * (L : ℝ) ^ (1 - θ) * ((n : ℝ) + 1) ^ (-(1 + θ))) :=
                mul_le_mul hc he (by positivity) (by positivity)
            _ = 2 * (L : ℝ) ^ (1 - θ) * w n := by simp only [hw]; ring
      _ = 2 * (L : ℝ) ^ (1 - θ) * ∑ n ∈ Finset.range L, w n := by rw [Finset.mul_sum]
      _ ≤ 2 * (L : ℝ) ^ (1 - θ) * S := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 2 * S * (L : ℝ) ^ (1 - θ) := by ring
  have hba : 0 ≤ b - a := by linarith
  have := mul_le_mul_of_nonneg_left hdiag hba
  nlinarith

/-- The explicit constant `Kmean κ = (3/κ²)(320 ((1 + 2κ)/(2κ))⁴ + 1585)`. -/
def Kmean (κ : ℝ) : ℝ := 3 / κ ^ 2 * (320 * ((1 + 2 * κ) / (2 * κ)) ^ 4 + 1585)

set_option maxHeartbeats 1000000 in
/-- **A power saving with polynomial explicit constants.** For `0 < κ ≤ 1/4`, `1/2 + 4κ ≤ σ ≤ 1` and
`T ≥ 4^{1/κ}`, `N(σ; T, 2T) ≤ Kmean κ · T^{1 − κ²}`. -/
theorem Nsigma_box_le_mean {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ)
    (hσ1 : σ ≤ 1) {T : ℝ} (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kmean κ * T ^ (1 - κ ^ 2) := by
  set θ : ℝ := 2 * κ with hθdef
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by linarith
  set S : ℝ := ((1 + θ) / θ) ^ 4 with hSdef
  have hS0 : 0 ≤ S := by positivity
  -- `T ≥ 256`
  have h256 : (256 : ℝ) ≤ T := by
    have h1 : (4 : ℝ) ^ (4 : ℝ) ≤ (4 : ℝ) ^ (1 / κ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [le_div_iff₀ hκ]; linarith)
    have e : (4 : ℝ) ^ (4 : ℝ) = 256 := by norm_num
    linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hmono : ∀ a b : ℝ, a ≤ b → T ^ a ≤ T ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hT1 h
  have hmul : ∀ a b : ℝ, T ^ a * T ^ b = T ^ (a + b) := fun a b => (Real.rpow_add hT0 a b).symm
  -- the mollifier length `X = ⌊T^{κ/2}⌋`
  set Y : ℝ := T ^ (κ / 2) with hYdef
  have hY2 : 2 ≤ Y := by
    have h1 : ((4 : ℝ) ^ (1 / κ)) ^ (κ / 2) ≤ T ^ (κ / 2) :=
      Real.rpow_le_rpow (by positivity) hT (by positivity)
    have e : ((4 : ℝ) ^ (1 / κ)) ^ (κ / 2) = 2 := by
      rw [← Real.rpow_mul (by norm_num), show 1 / κ * (κ / 2) = (1 / 2 : ℝ) by field_simp,
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set X : ℕ := ⌊Y⌋₊ with hXdef
  have hXY : (X : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hYX : Y < X + 1 := Nat.lt_floor_add_one Y
  have hX2 : 2 ≤ X := Nat.le_floor (by exact_mod_cast hY2)
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  have hX0 : (0 : ℝ) < X := by linarith
  have hYX2 : Y ≤ 2 * X := by linarith
  have hYT : Y ≤ T := by
    calc Y = T ^ (κ / 2) := rfl
      _ ≤ T ^ (1 : ℝ) := hmono _ _ (by linarith)
      _ = T := Real.rpow_one T
  have hTX : (X : ℝ) ≤ T := hXY.trans hYT
  -- the window bound
  have hw := Nsigma_window_le hX2 hκ hκ4 (by linarith) hσ1 (by linarith : (20 : ℝ) ≤ T)
    (fun σ' hσ' => fN_window_le_gen (tl := S * (X : ℝ) ^ (-θ)) (K := 52 * S) hθ hθ2 (by positivity)
      (by omega) (by linarith) hTX (by linarith [hσ'.1]) hσ'.2
      fun N hXN a b hab => integral_dirMoll_le_mean hθ (by linarith) (by linarith [hσ'.1])
        (by omega) hXN hab)
  -- the pieces
  set E : ℝ := T ^ (1 - κ ^ 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hYθ : Y ^ θ = T ^ (κ ^ 2) := by
    rw [hYdef, ← Real.rpow_mul hT0.le]; congr 1; rw [hθdef]; ring
  have hYsq : Y ^ 2 = T ^ κ := by
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  -- (a) the tail
  have F1 : (X : ℝ) ^ (-θ) ≤ 2 * T ^ (-(κ ^ 2)) := by
    have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
      calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hXθ : T ^ (κ ^ 2) ≤ 2 * (X : ℝ) ^ θ := by
      have h1 : Y ^ θ ≤ (2 * X) ^ θ := Real.rpow_le_rpow (by linarith) hYX2 hθ.le
      rw [Real.mul_rpow (by norm_num) hX0.le, hYθ] at h1
      have : 0 ≤ (X : ℝ) ^ θ := by positivity
      nlinarith
    have hP : 0 < T ^ (κ ^ 2) := by positivity
    have hXp : 0 < (X : ℝ) ^ θ := by positivity
    rw [Real.rpow_neg hX0.le, Real.rpow_neg hT0.le, ← one_div, ← one_div, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ hXp hP]
    linarith
  have hTE : T * T ^ (-(κ ^ 2)) = E := by
    rw [show T * T ^ (-(κ ^ 2)) = T ^ (1 : ℝ) * T ^ (-(κ ^ 2)) by rw [Real.rpow_one], hmul, hEdef]
    congr 1
  have Ta : 2 * ((T + 14) * (S * (X : ℝ) ^ (-θ))) ≤ 8 * S * E := by
    have hP : 0 ≤ T ^ (-(κ ^ 2)) := by positivity
    have hXθ0 : 0 ≤ (X : ℝ) ^ (-θ) := by positivity
    have h1 : (T + 14) * (S * (X : ℝ) ^ (-θ)) ≤ (2 * T) * (S * (2 * T ^ (-(κ ^ 2)))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left F1 hS0) (by positivity) (by linarith)
    have h2 : (2 * T) * (S * (2 * T ^ (-(κ ^ 2)))) = 4 * S * (T * T ^ (-(κ ^ 2))) := by ring
    rw [h2, hTE] at h1
    linarith
  -- (b) the `A T^{1−θ}` term
  have F3 : (X : ℝ) ^ 2 ≤ T ^ κ := by
    rw [← hYsq]; exact pow_le_pow_left₀ hX0.le hXY 2
  have Tb : (2 * (52 * S) * (3 * (X : ℝ)) ^ (1 - θ) + 9 * π * (X : ℝ) ^ 2) *
      T ^ (1 - θ) ≤ 312 * S * E + 29 * E := by
    have hT1θ : 0 ≤ T ^ (1 - θ) := by positivity
    have e1 : T ^ (κ / 2) * T ^ (1 - θ) ≤ E := by
      rw [hmul]; exact hmono _ _ (by rw [hθdef]; nlinarith)
    have e2 : T ^ κ * T ^ (1 - θ) ≤ E := by
      rw [hmul]; exact hmono _ _ (by rw [hθdef]; nlinarith)
    have h1 : 2 * (52 * S) * (3 * (X : ℝ)) ^ (1 - θ) * T ^ (1 - θ) ≤ 312 * S * E := by
      have h3X : (3 * (X : ℝ)) ^ (1 - θ) ≤ 3 * T ^ (κ / 2) := by
        calc (3 * (X : ℝ)) ^ (1 - θ) ≤ (3 * (X : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 3 * X := Real.rpow_one _
          _ ≤ 3 * T ^ (κ / 2) := by rw [← hYdef]; linarith
      have := mul_le_mul_of_nonneg_left h3X (by positivity : (0 : ℝ) ≤ 104 * S)
      have h' := mul_le_mul_of_nonneg_right this hT1θ
      have h'' := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 312 * S)
      nlinarith
    have h2 : 9 * π * (X : ℝ) ^ 2 * T ^ (1 - θ) ≤ 29 * E := by
      have hπ : π < 3.15 := Real.pi_lt_d2
      have hπ0 : 0 < π := Real.pi_pos
      have := mul_le_mul_of_nonneg_right F3 hT1θ
      have hX2' : 0 ≤ (X : ℝ) ^ 2 * T ^ (1 - θ) := by positivity
      nlinarith
    nlinarith
  -- (c) the constant term
  have Tc : 6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) ≤ 1300 * E := by
    have hπ : π < 3.15 := Real.pi_lt_d2
    have e3 : T ^ κ ≤ E := hmono _ _ (by nlinarith)
    have hX2' : 0 ≤ (X : ℝ) ^ 2 := by positivity
    nlinarith
  -- (d) the Jensen error term
  have F4 : (X : ℝ) ^ ((3 : ℝ) - 5) ≤ 4 * T ^ (-κ) := by
    rw [show (3 : ℝ) - 5 = -2 by norm_num, Real.rpow_neg hX0.le, Real.rpow_neg hT0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div, ← one_div,
      ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : Y ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by linarith) hYX2 2
    rw [hYsq] at this
    nlinarith
  have Td : (T + 1) * (2 * (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2) ≤ 256 * E := by
    have h0 : 0 ≤ (X : ℝ) ^ ((3 : ℝ) - 5) := by positivity
    have hG0 : 0 ≤ T ^ (-κ) := by positivity
    have hsq : (2 * (X : ℝ) ^ ((3 : ℝ) - 5)) ^ 2 ≤ 64 * (T ^ (-κ) * T ^ (-κ)) := by nlinarith
    have hG : T * (T ^ (-κ) * T ^ (-κ)) ≤ E := by
      rw [hmul, show T * T ^ (-κ + -κ) = T ^ (1 : ℝ) * T ^ (-κ + -κ) by rw [Real.rpow_one], hmul]
      exact hmono _ _ (by nlinarith)
    have hGG : 0 ≤ T ^ (-κ) * T ^ (-κ) := by positivity
    nlinarith
  -- assemble
  have hN0 : (0 : ℝ) ≤ Nsigma σ T (2 * T) := Nat.cast_nonneg _
  have hsum : κ / 6 * (2 * κ) * (Nsigma σ T (2 * T) : ℝ) ≤
      (320 * S + 1585) * E := by
    have hle := hw.trans (add_le_add (add_le_add (add_le_add Ta Tb) Tc) Td)
    calc κ / 6 * (2 * κ) * (Nsigma σ T (2 * T) : ℝ) ≤ _ := hle
      _ = (320 * S + 1585) * E := by ring
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hSκ : ((1 + 2 * κ) / (2 * κ)) ^ 4 = S := by rw [hSdef, hθdef]
  rw [Kmean, hSκ]
  rw [show κ / 6 * (2 * κ) = κ ^ 2 / 3 by ring] at hsum
  rw [show 3 / κ ^ 2 * (320 * S + 1585) * E = ((320 * S + 1585) * E) / (κ ^ 2 / 3) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The polynomial-constant power saving at `κ = (σ − 1/2)/4`.** For `1/2 < σ ≤ 1` and
`T ≥ 4^{4/(σ − 1/2)}`, `N(σ; T, 2T) ≤ Kmean((σ − 1/2)/4) · T^{1 − (σ − 1/2)²/16}`. -/
theorem Nsigma_box_le_mean_sigma {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (4 / (σ - 1 / 2)) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kmean ((σ - 1 / 2) / 4) * T ^ (1 - (σ - 1 / 2) ^ 2 / 16) := by
  have h := Nsigma_box_le_mean (κ := (σ - 1 / 2) / 4) (σ := σ) (by linarith) (by linarith)
    (by linarith) hσ1 (T := T) (by rwa [show 1 / ((σ - 1 / 2) / 4) = 4 / (σ - 1 / 2) by field_simp])
  rwa [show ((σ - 1 / 2) / 4) ^ 2 = (σ - 1 / 2) ^ 2 / 16 by ring] at h

end LeanClassics.CarlsonMean
