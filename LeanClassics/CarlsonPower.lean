/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/CarlsonPower.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.Carlson



/-!
# A power saving in the zero-density estimate, with explicit constants

`Nsigma_box_le_power`: for `0 < κ ≤ 1/4`, `1/2 + 4κ ≤ σ ≤ 1` and `T ≥ 4^{1/κ}`,
`N(σ; T, 2T) ≤ Kpow κ · T^{1 − κ²}` with
`Kpow κ = (3/κ²) ((4/κ + 624) divC(κ)² + 1585)` and `divC κ = max 1 (1/(κ log 2))^⌈2^{1/κ}⌉`
(the divisor-bound constant of `DivisorBound.sigma_zero_le_divC`). Every constant is a numeral or a closed
form in `κ`.

`Nsigma_box_le_power_sigma`: the same with `κ = (σ − 1/2)/4`, for `1/2 < σ ≤ 1`.

`Nsigma_isBigO_power`: for `1/2 < σ`, `N(σ; 0, T) = O(T^{1 − (σ − 1/2)²/16})`, a power saving over
Bohr–Landau's `O(T)` and Carlson's qualitative `o(T)` (`Carlson.Nsigma_isLittleO`).

Proof. `CarlsonWindow.fN_window_le_of` bounds the mean square of `ζ M_X − 1` over the window by
`2 (T + 14) ∑_{n ≥ X} d(n)² n^{−1−θ} + A(X) T^{1−θ} + B(X)` with `A, B = O(X²)`. The tail is at most
`C² X^{−θ}/θ` (`tsum_gMaj_le`, telescoping `rpow_neg_step`). Taking `θ = 2κ` and the mollifier length
`X = ⌊T^{κ/2}⌋` makes every term `O(T^{1−κ²})`, and the Jensen window count
`DensityHypJensen.Nsigma_window_le` turns that into the zero count.

This is not Carlson's exponent `4σ(1 − σ)`: the saving `κ² = (σ − 1/2)²/16` is far smaller, and the
constant `divC κ` is astronomically large (`log₁₀ divC(1/16) ≈ 8.9·10⁴`), so the bound beats the trivial
count only at enormous heights. Published explicit bounds (Kadiri–Lumley–Ng 2018, Simonič 2019,
Chourasiya 2024) are far sharper; see `explicit-carlson-2026-10-28/TABLE.md`.
-/

@[expose] public section

open Complex Real Set Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.CarlsonPower

open LeanClassics.Density LeanClassics.DensityHyp LeanClassics.Carlson LeanClassics.DivisorBound

/-- `θ (x + 1)^{−θ−1} ≤ x^{−θ} − (x + 1)^{−θ}` for `x ≥ 1` and `0 < θ ≤ 1`. -/
lemma rpow_neg_step {θ x : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hx : 1 ≤ x) :
    θ * (x + 1) ^ (-θ - 1) ≤ x ^ (-θ) - (x + 1) ^ (-θ) := by
  have hy0 : 0 < x + 1 := by linarith
  have hx0 : 0 < x := by linarith
  set r : ℝ := x / (x + 1) with hr
  have hr0 : 0 < r := by positivity
  have hxr : x = (x + 1) * r := by rw [hr]; field_simp
  have hs : (1 : ℝ) + -1 / (x + 1) = r := by rw [hr]; field_simp; ring
  have hbern := rpow_one_add_le_one_add_mul_self (s := -1 / (x + 1))
    (by rw [neg_div, neg_le_neg_iff, div_le_one hy0]; linarith) hθ.le hθ1
  rw [hs] at hbern
  set u : ℝ := θ / (x + 1) with hu
  have hu0 : 0 < u := by positivity
  have hb' : r ^ θ ≤ 1 - u := by
    have : θ * (-1 / (x + 1)) = -u := by rw [hu]; ring
    linarith
  have hrθ : 0 < r ^ θ := Real.rpow_pos_of_pos hr0 θ
  have hprod : r ^ (-θ) * r ^ θ = 1 := by
    rw [← Real.rpow_add hr0]; simp
  have hinv : 1 + u ≤ r ^ (-θ) := by
    have : (1 + u) * r ^ θ ≤ r ^ (-θ) * r ^ θ := by
      rw [hprod]; nlinarith
    exact le_of_mul_le_mul_right this hrθ
  have hsplit : x ^ (-θ) = (x + 1) ^ (-θ) * r ^ (-θ) := by
    conv_lhs => rw [hxr]
    exact Real.mul_rpow hy0.le hr0.le
  have hstep : (x + 1) ^ (-θ - 1) = (x + 1) ^ (-θ) / (x + 1) := Real.rpow_sub_one hy0.ne' _
  have hp : 0 < (x + 1) ^ (-θ) := Real.rpow_pos_of_pos hy0 _
  rw [hsplit, hstep]
  have e : θ * ((x + 1) ^ (-θ) / (x + 1)) = (x + 1) ^ (-θ) * u := by rw [hu]; field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hinv hp.le]

/-- **The tail of the mollifier coefficients**: `∑_{k ≥ 0} C² (k + X + 1)^{−θ−1} ≤ C² X^{−θ}/θ`. -/
lemma tsum_gMaj_le {C θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {X : ℕ} (hX : 1 ≤ X) :
    ∑' k : ℕ, gMaj C θ (k + X) ≤ C ^ 2 * (X : ℝ) ^ (-θ) / θ := by
  have hstep : ∀ k : ℕ, gMaj C θ (k + X) ≤
      C ^ 2 / θ * (((k : ℝ) + X) ^ (-θ) - (((k + 1 : ℕ) : ℝ) + X) ^ (-θ)) := by
    intro k
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have hk : (1 : ℝ) ≤ (k : ℝ) + X := by
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    have h := rpow_neg_step hθ hθ1 hk
    unfold gMaj
    have e : ((k + X : ℕ) : ℝ) + 1 = (k : ℝ) + X + 1 := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) + X = (k : ℝ) + X + 1 := by push_cast; ring
    rw [e, e2, div_mul_eq_mul_div, le_div_iff₀ hθ]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg C)]
  refine Real.tsum_le_of_sum_range_le (fun k => gMaj_nonneg _ _ _) fun L => ?_
  have htel : ∑ k ∈ Finset.range L,
      (((k : ℝ) + X) ^ (-θ) - (((k + 1 : ℕ) : ℝ) + X) ^ (-θ)) =
      (((0 : ℕ) : ℝ) + X) ^ (-θ) - ((L : ℝ) + X) ^ (-θ) :=
    Finset.sum_range_sub' (fun k : ℕ => ((k : ℝ) + X) ^ (-θ)) L
  have h0 : 0 ≤ ((L : ℝ) + X) ^ (-θ) := by positivity
  calc ∑ k ∈ Finset.range L, gMaj C θ (k + X)
      ≤ ∑ k ∈ Finset.range L,
          C ^ 2 / θ * (((k : ℝ) + X) ^ (-θ) - (((k + 1 : ℕ) : ℝ) + X) ^ (-θ)) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = C ^ 2 / θ * ((((0 : ℕ) : ℝ) + X) ^ (-θ) - ((L : ℝ) + X) ^ (-θ)) := by
        rw [← Finset.mul_sum, htel]
    _ ≤ C ^ 2 * (X : ℝ) ^ (-θ) / θ := by
        simp only [Nat.cast_zero, zero_add]
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hθ]
        nlinarith [sq_nonneg C]

/-- The explicit constant `Kpow κ = (3/κ²) ((4/κ + 624) divC(κ)² + 1585)`. -/
def Kpow (κ : ℝ) : ℝ := 3 / κ ^ 2 * ((4 / κ + 624) * divC κ ^ 2 + 1585)

set_option maxHeartbeats 1000000 in
/-- **A power saving with explicit constants.** For `0 < κ ≤ 1/4`, `1/2 + 4κ ≤ σ ≤ 1` and
`T ≥ 4^{1/κ}`, `N(σ; T, 2T) ≤ Kpow κ · T^{1 − κ²}`. -/
theorem Nsigma_box_le_power {κ σ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) (hσ : 1 / 2 + 4 * κ ≤ σ)
    (hσ1 : σ ≤ 1) {T : ℝ} (hT : (4 : ℝ) ^ (1 / κ) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow κ * T ^ (1 - κ ^ 2) := by
  set θ : ℝ := 2 * κ with hθdef
  have hθ : 0 < θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by linarith
  set C : ℝ := divC κ with hCdef
  have hC1 : 1 ≤ C := one_le_divC κ
  have hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2) := by
    intro n hn
    rw [show θ / 2 = κ by rw [hθdef]; ring]
    exact sigma_zero_le_divC hκ n hn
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
    (fun σ' hσ' => fN_window_le_of hθ hθ2 hC (by omega) (by linarith) hTX
      (by linarith [hσ'.1]) hσ'.2)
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
  have htl := tsum_gMaj_le (C := C) hθ (by linarith) (by omega : 1 ≤ X)
  have hTE : T * T ^ (-(κ ^ 2)) = E := by
    rw [show T * T ^ (-(κ ^ 2)) = T ^ (1 : ℝ) * T ^ (-(κ ^ 2)) by rw [Real.rpow_one], hmul, hEdef]
    congr 1
  have Ta : 2 * ((T + 14) * ∑' k : ℕ, gMaj C θ (k + X)) ≤ 4 / κ * C ^ 2 * E := by
    have h1 : ∑' k : ℕ, gMaj C θ (k + X) ≤ C ^ 2 * (2 * T ^ (-(κ ^ 2))) / θ := by
      refine htl.trans ?_
      gcongr
    have h2 : C ^ 2 * (2 * T ^ (-(κ ^ 2))) / θ = C ^ 2 / κ * T ^ (-(κ ^ 2)) := by
      rw [hθdef]; field_simp
    have h0 : 0 ≤ ∑' k : ℕ, gMaj C θ (k + X) := tsum_nonneg fun k => gMaj_nonneg _ _ _
    have hP : 0 ≤ T ^ (-(κ ^ 2)) := by positivity
    have h3 : (T + 14) * ∑' k : ℕ, gMaj C θ (k + X) ≤ 2 * T * (C ^ 2 / κ * T ^ (-(κ ^ 2))) := by
      have := mul_le_mul (by linarith : T + 14 ≤ 2 * T) (h1.trans_eq h2) h0 (by linarith)
      linarith
    have h4 : 2 * T * (C ^ 2 / κ * T ^ (-(κ ^ 2))) = 2 / κ * C ^ 2 * (T * T ^ (-(κ ^ 2))) := by ring
    rw [h4, hTE] at h3
    calc 2 * ((T + 14) * ∑' k : ℕ, gMaj C θ (k + X)) ≤ 2 * (2 / κ * C ^ 2 * E) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 4 / κ * C ^ 2 * E := by ring
  -- (b) the `A T^{1−θ}` term
  have F2 : (3 * (X : ℝ)) ^ (1 - θ) / (1 - θ) ≤ 6 * T ^ (κ / 2) := by
    have h1 : (3 * (X : ℝ)) ^ (1 - θ) ≤ 3 * X := by
      calc (3 * (X : ℝ)) ^ (1 - θ) ≤ (3 * (X : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 3 * X := Real.rpow_one _
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (3 * (X : ℝ)) ^ (1 - θ) := by positivity
    have hY0 : 0 ≤ T ^ (κ / 2) := by positivity
    nlinarith
  have F3 : (X : ℝ) ^ 2 ≤ T ^ κ := by
    rw [← hYsq]; exact pow_le_pow_left₀ hX0.le hXY 2
  have Tb : (52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 + 9 * π * (X : ℝ) ^ 2) *
      T ^ (1 - θ) ≤ 624 * C ^ 2 * E + 29 * E := by
    have hT1θ : 0 ≤ T ^ (1 - θ) := by positivity
    have e1 : T ^ (κ / 2) * T ^ (1 - θ) ≤ E := by
      rw [hmul]; exact hmono _ _ (by rw [hθdef]; nlinarith)
    have e2 : T ^ κ * T ^ (1 - θ) ≤ E := by
      rw [hmul]; exact hmono _ _ (by rw [hθdef]; nlinarith)
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    have h1 : 52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 * T ^ (1 - θ) ≤
        624 * C ^ 2 * E := by
      have := mul_le_mul_of_nonneg_left F2 (by positivity : (0 : ℝ) ≤ 104 * C ^ 2)
      have h' := mul_le_mul_of_nonneg_right this hT1θ
      have h'' := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 624 * C ^ 2)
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
      ((4 / κ + 624) * C ^ 2 + 1585) * E := by
    have hle := hw.trans (add_le_add (add_le_add (add_le_add Ta Tb) Tc) Td)
    calc κ / 6 * (2 * κ) * (Nsigma σ T (2 * T) : ℝ) ≤ _ := hle
      _ = ((4 / κ + 624) * C ^ 2 + 1585) * E := by ring
  have hκ2 : 0 < κ ^ 2 := by positivity
  rw [Kpow, ← hCdef]
  rw [show κ / 6 * (2 * κ) = κ ^ 2 / 3 by ring] at hsum
  rw [show 3 / κ ^ 2 * ((4 / κ + 624) * C ^ 2 + 1585) * E =
    (((4 / κ + 624) * C ^ 2 + 1585) * E) / (κ ^ 2 / 3) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The power saving at `κ = (σ − 1/2)/4`.** For `1/2 < σ ≤ 1` and `T ≥ 4^{4/(σ − 1/2)}`,
`N(σ; T, 2T) ≤ Kpow((σ − 1/2)/4) · T^{1 − (σ − 1/2)²/16}`. -/
theorem Nsigma_box_le_power_sigma {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {T : ℝ}
    (hT : (4 : ℝ) ^ (4 / (σ - 1 / 2)) ≤ T) :
    (Nsigma σ T (2 * T) : ℝ) ≤ Kpow ((σ - 1 / 2) / 4) * T ^ (1 - (σ - 1 / 2) ^ 2 / 16) := by
  have h := Nsigma_box_le_power (κ := (σ - 1 / 2) / 4) (σ := σ) (by linarith) (by linarith)
    (by linarith) hσ1 (T := T) (by rwa [show 1 / ((σ - 1 / 2) / 4) = 4 / (σ - 1 / 2) by field_simp])
  rwa [show ((σ - 1 / 2) / 4) ^ 2 = (σ - 1 / 2) ^ 2 / 16 by ring] at h

/-- **`N(σ, T) = O(T^{1 − (σ − 1/2)²/16})` for `σ > 1/2`** (unconditional power saving). -/
theorem Nsigma_isBigO_power {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 - (σ - 1 / 2) ^ 2 / 16) := by
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · set e : ℝ := 1 - (σ - 1 / 2) ^ 2 / 16 with hedef
    have he : 0 < e := by rw [hedef]; nlinarith
    set T₁ : ℝ := max 1 ((4 : ℝ) ^ (4 / (σ - 1 / 2))) with hT₁
    obtain ⟨M, D, hM, hD, hb⟩ := Nsigma_le_of_dyadic (σ := σ) (C := Kpow ((σ - 1 / 2) / 4)) he
      (le_max_left _ _) fun T hT => Nsigma_box_le_power_sigma hσ hσ1 (le_trans (le_max_right _ _) hT)
    refine Asymptotics.IsBigO.of_bound (M + D) ?_
    filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTe : 1 ≤ T ^ e := Real.one_le_rpow hT1 he.le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have := hb T hT
    nlinarith
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_one_le hσ1.le]; simp
    rw [this]
    exact Asymptotics.isBigO_zero _ _

end LeanClassics.CarlsonPower
