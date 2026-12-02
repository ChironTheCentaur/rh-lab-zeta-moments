/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/CarlsonWindow.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 988708cc11121fb569f9f576e88db2c42031343c.
-/
module

public import LeanClassics.CarlsonMV
public import LeanClassics.DensityHypJensen
public import LeanClassics.DensityMeanSquare
public import LeanClassics.DivisorBound



/-!
# The mollified mean square `∫ |ζ M_X − 1|²` over a window is `o(T)`, unconditionally

`fN X s = ζ(s) M_X(s) − 1` (`DensityHyp.fN`). For `σ' > 1/2` its mean square over `[T − 7, 2T + 7]` is
`(T + 14) ∑_{n ≥ X} |c_n|² n^{−2σ'} + o(T)`, and the first term is small once the mollifier length `X`
is large, because `∑ d(n)² n^{−2σ'}` converges. This is the unconditional input of Carlson's density
theorem (Titchmarsh ch. IX, mollifier method), in its qualitative `o(T)` form.

* `norm_fN_sq_le`: with `N ≥ u` and `N ≤ u²`, on `Re s = σ' ∈ [1/2, 11]`, `s = σ' + iu`,
  `|f_X(s)|² ≤ 2 |D_N(s) M_X(s) − 1|² + 6X² (N/u² + 1/N + (121 + N²) |tail_N(s)|²)`
  (Euler–Maclaurin, `Density.zeta_split`; `|M_X| ≤ X`).
* `integral_dirMoll_le`: if `d(n) ≤ C n^{θ/2}`, `0 < θ ≤ 1/2`, `σ' ≥ 1/2 + θ` and `1 ≤ X ≤ N`, then
  `∫_a^b |D_N M_X − 1|² ≤ (b − a) ∑_k g(k + X) + 52 C² (NX)^{1−θ}/(1 − θ)`, `g(n) = C² (n+1)^{−θ−1}`
  (`Carlson.integral_norm_sq_coeff_le'`; the coefficients vanish below `X`).
* `fN_window_le_of`: the window mean square with every constant shown,
  `≤ 2 (T + 14) ∑_k g(k + X) + A T^{1−θ} + B` (used for the explicit power saving, `CarlsonPower`).
* `fN_window_small`: for `σ₁ > 1/2` and `η > 0`, for all large `X` there is `T₁` with
  `∫_{T−7}^{2T+7} |f_X(σ' + iu)|² du ≤ η T` for every `T ≥ T₁` and `σ' ∈ [σ₁, 11]`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.Carlson

open LeanClassics.Density LeanClassics.DensityHyp

lemma norm_moll_le (X : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) : ‖moll X ((σ : ℂ) + t * I)‖ ≤ X := by
  unfold moll
  calc ‖∑ n ∈ Finset.range X, (μ (n + 1) : ℂ) / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖
      ≤ ∑ n ∈ Finset.range X, ‖(μ (n + 1) : ℂ) / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_div]
        have h1 : ‖(μ (n + 1) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 : 1 ≤ ‖((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ := by
          have e : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
          have hre : ((σ : ℂ) + t * I).re = σ := by simp
          rw [e, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), hre]
          exact Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 n) hσ
        exact div_le_one_of_le₀ (h1.trans h2) (by positivity)
    _ = X := by simp

lemma differentiable_dir (N : ℕ) : Differentiable ℂ (dir N) := by
  intro s
  unfold dir
  refine DifferentiableAt.fun_sum fun n _ => ?_
  have hb : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine (differentiableAt_const _).div ((differentiableAt_id).const_cpow (Or.inl hb)) ?_
  rw [Ne, cpow_eq_zero_iff]; tauto

lemma continuous_dirMoll (N X : ℕ) (σ : ℝ) :
    Continuous fun u : ℝ => ‖dir N ((σ : ℂ) + u * I) * moll X ((σ : ℂ) + u * I) - 1‖ ^ 2 := by
  have h1 : Continuous fun u : ℝ => (σ : ℂ) + u * I := by fun_prop
  have h2 : Continuous fun s : ℂ => dir N s * moll X s - 1 :=
    ((differentiable_dir N).mul (differentiable_moll X)).continuous.sub continuous_const
  exact (h2.comp h1).norm.pow 2

/-- **Pointwise bound for `f_X` on a vertical line.** -/
theorem norm_fN_sq_le {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N) {σ' u : ℝ} (hσ : 1 / 2 ≤ σ')
    (hσ' : σ' ≤ 11) (hu : 0 < u) (huN : u ≤ N) (hNu : (N : ℝ) ≤ u ^ 2) :
    ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 +
        6 * (X : ℝ) ^ 2 * ((N : ℝ) / u ^ 2 + 1 / (N : ℝ) +
          (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2) := by
  set s : ℂ := (σ' : ℂ) + u * I with hs
  have hsre : s.re = σ' := by simp [hs]
  have hN0 : 0 < N := hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hσ0 : 0 < σ' := by linarith
  set B : ℂ := (-((N : ℂ) ^ (1 - s))) / (1 - s) with hBdef
  set Cc : ℂ := (-((N : ℂ) ^ (-s))) / 2 with hCdef
  set D : ℂ := s * tailFn N σ' u with hDdef
  set M : ℂ := moll X s with hM
  have hz : riemannZeta s = dir N s + B + Cc + D := zeta_split hσ0 hu.ne' hN0
  have hf : fN X s = (dir N s * M - 1) + (B + Cc + D) * M := by
    simp only [fN, hz, hM]; ring
  have hMle : ‖M‖ ≤ X := norm_moll_le X hσ0.le u
  have hB : ‖B‖ ^ 2 ≤ (N : ℝ) / u ^ 2 := by
    rw [hBdef, norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN0]
    have h1s : u ≤ ‖1 - s‖ := by
      have := Complex.abs_im_le_norm (1 - s)
      simp [hs] at this
      rwa [abs_of_pos hu] at this
    have hre1 : (1 - s).re = 1 - σ' := by simp [hs]
    rw [hre1, div_pow]
    have hpow : ((N : ℝ) ^ (1 - σ')) ^ 2 ≤ N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
      calc (N : ℝ) ^ ((1 - σ') * ((2 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
        _ = N := Real.rpow_one _
    have hu2 : u ^ 2 ≤ ‖1 - s‖ ^ 2 := by gcongr
    calc ((N : ℝ) ^ (1 - σ')) ^ 2 / ‖1 - s‖ ^ 2 ≤ (N : ℝ) / ‖1 - s‖ ^ 2 := by gcongr
      _ ≤ (N : ℝ) / u ^ 2 := by gcongr
  have hC : ‖Cc‖ ^ 2 ≤ 1 / (N : ℝ) := by
    rw [hCdef, norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hN0]
    have hre : (-s).re = -σ' := by simp [hs]
    rw [hre, show ‖(2 : ℂ)‖ = 2 by simp, div_pow]
    have hp : ((N : ℝ) ^ (-σ')) ^ 2 ≤ (N : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    rw [Real.rpow_neg_one] at hp
    have h0 : 0 ≤ ((N : ℝ) ^ (-σ')) ^ 2 := by positivity
    rw [one_div]
    nlinarith
  have hD : ‖D‖ ^ 2 ≤ (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2 := by
    rw [hDdef, norm_mul, mul_pow]
    gcongr
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre]
    simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
    have h1 : σ' * σ' ≤ 121 := by nlinarith
    have h2 : u * u ≤ (N : ℝ) ^ 2 := by nlinarith
    linarith
  have hBCD : ‖B + Cc + D‖ ^ 2 ≤ 3 * (‖B‖ ^ 2 + ‖Cc‖ ^ 2 + ‖D‖ ^ 2) := by
    have h : ‖B + Cc + D‖ ≤ ‖B‖ + ‖Cc‖ + ‖D‖ := norm_add₃_le
    have h0 : 0 ≤ ‖B + Cc + D‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖B‖ - ‖Cc‖), sq_nonneg (‖B‖ - ‖D‖), sq_nonneg (‖Cc‖ - ‖D‖),
      norm_nonneg B, norm_nonneg Cc, norm_nonneg D]
  have hsum : ‖fN X s‖ ^ 2 ≤ 2 * ‖dir N s * M - 1‖ ^ 2 + 2 * (‖B + Cc + D‖ ^ 2 * ‖M‖ ^ 2) := by
    rw [hf]
    have h : ‖(dir N s * M - 1) + (B + Cc + D) * M‖ ≤ ‖dir N s * M - 1‖ + ‖B + Cc + D‖ * ‖M‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    have h0 : 0 ≤ ‖(dir N s * M - 1) + (B + Cc + D) * M‖ := norm_nonneg _
    have h1 : 0 ≤ ‖B + Cc + D‖ * ‖M‖ := by positivity
    nlinarith [sq_nonneg (‖dir N s * M - 1‖ - ‖B + Cc + D‖ * ‖M‖), norm_nonneg (dir N s * M - 1)]
  have hM2 : ‖M‖ ^ 2 ≤ (X : ℝ) ^ 2 := by gcongr
  have hBCD' : ‖B + Cc + D‖ ^ 2 ≤ 3 * ((N : ℝ) / u ^ 2 + 1 / (N : ℝ) +
      (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2) := by linarith
  have hprod : ‖B + Cc + D‖ ^ 2 * ‖M‖ ^ 2 ≤ 3 * ((N : ℝ) / u ^ 2 + 1 / (N : ℝ) +
      (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2) * (X : ℝ) ^ 2 :=
    mul_le_mul hBCD' hM2 (by positivity) (by positivity)
  linarith

/-- `∑_{n<L} (n+1)^{−θ} ≤ L^{1−θ}/(1 − θ)` for `0 < θ < 1`. -/
lemma sum_rpow_neg_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (L : ℕ) :
    ∑ n ∈ Finset.range L, ((n : ℝ) + 1) ^ (-θ) ≤ (L : ℝ) ^ (1 - θ) / (1 - θ) := by
  have hp : 0 < 1 - θ := by linarith
  induction L with
  | zero => simp [Real.zero_rpow hp.ne']
  | succ L ih =>
    rw [Finset.sum_range_succ]
    set x : ℝ := (L : ℝ) + 1 with hxdef
    have hx : 0 < x := by positivity
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hcast : ((L + 1 : ℕ) : ℝ) = x := by push_cast; rfl
    rw [hcast]
    have hbern := rpow_one_add_le_one_add_mul_self (s := -1 / x)
      (by rw [neg_div, neg_le_neg_iff, div_le_one hx]; linarith) hp.le (by linarith : 1 - θ ≤ 1)
    have hs : (1 : ℝ) + -1 / x = (L : ℝ) / x := by
      field_simp; rw [hxdef]; ring
    rw [hs, Real.div_rpow hL hx.le] at hbern
    have hxp : 0 < x ^ (1 - θ) := Real.rpow_pos_of_pos hx _
    have hneg : x ^ (-θ) = x ^ (1 - θ) / x := by
      rw [← Real.rpow_sub_one hx.ne']; congr 1; ring
    have key : (L : ℝ) ^ (1 - θ) ≤ x ^ (1 - θ) - (1 - θ) * x ^ (-θ) := by
      rw [div_le_iff₀ hxp] at hbern
      rw [hneg]
      have : (1 + (1 - θ) * (-1 / x)) * x ^ (1 - θ) = x ^ (1 - θ) - (1 - θ) * (x ^ (1 - θ) / x) := by
        field_simp; ring
      linarith
    calc ∑ n ∈ Finset.range L, ((n : ℝ) + 1) ^ (-θ) + x ^ (-θ)
        ≤ (L : ℝ) ^ (1 - θ) / (1 - θ) + x ^ (-θ) := by linarith
      _ ≤ x ^ (1 - θ) / (1 - θ) := by
        rw [div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]
        linarith

/-- The majorant `g(n) = C² (n+1)^{−θ−1}` of `|c_n|² (n+1)^{−2σ'}`. -/
def gMaj (C θ : ℝ) (n : ℕ) : ℝ := C ^ 2 * ((n : ℝ) + 1) ^ (-θ - 1)

lemma summable_gMaj (C : ℝ) {θ : ℝ} (hθ : 0 < θ) : Summable (gMaj C θ) := by
  have := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < θ + 1))
  have h' := (summable_nat_add_iff 1).mpr this
  refine (h'.mul_left (C ^ 2)).congr fun n => ?_
  simp only [gMaj]
  push_cast
  rw [← Real.rpow_neg (by positivity)]
  congr 2; ring

lemma gMaj_nonneg (C θ : ℝ) (n : ℕ) : 0 ≤ gMaj C θ n := by
  unfold gMaj; positivity

/-- **The coefficient bound**: `|c_n|² (n+1)^{−2σ'} ≤ g(n)` for `n ≥ X`, and `= 0` for `n < X`. -/
lemma cf_term_le {C θ σ' : ℝ} (hθ : 0 < θ) (hσ : 1 / 2 + θ ≤ σ')
    (hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2))
    {N X : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N) (n : ℕ) :
    ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) ≤ if X ≤ n then gMaj C θ n else 0 := by
  split_ifs with hn
  · have hn0 : 0 < n := by omega
    have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hd := hC (n + 1) (Nat.succ_ne_zero n)
    push_cast at hd
    have hcf := norm_cf_le (N := N) (X := X) hn0.ne'
    have hsig0 : (0 : ℝ) ≤ (ArithmeticFunction.sigma 0 (n + 1) : ℝ) := Nat.cast_nonneg _
    have hsq : ‖cf N X n‖ ^ 2 ≤ C ^ 2 * ((n : ℝ) + 1) ^ θ := by
      have h1 : ‖cf N X n‖ ^ 2 ≤ (C * ((n : ℝ) + 1) ^ (θ / 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcf.trans hd) 2
      have h2 : (C * ((n : ℝ) + 1) ^ (θ / 2)) ^ 2 = C ^ 2 * ((n : ℝ) + 1) ^ θ := by
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) + 1) ^ (θ / 2)), ← Real.rpow_mul hx0.le]
        congr 2; push_cast; ring
      linarith
    have hexp : ((n : ℝ) + 1) ^ (-(2 * σ')) ≤ ((n : ℝ) + 1) ^ (-1 - 2 * θ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hprod : ((n : ℝ) + 1) ^ θ * ((n : ℝ) + 1) ^ (-1 - 2 * θ) = ((n : ℝ) + 1) ^ (-θ - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    unfold gMaj
    calc ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ'))
        ≤ C ^ 2 * ((n : ℝ) + 1) ^ θ * ((n : ℝ) + 1) ^ (-1 - 2 * θ) :=
          mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = C ^ 2 * ((n : ℝ) + 1) ^ (-θ - 1) := by rw [mul_assoc, hprod]
  · rw [cf_eq_zero_of_lt hXN (by omega)]; simp

/-- **Mean square of `D_N M_X − 1`** on `Re s = σ' ≥ 1/2 + θ`. -/
theorem integral_dirMoll_le {C θ σ' : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 1 / 2 + θ ≤ σ')
    (hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2))
    {N X : ℕ} (hX : 1 ≤ X) (hXN : X ≤ N) {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
      (b - a) * ∑' k : ℕ, gMaj C θ (k + X) +
        52 * C ^ 2 * (((N * X : ℕ) : ℝ) ^ (1 - θ) / (1 - θ)) := by
  have hN : 1 ≤ N := hX.trans hXN
  have hfun : ∀ u : ℝ, dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1 =
      ∑ n ∈ Finset.range (N * X), cf N X n / ((n : ℂ) + 1) ^ ((σ' : ℂ) + u * I) :=
    fun u => dir_mul_moll_sub_one hN hX _
  simp_rw [hfun]
  refine (integral_norm_sq_coeff_le' σ' (N * X) (cf N X) (a := a) (b := b)).trans ?_
  set L := N * X
  have hterm := cf_term_le hθ hσ hC hX hXN
  -- the diagonal
  have hsumg : Summable fun k : ℕ => gMaj C θ (k + X) :=
    (summable_nat_add_iff X).mpr (summable_gMaj C hθ)
  have hdiag : ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) ≤
      ∑' k : ℕ, gMaj C θ (k + X) := by
    calc ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ'))
        ≤ ∑ n ∈ Finset.range L, (if X ≤ n then gMaj C θ n else 0) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ ≤ ∑ n ∈ Finset.range (X + L), (if X ≤ n then gMaj C θ n else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
          intro n _ _
          split_ifs
          · exact gMaj_nonneg _ _ _
          · exact le_rfl
      _ = ∑ k ∈ Finset.range L, gMaj C θ (k + X) := by
          rw [Finset.sum_range_add]
          have h0 : ∑ n ∈ Finset.range X, (if X ≤ n then gMaj C θ n else 0) = 0 :=
            Finset.sum_eq_zero fun n hn => by
              rw [if_neg (by simp only [Finset.mem_range] at hn; omega)]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [if_pos (by omega), add_comm]
      _ ≤ ∑' k : ℕ, gMaj C θ (k + X) :=
          hsumg.sum_le_tsum _ fun k _ => gMaj_nonneg _ _ _
  -- the off-diagonal
  have hoff : ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2) ≤
      2 * C ^ 2 * ((L : ℝ) ^ (1 - θ) / (1 - θ)) := by
    calc ∑ n ∈ Finset.range L, ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2)
        ≤ ∑ n ∈ Finset.range L, 2 * C ^ 2 * ((n : ℝ) + 1) ^ (-θ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hg : gMaj C θ n * ((n : ℝ) + 2) ≤ 2 * C ^ 2 * ((n : ℝ) + 1) ^ (-θ) := by
            have he : ((n : ℝ) + 1) ^ (-θ - 1) = ((n : ℝ) + 1) ^ (-θ) / ((n : ℝ) + 1) :=
              Real.rpow_sub_one hx0.ne' _
            unfold gMaj
            rw [he]
            have hp : 0 ≤ ((n : ℝ) + 1) ^ (-θ) := by positivity
            rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
            have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ 2 := by
              rw [div_le_iff₀ hx0]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
            calc C ^ 2 * (((n : ℝ) + 1) ^ (-θ) * (((n : ℝ) + 2) / ((n : ℝ) + 1)))
                ≤ C ^ 2 * (((n : ℝ) + 1) ^ (-θ) * 2) := by gcongr
              _ = 2 * C ^ 2 * ((n : ℝ) + 1) ^ (-θ) := by ring
          have h1 := hterm n
          have h2 : (if X ≤ n then gMaj C θ n else 0) ≤ gMaj C θ n := by
            split_ifs
            · exact le_rfl
            · exact gMaj_nonneg _ _ _
          calc ‖cf N X n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ')) * ((n : ℝ) + 2)
              ≤ gMaj C θ n * ((n : ℝ) + 2) := by gcongr; exact h1.trans h2
            _ ≤ 2 * C ^ 2 * ((n : ℝ) + 1) ^ (-θ) := hg
      _ = 2 * C ^ 2 * ∑ n ∈ Finset.range L, ((n : ℝ) + 1) ^ (-θ) := by rw [Finset.mul_sum]
      _ ≤ 2 * C ^ 2 * ((L : ℝ) ^ (1 - θ) / (1 - θ)) := by
          gcongr; exact sum_rpow_neg_le hθ hθ1 L
  have hba : 0 ≤ b - a := by linarith
  have := mul_le_mul_of_nonneg_left hdiag hba
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
/-- **The mollified mean square over a window, from any mean-value bound for `D_N M_X − 1`**: if
`∫_a^b |D_N M_X − 1|²(σ' + iu) du ≤ (b − a) tl + K (NX)^{1−θ}` for every `N ≥ X` and `a ≤ b`, with
`0 < θ ≤ 1/2`, `K ≥ 0`, `1 ≤ X ≤ T`, `T ≥ 14` and `1/2 + θ ≤ σ' ≤ 11`, then
`∫_{T−7}^{2T+7} |ζ M_X − 1|²(σ' + iu) du ≤ 2 (T + 14) tl + (2K (3X)^{1−θ} + 9π X²) T^{1−θ} + 6 X² (26 + 121 π/2)`. -/
theorem fN_window_le_gen {θ tl K : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (hK : 0 ≤ K)
    {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT14 : 14 ≤ T) (hTX : (X : ℝ) ≤ T) {σ' : ℝ}
    (hσθ : 1 / 2 + θ ≤ σ') (hσ11 : σ' ≤ 11)
    (hDM : ∀ N : ℕ, X ≤ N → ∀ a b : ℝ, a ≤ b →
      ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
        (b - a) * tl + K * (((N * X : ℕ) : ℝ)) ^ (1 - θ)) :
    ∫ u in (T - 7)..(2 * T + 7), ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ((T + 14) * tl) + (2 * K * (3 * (X : ℝ)) ^ (1 - θ) + 9 * π * (X : ℝ) ^ 2) * T ^ (1 - θ) +
        6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) := by
  have hθ1 : θ < 1 := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set A : ℝ := 2 * K * (3 * (X : ℝ)) ^ (1 - θ) + 9 * π * (X : ℝ) ^ 2 with hA
  set B : ℝ := 6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) with hB
  have hσ' : σ' ∈ Icc σ' 11 := ⟨le_rfl, hσ11⟩
  have hσ0 : 1 / 2 ≤ σ' := by linarith
  -- the Euler–Maclaurin length `N`
  set N : ℕ := ⌈2 * T + 7⌉₊ with hNdef
  have hN1 : 2 * T + 7 ≤ (N : ℝ) := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 3 * T := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * T + 7 by linarith)
    linarith
  have hNpos : (1 : ℝ) ≤ N := by linarith
  have hN : 1 ≤ N := by exact_mod_cast hNpos
  have hXN : X ≤ N := by exact_mod_cast (show (X : ℝ) ≤ N by linarith)
  have hNr : (0 : ℝ) < N := by linarith
  -- pointwise bound on the window
  set a : ℝ := T - 7
  set b : ℝ := 2 * T + 7
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hpt : ∀ u ∈ Icc a b, ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 +
        6 * (X : ℝ) ^ 2 * (13 / T + (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2) := by
    intro u hu
    have hu1 : T - 7 ≤ u := hu.1
    have hu2 : u ≤ 2 * T + 7 := hu.2
    have hu0 : 0 < u := by linarith
    have hT0 : 0 < T := by linarith
    have hNu : (N : ℝ) ≤ u ^ 2 := by nlinarith
    have h := norm_fN_sq_le hX hN hσ0 hσ'.2 hu0 (by linarith) hNu
    have hq : (N : ℝ) / u ^ 2 + 1 / (N : ℝ) ≤ 13 / T := by
      have h1 : (N : ℝ) / u ^ 2 ≤ 12 / T := by
        rw [div_le_div_iff₀ (by positivity) hT0]
        nlinarith
      have h2 : 1 / (N : ℝ) ≤ 1 / T := one_div_le_one_div_of_le hT0 (by linarith)
      have : 12 / T + 1 / T = 13 / T := by ring
      linarith
    have hX2 : 0 ≤ 6 * (X : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq hX2]
  -- integrate
  have hiF : IntervalIntegrable (fun u : ℝ => ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_fN_line X σ' (by simp only [a]; linarith)
  have hiP : IntervalIntegrable (fun u : ℝ =>
      2 * ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2) volume a b :=
    ((continuous_dirMoll N X σ').const_mul 2).intervalIntegrable _ _
  have hiT : IntervalIntegrable (fun u : ℝ =>
      6 * (X : ℝ) ^ 2 * (13 / T + (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2)) volume a b := by
    refine (intervalIntegrable_const.add ?_).const_mul _
    exact ((integrable_norm_sq_tailFn hσ0 hNr).const_mul _).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hiF (hiP.add hiT) hpt
  refine hmono.trans ?_
  have hiTail : IntervalIntegrable (fun u : ℝ => (121 + (N : ℝ) ^ 2) * ‖tailFn N σ' u‖ ^ 2)
      volume a b := ((integrable_norm_sq_tailFn hσ0 hNr).const_mul _).intervalIntegrable
  rw [intervalIntegral.integral_add hiP hiT, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hiTail,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  -- the four pieces
  have IP := hDM N hXN a b hab
  have IT := integral_norm_sq_tail_le hσ0 hNr hab
  have hba : b - a = T + 14 := by simp only [a, b]; ring
  rw [hba] at IP ⊢
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hθp : 0 < 1 - θ := by linarith
  -- `(NX)^{1−θ} ≤ (3X)^{1−θ} T^{1−θ}`
  have hNX : (((N * X : ℕ) : ℝ)) ^ (1 - θ) ≤ (3 * (X : ℝ)) ^ (1 - θ) * T ^ (1 - θ) := by
    rw [← Real.mul_rpow (by positivity) hT0.le]
    push_cast
    exact Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_right hN2 (Nat.cast_nonneg X)).trans_eq (by ring)) hθp.le
  -- `(121 + N²) N^{−2σ'} ≤ 121 + 3 T^{1−θ}`
  have hNt : (121 + (N : ℝ) ^ 2) * (N : ℝ) ^ (-(2 * σ')) ≤ 121 + 3 * T ^ (1 - θ) := by
    have h1 : (N : ℝ) ^ (-(2 * σ')) ≤ (N : ℝ) ^ (-1 - 2 * θ) :=
      Real.rpow_le_rpow_of_exponent_le hNpos (by linarith)
    have h2 : (N : ℝ) ^ (-1 - 2 * θ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hNpos (by linarith)
    have h3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 - 2 * θ) = (N : ℝ) ^ (1 - 2 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hNr]; congr 1; push_cast; ring
    have h4 : (N : ℝ) ^ (1 - 2 * θ) ≤ (3 * T) ^ (1 - 2 * θ) :=
      Real.rpow_le_rpow hNr.le hN2 (by linarith)
    have h5 : (3 * T) ^ (1 - 2 * θ) ≤ 3 * T ^ (1 - θ) := by
      rw [Real.mul_rpow (by norm_num) hT0.le]
      have h6 : (3 : ℝ) ^ (1 - 2 * θ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 - 2 * θ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3
      have h7 : T ^ (1 - 2 * θ) ≤ T ^ (1 - θ) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have h8 : 0 ≤ T ^ (1 - 2 * θ) := by positivity
      nlinarith
    have hNn : 0 ≤ (N : ℝ) ^ (-(2 * σ')) := by positivity
    calc (121 + (N : ℝ) ^ 2) * (N : ℝ) ^ (-(2 * σ'))
        ≤ (121 + (N : ℝ) ^ 2) * (N : ℝ) ^ (-1 - 2 * θ) := by gcongr
      _ = 121 * (N : ℝ) ^ (-1 - 2 * θ) + (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 - 2 * θ) := by ring
      _ ≤ 121 * 1 + 3 * T ^ (1 - θ) := by rw [h3]; nlinarith
      _ = 121 + 3 * T ^ (1 - θ) := by ring
  -- `T^{1−θ} = T · T^{−θ}`
  have hTsplit : T ^ (1 - θ) = T * T ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hT0, Real.rpow_one]
  have hTθ0 : 0 ≤ T ^ (-θ) := by positivity
  have hX2 : 0 ≤ (X : ℝ) ^ 2 := by positivity
  have hπ : 0 < π := Real.pi_pos
  -- assemble
  have hP : 2 * ∫ u in a..b, ‖dir N ((σ' : ℂ) + u * I) * moll X ((σ' : ℂ) + u * I) - 1‖ ^ 2 ≤
      2 * ((T + 14) * tl) + 2 * K * (3 * (X : ℝ)) ^ (1 - θ) * T ^ (1 - θ) := by
    have h52 : K * (((N * X : ℕ) : ℝ)) ^ (1 - θ) ≤ K * ((3 * (X : ℝ)) ^ (1 - θ) * T ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hNX hK
    linarith
  have hTl : 6 * (X : ℝ) ^ 2 * (13 / T * (T + 14) +
      (121 + (N : ℝ) ^ 2) * ∫ u in a..b, ‖tailFn N σ' u‖ ^ 2) ≤
      6 * (X : ℝ) ^ 2 * (26 + (π / 2) * (121 + 3 * T ^ (1 - θ))) := by
    have h13 : 13 / T * (T + 14) ≤ 26 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hT0]; nlinarith
    have hti : (121 + (N : ℝ) ^ 2) * ∫ u in a..b, ‖tailFn N σ' u‖ ^ 2 ≤
        (π / 2) * (121 + 3 * T ^ (1 - θ)) := by
      calc (121 + (N : ℝ) ^ 2) * ∫ u in a..b, ‖tailFn N σ' u‖ ^ 2
          ≤ (121 + (N : ℝ) ^ 2) * (π / 2 * (N : ℝ) ^ (-(2 * σ'))) := by gcongr
        _ = (π / 2) * ((121 + (N : ℝ) ^ 2) * (N : ℝ) ^ (-(2 * σ'))) := by ring
        _ ≤ (π / 2) * (121 + 3 * T ^ (1 - θ)) := by gcongr
    gcongr
  have hsplitA : 2 * K * (3 * (X : ℝ)) ^ (1 - θ) * T ^ (1 - θ) +
      6 * (X : ℝ) ^ 2 * (26 + (π / 2) * (121 + 3 * T ^ (1 - θ))) = A * T ^ (1 - θ) + B := by
    rw [hA, hB]; ring
  linarith [hP, hTl, hsplitA]


/-- **The mollified mean square over a window, with every constant shown**: if `d(n) ≤ C n^{θ/2}`,
`0 < θ ≤ 1/2`, `1 ≤ X ≤ T`, `T ≥ 14` and `1/2 + θ ≤ σ' ≤ 11`, then
`∫_{T−7}^{2T+7} |ζ M_X − 1|²(σ' + iu) du ≤ 2 (T + 14) ∑_{k} g(k + X) + A T^{1−θ} + B` with
`A = 104 C² (3X)^{1−θ}/(1 − θ) + 9π X²` and `B = 6 X² (26 + 121 π/2)`. -/
theorem fN_window_le_of {C θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hC : ∀ n : ℕ, n ≠ 0 → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ (θ / 2))
    {X : ℕ} (hX : 1 ≤ X) {T : ℝ} (hT14 : 14 ≤ T) (hTX : (X : ℝ) ≤ T) {σ' : ℝ}
    (hσθ : 1 / 2 + θ ≤ σ') (hσ11 : σ' ≤ 11) :
    ∫ u in (T - 7)..(2 * T + 7), ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤
      2 * ((T + 14) * ∑' k : ℕ, gMaj C θ (k + X)) +
        (52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 + 9 * π * (X : ℝ) ^ 2) * T ^ (1 - θ) +
        6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) := by
  have hθ1 : θ < 1 := by linarith
  have hθp : 0 < 1 - θ := by linarith
  have h := fN_window_le_gen (tl := ∑' k : ℕ, gMaj C θ (k + X)) (K := 52 * C ^ 2 / (1 - θ)) hθ hθ2
    (by positivity) hX hT14 hTX hσθ hσ11 fun N hXN a b hab => by
      have := integral_dirMoll_le hθ hθ1 hσθ hC hX hXN hab
      calc _ ≤ _ := this
        _ = _ := by field_simp
  have e : 2 * (52 * C ^ 2 / (1 - θ)) * (3 * (X : ℝ)) ^ (1 - θ) =
      52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 := by field_simp
  rwa [e] at h

set_option maxHeartbeats 1000000 in
/-- **The mollified mean square is small in every window**: for `σ₁ > 1/2` and `η > 0`, for every large
`X` there is `T₁` with `∫_{T−7}^{2T+7} |ζ M_X − 1|²(σ' + iu) du ≤ η T` for `T ≥ T₁`, `σ' ∈ [σ₁, 11]`. -/
theorem fN_window_small {σ₁ : ℝ} (h₁ : 1 / 2 < σ₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ σ' ∈ Icc σ₁ 11,
      ∫ u in (T - 7)..(2 * T + 7), ‖fN X ((σ' : ℂ) + u * I)‖ ^ 2 ≤ η * T := by
  set θ : ℝ := min (σ₁ - 1 / 2) (1 / 2) with hθdef
  have hθ : 0 < θ := lt_min (by linarith) (by norm_num)
  have hθ2 : θ ≤ 1 / 2 := min_le_right _ _
  have hθσ : 1 / 2 + θ ≤ σ₁ := by linarith [min_le_left (σ₁ - 1 / 2) (1 / 2)]
  have hθ1 : θ < 1 := by linarith
  obtain ⟨C, hC⟩ := LeanClassics.DivisorBound.sigma_zero_le_rpow (ε := θ / 2) (by positivity)
  have htl : Tendsto (fun X : ℕ => ∑' k : ℕ, gMaj C θ (k + X)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (gMaj C θ)
  have hev : ∀ᶠ X : ℕ in atTop, ∑' k : ℕ, gMaj C θ (k + X) ≤ η / 8 :=
    htl.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev, eventually_ge_atTop 1] with X htlX hX
  set tl : ℝ := ∑' k : ℕ, gMaj C θ (k + X) with htldef
  have htl0 : 0 ≤ tl := tsum_nonneg fun k => gMaj_nonneg _ _ _
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set A : ℝ := 52 * C ^ 2 * ((3 * (X : ℝ)) ^ (1 - θ) / (1 - θ)) * 2 + 9 * π * (X : ℝ) ^ 2 with hA
  set B : ℝ := 6 * (X : ℝ) ^ 2 * (26 + 121 * (π / 2)) with hB
  have hA0 : 0 ≤ A := by
    have : 0 < 1 - θ := by linarith
    positivity
  -- eventually `A T^{1−θ} + B ≤ η T / 2`
  have hlim : Tendsto (fun T : ℝ => T ^ (-θ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hθ
  have hev1 : ∀ᶠ T : ℝ in atTop, A * T ^ (-θ) ≤ η / 4 := by
    have : Tendsto (fun T : ℝ => A * T ^ (-θ)) atTop (𝓝 0) := by
      simpa using hlim.const_mul A
    exact this.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ T : ℝ in atTop, B ≤ η / 4 * T :=
    (tendsto_id.const_mul_atTop (by positivity : 0 < η / 4)).eventually (eventually_ge_atTop B)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨max (max T₂ 14) X, fun T hT σ' hσ' => ?_⟩
  have hT14 : 14 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTX : (X : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hTT₂ : T₂ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  obtain ⟨hA1, hB1⟩ := hT₂ T hTT₂
  have hw := fN_window_le_of hθ hθ2 hC hX hT14 hTX (hθσ.trans hσ'.1) hσ'.2
  rw [← htldef, ← hA, ← hB] at hw
  have hT0 : 0 < T := by linarith
  have hTsplit : T ^ (1 - θ) = T * T ^ (-θ) := by
    rw [sub_eq_add_neg, Real.rpow_add hT0, Real.rpow_one]
  have hfin : 2 * ((T + 14) * tl) ≤ η / 2 * T := by nlinarith
  have hAT : A * T ^ (1 - θ) ≤ η / 4 * T := by
    rw [hTsplit]
    have := mul_le_mul_of_nonneg_left hA1 hT0.le
    nlinarith
  linarith

end LeanClassics.Carlson
