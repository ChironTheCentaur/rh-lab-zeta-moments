import ZetaMomentsFC
/-! PLANTED CONTROL: errors at exactly lines 13, 21, 29, 35, 41, 45 (one per plant); the true restatements must pass. -/
open Complex Filter Real MeasureTheory Set ZetaMomentsFC.FourthCor RamanujanSq
open scoped Asymptotics

-- upper bound with a constant below Ingham's 1/(2π²) cannot come from the 1/π² theorem
theorem true1 : ∀ᶠ T : ℝ in atTop, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ≤
    T * Real.log T ^ 4 / π ^ 2 :=
  integral_fourth_bounds.mono fun _ h => h.2

-- wrong constant: 1/(4π²) is the LOWER bound's constant
theorem plant1 : ∀ᶠ T : ℝ in atTop, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 4 ≤
    T * Real.log T ^ 4 / (4 * π ^ 2) := integral_fourth_bounds.mono fun _ h => h.2

theorem true2 : ∀ᶠ T : ℝ in atTop, ∀ V : ℝ, 0 < V →
    volume.real {t | t ∈ Ioc 0 T ∧ V ≤ ‖riemannZeta (1 / 2 + I * t)‖} ≤
      T * Real.log T ^ 4 / (π ^ 2 * V ^ 4) := volume_large_values_le
-- wrong power of V
theorem plant2 : ∀ᶠ T : ℝ in atTop, ∀ V : ℝ, 0 < V →
    volume.real {t | t ∈ Ioc 0 T ∧ V ≤ ‖riemannZeta (1 / 2 + I * t)‖} ≤
      T * Real.log T ^ 4 / (π ^ 2 * V ^ 5) := volume_large_values_le

theorem true3 : ∀ᶠ T : ℝ in atTop, π ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2 * (T / Real.log T ^ 2) ≤
    volume.real {t | t ∈ Ioc 0 T ∧ (1 / 2 : ℝ) * Real.log T ≤ ‖riemannZeta (1 / 2 + I * t)‖ ^ 2} :=
  volume_large_sq_ge (by norm_num) (by norm_num)
-- θ = 1 is excluded
theorem plant3 : ∀ᶠ T : ℝ in atTop, π ^ 2 * (1 - (1 : ℝ)) ^ 2 * (T / Real.log T ^ 2) ≤
    volume.real {t | t ∈ Ioc 0 T ∧ (1 : ℝ) * Real.log T ≤ ‖riemannZeta (1 / 2 + I * t)‖ ^ 2} :=
  volume_large_sq_ge (by norm_num) (by norm_num)

theorem true4 : ∀ᶠ T : ℝ in atTop, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 3 ≤
    T * Real.log T ^ ((5 : ℝ) / 2) := integral_third_le
-- wrong exponent 9/4 (the conjectured sharp one)
theorem plant4 : ∀ᶠ T : ℝ in atTop, ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ 3 ≤
    T * Real.log T ^ ((9 : ℝ) / 4) := integral_third_le

theorem true5 : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) ~[atTop]
    fun N : ℕ => (1 / π ^ 2) * N * Real.log N ^ 3 := sum_sigma_zero_sq_isEquiv
-- wrong constant 6/π² (the squarefree density)
theorem plant5 : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) ~[atTop]
    fun N : ℕ => (6 / π ^ 2) * N * Real.log N ^ 3 := sum_sigma_zero_sq_isEquiv

-- wrong log power 4 in the harmonic divisor sum's companion
theorem plant6 : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2) ~[atTop]
    fun N : ℕ => (1 / π ^ 2) * N * Real.log N ^ 4 := sum_sigma_zero_sq_isEquiv
