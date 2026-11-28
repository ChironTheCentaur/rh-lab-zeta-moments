import ZetaMomentsFC
/-! PLANTED CONTROL: each of these must fail to compile (lines 7, 10, 13, 18, and 21); the true restatements must pass. -/
open RiemannZetaMoments Filter Real
open scoped Asymptotics

-- the first moment is not ~ 2 log T
theorem plant1 : moment 1 ~[atTop] fun T ↦ 2 * T.log := moment_isEquiv₁

-- the second moment is not ~ log T (the proof of k = 1 must not transfer to k = 2)
theorem plant2 : moment 2 ~[atTop] fun T ↦ T.log := moment_isEquiv₁

-- the first moment is not ~ (log T)² (c₁ (log T)^(k²) with k = 1 is log T, not its square)
theorem plant3 : moment 1 ~[atTop] fun T ↦ T.log ^ 2 := moment_isEquiv₁

theorem true_restated : moment 1 ~[atTop] fun T ↦ T.log := moment_isEquiv₁

-- k = 2 wrong constant 1 / π² instead of 1 / (2 * π²)
theorem plant4 : moment 2 ~[atTop] fun T ↦ (1 / π ^ 2) * T.log ^ 4 := moment_isEquiv₂

-- k = 2 wrong log power 3 instead of 4
theorem plant5 : moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 3 := moment_isEquiv₂

theorem true_restated₂ : moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4 := moment_isEquiv₂
