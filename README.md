# The second and fourth moments of ζ on the critical line (Hardy–Littlewood 1918, Ingham 1926), in Lean 4, with Ramanujan's ∑ d(n)²

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-11-27.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic, and,
> for the first reduction step of the fourth moment, another AI coding agent), under the author's direction. The
> results are listed only because the Lean kernel checks them here and `#print axioms` shows nothing beyond Lean's
> three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## The theorems

```lean
-- moment k T = 1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)
theorem RiemannZetaMoments.moment_isEquiv₁ : moment 1 ~[atTop] fun T ↦ T.log
theorem RiemannZetaMoments.moment_isEquiv₂ : moment 2 ~[atTop] fun T ↦ (1 / (2 * π ^ 2)) * T.log ^ 4
```

Hardy and Littlewood (1918): (1/T) ∫₀ᵀ |ζ(1/2 + it)|² dt ∼ log T. Ingham (1926):
(1/T) ∫₀ᵀ |ζ(1/2 + it)|⁴ dt ∼ (1/(2π²)) (log T)⁴. No hypothesis: no RH, no GRH.

The definition `moment` and both statements are, token for token, those of google-deepmind/formal-conjectures
(`FormalConjectures/Paper/RiemannZetaMoments.lean`, commit `ea8e3e19`, where both proofs are `sorry`).
formal-conjectures is on another Lean toolchain, so the text is copied (Apache-2.0, see `NOTICE`).

The fourth moment goes through dyadic blocks ∫_X^{2X}, a smoothed approximate functional equation for ζ² with a
Gaussian Mellin weight, the divisor-sum asymptotic ∑_{n≤N} d(n)²/n ∼ (log N)⁴/(4π²), a mean value theorem for
Dirichlet polynomials, and a bound on the cross term. The sharper error terms (Heath-Brown's T P₄(log T) + O(T^{7/8+ε}))
are **not** proved here. The mathematics is Hardy–Littlewood's and Ingham's; the formal proofs are ours.

Also proved, with no hypotheses: Ramanujan's (1916) main term ∑_{n≤N} d(n)² ∼ N (log N)³/π²
(`RamanujanSq.sum_sigma_zero_sq_isEquiv`, with an O(N log² N) error, not Wilson's O(N^{1/2+ε})), and corollaries
of the fourth moment in `ZetaMomentsFC.FourthCor` (the integral and dyadic forms of Ingham's asymptotic, bounds on
the measure of large values of |ζ(1/2+it)|, the existence of large values, and the convexity bound
∫₀ᵀ |ζ(1/2+it)|³ dt ≪ T (log T)^{5/2}; Heap, Radziwiłł, and Soundararajan established unconditional upper bounds of order T (log T)^{k²} for 0 ≤ k ≤ 2, including k = 3/2 giving T (log T)^{9/4}; the T (log T)^{5/2} bound proved here is the convexity bound obtained from our formalized second and fourth moments).

This package supersedes [rh-lab-zeta-second-moment](https://github.com/ChironTheCentaur/rh-lab-zeta-second-moment),
which has the second moment alone.

## Other Lean proofs we know of (GitHub code search, 2026-11-27)

| statement | other Lean work | here |
|---|---|---|
| `moment_isEquiv₁` | none found besides formal-conjectures' `sorry` | formal-conjectures' text, proved |
| `moment_isEquiv₂` | none found; TauCetiProject/TauCetiRoadmap states a fourth-moment asymptotic with proof `sorry` | formal-conjectures' text, proved |
| ∑ d(n)² ∼ N (log N)³/π² | TomasOrtega/Sidon proves the upper bound ∑ d(n)² ≤ N H_N⁴ only; bjbraams/lean-DLMF has other divisor sums, not this one | the asymptotic main term |

"None found" is a search result with the limits of GitHub code search (default branches only), not proof that
nothing exists.

## What is in the package

The import closure, 185 modules (64488 lines of Lean) under their original module names. Every file
starts with a header naming its source. `Zeta23/` is a subset of Anthropic's zeta-23-lean (Apache-2.0,
`LICENSE.zeta23`, `NOTICE.zeta23`), ported to Lean v4.35.0. Only Mathlib (pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`) is fetched at
build time.

Source commit: `988708cc11121fb569f9f576e88db2c42031343c` in the author's research repository: the commit whose checks passed, merged
unchanged into that repository's main branch.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 35 `#print axioms` lines (the two moments, Ramanujan's sum, the corollaries and the lemmas named in their proofs). PASS
  needs every one to report only standard axioms, and the set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/ZetaMomentsFCPlant.lean` and `controls/FourthCorPlant.lean`: eleven false variants (wrong constant, wrong
  power of log, the k = 1 proof reused for k = 2, wrong corollary constants) that must fail at exactly the expected
  lines, beside the true statements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

Statement fidelity against formal-conjectures itself (needs a clone of it):

```
git clone https://github.com/google-deepmind/formal-conjectures FC
git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8
python3 -I controls/zeta_moments_fc_fidelity.py FC --self-test
```
