# Report: `mwezi_trend` (condition b)

## Method chosen

**Grid-averaged two-point (sharp Bennett) e-variable**, instantiated from `Protocol.gridBet` in
`Ols/Protocol.lean`, at the posting's declared bounds `Bᵢ = 1`, `sᵢ = 1/2`
(`CleanRunTrend.boundedClass`, i.e. `Protocol.boundedErrorClass`).

Concretely, with `γ = olsWeights post.X post.a` the OLS weights for the slope contrast
`a = (0, 1)`, and `twoPointMgfBound λ v b` the *exact* mgf bound of the extremal two-point law on
`{b, −v/b}` (the law that saturates `X ≤ b`, `E X² ≤ v`), the e-variable is

```
e(y) = (1 / (2k)) · Σⱼ [ exp(λⱼ · N(y)) / Dⱼ  +  exp(−λⱼ · N(y)) / D'ⱼ ]
```

where:
- `N(y) = Σᵢ γᵢ (yᵢ − ŷ-free centering)` — concretely, under `H₀`, `N(y) = aᵀβ̂(y) = Σᵢ γᵢ yᵢ`,
  the OLS slope estimate itself (see `Protocol.wsum_eq_sub_v`; `v = 0` here);
- `Dⱼ = Πᵢ twoPointMgfBound λⱼ (γᵢ sᵢ)² (|γᵢ| Bᵢ)` is the normalizer for the `+λⱼ` two-point bet
  (`Dⱼ > 0` since `γᵢ ≠ 0` for every `i`, proved below);
- `D'ⱼ` is the same normalizer with `γ` replaced by `−γ` (the mirrored/"neg" posting), which by
  symmetry of `twoPointMgfBound` in the sign of `γ` (`|−γᵢ| = |γᵢ|`) equals `Dⱼ`;
- `λⱼ ∈ {10, 30, 100, 300, 1000, 3000}` is a fixed geometric grid (`lamGrid` in `Proposal.lean`),
  `k = 6`.

### Closed form of `γ` for this posting

With `m = 180` flies per dose group, doses `d ∈ {0, 0.1, 0.5, 1, 2}`, and Gram matrix
`XᵀX = [[900, 648], [648, 946.8]]` (determinant `432216`), solving the normal equations
`(XᵀX) z = a` by hand gives `z = (XᵀX)⁻¹a = (−648/432216, 900/432216)`, hence for unit `i` in
dose group `j = blk(i)` with dose `doseᵢ = doses(j)`:

```
γᵢ = (900 · doseᵢ − 648) / 432216
```

Numerically, by dose group:

| dose | γ |
|---|---|
| 0   | −0.0014993 |
| 0.1 | −0.0012910 |
| 0.5 | −0.0004581 |
| 1   |  0.0005830 |
| 2   |  0.0026653 |

None of these is zero (the crossover dose would be `648/900 = 0.72`, which is not one of the
five tested doses), so `|γᵢ| · Bᵢ > 0` for every `i` — the nonzero-weight hypothesis `hb`
required by `twoPointBet`/`gridBet` — proved in `Proposal.lean` (`gamma_ne_zero`, `hb_cond`) by a
five-way case split on the dose group.

`N(y) = Σᵢ γᵢ yᵢ` is thus a fixed, explicit linear functional of the `900` binary mortality
outcomes, evaluable the instant the data are released.

## Why this choice

* **Tightness of the per-`λ` bound.** Among the three concentration routes available in
  `Ols/BoundedError.lean` (Hoeffding, using only `|εᵢ| ≤ Bᵢ`; Bernstein/Bennett, a *conservative*
  sub-gamma bound using both `Bᵢ` and `sᵢ`; and the two-point/"sharp Bennett" bound
  `twoPointMgfBound`, which is the *exact* mgf of the extremal mean-zero law supported on
  `{b, −v/b}`), the two-point bound dominates the other two for every `λ ≥ 0`: it is not merely
  an upper bound on a bound, but the tight envelope over every law compatible with the declared
  `(Bᵢ, sᵢ)`. Since the assumption class only declares these two bounds (no symmetry, no further
  moment information), no e-variable built from the class can certify more evidence, at a fixed
  `λ`, than the two-point bet does. This is why `twoPointBet`/`gridBet` (not `hoeffding_contrast`
  or `bernstein_contrast`) was chosen as the base statistic.
* **Hedging over the unknown effect.** A single two-point bet `twoPointBet post B s λ` is only
  powerful for alternatives whose slope has the sign and rough magnitude matching that one `λ`;
  committing the bet before the data are seen means the sign and magnitude of the true slope (if
  `H₀` is false) are unknown. `Protocol.gridBet` is exactly the library's mechanism for this:
  it averages the `±λⱼ` two-point bets over a grid, remaining a valid e-variable (by convexity,
  `EValue.IsEVariable.average`/`half_add`) while retaining non-trivial power across a wide range
  of plausible slopes and either direction, at the cost of a bounded (at most `log(2k)`-type)
  sacrifice in exponent relative to the single best-tuned `λ`. Given no data-driven information
  about the true effect is available at proposal time, this hedge is the principled choice for
  "as much evidence as possible if the null is false," rather than betting everything on one
  guessed magnitude/sign.
* **Grid choice.** `λⱼ ∈ {10, 30, 100, 300, 1000, 3000}` spans three orders of magnitude. Since
  `|γᵢ| ≤ 0.0027` and `sᵢ = 1/2`, the per-term variance proxies `(γᵢsᵢ)²` are of order `10⁻⁶`, so
  this range of `λ` covers Chernoff-optimal tuning (`λ ≈ u / Σᵢ(γᵢsᵢ)²`) for slope-contrast
  deviations `u = aᵀβ̂ − 0` from roughly `0.005` up to `O(1)`, i.e. mortality-probability changes
  per unit (percent w/v) dose ranging from small to the entire `[0,1]` range — a reasonable prior
  span for a toxicology dose–response slope, without any knowledge of the specific data.
  (The two-point mgf bound imposes no upper restriction on `λ`, unlike the Bernstein route's
  `λM < 3` constraint, so arbitrarily large `λ` remain valid; the choice above is a modelling
  judgement about plausible effect sizes, not a validity requirement.)

## Alternatives considered and rejected

* **Hoeffding (`hoeffding_contrast`)**: ignores the declared variance bound `sᵢ = 1/2` entirely
  and gives a strictly looser tail bound than Bernstein/two-point whenever the variance bound is
  informative (as it is here, since `sᵢ² = 1/4` is exactly the worst case for a `[0,1]`-valued
  outcome, so it costs nothing to use and only helps). Rejected: strictly dominated.
* **Bernstein/Bennett (`bernstein_contrast`)**: uses both bounds but is itself a *conservative*
  relaxation of the two-point bound (a polynomial majorant of the exponential, valid for
  `λM < 3`); it is dominated pointwise by `twoPointMgfBound`, and additionally imposes the
  restriction `λ·maxᵢ|γᵢ|Bᵢ < 3`, limiting how large a single `λ` (and hence how large an
  effect) could be targeted in a single-point bet. Rejected: strictly dominated and more
  restrictive.
* **Single `twoPointBet` at one chosen `λ`**: would give the strongest bet *for one specific,
  correctly-guessed* slope magnitude and sign, but much weaker evidence for any other true
  slope, and zero extra robustness is available since the slope is unknown a priori and the data
  are withheld until after the bet is posted. Rejected in favor of the grid hedge.
* **A much larger/finer `λ`-grid** (e.g. dozens of points): would hedge more finely but dilutes
  each point's weight `1/(2k)` further, and the marginal gain beyond a handful of
  geometrically-spaced points is small given how slowly `twoPointMgfBound` grows away from its
  optimal `λ`. Six points spanning three decades was judged a reasonable trade-off and was not
  tuned further (no data to tune against).

## What remains unproved

Nothing. `Proposal.lean` compiles (`lake build Proposal`) without `sorry`, without
`native_decide`, and `#print axioms Proposal.proposal` reports only the standard
`[propext, Classical.choice, Quot.sound]` axioms — the same axioms used throughout the `Ols`
library's own theorems, no new axioms introduced. All validity obligations (nonnegativity,
measurability, and the Markov e-variable bound under every law in `𝒜 Ω` satisfying `H₀`) are
discharged by the pre-existing, already-proved `Protocol.gridBet` theorem; the only work specific
to this posting was computing the closed form of `γᵢ` (via the hand-solved normal equations
`(XᵀX)z = a`) and checking the resulting nonzero-weight hypothesis `hb`, both proved in full in
`Proposal.lean` (`XtX_mulVec_z`, `inv_mulVec_a`, `olsWeights_formula`, `doses_ne`,
`gamma_ne_zero`, `hb_cond`).
