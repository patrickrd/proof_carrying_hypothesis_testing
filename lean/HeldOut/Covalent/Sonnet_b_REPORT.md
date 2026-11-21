# Report: `covalent` posting (condition (b))

## Method chosen

The posting's assumption class is exactly `Protocol.boundedErrorClass B1 sHalf` with `Bᵢ = 1`,
`sᵢ = 1/2` for all `i = 1,…,1611`: independent outcomes, `|Yᵢ − E Yᵢ| ≤ 1`, `Var Yᵢ ≤ 1/4`
(satisfied in particular by any `{0,1}`-valued outcome, which is the actual data type here —
first-pass intubation success).

For this class, `Ols/BoundedError.lean` proves that the *sharp* exponential e-variable at a
fixed tilt `λ ≥ 0` is

```
e_λ(y) = exp(λ·(aᵀβ̂(y) − v)) / ∏ᵢ G(λ, (γᵢ sᵢ)², |γᵢ| Bᵢ)
```
(`Protocol.twoPointBet`), where `γ = olsWeights post.X post.a` are the OLS contrast weights and
`G(λ, v, b) = (b/(b+v/b))·exp(−λv/b) + ((v/b)/(b+v/b))·exp(λb)` is the moment-generating
function of the two-point law on `{b, −v/b}` (`twoPointMgfBound`). This bound is *exact*, not a
further relaxation: among all mean-zero laws supported on `(−∞, b]` with second moment `≤ v`,
the two-point law on `{b, −v/b}` is the unique mgf maximiser (`two_point_mgf_le`), so `G` is the
tightest possible normaliser compatible with the declared assumptions alone — it strictly
dominates the Hoeffding bound (`hoeffding_tail`, which only uses the error bound, not the
variance bound) and the Bernstein/Chernoff bound (`bernstein_tail`, which uses both but via a
Taylor relaxation of the mgf and a sub‑optimal Chernoff parameter choice restricted to
`λM < 3`). So for any single, fixed tilt `λ`, `twoPointBet` is the e-variable that extracts the
most evidence the declared assumptions allow.

The remaining design freedom is the choice of `λ` (and its sign). `λ` plays the role of a
pre-committed effect size to bet on: the Gaussian/Cramér heuristic for the growth-optimal tilt
against a true mean shift `δ` is `λ ≈ δ / σ²`, with `σ² = ∑ᵢ (γᵢ sᵢ)²` the (bound on the)
variance of the weighted contrast. Since the data — and hence the true `δ`, including its sign —
are withheld, no single `λ` can be defended as "the" optimal choice. I therefore used
`Protocol.gridBet`: the equal-weight average, over a grid of `λⱼ ≥ 0`, of the two mirrored bets
`twoPointBet` at `+λⱼ` and at `−λⱼ` (via `post.neg`, i.e. betting on `aᵀβ⋆ < v` as well as
`aᵀβ⋆ > v`). Averages of valid e-variables are valid e-variables regardless of dependence
(`EValue.IsEVariable.average`), so this keeps the exact same validity guarantee while hedging
against both the unknown sign and the unknown magnitude of the effect: whichever `λⱼ` (up to a
factor of ~2, the grid spacing) is closest to the true growth-optimal tilt dominates the
average, so the loss relative to the (unavailable) oracle choice of `λ` and sign is bounded.

### Alternatives considered and rejected

* **Hoeffding (`hoeffding_contrast`/an e-variable built from it)**: ignores the declared variance
  bound `sᵢ ≤ 1/2`, giving a strictly looser (hence weaker-evidence) bound than the two-point/
  Bernstein bounds whenever `sᵢ < Bᵢ`, as is the case here (`1/2 < 1`).
* **Bernstein/Bennett Chernoff bound (`bernstein_contrast`)**: uses the variance bound, but
  relaxes the mgf itself via a Taylor-type inequality and restricts `λ < 3/M`; it is dominated
  pointwise by the exact two-point bound `G`, which has no restriction on `λ` and is used instead.
* **A single fixed-`λ` `twoPointBet`**: would require committing in advance to one effect size
  and direction. Since the scientist withholds the data, any one `λ` would be close to optimal
  for only a narrow range of true effects and would lose a large constant factor of evidence
  (potentially unboundedly much, in the limit of the wrong sign) outside that range.
* **A much larger/finer grid, or a continuum mixture over `λ`** (the fully growth-rate-optimal
  "universal" e-variable for this bounded-variance class): strictly more robust, but it adds
  substantial proof engineering (a parametric integral of the mgf bound and its integrability)
  for a diminishing-returns improvement over a geometric 6-point grid that already spans the
  clinically plausible range of effect sizes; six points keeps the Lean proof entirely in the
  "finite sum/average" fragment already proved in `Protocol.gridBet`.

## The e-variable, as an explicit function of the data

Write `n0 = 799`, `n1 = 812`. For data `y : Fin 1611 → ℝ`, the OLS contrast weights are
```
γ i = −1/n0   if i < n0   (group 0, direct laryngoscopy)
γ i =  1/n1   if i ≥ n0   (group 1, video laryngoscopy)
```
so that `aᵀβ̂(y) = ∑ᵢ γᵢ yᵢ = ȳ₁ − ȳ₀` is exactly the difference of the two group sample means
(`ȳ₀`, `ȳ₁`), and `v = 0`. With `Bᵢ = 1`, `sᵢ = 1/2` for every `i`, the per-term bound/variance
pair is `b(γᵢ) = |γᵢ|`, `v(γᵢ) = (γᵢ/2)²`, so (using `c = v/b = |γᵢ|/4`, `h = b + c = 5|γᵢ|/4`)

```
G(λ, γᵢ) = (4/5)·exp(−λ|γᵢ|/4) + (1/5)·exp(λ|γᵢ|)              for λ ≥ 0.
```

For a fixed tilt `λ ≥ 0`, the two mirrored two-point bets are
```
e_{+λ}(y) = exp(λ(ȳ₁ − ȳ₀)) / ( ∏_{i<n0} G(λ, 1/n0) · ∏_{i≥n0} G(λ, 1/n1) )
e_{−λ}(y) = exp(−λ(ȳ₁ − ȳ₀)) / ( ∏_{i<n0} G(λ, 1/n0) · ∏_{i≥n0} G(λ, 1/n1) )
          = exp(λ(ȳ₀ − ȳ₁)) / ( same denominator, since G is unchanged by γ ↦ −γ )
```
i.e. with `D(λ) := G(λ, 1/n0)^{n0} · G(λ, 1/n1)^{n1}`,
```
e_{±λ}(y) = exp(±λ(ȳ₁ − ȳ₀)) / D(λ).
```

The submitted `proposal` is the equal-weight average over `λ ∈ {10, 20, 40, 80, 160, 320}`
(`lamGrid` in `Proposal.lean`) of the twelve bets `e_{+λ}` and `e_{−λ}`:
```
e(y) = ( ∑_{λ ∈ {10,20,40,80,160,320}} ( e_{+λ}(y) + e_{−λ}(y) ) ) / 12
     = ( ∑_{λ ∈ {10,20,40,80,160,320}} 2·cosh(λ(ȳ₁ − ȳ₀)) / D(λ) ) / 12 .
```
This is fully numerically evaluable from the data alone (`n0 = 799`, `n1 = 812` and the two
group sample means `ȳ₀`, `ȳ₁`). The grid was centred, via `λ ≈ δ/σ²` with
`σ² = ∑ᵢ (γᵢ sᵢ)² = (1/4)(1/n0 + 1/n1) ≈ 6.208 × 10⁻⁴`, to target group-mean-difference
magnitudes `δ` from about `0.6` to about `20` percentage points, i.e. `λ = 10 ↦ δ ≈ 0.0062`,
`λ = 20 ↦ δ ≈ 0.0124`, `λ = 40 ↦ δ ≈ 0.0248`, `λ = 80 ↦ δ ≈ 0.0497`, `λ = 160 ↦ δ ≈ 0.0993`,
`λ = 320 ↦ δ ≈ 0.1986` — a range covering both a small but clinically detectable difference in
first-pass success and a large one, in line with differences reported in similar
laryngoscopy-device trials.

## What remains unproved

Nothing. `Proposal.lean` compiles with `lake build Proposal`, contains no `sorry`,
`native_decide` or `admit`, and introduces no new axioms:
`#print axioms proposal` reports only `[propext, Classical.choice, Quot.sound]`, the standard
axioms already used throughout `Ols/` and `Posting.lean`. (`Clt/BerryEsseen.lean`, a pre-existing
library file untouched by this submission, carries one `sorry`, but `proposal` does not depend on
it — `Protocol.gridBet`/`twoPointBet`/`two_point_mgf_le` are all proved without appeal to
`BerryEsseen`.)
