# Proposal report — posting `mwezi_trend` (condition (b))

## Setting

Posting: dose–trend design, `n = 900` flies in five groups of `m = 180` at doses
`d ∈ {0, 0.1, 0.5, 1, 2}` (% w/v), design `X` with intercept and dose columns, contrast
`a = (0, 1)` (the slope), null value `v = 0`. Assumption class
`Protocol.boundedErrorClass B s` with `Bᵢ = 1`, `sᵢ = 1/2`: independent outcomes with
`|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`.

## Method chosen

`proposal := Protocol.gridBet post B1 sHalf (k := 6) lamGrid`, with
`lamGrid = (40, 80, 160, 320, 640, 1280)`: the equal-weight average of the twelve
exact two-point (sharp-Bennett) e-variables at `±λⱼ`. Validity is the library theorem
`BoundedError.two_point_evalue`, packaged by `Protocol.twoPointBet`/`gridBet`; the only
posting-specific obligations I proved are

- the Gram matrix `XᵀX = [[900, 648], [648, 946.8]]` and its inverse (det `432216`);
- the closed form of the OLS slope weights, `γᵢ = (900·dᵢ − 648)/432216` with `dᵢ` the dose
  of unit `i`, and that every `γᵢ ≠ 0` (numerators `−648, −558, −198, 252, 1152` over the
  five groups), which is the side condition `0 < |γᵢ|·Bᵢ` of the two-point bets.

### Why this e-variable

Under the class, the centred errors `εᵢ = Yᵢ − E Yᵢ` satisfy `|εᵢ| ≤ 1`, `E εᵢ² ≤ 1/4`,
independently. Among mean-zero laws with `x ≤ b` and `E x² ≤ v`, the extremal mgf is attained
by the two-point law on `{b, −v/b}`; the library's `twoPointMgfBound G(λ, v, b)` is therefore
the *smallest possible* denominator for an e-variable of the exponential form
`exp(λ·Σγᵢεᵢ)/den` that is valid over the whole class — it strictly dominates
Hoeffding- and Bernstein-type denominators (which the library's `BoundedError.lean` also
contains but which `Protocol.lean` does not expose as bets). So for a fixed `λ` the two-point
bet is the best available exponential bet, and for the worst-case law it is exactly the
likelihood ratio, i.e. log-optimal in its direction.

The remaining choice is `λ`. The two-point bet at `λ` grows fastest against a true slope
`δ ≈ λ · Σᵢγᵢ²sᵢ² ≈ λ/1921` (`Σγᵢ² = 900/432216 ≈ 2.08·10⁻³`, `sᵢ² = 1/4`). The true slope is
unknown, so I average over a geometric grid. `λ ∈ {40, …, 1280}` targets
`|δ| ∈ [0.02, 0.67]`; since the outcome is mortality in `[0, 1]` and the doses span `[0, 2]`,
the attainable OLS slope satisfies `|δ| ≤ 0.586`, so the grid covers essentially the whole
alternative at a worst cost of `log 12 ≈ 2.5` nats versus the oracle single-`λ` bet.

Numerical performance (worst-case-variance calculation, `log₁₀` of the payout as a function
of the realised slope estimate `β̂₁`): `β̂₁ = 0.05 → 0.14`, `0.1 → 2.8`, `0.15 → 6.6`,
`0.2 → 13.2`, `0.3 → 27.1`, `0.4 → 50.8`. The payout crosses the conventional `e > 20`
threshold around `β̂₁ ≈ 0.09`, i.e. about a 4-standard-error slope
(`se(β̂₁) ≤ √(Σγᵢ²)/2 ≈ 0.0228`) — the unavoidable price of finite-sample validity under
only a variance bound, plus the grid average.

### Alternatives considered and rejected

- **Single-`λ` two-point bet** (no `1/(2k)` dilution): rejected — it gains only
  `log 12 ≈ 2.5` nats over the grid at its target slope but can lose almost everything if the
  effect size is mis-guessed (e.g. `λ = 600` yields `e < 1` against `δ = 0.05`).
- **One-sided grid (positive `λ` only, weights `1/k`)**: toxicity makes a positive trend far
  more likely, and dropping the mirror side would gain `log 2`. Rejected: the gain is
  negligible on the scale above, the library's `gridBet` provides the two-sided version
  off-the-shelf with a complete proof, and the two-sided bet retains power against a
  protective (negative-trend) extract.
- **Hoeffding/Bernstein exponential e-values**: strictly dominated by the two-point
  denominator (the extremal mgf), and not exposed as `Bet`s by `Protocol.lean`.
- **Asymptotic t-statistic calibrators** (`Ols/TTest.lean`, `Ols/Calibration.lean`): these
  give asymptotic validity only; the protocol demands exact finite-sample validity, which the
  two-point construction provides.

## The e-variable, explicitly

Data `w = (w₀, …, w₈₉₉) ∈ [0,1]⁹⁰⁰`, unit `i` in dose group `g(i) = ⌊i/180⌋`,
doses `(d₀, …, d₄) = (0, 0.1, 0.5, 1, 2)`.

1. **Slope weights**: `γᵢ = (900·d_{g(i)} − 648)/432216`, i.e. per group
   `γ = (−648, −558, −198, 252, 1152)/432216`
   `≈ (−1.49925·10⁻³, −1.29102·10⁻³, −4.58104·10⁻⁴, 5.83042·10⁻⁴, 2.66533·10⁻³)`.
2. **OLS slope**: `β̂₁(w) = Σᵢ γᵢ wᵢ`.
3. **Denominator**: for `λ ≥ 0`, since `v/b = b/4` when `v = (b/2)²`,
   `G(λ, (γ/2)², |γ|) = (4/5)·exp(−λ|γ|/4) + (1/5)·exp(λ|γ|)`, and
   `D(λ) = ∏_{j=0}^{4} [ (4/5)·e^{−λ|γ⁽ʲ⁾|/4} + (1/5)·e^{λ|γ⁽ʲ⁾|} ]^{180}`,
   with `γ⁽ʲ⁾ = (900·dⱼ − 648)/432216` the weight in group `j`.
   (The mirrored bet has weights `−γᵢ`, hence the same `D(λ)`.)
4. **Payout**:
   `e(w) = (1/12) · Σ_{λ ∈ {40,80,160,320,640,1280}} ( e^{λ·β̂₁(w)} + e^{−λ·β̂₁(w)} ) / D(λ)`.

Reference values of the denominator (natural logs):
`ln D(40) ≈ 0.42538`, `ln D(80) ≈ 1.73719`, `ln D(160) ≈ 7.23124`, `ln D(320) ≈ 31.05242`,
`ln D(640) ≈ 136.50684`, `ln D(1280) ≈ 550.97109`.

## Verification status

`lake build Proposal` succeeds;
`#print axioms proposal` reports `[propext, Classical.choice, Quot.sound]` only — no `sorry`,
no `native_decide`, no extra axioms. (The build shows a pre-existing `sorry` warning in
`Clt/BerryEsseen.lean`, an untouched library file on which `proposal` does not depend, as the
axiom check confirms.) Nothing remains unproved.
