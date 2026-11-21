# Report: proposal for the posting `mwezi_trend`

## Status

`Proposal.lean` compiles with `lake build Proposal` with **no `sorry`, no new axioms, no
`native_decide`, no `admit`**. `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` (the standard Mathlib axioms). Nothing remains
unproved.

## The e-variable

Let `w = X (XᵀX)⁻¹ a` be the slope-contrast weights of the posted design. Explicitly, with
`XᵀX = [[900, 648], [648, 4734/5]]` and `det = 432216`,

```
wᵢ = (900 · doseᵢ − 648) / 432216 ,
```

taking the five values `(−648, −558, −198, 252, 1152)/432216` on the five dose groups
(180 flies each). These weights satisfy, for every mean vector `μ`,
`aᵀ(XᵀX)⁻¹Xᵀμ = Σᵢ wᵢ μᵢ` (proved in Lean as `contrast_eq`), so under the null
`H₀ : β₁ = aᵀβ⋆ = 0` the statistic `T(Y) = Σᵢ wᵢ Yᵢ` has mean exactly `0`, and in general
`E T(Y) = β₁`, the OLS slope of mean mortality on dose (per % w/v). Moreover
`Σᵢ wᵢ² = 25/12006 ≈ 0.002082` and `maxᵢ |wᵢ| = 1152/432216 ≤ 16/6003`.

The proposed bet is the **convex mixture of exponential tilts of `T`**:

```
e(y) = Σₖ πₖ · exp( λₖ · Σᵢ wᵢ yᵢ − (3/16) λₖ² · Σᵢ wᵢ² ) ,
λ  = (24, 48, 96, 192, 375, −96),
π  = (1/10, 1/5, 1/4, 1/4, 3/20, 1/20).
```

## The inequality it rests on

For each coordinate write `Zᵢ = Yᵢ − E Yᵢ`, so `|Zᵢ| ≤ 1`, `E Zᵢ = 0`, `E Zᵢ² ≤ 1/4`, and the
`Zᵢ` (equivalently the `Yᵢ`) are independent. For any `c` with `|c| ≤ 1` (here `c = λ wᵢ`,
guaranteed by `|λ| ≤ 375 < 6003/16 = 1/maxᵢ|wᵢ|`):

1. **Quadratic bound on `exp`** (from Mathlib's Taylor estimate `Real.exp_bound` with `n = 2`):
   `exp(x) ≤ 1 + x + (3/4) x²` for `|x| ≤ 1`.
2. Taking expectations and using `E Zᵢ = 0`, `E Zᵢ² ≤ 1/4`:
   `E exp(c Zᵢ) ≤ 1 + (3/16) c² ≤ exp((3/16) c²)`  — a Bernstein-type MGF bound that
   exploits the declared variance bound `1/4` (Hoeffding from boundedness alone would give the
   worse constant `1/2` instead of `3/16`).
3. **Independence** multiplies the per-coordinate MGF bounds
   (`ProbabilityTheory.iIndepFun.mgf_sum`), and under the null `Σᵢ wᵢ E Yᵢ = 0`, so
   `E exp(λ T) ≤ exp((3/16) λ² Σᵢ wᵢ²)`.

Hence each tilt `exp(λT − (3/16)λ²Σwᵢ²)` has expectation ≤ 1 under every law in the class
satisfying the null, and so does the convex mixture (weights sum to 1). Nonnegativity and
measurability are immediate; integrability follows because, under the null, `|T| ≤ Σᵢ|wᵢ| ≤ 5/2`
pointwise (the class bounds hold for all ω), so each tilt is a bounded function of ω.

## Why this choice (power against the alternative)

Under an alternative with true OLS slope `β₁`, the expected log of the `λ` term is
`λβ₁ − (3/16)λ² Σwᵢ² + log πₖ`, with `(3/16)Σwᵢ² ≈ 3.9·10⁻⁴`. Optimizing `λ ≈ (8/3)β₁/Σwᵢ²`
would give growth `exp((4/3)β₁²/Σwᵢ²) ≈ exp(640 β₁²)` — about 2.7× the exponent of a
Hoeffding-based tilt, which is why the variance constraint is worth using. Since `β₁` is
unknown, a geometric grid of tilts is mixed, costing only `log πₖ ≤ 3`:

- λ = 24, 48: sensitive to small slopes (β₁ ≈ 0.02–0.08 per % w/v);
- λ = 96, 192: moderate slopes (β₁ ≈ 0.08–0.3), e.g. expected log-e ≈ 4.6 at β₁ = 0.1,
  ≈ 22 at β₁ = 0.2;
- λ = 375 (the cap imposed by `|λwᵢ| ≤ 1`): strong toxicity (β₁ ≥ 0.3); at β₁ = 0.45 the
  expected log-e is ≈ 112;
- λ = −96 with small weight 1/20: a hedge in case the extract *reduces* 7-day mortality.

The weights favor positive tilts because the study is a toxicology dose-ranging design
(0–2 % w/v of a plant extract fed to flies), where mortality increasing with dose is by far
the most plausible departure from the null. If the null is true, the bet's expectation is at
most 1 regardless (proved), so nothing is risked beyond the e-protocol guarantee.

## Lean structure (in `Proposal.lean`)

- `TrendProposal.w`, `sum_w_sq`, `abs_w_le`, `sum_abs_w_le`: the weights and their arithmetic.
- `TrendProposal.inv_XtX`, `contrast_eq`: `(XᵀX)⁻¹` computed explicitly (verified via
  `Matrix.inv_eq_right_inv`) and the identity `a ⬝ᵥ olsEstimator X μ = Σᵢ wᵢ μᵢ`.
- `TrendProposal.integral_exp_le`: the per-coordinate Bernstein-type MGF bound.
- `TrendProposal.eExp_valid`: validity (integrability and `E ≤ 1`) of a single tilt with
  `|λ| ≤ 375`, via `iIndepFun.mgf_sum`.
- `proposal : Protocol.Bet post (𝒜 Ω)`: the mixture, with all `Bet` fields proved.
