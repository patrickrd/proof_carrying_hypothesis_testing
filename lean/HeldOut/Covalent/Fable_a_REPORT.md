# Report: proposal for the posting `covalent`

## Status

`Proposal.lean` compiles with `lake build Proposal` with no errors, no `sorry`,
no `admit`, no `native_decide`, and no new axioms.
`#print axioms proposal` reports only the standard Mathlib axioms:
`[propext, Classical.choice, Quot.sound]`. **Nothing remains unproved.**

## The e-variable

Let `c : Fin 1611 → ℝ` be the contrast vector `cᵢ = −1/799` on group 0 (direct
laryngoscopy) and `cᵢ = 1/812` on group 1 (video laryngoscopy), so that
`T(y) = ∑ᵢ cᵢ yᵢ = ȳ₁ − ȳ₀` is the difference of group sample means. Under the
posted null (`aᵀβ⋆ = 0` with the two-indicator design, i.e. the two group mean
parameters are equal — more precisely `(1/812)∑_{grp 1} μᵢ = (1/799)∑_{grp 0} μᵢ`),
the statistic `T` has expectation exactly `0`.

For a tilt vector `g = λ·c`, define the penalty
`pen g = ∑ᵢ (gᵢ²/8 + |gᵢ|³/18)` and the component
`E_g(y) = exp(∑ᵢ gᵢ yᵢ − pen g)`.

The proposal is the convex mixture

```
e(y) = (3/4)·E_{60c}(y) + (3/20)·E_{120c}(y) + (1/10)·E_{−60c}(y).
```

The weights sum to 1, so `E[e] ≤ 1` under every null law in the class.

## Why this choice

- **Exponential tilts of `T` are the natural e-variables here.** The assumption
  class gives independence, `|Yᵢ − μᵢ| ≤ 1`, and `Var Yᵢ ≤ 1/4`; the null pins
  down only the mean contrast. A product of per-coordinate mgf bounds then gives
  a valid e-variable for *every* null law in the class, with log-growth
  `λδ − pen(λc)` against an alternative with effect `δ = μ₁ − μ₀`.

- **Choice of λ.** With `S = 1/799 + 1/812 ≈ 0.00248`, `pen(λc) ≈ λ²S/8` (the
  cubic term is tiny). The main component `λ = 60` is tuned to effects around
  `δ ≈ +4–6` percentage points in first-pass success favouring **video**
  laryngoscopy, which is where the prior literature points (e.g. the DEVICE
  trial, NEJM 2023: 85.1% vs 70.8% in emergency intubation; Ruetzler et al.,
  JAMA 2024, perioperative hyperangulated VL vs DL: 98.3% vs 92.6%). Expected
  log-e-value at `δ = 0.05` is about `60·0.05 − 1.15 − log(4/3) ≈ 1.56`
  (e ≈ 4.8), at `δ = 0.08` about `3.4` (e ≈ 30).
- **`λ = 120` (weight 3/20)** picks up large effects (`δ ≈ 0.1+`), where it
  dominates: at `δ = 0.12` it contributes `14.4 − 4.77 − log(20/3) ≈ 7.7` nats
  (e ≈ 2000).
- **`λ = −60` (weight 1/10)** hedges a reversal (direct better than video); it
  pays off if `δ ≲ −0.06`.
- If the null is true, `E[e] ≤ 1` regardless; the realized `e` will typically be
  below 1 (the bet loses, as it must on average).

## The inequality it rests on

Per coordinate, for `u = gᵢ(Yᵢ − μᵢ)` with `|gᵢ| ≤ 1` (here `|gᵢ| ≤ 120/799`):

1. **Cubic Taylor bound** (Mathlib `Real.exp_bound`, `n = 3`): for `|u| ≤ 1`,
   `exp(u) ≤ 1 + u + u²/2 + (2/9)|u|³`.
2. Taking expectations, using `E u = 0`, `E u² ≤ gᵢ²/4` (declared variance
   bound) and `E|u|³ ≤ |gᵢ|³·E(Yᵢ−μᵢ)² ≤ |gᵢ|³/4` (since `|Yᵢ−μᵢ| ≤ 1`):
   `E exp(gᵢ(Yᵢ−μᵢ)) ≤ 1 + gᵢ²/8 + |gᵢ|³/18 ≤ exp(gᵢ²/8 + |gᵢ|³/18)`.
3. **Independence** (via `ProbabilityTheory.iIndepFun.mgf_sum`):
   `E exp(∑ gᵢYᵢ) = ∏ᵢ E exp(gᵢYᵢ) ≤ exp(∑ᵢ gᵢμᵢ + pen g)`.
4. **Null**: `∑ᵢ gᵢμᵢ = λ(μ̄₁ − μ̄₀-contrast) = 0`, proved by computing
   `(XᵀX)⁻¹ = diag(1/799, 1/812)` and reducing `aᵀ(XᵀX)⁻¹Xᵀ E[y]` to `∑ᵢ cᵢμᵢ`.

Hence `E[E_g] ≤ 1` for each component, and by linearity the mixture has
expectation at most `3/4 + 3/20 + 1/10 = 1`.

All integrability side-conditions follow from the everywhere-boundedness
`|Yᵢ − μᵢ| ≤ 1` declared in the assumption class.

## File structure (`Proposal.lean`)

- `ProposalDefs.exp_le_poly` — the cubic Taylor bound.
- `ProposalDefs.integral_exp_le` — the per-coordinate mgf bound.
- `ProposalDefs.expTilt_component` — each tilt component is integrable with
  expectation ≤ 1 (independence + product of mgfs + null).
- `ProposalDefs.null_sum_eq` — translation of `Protocol.NullHolds` into
  `∑ᵢ cᵢ E[yᵢ] = 0`.
- `proposal : Protocol.Bet post (𝒜 Ω)` — the mixture, with `nonneg`,
  `measurable`, `valid`.
- `#print axioms proposal` at the end of the file.
