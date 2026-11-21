# Report: proposal for `hackenburg_s2`

## Method

The posting declares `𝒜 Ω = Protocol.boundedErrorClass B1 sHalf`, i.e. the outcomes
`Y₁, …, Y₉₉₅₀` are independent with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` — exactly the class for
which `Ols/BoundedError.lean` and `Ols/Protocol.lean` supply the *two-point* e-variable family
(`Protocol.twoPointBet`) and its grid average (`Protocol.gridBet`). `twoPointMgfBound λ v b` is
proved to be the **sharp** bound on the mgf of any mean-zero error with `|ε| ≤ b`, `E ε² ≤ v`
(attained by the extremal two-point law on `{b, −v/b}`), so for a *fixed* `λ`, `twoPointBet`
is already the most evidence a valid e-variable can extract from the declared moment bounds
alone — it cannot be tightened further without assuming more about the law. The only remaining
freedom is the choice of `λ` (which trades off power at different true effect sizes `μ₁ − μ₀`)
and of sign (whether `μ₁ > μ₀` or `μ₁ < μ₀`). Since the data, and hence the true effect size and
its sign, are withheld, I used **`Protocol.gridBet`**: the equal-weight (`1/(2k)`) average of the
`±λⱼ` two-point bets over a geometric grid of `k = 8` values
`λⱼ = 20 · 2ʲ`, `j = 0, …, 7` (`20, 40, 80, 160, 320, 640, 1280, 2560`). Averaging valid
e-variables keeps the result exactly valid (`EValue.IsEVariable.average`/`half_add`, used inside
`gridBet`'s existing proof), while hedging over the unknown sign and over several orders of
magnitude of effect size, so that whichever single-`λ` bet would have been best in hindsight,
the mixture still captures a sizeable fraction of its evidence.

**Grid calibration.** Under the declared bounds the weighted-sum variance is
`Σᵢ(γᵢsᵢ)² = (1/4)(1/n0 + 1/n1) ≈ 1.591 × 10⁻⁴` (`n0 = 1956`, `n1 = 7994`), so the
(Gaussian-heuristic) growth-optimal `λ` for a true contrast `θ = μ₁ − μ₀` is of order
`λ ≈ θ / 1.591 × 10⁻⁴`. The chosen grid (`20` to `2560`) targets `θ` from about `0.003` to
about `0.41`, i.e. from a tiny effect to a large one, which is the plausible range for a
`[0, 1]`-valued petition-signing outcome.

### Alternatives considered and rejected

- **A single fixed-`λ` `twoPointBet`.** Maximal evidence *if* `λ` is tuned to the true effect,
  but the data (and even its sign) are withheld, so any single guess risks being badly
  mismatched (e.g. picking the wrong sign loses essentially all power). Rejected in favour of
  the grid, which is only moderately less powerful at the best `λ` but far more robust.
- **A much finer or wider grid.** More grid points dilute the mixture (each point carries weight
  `1/(2k)`) for diminishing coverage gains once the range already spans the plausible effect
  sizes; `k = 8` was chosen as a small grid that already spans two orders of magnitude in `λ`
  (hence in detectable effect size).
- **CLT/asymptotic bets (`Ols/TTest.lean`, `Ols/Welch.lean`, `Ols/FiniteN.lean`).** These target
  the same contrast but under weaker finite-sample guarantees (asymptotic normal approximations,
  Berry–Esseen-type remainder terms) or additional nuisance-parameter estimation. The posting's
  declared class is exactly the finite-sample bounded-error class that `twoPointBet`/`gridBet`
  are built for and proved exactly (not asymptotically) valid against, so these were not used.

## The e-variable, as a function of the data

Write the data as `y₁, …, y₁₉₅₆` (control) and `y₁₉₅₇, …, y₉₉₅₀` (persuasion), and let
`ȳ₀ = mean of the control group`, `ȳ₁ = mean of the persuasion group`, `Δ = ȳ₁ − ȳ₀`
(the OLS contrast estimate minus the null value `v = 0`).

For `λ ≥ 0`, define
```
G0(λ) = (4/5)·exp(−λ/(4·1956)) + (1/5)·exp(λ/1956)
G1(λ) = (4/5)·exp(−λ/(4·7994)) + (1/5)·exp(λ/7994)
D(λ)  = G0(λ)^1956 · G1(λ)^7994
```
(`D(λ)` is `twoPointDen` specialised to this posting: the two-group design has OLS weight
`γᵢ = −1/1956` on the 1956 control rows and `γᵢ = 1/7994` on the 7994 persuasion rows, each with
`Bᵢ = 1`, `sᵢ = 1/2`.)

The proposed e-value is the grid average over `λⱼ = 20 · 2ʲ`, `j = 0, …, 7`:
```
e(y) = (1/16) · Σⱼ₌₀⁷ [ exp(λⱼ·Δ) + exp(−λⱼ·Δ) ] / D(λⱼ)
```
This is a fully explicit, numerically evaluable function of the data (only via the two group
means `ȳ₀, ȳ₁`). It is `proposal.e` in `Proposal.lean` after unfolding `Protocol.gridBet`,
`Protocol.twoPointBet`, `Protocol.twoPointDen` and `BoundedError.twoPointMgfBound`.

## What remains unproved

Nothing. `Proposal.lean` compiles with `lake build Proposal`, contains no `sorry`/`admit`/
`native_decide`, and `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` — the standard Mathlib axioms, no new ones. The
validity proof (`proposal.valid`) is the one already established for `Protocol.gridBet` in
`Ols/Protocol.lean`; the work specific to this posting is the explicit computation of the OLS
weights `olsWeights post.X post.a` (`olsWeights_eq`, `olsWeights_ne_zero` in `Proposal.lean`)
needed to discharge `gridBet`'s side condition `hb`, and the choice of `B`, `s`, `k`, `λ`.
