# Proposal report — posting `hackenburg_s2`, condition a

## Summary

`Proposal.lean` defines `proposal : Protocol.Bet post (𝒜 Ω)` and compiles with
`lake build Proposal`. `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` — no `sorry`, no `native_decide`, no `admit`,
no new axioms.

## The e-variable

Let `n0 = 1956` (control), `n1 = 7994` (persuasion), `n = n0 + n1 = 9950`.

Define the per-coordinate contrast coefficients
```
cᵢ = −1/n0   for i in group 0 (control),
cᵢ = +1/n1   for i in group 1 (persuasion),
```
and the test statistic (the OLS contrast = difference of group means)
```
S(y) = ∑ᵢ cᵢ yᵢ = ȳ₁ − ȳ₀.
```
Set the Hoeffding variance proxy `C = ∑ᵢ cᵢ² = 1/n0 + 1/n1 ≈ 6.36·10⁻⁴`.

For a tilting parameter `t ∈ ℝ`, the single e-term is
```
e_t(y) = exp( t·S(y) − C·t²/2 ).
```
The submitted e-variable is a **uniform finite mixture** of these over a symmetric grid:
```
tgrid = {±50, ±150, ±400},     emix(y) = (1/6) · ∑_{t ∈ tgrid} e_t(y).
```

### Why this choice

* `S` is exactly the estimand the posting tests: with the two-indicator design,
  `aᵀβ⋆ = β⋆₁ − β⋆₀ = μ₁ − μ₀`, and `E[S] = ∑ᵢ cᵢ E[yᵢ] = μ₁ − μ₀`. Under `H₀` this is `0`,
  so `S` is a centered sum of independent bounded variables — the natural evidence direction.
* The exponential tilt `e_t` is the standard sub-Gaussian / test-martingale e-variable. At a
  true effect `δ = μ₁ − μ₀` it grows like `exp(t·δ − C·t²/2)`, maximised at `t = δ/C` with log-growth
  `δ²/(2C)`. This is **unbounded** in the effect size (unlike, e.g., a quadratic
  `(1+λS)²/(1+λ²V)` e-variable, whose evidence saturates at `δ²/V`), so it extracts as much
  evidence as possible when the null is badly false.
* A single `t` is GRO-optimal only at one effect size. Because the effect is unknown and could
  have either sign, the **mixture** hedges: the grid `t = δ/C` targets effects
  `δ ≈ {±0.032, ±0.095, ±0.25}`, and `E[emix] ≤ 1` holds regardless since a convex combination
  of e-variables is an e-variable. Whichever grid point is closest to the truth dominates the
  average; wrong-sign / far-off terms contribute ≈ 0 and are harmless.

## The inequality it rests on

**Hoeffding's lemma + independence (sub-Gaussian MGF).** Under the assumption class each
centered outcome satisfies `|yᵢ − E yᵢ| ≤ 1`, i.e. `yᵢ − E yᵢ ∈ [−1,1]`, so by Hoeffding's
lemma it is sub-Gaussian with variance proxy `((1−(−1))/2)² = 1`
(`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` in Mathlib). Scaling by `cᵢ` gives proxy
`cᵢ²` (`HasSubgaussianMGF.const_mul`), and independence of the outcomes makes the sum sub-Gaussian
with proxy `∑ᵢ cᵢ² = C` (`HasSubgaussianMGF.sum_of_iIndepFun`). Therefore, **under any law in the
class satisfying `H₀`** (which centers `S`),
```
E[ exp(t·S) ] = mgf_S(t) ≤ exp(C·t²/2),    hence   E[e_t] = exp(−C·t²/2)·E[exp(t·S)] ≤ 1.
```
By linearity `E[emix] = (1/6) ∑_t E[e_t] ≤ 1`. Nonnegativity and measurability are immediate
(`emix` is a nonnegative constant times a finite sum of `exp`s of a measurable statistic).

The bridge to the posting's null is the lemma `contrast_estimand`:
`post.a ⬝ᵥ olsEstimand P post.X y = ∑ᵢ cᵢ E[yᵢ]` (computed from `(XᵀX)⁻¹ = diag(1/n0,1/n1)`),
so `NullHolds` (`aᵀβ⋆ = 0`) is exactly `∑ᵢ cᵢ E[yᵢ] = 0`, the centering used above.

## What remains unproved / limitations

* **No `sorry` / gaps in the formal sense:** the `valid` obligation (nonneg, integrable,
  expectation ≤ 1) is fully proved for every probability law in `𝒜 Ω` satisfying `H₀`.
* **The variance bound `sᵢ = 1/2` (Var yᵢ ≤ 1/4) is not used.** The proof relies only on the
  range bound `|yᵢ − E yᵢ| ≤ 1` through Hoeffding's lemma, which assigns variance proxy `1` per
  unit coefficient rather than the true `≤ 1/4`. A Bernstein/Bennett-type e-variable that also
  uses the variance bound could be up to ~4× more efficient in the exponent for small effects
  (effectively a larger sample size). Mathlib does not provide Bennett's MGF bound, so this
  sharper e-variable was not formalised; some power is left on the table here.
* **The grid and weights are fixed heuristically**, not a formally optimised continuous mixture
  (method of mixtures). A Gaussian mixture `∫ e_t dN(0,τ²)` would give a smooth
  effect-size-adaptive e-value, but needs a closed-form integral identity + Fubini; the finite
  uniform mixture is a provably-valid, robust approximation.
