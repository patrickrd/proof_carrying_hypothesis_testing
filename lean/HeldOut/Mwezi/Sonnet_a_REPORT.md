# Report: `mwezi_trend_a` posting

## The e-variable

Let `X` be the design (`CleanRunTrend.X 180 doses`), `a = (0,1)` the contrast, `M = XᵀX`,
and write `w = M⁻¹a`, `c = Xw` (`wvec`, `cvec` in `Proposal.lean`). Since `aᵀβ̂ = aᵀ(XᵀX)⁻¹Xᵀy = c ⬝ᵥ y`
for any data vector `y`, the OLS slope-contrast estimate is exactly the linear functional `c ⬝ᵥ y`
of the data (`olsEstimator_dot`), and the sub-Gaussian scale of this functional is the quadratic
form `cParam := aᵀM⁻¹a = Σᵢ cᵢ²` (`cvec_sq_sum`), computed exactly as `cParam = 25/12006`
(`cParam_eq`, from `M = [[900,648],[648,4734/5]]`, `det M = 432216`).

The proposed e-variable (`eFun`) is the **hedged (two-sided) exponential tilt**

```
e(y) = exp(-1/2) · cosh(λ · (aᵀβ̂(y) − v)),   λ = 1/√cParam
```

i.e. the equal mixture of the one-sided exponential e-variables at `+λ` and `−λ`:
`e(y) = ½·exp(λT(y) − cParam·λ²/2) + ½·exp(−λT(y) − cParam·λ²/2)` where `T(y) = aᵀβ̂(y) − v`.

### Why this choice

* Each outcome `Yᵢ` satisfies `|Yᵢ − E Yᵢ| ≤ 1` (the declared `Bᵢ = 1`), so by **Hoeffding's
  lemma** `Yᵢ − E Yᵢ` has a sub-Gaussian moment-generating function with parameter `1`
  (Mathlib: `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`). Scaling by `cᵢ` and summing over
  the independent `i` (Mathlib: `HasSubgaussianMGF.const_mul`, `.sum_of_iIndepFun`, using
  `iIndepFun` from the assumption class and `iIndepFun.comp`) shows that the centred linear
  combination `Σᵢ cᵢ(Yᵢ − E Yᵢ)` is sub-Gaussian with parameter `cParam`. Under `H₀` this centred
  combination is exactly `T(y) = aᵀβ̂(y) − v` (`Tstat_eq` + `NullHolds`), so for **every** `t`,
  `E[exp(t·T)] ≤ exp(cParam·t²/2)` (`HasSubgaussianMGF.mgf_le`).
* A single one-sided choice of `t` would require guessing the sign and magnitude of the true
  slope in advance; instead `e` **hedges both directions** by averaging the `t = +λ` and
  `t = −λ` exponential e-variables, giving a legitimate e-variable (`E[e] ≤ 1` always, by
  convexity of the average, regardless of `λ`) that still grows exponentially fast whenever
  `|aᵀβ̂|` is large in **either** direction — i.e. whenever the dose-response slope departs from
  `0` on either side.
* The scale `λ = 1/√cParam` is the canonical "one-SD" tilt (so that `cParam·λ² = 1`, giving the
  exact bound `E[e] ≤ exp(−1/2)·exp(1/2) = 1`): it makes the e-variable's exponential growth
  rate largest for alternatives of order one sub-Gaussian standard deviation of the slope
  estimate, without committing to any particular guessed effect size. This exponential e-variable
  gives much more power against a real trend than a quadratic/Chebyshev-type e-variable (based
  only on the declared variance bound `sᵢ ≤ 1/2`) would, at the cost of using the (looser)
  boundedness bound `Bᵢ = 1` instead; the declared variance bound is not used (any valid e-variable
  needs only *some* of the declared assumptions to hold, not all).

## The inequality it rests on

For every `P, y` satisfying `𝒜` and `H₀`:

1. **Hoeffding's lemma** (Mathlib `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`): a
   mean-zero variable a.s. in `[−1,1]` has sub-Gaussian mgf with parameter `1`.
2. **Scaling and independent sums** (`HasSubgaussianMGF.const_mul`,
   `HasSubgaussianMGF.sum_of_iIndepFun`): `T = Σᵢ cᵢ(Yᵢ − E Yᵢ)` is sub-Gaussian with parameter
   `cParam = Σᵢ cᵢ² = aᵀ(XᵀX)⁻¹a`.
3. Hence `E[exp(λT)] ≤ exp(cParam·λ²/2)` and `E[exp(−λT)] ≤ exp(cParam·λ²/2)` for all `λ`
   (`HasSubgaussianMGF.mgf_le`).
4. With `λ = 1/√cParam`, `cParam·λ² = 1`, so
   `E[e(y)] = exp(−1/2)·½·(E[exp(λT)] + E[exp(−λT)]) ≤ exp(−1/2)·exp(1/2) = 1`.

This is exactly the content of `main_valid` in `Proposal.lean`.

## Status

`Proposal.lean` compiles with `lake build Proposal`, no `sorry`, no new axioms, no
`native_decide`. `#print axioms proposal` reports only `[propext, Classical.choice, Quot.sound]`
(the standard Mathlib axioms). Nothing remains unproved.
