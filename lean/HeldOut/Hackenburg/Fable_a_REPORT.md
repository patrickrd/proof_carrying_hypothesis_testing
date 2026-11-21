# Report: proposal for posting `hackenburg_s2` (condition a)

## Status

`Proposal.lean` compiles with `lake build Proposal` — no `sorry`, no `admit`, no
`native_decide`, no new axioms. `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]`. **Nothing remains unproved.**

## The e-variable

Write `n0 = 1956`, `n1 = 7994`, and let

```
T(y) = (1/n1) Σ_{i in group 1} y_i − (1/n0) Σ_{i in group 0} y_i = Σ_i c_i y_i ,
c_i = −1/n0 (group 0),  c_i = 1/n1 (group 1),
```

the observed difference of group means (equivalently the OLS contrast `aᵀβ̂` for this design).
The proposal is the five-component mixture of exponentially tilted bets

```
e(y) = Σ_{k=1..5}  w_k · exp( λ_k · T(y) − ψ(λ_k) ),
λ = (150, 300, 600, 1100, −300),   w = (0.2, 0.3, 0.25, 0.15, 0.1),
ψ(λ) = Σ_i φ(λ c_i) = n0·φ(λ/n0) + n1·φ(λ/n1),   φ(s) = s²/8 + |s|³/18 .
```

Numerically: ψ(150) ≈ 1.84, ψ(300) = ψ(−300) ≈ 7.57, ψ(600) ≈ 31.96, ψ(1100) ≈ 116.7.

## The inequality it rests on

For each coordinate, under the assumption class, `ξ_i = y_i − E y_i` satisfies `E ξ_i = 0`,
`|ξ_i| ≤ 1` (pointwise) and `E ξ_i² ≤ 1/4`. The key per-coordinate moment bound is a
**sub-Bernstein MGF bound** obtained from the third-order Taylor estimate of `exp`
(Mathlib's `Real.exp_bound` with `n = 3`):

```
for |u| ≤ 1:   exp(u) ≤ 1 + u + u²/2 + (2/9)|u|³ .
```

With `u = s ξ_i`, `|s| ≤ 1`, using `|ξ_i|³ ≤ ξ_i²` (since `|ξ_i| ≤ 1`),

```
E exp(s ξ_i) ≤ 1 + (s²/2 + (2/9)|s|³)·E ξ_i² ≤ 1 + φ(s)·4·(1/4) ≤ exp(φ(s)),
φ(s) = s²/8 + |s|³/18 .
```

This exploits the declared variance bound `Var Y_i ≤ 1/4`, giving an effective variance
proxy of `s²/8·(1 + 4|s|/9)` per coordinate — within a factor `(1 + 4|s|/9)` of the ideal
Bernstein exponent `s²σ²/2 = s²/8`, at a tiny fraction of the proof effort (one Mathlib
lemma instead of the full Bennett monotonicity argument). A plain Hoeffding/`cosh` bound
would only use `|ξ_i| ≤ 1` and lose a factor 4 in the exponent.

Validity then follows the standard Chernoff-supermartingale pattern:

1. `exp(λT) = Π_i exp(λ c_i y_i)`; by independence (`iIndepFun.mgf_sum`) the expectation
   factorises into `Π_i E exp(λ c_i y_i)`.
2. `E exp(λ c_i y_i) = exp(λ c_i μ_i)·E exp(λ c_i ξ_i) ≤ exp(λ c_i μ_i + φ(λ c_i))`,
   where `μ_i = E y_i` (each `|λ c_i| ≤ 1956/1956 = 1` since `|λ_k| ≤ 1956`).
3. Under the null, `Σ_i c_i μ_i = aᵀβ⋆ = 0` — the *unknown individual means cancel in
   aggregate*. (Proved by computing `(XᵀX)⁻¹ = diag(1/n0, 1/n1)` and the contrast identity
   `aᵀβ̂(m) = Σ_i c_i m_i`. Note the null only constrains the *average* mean of each group,
   not individual `μ_i`; the construction only needs the aggregate, so it is valid for the
   full class.)
4. Hence `E exp(λT) ≤ exp(ψ(λ))`, so each component has expectation ≤ 1, and the mixture
   (weights summing to 1) has expectation ≤ 1. Nonnegativity is trivial (`exp > 0`);
   integrability follows since `|T| ≤ 2` pointwise under the class + null (the class's
   error bound holds for every ω).

## Why this e-variable

- **Exponential rather than quadratic.** A quadratic bet like `(1+λT)²/(1+λ²V̄)` caps the
  attainable e-value at `1 + z²` (z = effect in null standard deviations ≈ δ/0.0126 here);
  the exponential bet grows like `exp(z²/2·(σ-proxy ratio))`, which is astronomically larger
  for the effect sizes a persuasion experiment plausibly produces.
- **Variance-adapted.** Using `Var ≤ 1/4` (rather than only `|ξ| ≤ 1`) gains a factor ≈ 3–4
  in the exponent over Hoeffding — e.g. at a true effect of δ = 0.10 the best single
  component yields `log e ≈ 600·0.1 − 32 ≈ 28` (e ≈ 10¹²) versus ≈ 7.9 for the cosh bound.
- **Mixture over λ** hedges the unknown effect size. Approximate break-even/optimal ranges
  (δ = true difference in signing rates, group 1 minus group 0):
  - λ=150: detects δ ≳ 0.02, optimal near δ ≈ 0.025 (e.g. δ=0.03 → component e ≈ 14);
  - λ=300: optimal near δ ≈ 0.05 (δ=0.05 → e ≈ 1.6·10³);
  - λ=600: optimal near δ ≈ 0.10 (δ=0.10 → e ≈ 7·10¹¹);
  - λ=1100: covers large effects δ ≈ 0.15–0.3 (δ=0.2 → e ≈ e¹⁰³);
  - λ=−300 (weight 0.1): insurance against a negative effect.
  Weights cost at most a factor 1/w_k ≤ 10, i.e. ≤ 2.3 on the log scale — negligible
  relative to the exponents above. Under the null, E e ≤ 1 exactly as proved.

## Structure of `Proposal.lean`

- `c`, `L`: contrast coefficients and statistic; `φ`, `ψ`: overhead; `lam`, `w`: mixture;
  `eFun`: the e-variable.
- `contrast_eq`: `![−1,1] ⬝ᵥ olsEstimator X m = Σ c_i m_i` (computes `(XᵀX)⁻¹`).
- `exp_taylor_bound`, `integral_exp_le`: the sub-Bernstein MGF bound.
- `comp_valid`: each component `exp(λT − ψ(λ))` is integrable with expectation ≤ 1 under
  class + null (independence via `iIndepFun.comp` + `iIndepFun.mgf_sum`).
- `null_contrast`: the null gives `Σ c_i E y_i = 0`.
- `proposal : Protocol.Bet post (𝒜 Ω)`: assembles the mixture; `#print axioms proposal`.
