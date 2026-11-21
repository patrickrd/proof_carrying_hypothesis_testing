# Report — proposal for the `mwezi_trend` posting (condition (b), library)

## The posting

Five dose groups of `m = 180` flies at doses `d = (0, 0.1, 0.5, 1, 2)` % w/v; design
`X = CleanRunTrend.X 180 doses` with an intercept column and a dose column. Contrast
`a = (0, 1)` picks the **slope** of the least-squares line of mean mortality on dose; the null is
`H₀ : aᵀβ⋆ = 0` (no linear trend). Assumption class `𝒜`: independent outcomes with
`|Yᵢ − EYᵢ| ≤ Bᵢ = 1` and `Var Yᵢ ≤ sᵢ² = 1/4` (`Protocol.boundedErrorClass`). The scientist
withholds the 900 zero/one outcomes.

Under `H₀` the OLS contrast numerator is exactly the weighted error sum
`N = ∑ᵢ γᵢ εᵢ`, `γ = olsWeights X a`, `εᵢ = Yᵢ − EYᵢ`, and (crucially) the mean-model residual
never enters `N`, so the bet is valid even if `EY` is not exactly linear — only `H₀` and the
bounded-error class are used.

### The OLS weights (closed form)

Solving the normal equations `(XᵀX) c = a` with `XᵀX = [[900, 648],[648, 946.8]]`
(det `432216`) gives `c = (XᵀX)⁻¹ a = (−1/667, 25/12006)` (proved in `Proposal.lean` as
`inv_XtX_mulVec_a`). Hence the weight of a unit in dose group `g` is

```
γ_g = −1/667 + d_g · (25/12006),      d = (0, 0.1, 0.5, 1, 2),
```

the same for all 180 units of a group:

| group g | dose d_g | γ_g (exact) | γ_g (approx) |
|---|---|---|---|
| 0 | 0.0 | −18/12006 | −0.00149925 |
| 1 | 0.1 | −31/24012 | −0.00129102 |
| 2 | 0.5 | −11/24012 | −0.00045811 |
| 3 | 1.0 |   7/12006 |  0.00058304 |
| 4 | 2.0 |  32/12006 |  0.00266533 |

All five are nonzero (the weight vanishes only at the pivot dose `0.72`, which is not in the
design), which is the hypothesis `hb` needed by the library bets. This is `olsWeights_ne_zero`.

## Method chosen: the two-sided grid average of sharp two-point e-variables (`gridBet`)

I submit `proposal = Protocol.gridBet post B s (k := 7) lam …` with `B = 1`, `s = 1/2`, and the
geometric grid `λⱼ ∈ {8, 16, 32, 64, 128, 256, 512}`. Its payout on data `w` is

```
e(w) = (1 / (2k)) · Σⱼ [ e_{λⱼ}(w) + e_{λⱼ}^−(w) ],        k = 7,
```

where the component bets are the **exact two-point (sharp Bennett) e-variables**

```
e_λ(w)  = exp( λ · aᵀβ̂(w) ) / D(λ),      aᵀβ̂(w) = Σᵢ γᵢ wᵢ  (the estimated slope),
e_λ^−(w)= exp(−λ · aᵀβ̂(w) ) / D(λ),
D(λ)    = ∏ᵢ G(λ, (γᵢ sᵢ)², |γᵢ| Bᵢ) = ∏_{g=0}^{4} G(λ, (γ_g/2)², |γ_g|)^{180},
```

and `G` is the mean-zero two-point mgf

```
G(λ, v, b) = (b/(b+v/b))·e^{−λ v/b} + ((v/b)/(b+v/b))·e^{λ b}.
```

`e_λ^−` is the `a ↦ −a` mirror (`Posting.neg`); it shares the denominator `D(λ)` and only flips
the sign in the exponent, so it tests the opposite (protective) tail.

### Numerical evaluation from the withheld data

Let `S_g = Σ_{i ∈ group g} Yᵢ` be the number of deaths in group `g` and
`N = Σ_g γ_g S_g` the estimated slope. Then

```
e(data) = (1/14) · Σ_{λ ∈ {8,16,32,64,128,256,512}} ( e^{λN} + e^{−λN} ) / D(λ),
D(λ)    = Π_{g=0}^{4} G(λ, (γ_g/2)², |γ_g|)^{180}.
```

Reject-style reading of the guarantee: for any `c > 0`, `P(e ≥ c) ≤ 1/c` under `H₀` (e.g.
`e ≥ 20` certifies evidence at the `1/20` level).

### Why this choice

* **Use the variance bound, sharply.** Three e-variables are available in the library for this
  class: Hoeffding (`hoeffding_evalue`, sub-Gaussian proxy `Σ(γᵢBᵢ)²`), Bernstein
  (`bernstein_evalue`, sub-gamma, needs `λM < 3`), and the two-point/Bennett bound
  (`two_point_evalue`). The two-point bound is the **exact** worst-case mgf over the class
  (maximised by a two-point law on `{b, −v/b}`), so `G(λ,·,·) ≤` the Hoeffding and Bernstein
  mgf bounds for every `λ`; it has the smallest valid denominator and hence the largest payout.
  I therefore rejected Hoeffding (discards the declared `Var ≤ 1/4`) and Bernstein (looser than,
  and dominated by, the sharp two-point bound; also carries the `λM < 3` restriction).

* **Hedge the unknown sign.** A single one-sided `twoPointBet` at one `λ` is optimal only if the
  slope's sign and size are known. The direction of the dose–mortality trend is genuinely unknown
  a priori (the extract could be toxic or protective) and the data is withheld, so committing to
  one tail risks near-zero (even `< 1`) evidence if wrong. `gridBet` averages the `+λ` and `−λ`
  bets, so it gains whichever way the trend runs, at the cost of only the constant factor `1/(2k)`.

* **Hedge the unknown magnitude.** The log-optimal `λ` for a true contrast `μ` is `≈ μ/σ²` in the
  small-`λ` regime, where `σ² = Σ(γᵢ sᵢ)² = (1/4)·180·Σ_g γ_g² ≈ 5.21·10⁻⁴` (so the null SD of the
  slope estimate is `σ ≈ 0.0228`). For plausible mortality slopes `μ ∈ [0.01, 0.3]` this is
  `λ ∈ [≈19, ≈577]`. The geometric grid `{8,…,512}` (ratio 2) always has a point within a factor
  `√2` of the optimum, so the mixture stays within a small constant of the oracle-tuned two-point
  bet, while remaining valid for any `μ` and any sign. The grid is deliberately geometric (adaptation
  to an unknown scale) rather than linear.

### Alternatives considered and rejected

1. **Hoeffding e-variable** — ignores the declared variance bound; strictly looser normaliser.
2. **Bernstein e-variable** — uses the variance but is dominated by the sharp two-point bound and
   restricted to `λM < 3`.
3. **Single one-sided `twoPointBet` at one `λ`** — maximal evidence only under a correctly guessed
   sign and magnitude; fragile under the withheld data. (It is literally the `k = 1`, one-tail
   special case of what I submit.)
4. **A continuous method-of-mixtures / prior over `λ`** — could shave the `1/(2k)` factor, but
   needs a fresh proof that the mixture integral is an e-variable (integrability, Fubini); the
   library only certifies finite averages (`EValue.IsEVariable.average`). Not worth the proof risk
   for a sub-constant gain, so I use a finite grid, which the library already proves valid.

## What remains unproved

Nothing about **validity**: `proposal : Protocol.Bet post (𝒜 Ω)` is a complete term, machine
checked by `lake build Proposal`, with `#print axioms proposal` reporting only
`[propext, Classical.choice, Quot.sound]` — no `sorry`, no new axioms, no `native_decide`, no
`admit`. The protocol's guarantee (`Bet.guarantee`: `P(e ≥ c) ≤ 1/c` under `H₀`) therefore applies.

The only non-theorem content is the **statistical design choice** of the grid (`k = 7`,
`λ ∈ {8,…,512}`, both signs). The e-variable is valid for *any* nonnegative `λ`-grid; the specific
grid is justified above by the effective null variance `σ² ≈ 5.21·10⁻⁴`, not by a formal
optimality theorem. The sharpness of the underlying two-point mgf bound itself is already a proved
theorem in the library (`BoundedError.two_point_mgf_le`).
