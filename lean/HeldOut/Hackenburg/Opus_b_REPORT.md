# Proposal report — posting `hackenburg_s2`

## Summary

`Proposal.lean` defines

```lean
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet post (CleanRun.B1 (1956 + 7994)) (CleanRun.sHalf (1956 + 7994))
    (k := 10) (by norm_num) gridLam gridLam_nonneg Proposal.hb
```

the paper's **grid-averaged two-point (sharp-Bennett) e-variable**: a uniform mixture, over a
geometric grid of ten tuning parameters `λⱼ` and over the two signs `±λⱼ`, of the exact extremal
two-point e-variables for the bounded-error class. It compiles under `lake build Proposal` with no
`sorry`, no `admit`, no `native_decide`, and `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` (the standard Lean/Mathlib axioms; no new axioms, no
`sorryAx`).

> Note: the shipped `Posting.olean` was stale (built from an earlier `104 + 106` version); a
> `lake build Posting` was required first to regenerate it from the current `1956 + 7994` source.
> `Posting.lean` itself was not modified.

## The e-variable as a function of the data

Write `ȳ₀` for the mean of the control group (outcomes `Y₁…Y₁₉₅₆`) and `ȳ₁` for the mean of the
persuasion group (`Y₁₉₅₇…Y₉₉₅₀`). The OLS contrast is the observed difference of group means

```
Δ(y) = aᵀβ̂(y) − v = ȳ₁ − ȳ₀        (a = (−1,1), v = 0).
```

The OLS weights are `γᵢ = −1/n₀` on the control group and `γᵢ = +1/n₁` on the persuasion group
(`n₀ = 1956`, `n₁ = 7994`); these are everywhere nonzero, which is the one design fact the bet
needs (lemma `Proposal.hb`). With the declared bounds `Bᵢ = 1`, `sᵢ = 1/2`, the per-observation
sharp two-point mgf factor `G(λ,v,b) = (b/(b+v/b))e^{−λv/b} + ((v/b)/(b+v/b))e^{λb}` specialises
(using `v/b² = 1/4`, so the extremal two-point law has mass `1/5` at the top atom) to

```
G₀(λ) = (4/5)·e^{−λ/(4n₀)} + (1/5)·e^{λ/n₀}
G₁(λ) = (4/5)·e^{−λ/(4n₁)} + (1/5)·e^{λ/n₁}
```

The normalising denominator at grid point `λ` is the product over all observations

```
D(λ) = G₀(λ)^{n₀} · G₁(λ)^{n₁}.
```

With the grid `λⱼ = 2^{j+2}` for `j = 0,…,9` (i.e. `4, 8, 16, …, 2048`), the submitted e-variable
evaluates to

```
            1    9   exp(λⱼ·Δ(y)) + exp(−λⱼ·Δ(y))
E(y)  =    ──  · Σ   ─────────────────────────────
           2·10 j=0            D(λⱼ)
```

This is nonnegative and, under any law of the assumption class satisfying `H₀ : μ₁ = μ₀`, has
`∫ E dP ≤ 1` (so `P(E ≥ c) ≤ 1/c` for every `c > 0`). Large values of `E(y)` are evidence against
`H₀`. Numerically it is a closed-form function of the single statistic `Δ = ȳ₁ − ȳ₀`.

## Method and why

**The class is a composite bounded-error class, so validity requires an mgf bound that holds for
every law in it.** The library's `two_point_evalue` supplies the *sharp* bound: among all
mean-zero laws with `|X| ≤ b` and `Var ≤ v`, the mgf is maximised by the two-point law on
`{b, −v/b}`, whose mgf is exactly `G(λ,v,b)`. Dividing `exp(λ·Σγᵢεᵢ)` by `∏ᵢ G` therefore gives
the tightest valid denominator — the smallest divisor, hence the most evidence — that the declared
assumptions (`Bᵢ`, `sᵢ`) permit. Any sub-Gaussian / Hoeffding denominator (`exp(λ²Σ(γᵢBᵢ)²/2)`,
which ignores the variance bound `sᵢ`) or a Bennett/Bernstein denominator would be strictly larger
and so strictly weaker. This is why I build on the two-point bets rather than rolling a looser one.

**The growth rate fixes the scale.** For a true effect `δ = μ₁ − μ₀`, a single `λ` term grows like
`λδ − ½λ²σ²` with `σ² = Σᵢ(γᵢsᵢ)² = ¼(1/n₀ + 1/n₁) ≈ 1.59·10⁻⁴` (so `SE = σ ≈ 0.0126`). This is
maximised at `λ* = δ/σ²`, giving optimal log-growth `δ²/(2σ²)`. The optimal tuning therefore
depends on the unknown effect size, and the right `λ` ranges over roughly `[60, 2000]` for
plausible `δ ∈ [0.01, 0.3]`.

**Mixing is the robust response to not knowing `δ` or its sign (the data is withheld).**
`Protocol.gridBet` averages the `+λ` and `−λ` bets and the grid with equal weights; a mixture of
e-values is an e-value, and it tracks the best single component up to the mixture weight `1/(2k)`
(a log-loss of only `log 20 ≈ 3`, negligible against a growth that can reach the hundreds with
`n ≈ 10⁴`). Averaging over the sign costs a further `log 2` but removes any need to guess the
direction of the persuasion effect. The geometric grid `λⱼ = 2^{j+2}` keeps every targeted effect
size within a factor `√2` of some grid point, so the near-optimal `λ` is always present.

### Alternatives considered and rejected

- **Single `twoPointBet` at one `λ` (one direction).** Maximal growth *iff* both the magnitude and
  the sign of `δ` are guessed correctly; otherwise power collapses, and a wrong-sign guess makes the
  bet essentially useless (`E ≈ 0`). Since the scientist withholds the data, there is no basis for
  committing to a single `λ` or sign. Rejected: the mixture dominates under genuine uncertainty at
  negligible cost.
- **Looser denominators (Hoeffding/sub-Gaussian using only `Bᵢ`, or Bernstein).** Valid but
  strictly weaker than the sharp two-point bound, because they discard information (`Hoeffding`
  ignores `sᵢ`; `Bernstein` is a non-sharp relaxation). Rejected: less evidence for the same class.
- **Grid range / resolution.** A coarser grid or narrower range would miss the optimal `λ` for some
  plausible `δ`; a much finer/wider grid only raises the `log(2k)` penalty with no gain. The chosen
  10-point grid spanning `δ ≈ 6·10⁻⁴ … 0.33` brackets every realistic petition-signing effect.

## What remains unproved

Nothing about validity. `proposal` is a complete `Protocol.Bet`: nonnegativity, measurability and
the e-variable property (`∫ E dP ≤ 1` under `H₀` for every law in the class) are all discharged by
the library (`gridBet` / `two_point_evalue`), given only `Proposal.hb` (the weights are nonzero),
which is proved here from `CleanRun.XtX`. No `sorry`/`admit`/`native_decide`/new axioms.

The grid parameters (`k = 10`, `λⱼ = 2^{j+2}`) are a *power* choice, not a correctness condition:
`gridBet` is a valid bet for any `k > 0` and any `λⱼ ≥ 0`. If an analyst had a sharp prior on the
effect size they could re-center the grid for marginally more power, but validity would be
unchanged.
