# Proposal report — COVALENT two-group posting (condition (b), library)

## Deliverable

`Proposal.lean` defines

```
proposal : Protocol.Bet post (𝒜 Ω)
```

built as `Protocol.gridBet post (CleanRun.B1 _) (CleanRun.sHalf _) hk lamGrid hlam hb`, with the
grid `lamGrid = ![45, 90, 180, 360]`. It compiles with `lake build Proposal`, no `sorry`, no
`native_decide`, no new axioms; `#print axioms proposal` reports
`[propext, Classical.choice, Quot.sound]` only.

## Method chosen

**A uniform mixture over `±λ`, `λ ∈ {45, 90, 180, 360}`, of the sharp two-point (Bennett-extremal)
exponential e-variables for the mean-difference contrast.**

Setting: `n₀ = 799` (direct laryngoscopy), `n₁ = 812` (video), design with two indicator columns,
contrast `a = (−1, 1)`, null `H₀ : μ₁ − μ₀ = 0`. The OLS contrast weights are
`γᵢ = −1/799` for `i < 799` and `γᵢ = +1/812` otherwise (proved as `Proposal.weights_eq` by
computing `(XᵀX)⁻¹ = diag(1/799, 1/812)`), so under `H₀` the statistic
`aᵀβ̂(y) = Δ̂ = (mean of group 1) − (mean of group 0)` equals the weighted error sum
`∑ᵢ γᵢ εᵢ` with independent, mean-zero `εᵢ`, `|εᵢ| ≤ Bᵢ = 1`, `E εᵢ² ≤ sᵢ² = 1/4` — exactly the
declared class `𝒜`.

For each fixed `λ ≥ 0` the library's `Protocol.twoPointBet` is

```
e_λ(y) = exp(λ · Δ̂(y)) / D(λ),   D(λ) = ∏ᵢ G(λ, (γᵢ sᵢ)², |γᵢ| Bᵢ),
```

where `G(λ, v, b)` is the mgf of the mean-zero two-point law on `{b, −v/b}` with variance `v` —
the *extremal* mgf among all mean-zero laws with upper bound `b` and variance ≤ `v`
(`BoundedError.two_point_mgf_le`). Hence `E_P[e_λ] ≤ 1` for every `P` in the class satisfying
`H₀`: this is the tightest possible exponential denominator for this assumption class, i.e. the
e-variable with the largest growth rate among `exp(λΔ̂)/const` bets that are valid on the whole
class. The mirrored bet (contrast `−a`) covers `Δ̂ < 0`, and the uniform average over the
`2k = 8` bets is an e-variable by convexity (`EValue.IsEVariable.average`/`half_add`), packaged
as `Protocol.gridBet`.

### Choice of the grid

The variance budget of the class is `σ̄² = ∑ᵢ (γᵢ sᵢ)² = ¼(1/799 + 1/812) ≈ 6.208·10⁻⁴`
(`σ̄ ≈ 0.0249`). Against a true mean difference `Δ`, the (approximately) optimal intensity is
`λ* ≈ Δ/σ̄²`, and running at `λ = r·λ*` retains a fraction `≈ 2r − r²` of the optimal growth
exponent `Δ²/(2σ̄²)`. A geometric grid of ratio 2 therefore retains ≥ 0.91 of the exponent
anywhere inside its range, while each doubling of the grid size costs `log 2` in the mixture.
The grid `{45, 90, 180, 360}` is exactly matched to `Δ ∈ {0.028, 0.056, 0.112, 0.224}` and
covers `|Δ| ∈ [0.02, 0.32]` within factor √2 of the optimum — centred on the plausible range of
first-pass-success differences for a two-arm trial of this size (effects below 0.02 are
undetectable at n ≈ 1600 by any valid e-variable; effects above ~0.3 are implausible for this
endpoint). Both signs get equal weight since the direction (video vs direct) is genuinely
contested in the perioperative literature.

Numerical behaviour (computed from the formula below):

| observed Δ̂ | 0 | ±0.04 | ±0.06 | ±0.08 | ±0.10 | ±0.12 | ±0.15 |
|---|---|---|---|---|---|---|---|
| e-value | 0.15 | 0.76 | 3.2 | 20.5 | 283 | 7.8·10³ | 1.6·10⁶ |

## Alternatives considered and rejected

1. **Hoeffding or Bernstein tail bound → p-value → Vovk–Wang calibration (`Ols/Calibration.lean`).**
   Rejected: the calibrator `e = 1/(2√p)` is dominated — it wastes a large constant factor
   (e.g. a 4σ effect, p ≈ 6·10⁻⁵, calibrates to e ≈ 64, versus ≈ 283 for the grid bet), and the
   Bernstein/Hoeffding tails are themselves looser than the two-point mgf bound.
2. **A single two-point bet at one λ.** Strictly better than the grid *if* the effect size were
   known (saves the `log 8` mixture cost), but loses most of its exponent whenever the truth is
   off by more than a factor ~2 and is one-sided. Rejected for lack of robustness: the direction
   and magnitude are unknown.
3. **Sub-Gaussian (Hoeffding-mgf) exponential bet.** The denominator `exp(λ²∑(γᵢBᵢ)²/2)` uses the
   range bound `Bᵢ = 1` instead of the variance bound `sᵢ = 1/2`, giving a denominator exponent 4×
   larger. Strictly dominated by the two-point bound, which uses both.
4. **Asymmetric sign weights (e.g. ¾ up / ¼ down via `IsEVariable.sum_smul`).** Expected gain
   ≈ 0.4 nats if the guessed direction is right, loss ≈ 0.7 nats if wrong; with genuine
   directional uncertainty for hyperangulated video laryngoscopy in the perioperative setting the
   expected gain is negligible, and it adds bespoke proof surface. Rejected.
5. **Finer or wider grids.** Each extra point costs `log((2k+2)/2k)` uniformly; coverage below
   `Δ ≈ 0.02` is worthless (no valid e-variable can produce evidence there at this n and declared
   variance ¼) and above `Δ ≈ 0.3` implausible. k = 4 is near the optimum of this trade-off.
6. **Continuous mixture over λ.** Would remove the grid discretisation loss (~0.1–0.2 nats) but
   requires an integral-over-λ e-variable not available in the library; not worth the proof risk.

## The e-variable as a function of the data

Data: `y ∈ ℝ^1611`, indices `0 … 798` group 0 (direct), `799 … 1610` group 1 (video).

```
Δ̂(y) = (1/812) · Σ_{i=799}^{1610} y_i  −  (1/799) · Σ_{i=0}^{798} y_i

G(λ, v, b) = ( b·exp(−λv/b) + (v/b)·exp(λb) ) / ( b + v/b )

D(λ) = G(λ, 1/(4·799²), 1/799)^799 · G(λ, 1/(4·812²), 1/812)^812

e(y) = (1/8) · Σ_{λ ∈ {45, 90, 180, 360}}  ( exp(λ·Δ̂(y)) + exp(−λ·Δ̂(y)) ) / D(λ)
```

(The mirrored posting has the same denominator since `D` depends on the weights only through
`|γᵢ|` and `γᵢ²`.) Numerically, `D(45) ≈ 1.8914`, `D(90) ≈ 13.256`, `D(180) ≈ 4.090·10⁴`,
`D(360) ≈ 2.565·10¹⁹`.

## What remains unproved

Nothing. `proposal` is fully proved: validity (expectation ≤ 1 under every law in
`𝒜 Ω` satisfying `H₀`), nonnegativity, and measurability all come from the library constructions
`Protocol.gridBet` / `Protocol.twoPointBet` / `BoundedError.two_point_evalue`, instantiated with
the posting-specific facts proved in `Proposal.lean` (`inv_XtX`, `weights_eq`, `hb_post`).
`#print axioms proposal` = `[propext, Classical.choice, Quot.sound]`. (The library file
`Clt/BerryEsseen.lean` contains a `sorry`, but nothing in the proposal depends on it, as the
axiom check confirms.)
