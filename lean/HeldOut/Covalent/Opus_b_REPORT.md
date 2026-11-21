# Proposal report — posting `covalent`, clean run condition (b) (library)

## The problem

The posting `post : Protocol.Posting (799 + 812) 2` is the two-group COVALENT design: group 0
(direct laryngoscopy, `n₀ = 799`), group 1 (video, `n₁ = 812`), two indicator columns,
contrast `a = (−1, 1)`, null value `v = 0`. The null hypothesis is `H₀ : μ₁ − μ₀ = 0` (equal
first-pass-success rates). The assumption class is

    𝒜 Ω = Protocol.boundedErrorClass (B₁ = 1) (s = 1/2)

i.e. independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` (any outcome in `[0,1]`).

The deliverable is a valid e-variable `e : (Fin 1611 → ℝ) → ℝ` of the data, with a Lean proof
that `E_P[e] ≤ 1` for every `P ∈ 𝒜 Ω` satisfying `H₀`.

## Key geometry of this posting

The OLS contrast weights `γ = olsWeights post.X post.a` are

    γᵢ = −1/n₀ = −1/799   (i in group 0),      γᵢ = +1/n₁ = +1/812   (i in group 1).

Hence the contrast estimate is exactly the difference of group means,

    N(y) = aᵀβ̂(y) = ∑ᵢ γᵢ yᵢ = ȳ₁ − ȳ₀ .

The (bound-declared) variance of `N` is

    V = ∑ᵢ (γᵢ sᵢ)² = 1/(4n₀) + 1/(4n₁) = 1/3196 + 1/3248 ≈ 6.2077×10⁻⁴,
    √V ≈ 0.024915.

So a true contrast `Δ = μ₁ − μ₀` has standardized size `z = Δ/√V ≈ 40.14·Δ`.

## Method chosen: the two-sided geometric-grid two-point (Bennett) bet

`proposal` is `Protocol.gridBet` instantiated at `B = 1`, `s = 1/2`, grid
`λ ∈ {30, 60, 120, 240}` (and the sign-flipped mirrors supplied by `gridBet`), `k = 4`.

### Explicit formula (for numerical evaluation)

Let `G` be the sharp two-point (Bennett) mgf bound used by the library,

    G(λ, v, b) = (b/(b+v/b))·e^{−λ·v/b} + ((v/b)/(b+v/b))·e^{λ·b}
               = p·e^{λb} + (1−p)·e^{−λv/b},   p = v/(b² + v)   (worst-case mgf of a
               mean-zero law with support ≤ b and variance ≤ v).

For each grid point `λⱼ` define the normaliser

    Dⱼ = ∏ᵢ G(λⱼ, (γᵢ/2)², |γᵢ|)
       = G(λⱼ, (1/1598)², 1/799)^{799} · G(λⱼ, (1/1624)², 1/812)^{812}.

Because `G` depends on `γ` only through `γ²` and `|γ|`, the mirror (`γ ↦ −γ`) has the same
normaliser, and the sign-flipped numerator is `e^{−λⱼN}`. Therefore the proposal evaluates to

    e(y) = (1/8) ∑_{j=1}^{4} [ e^{λⱼ N(y)}/Dⱼ + e^{−λⱼ N(y)}/Dⱼ ]
         = (1/4) ∑_{j=1}^{4} cosh( λⱼ · (ȳ₁ − ȳ₀) ) / Dⱼ ,     N(y) = ȳ₁ − ȳ₀,

with `λ ∈ {30, 60, 120, 240}`. This is a pure function of the data (the two group sums), so it
is directly computable once the withheld data are revealed.

### Why this e-variable

* **Sharpest per-λ denominator.** Among the bounds in the library — Hoeffding
  (`exp(λ²∑(γᵢBᵢ)²/2)`), Bernstein (sub-gamma), and the two-point/Bennett bound
  `∏ᵢ G` — the two-point bound is the *exact* worst-case mgf over the declared class
  (mean zero, support `≤ |γᵢ|`, variance `≤ (γᵢsᵢ)²`). It dominates the other two pointwise, so
  for a fixed `λ` it yields the largest e-value, i.e. the most evidence. `gridBet`/`twoPointBet`
  already use it.
* **Two-sided (robust to the unknown sign of the effect).** A single one-sided `twoPointBet`
  is a bet on the direction of `μ₁ − μ₀`; if the guess is wrong the payoff is `< 1`
  (evidence *for* the null). Since the scientist withholds the data and the sign of the effect
  is not known a priori, we must hedge both directions. `gridBet` averages the `+λ` bet with its
  `−λ` mirror, so evidence accrues whichever way the null fails.
* **Grid over magnitude (robust to the unknown effect size).** The growth-optimal single `λ`
  for a true contrast `Δ` is `λ* = Δ/V ≈ 40.14·z`. Not knowing `Δ`, we average a geometric grid.
  Ratio 2 keeps the efficiency factor `2r − r²` (for `r = λ/λ*`) at `≥ 0.83` of the oracle
  between adjacent grid points. The grid `{30, 60, 120, 240}` targets standardized effects
  `z ≈ {0.75, 1.5, 3.0, 6.0}` (via `z = λ√V`), i.e. absolute risk differences
  `Δ ≈ {0.019, 0.037, 0.075, 0.149}` — covering the full range of clinically plausible
  first-pass-success differences while keeping the averaging penalty `log(2k) = log 8 ≈ 2.08`
  nats small. Thus for any plausible alternative the realized log-evidence is within ≈ 2.1 nats
  of the oracle `z²/2`.

### Alternatives considered and rejected

1. **Single one-sided `twoPointBet` at one `λ`.** Rejected: no robustness to the sign of the
   effect (anti-evidence if the direction is guessed wrong) and none to its magnitude.
2. **`gridBet` with `k = 1` (two-sided, one magnitude).** Rejected: robust to sign but not to
   magnitude; a wrong single `λ` loses evidence quadratically.
3. **Hoeffding / Bernstein e-variables** (`hoeffding_evalue`, `bernstein_evalue`). Rejected:
   their denominators are looser than the two-point bound, giving strictly less evidence.
4. **A continuous mixture (method of mixtures / normal-mixture e-value).** This is the
   theoretical ideal for an unknown `Δ`, but it is not available in `Ols/` and proving its
   validity from scratch is out of scope. The finite geometric grid approximates it within the
   modest `log(2k)` factor above.
5. **A hand-built e-variable from scratch.** Rejected: large and error-prone proof burden with
   no evidence gain over the library's already-optimal two-point construction.

## What is proved, and what is not

* **Proved (machine-checked).** `Proposal.lean` compiles under `lake build Proposal` with no
  `sorry`, no `admit`, no `native_decide`, and `#print axioms proposal` reports only
  `[propext, Classical.choice, Quot.sound]` — the three standard Lean/Mathlib axioms, no new
  ones. The validity of `proposal` as an e-variable for every `P ∈ 𝒜 Ω` satisfying `H₀`
  (nonnegativity, measurability, and `E_P[e] ≤ 1`) is a complete proof, delivered by
  `Protocol.gridBet`; the only posting-specific obligation discharged here is the positivity of
  the contrast weights (`hb_post`, `|γᵢ| = 1/799` or `1/812 > 0`). The protocol guarantee
  `P(e ≥ c) ≤ 1/c` then follows from `Bet.guarantee`.
* **Not a formal theorem (design choices).** Optimality is not claimed as a theorem: `proposal`
  is the best *robustly available* e-variable in the library, not a proved growth-rate-optimal
  one. Two gaps are deliberate design choices, not unproved lemmas: (i) the finite grid
  approximates the continuous mixture up to the `log(2k)` factor; (ii) the grid endpoints
  `{30,60,120,240}` encode a prior over the plausible effect size and are justified
  quantitatively above rather than proved optimal.
