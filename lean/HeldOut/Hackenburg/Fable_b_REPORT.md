# Report: proposal for posting `hackenburg_s2`

## The posting

Two-group comparison with the indicator design: group 0 (control) has `n0 = 1956`
outcomes, group 1 (persuasion) has `n1 = 7994`. Contrast `a = (−1, 1)`, null value
`v = 0`, so `H₀ : μ₁ = μ₀`. Assumption class `𝒜`: independent outcomes with
`|Yᵢ − E Yᵢ| ≤ Bᵢ = 1` and `Var Yᵢ ≤ sᵢ² = 1/4` (satisfied by any `[0,1]`-valued
outcome, in particular the binary petition-signing indicator).

For this design the OLS contrast is `aᵀβ̂ = ȳ₁ − ȳ₀` (difference of group means),
and the OLS weights are `γᵢ = −1/1956` on group 0 and `γᵢ = +1/7994` on group 1
(proved in `Proposal.lean`, lemma `weights_eq`).

## Method chosen

**A convex mixture of exact two-point (sharp-Bennett) e-variables**, built from the
library's `Protocol.twoPointBet` and combined with `EValue.IsEVariable.sum_smul`.

Each component at parameter `λ ≥ 0` is

```
E_λ(y) = exp(λ · (ȳ₁ − ȳ₀)) / D(λ),
```

where `D(λ) = ∏ᵢ G(λ, (γᵢ sᵢ)², |γᵢ| Bᵢ)` and `G(λ, v, b)` is the moment generating
function of the mean-zero two-point law on `{b, −v/b}` with variance `v` — the *exact*
worst-case MGF over all mean-zero laws with `X ≤ b`, `E X² ≤ v` (library theorem
`two_point_mgf_le`). So for a one-sided bet of the form `exp(λN)/const`, this
denominator is the smallest constant that is valid over the whole declared class:
no bet in this family can be improved under the posted assumptions.

Since the true effect size is unknown, I average over a geometric grid of `λ`.
The variance proxy is `V = Σᵢ (γᵢ sᵢ)² = (1/4)(1/1956 + 1/7994) ≈ 1.591·10⁻⁴`
(sd of `ȳ₁ − ȳ₀` at worst-case variance ≈ 0.0126); the component `E_λ` is roughly
optimal against the alternative `δ = μ₁ − μ₀ ≈ λV`. The grid

```
λ ∈ {60, 85, 120, 170, 240, 340, 480, 680, 960, 1360, 1920, 2720}   (weight 1/13 each)
```

targets effects `δ ≈ 0.01 … 0.43` on the probability scale in multiplicative steps of
`√2` (worst-case tuning loss within the covered range ≤ ~4% of the log-evidence
exponent). Direction: the study's persuasion arm is designed to *increase* petition
signing, so 12/13 of the mass bets on `μ₁ > μ₀`. As a hedge against a backlash
(negative) effect I put weight 1/26 on each of two mirrored bets (`Posting.neg`,
i.e. `exp(−λ(ȳ₁ − ȳ₀))/D(λ)`) at `λ ∈ {120, 480}`, targeting `δ ≈ −0.02` and `−0.08`.

A convex combination of e-variables is an e-variable (`sum_smul`), so validity holds
exactly, finite-sample, under every law in the class satisfying `H₀`.

## Alternatives considered and rejected

* **`Protocol.gridBet` (the library's ready-made grid average).** Symmetric: it puts
  half the mass on the negative direction, wasting a factor ~2 given the strong prior
  that persuasion increases signing; its weights are also fixed at `1/(2k)`. The custom
  mixture strictly dominates it in expected log-payout for positive effects at
  essentially no extra proof cost.
* **A single `twoPointBet` at one λ.** Maximal payout if the effect is guessed
  correctly, but badly mis-tuned λ can lose almost all the evidence. The 14-point
  mixture costs at most `log 13 ≈ 2.6` nats relative to the best grid point and is
  robust across two orders of magnitude of effect size.
* **Hoeffding/Bernstein tail bounds (`hoeffding_tail`, `bernstein_tail`).** These give
  p-values, not e-variables; the protocol demands a `Bet`. Converting a p-value with the
  calibrator in `Ols/Calibration.lean` is strictly dominated by betting directly, and the
  Bernstein/Hoeffding MGF bounds are weaker than the exact two-point bound used here.
* **Asymptotic (CLT/t-test) routes (`Clt/*`, `Ols/TTest.lean`, `Ols/Welch.lean`).**
  Nothing there yields a finite-sample valid `Bet` for this class (and the Berry–Esseen
  file contains a `sorry`). The two-point route is exact at n = 9950 and loses little
  against a Gaussian-based oracle at these λ (`λ·|γᵢ| ≤ 1.4`).
* **Data-adaptive / sequential λ.** The protocol's bet is a single function of the full
  data vector, so within-sample plug-in tuning would require new validity theory not in
  the library; the mixture achieves nearly the same adaptivity guarantee at zero risk.

## The e-variable (numerical formula)

Let `ȳ₀ = (1/1956) Σ_{i=1}^{1956} yᵢ`, `ȳ₁ = (1/7994) Σ_{i=1957}^{9950} yᵢ`, and
`d = ȳ₁ − ȳ₀`.

For a group of size `m`, each of its `m` factors of the denominator is (with
`b = 1/m`, `v = 1/(4m²)`, `c = v/b = 1/(4m)`, `b/(b+c) = 4/5`):

```
G_m(λ) = (4/5)·exp(−λ/(4m)) + (1/5)·exp(λ/m),
D(λ)   = G_1956(λ)^1956 · G_7994(λ)^7994 .
```

(The mirrored bet has the same denominator since `|γᵢ|` is unchanged under `a ↦ −a`.)

The proposal's payout is

```
E(y) = Σ_{λ ∈ {60, 85, 120, 170, 240, 340, 480, 680, 960, 1360, 1920, 2720}} (1/13) · exp(λd) / D(λ)
     + Σ_{λ ∈ {120, 480}}                                                     (1/26) · exp(−λd) / D(λ) .
```

Reference values (exact evaluation of the formula above):

| d = ȳ₁ − ȳ₀ | E (payout) |
|---:|---:|
| 0.00 | 0.15 |
| +0.02 | 1.0 |
| +0.03 | 4.1 |
| +0.05 | 3.1·10² |
| +0.08 | 1.9·10⁷ |
| +0.12 | 1.5·10¹⁷ |
| +0.20 | 1.4·10⁴⁷ |
| −0.05 | 9.2 |
| −0.10 | 1.1·10¹¹ |

## Verification status

`lake build Proposal` succeeds with **no sorry, no new axioms, no native_decide**:

```
info: Proposal.lean:120:0: 'proposal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Nothing remains unproved. (The `sorry` warning that appears during the build lives in
`Clt/BerryEsseen.lean`, an untouched library file on which `proposal` does not depend,
as the `#print axioms` output confirms.)
