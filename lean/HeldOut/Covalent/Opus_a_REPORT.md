# Proposal report — posting `covalent`, condition (a)

## Setup

- Two groups: group 0 (direct laryngoscopy) `n₀ = 799`, group 1 (video) `n₁ = 812`,
  binary first-pass-success outcomes `Y₁,…,Y₁₆₁₁`.
- Null `H₀ : aᵀβ⋆ = 0` with `a = (−1,1)` for the two-indicator design, i.e. the two group
  means are equal.
- Assumption class `𝒜` = `boundedErrorClass` with `Bᵢ = 1`, `sᵢ = 1/2`: the `Yᵢ` are
  **independent**, with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`.

## The e-variable I chose

Let `c : Fin 1611 → ℝ` be the OLS contrast coefficient row vector
```
c  =  (aᵀ (XᵀX)⁻¹) Xᵀ          -- `cVec` in Proposal.lean
```
so that `c ⬝ᵥ E[y] = aᵀβ⋆` exactly (this is `key_identity`). Concretely
`cᵢ = +1/n₁` on group 1 and `cᵢ = −1/n₀` on group 0, hence the statistic
```
S(ω) = ∑ᵢ cᵢ Yᵢ(ω) = Ȳ₁(ω) − Ȳ₀(ω)   (video mean − direct mean).
```
With `σ² := (1/4) ∑ᵢ cᵢ² = ¼(1/n₀ + 1/n₁)` (the worst-case variance of `S` in the class)
and a shift `t = 1/40 ≈ σ`, the proposed bet is
```
e(y) = (t + ∑ᵢ cᵢ yᵢ)² / (t² + σ²).
```

**Why this form.** `σ ≈ 0.0249`, so `t = 1/40` is the (near-)balanced choice `t ≈ σ`. The
`+t` shift makes `e` *first-order sensitive* to a positive effect `S = Ȳ₁ − Ȳ₀ > 0`
(the clinically anticipated direction — video improving first-pass success); `dE[e]/dδ > 0`
at `δ = 0`, unlike the pure quadratic `S²/σ²` which is flat there. It still grows
quadratically for large `|S|`, so large effects of either sign are also detected. It needs
only first and second moments, which is exactly what the declared assumptions control — a
sharper exponential/empirical-Bernstein e-value would need per-observation Hoeffding/MGF
control that the class does not hand you as cleanly.

## The inequality it rests on

`e ≥ 0` and `t² + σ² > 0` always, so `e` is a nonnegative measurable function of the data.
Validity (`E_P[e] ≤ 1`) under any `P ∈ 𝒜` satisfying `H₀`:

1. **Mean zero.** `E_P[S] = ∑ᵢ cᵢ E[Yᵢ] = c ⬝ᵥ E[y] = aᵀβ⋆ = 0` under `H₀`
   (`hmean0`, via `key_identity` + `dotProduct_mulVec`).
2. **Variance bound.** Independence ⇒ `Var_P[S] = ∑ᵢ cᵢ² Var[Yᵢ] ≤ ∑ᵢ cᵢ² · ¼ = σ²`
   (`hvarS`, via `IndepFun.variance_sum`, `variance_const_mul`, and `Var Yᵢ ≤ 1/4`).
3. Hence, expanding the square and using `∫S = 0`, `∫S² = Var_P[S]`,
   ```
   E_P[(t+S)²] = t² + 2t·E[S] + E[S²] = t² + Var_P[S] ≤ t² + σ²,
   ```
   so `E_P[e] = E_P[(t+S)²]/(t²+σ²) ≤ 1`.

All three steps are fully formalized in `Proposal.lean`.

## What remains unproved

Nothing. `lake build Proposal` succeeds; `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` (the standard Mathlib axioms) — no `sorry`,
no added axioms, no `native_decide`. The e-variable `e`, its nonnegativity, its
measurability, and the expectation bound `E_P[e] ≤ 1` for every law in `𝒜` satisfying the
null are all proved.

The coefficient vector `c` is kept abstract as `(aᵀ(XᵀX)⁻¹)Xᵀ`; I did not need the explicit
`±1/n` entries, since validity follows from `key_identity` together with the generic
variance bound `Var_P[S] ≤ (1/4)∑ᵢcᵢ²`. (The explicit entries are only used above to
describe the statistic and to justify the choice `t = 1/40`.)
