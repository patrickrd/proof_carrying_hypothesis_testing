# Proposal report — `mwezi_trend`, condition (a)

## Summary

`Proposal.lean` defines `proposal : Protocol.Bet post (𝒜 Ω)` and closes every goal.
`lake build Proposal` succeeds; `#print axioms proposal` reports only
`[propext, Classical.choice, Quot.sound]` (the standard Lean/Mathlib axioms) — no `sorry`,
no `native_decide`, no `admit`, no new axioms.

(Note: the shipped `Posting.olean` was stale — it still held the two-group clean-run posting
`CleanRun.twoGroupPosting 104 106`. I rebuilt it with `lake build Posting` so that `post`
resolves to the trend posting `Protocol.Posting (5 * 180) 2` actually stated in `Posting.lean`.
`Posting.lean` itself was not modified.)

## The e-variable

Let `X = CleanRunTrend.X 180 doses` be the design and `a = (0,1)`, `v = 0` the posting's contrast
and null value. Define the **contrast row vector**

```
c := X *ᵥ (((Xᵀ X)⁻¹)ᵀ *ᵥ a)        -- `cvec` in the file
```

and the worst-case **variance proxy**

```
V := (1/4) * Σ_i (c_i)²               -- `Vval`
```

The proposed e-variable is the standardized squared slope statistic

```
e(y) := (c ⬝ᵥ y)² / V                 -- `evar`
```

Writing `T = c ⬝ᵥ y = Σ_i c_i y_i`, this is `T² / V`.

### Why this c?

By the matrix adjunction `(X *ᵥ (Aᵀ *ᵥ a)) ⬝ᵥ μ = a ⬝ᵥ (A *ᵥ (Xᵀ *ᵥ μ))` (proved as
`cvec_dotProduct`, with `A = (XᵀX)⁻¹`), for the mean vector `μ = E[y]` we get

```
c ⬝ᵥ μ = aᵀ (XᵀX)⁻¹ Xᵀ μ = aᵀ β⋆ = (OLS slope of E[y] on dose).
```

So `c ⬝ᵥ μ` is **exactly** the estimand `aᵀβ⋆` that the null constrains. Concretely `c_i` is affine
in dose, `c_i = g₀ + g₁·dose_i` with `g = (XᵀX)⁻¹ a`; it up-weights the extreme doses, which is where
a genuine linear trend in mortality shows up. The statistic `T = c ⬝ᵥ y` is the natural (unnormalized)
slope estimate, so `e` grows quadratically as the observed slope moves away from the null value `0` —
evidence against `H₀` in either direction.

### Why the quadratic (χ²-type) form

Under any law in the class satisfying `H₀`, `T` is a sum of **independent**, mean-centred, bounded
terms with `E[T] = c ⬝ᵥ μ = 0`. Hence

```
E[T²] = Var[T] = Σ_i c_i² Var[y_i] ≤ Σ_i c_i² · (1/4) = V,
```

using independence (cross-covariances vanish) and the declared bound `Var[y_i] ≤ s_i² = 1/4`.
Therefore `E[e(y)] = E[T²]/V ≤ 1`, and `e ≥ 0` everywhere, so `e` is a valid e-variable.

`V = (1/4)Σc_i²` is the *smallest* constant for which this holds across the whole class (it uses the
worst-case variance `1/4`), so among quadratics `T²/V` it is the most powerful valid choice — no
slack is left on the table beyond what the variance bound forces. It also needs only the
second-moment information the class provides, which is what makes the proof fully elementary.

## The inequality it rests on

The expectation bound is the chain

```
∫ e(y) dP = (∫ T² dP) / V = Var[T]/V = (Σ_i c_i² Var[y_i]) / V ≤ (Σ_i c_i² · 1/4)/V = V/V ≤ 1,
```

whose two non-trivial ingredients are:

1. **`E[T²] = Var[T]`** because `E[T] = 0` under the null (`variance_eq_integral` + `hc0`), where
   `hc0 : c ⬝ᵥ μ = 0` comes from `NullHolds` via the adjunction identity.
2. **`Var[T] = Σ_i c_i² Var[y_i]`** from pairwise independence (`ProbabilityTheory.IndepFun.variance_sum`,
   fed by `iIndepFun.indepFun` + `IndepFun.comp`), then `Var[y_i] ≤ 1/4` from the class's variance bound.

The final `V/V ≤ 1` is `div_le_one_of_le₀` (valid even in the degenerate `V = 0` case, where `e ≡ 0`,
since in Lean `x / 0 = 0`; no proof that `V > 0` is needed).

Nonnegativity (`sq_nonneg / Vval_nonneg`), measurability (finite sum/product/power/division), and
integrability (`T` is bounded ⇒ `MemLp 2` ⇒ `T²` integrable) are all discharged directly.

## What remains unproved

Nothing in the formal claim: the term `proposal` type-checks as `Protocol.Bet post (𝒜 Ω)` with the
validity obligation fully proved for every probability law in the class that satisfies `H₀`, over an
arbitrary measurable space `Ω`.

Modelling caveats (outside the Lean obligation, inherited from the posting's declared assumptions):
the validity of `E[e] ≤ 1` relies on the scientist's declared judgements — independence of all 900
flies (including flies sharing a vial) and `Var y_i ≤ 1/4` / `|y_i − E y_i| ≤ 1` (automatic for 0/1
outcomes). If fly-to-fly independence within a vial fails, the cross-covariances in step (2) need not
vanish and the bound can break; that is a property of the posted assumption class, not of this proof.

A strictly more *powerful* alternative would be a one-sided / exponential (sub-Gaussian) e-variable
tuned to the expected direction (mortality increasing in dose); that was not pursued because the
quadratic e-value already extracts the optimal use of the declared second-moment bound and admits a
fully elementary, axiom-clean Lean proof, whereas an exponential e-value would require formalizing a
Hoeffding-type MGF bound for sums of independent bounded variables.
