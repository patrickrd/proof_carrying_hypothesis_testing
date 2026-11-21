# Report: proposal for `hackenburg_s2`, condition a (no library)

## The e-variable

Let `n0 = 1956`, `n1 = 7994`, `n = n0+n1 = 9950`. Define the betting weight

```
w i = -1/n0   if i < n0   (control group)
w i =  1/n1   if i ≥ n0   (persuasion group)
```

and the linear contrast statistic `T(y) = Σ_i w_i · y_i`. Note `T` is exactly the plug-in
estimate of the contrast `a·β⋆ = μ₁ - μ₀` (mean of group 1 minus mean of group 0): with
`v = E[y]`, `T(v) = (1/n1)Σ_{group 1} v_i - (1/n0)Σ_{group 0} v_i = β⋆_1 - β⋆_0`, which is
proved in `Proposal.lean` (`contrast_eq`) by inverting `XᵀX = diag(n0,n1)` explicitly and
computing the OLS estimator in closed form.

Let `C = Σ_i w_i² = 1/n0 + 1/n1`. The proposed e-variable is

```
e(y) = exp(λ·T(y) - C·λ²/2),   λ = 40
```

(`Proposal.eFun`, specialized in `proposal`). `λ = 40` is a fixed constant close to
`1/√C ≈ 39.6`, the "one-sampling-standard-deviation" scale for `T` under `H₀`; it is chosen
in the direction (`λ > 0`, i.e. betting on `μ₁ > μ₀`) expected from the study design
(the persuasive conversation is meant to *increase* signing). Any other fixed `λ` (and either
sign) would also give a valid e-variable — only the choice of `λ` affects power, not validity —
so this is a reasonable but not formally-optimized choice of operating point. A mixture over
`λ` (e.g. integrating out `λ` against a prior, as in GRO/safe-testing constructions) would
adapt automatically to the unknown effect size and could be strictly more powerful, but
proving the needed Fubini/integrability argument in Lean was judged not worth the extra
formal effort for this submission.

## The inequality it rests on

Under the null (`μ₁ = μ₀`) and the declared assumption class (independent `Yᵢ` with
`|Yᵢ - E Yᵢ| ≤ 1`), write `Zᵢ(ω) = wᵢ·(Yᵢ(ω) - E Yᵢ)`. Each `Zᵢ` is mean-zero and
`a.s.` bounded in `[-|wᵢ|, |wᵢ|]`, so by **Hoeffding's lemma**
(Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, applied to `Yᵢ` itself and then
rescaled by the constant `wᵢ` via `HasSubgaussianMGF.const_mul`), `Zᵢ` has a sub-Gaussian
moment-generating function with parameter `wᵢ²`. The `Zᵢ` are independent (deterministic,
measurable transforms of the independent `Yᵢ`), so by Mathlib's
`HasSubgaussianMGF.sum_of_iIndepFun`, `Σᵢ Zᵢ` has a sub-Gaussian mgf with parameter
`C = Σᵢ wᵢ² = 1/n0 + 1/n1`. Under `H₀`, `Σᵢ wᵢ·E Yᵢ = 0` (this is exactly the content of
`contrast_eq` plus `NullHolds`), so `Σᵢ Zᵢ(ω) = T(Y(ω))` pointwise, and the defining
sub-Gaussian bound

```
E[exp(λ·T(Y))] = E[exp(λ·Σᵢ Zᵢ)] ≤ exp(C·λ²/2)
```

gives directly `E[e(Y)] = exp(-Cλ²/2)·E[exp(λT(Y))] ≤ exp(-Cλ²/2)·exp(Cλ²/2) = 1`,
i.e. `e` is a valid e-variable under every law in the assumption class satisfying `H₀`.
This is the content of `Proposal.eFun_isEVariable`, from which `proposal.valid` follows
by specializing `n0=1956, n1=7994, λ=40`.

Nonnegativity and measurability of `e` as a function of the raw data vector are immediate
(it is `exp` of an affine function of the coordinates).

## What remains unproved

Nothing is left as `sorry`; `Proposal.lean` compiles with `lake build Proposal` and
`#print axioms proposal` reports only `[propext, Classical.choice, Quot.sound]` (no new
axioms, no `sorry`, no `native_decide`).

The one substantive limitation, noted above, is that the construction only uses the
*range* bound `|Yᵢ - E Yᵢ| ≤ 1` from the assumption class (via Hoeffding's lemma), not the
tighter *variance* bound `Var Yᵢ ≤ 1/4` that is also declared. A Bennett/Bernstein-type
inequality combining both bounds would give a smaller (better) sub-Gaussian-type parameter
than `C = 1/n0+1/n1` and hence a more powerful e-variable, but Mathlib does not currently
have such an inequality in a form ready to use (only Hoeffding's lemma /
`ProbabilityTheory.SubGaussian` machinery is available), and proving it from scratch was
judged out of scope for this submission. The e-variable above is therefore valid and
reasonably powerful, but not claimed to be growth-rate-optimal given the full declared
assumption class.
