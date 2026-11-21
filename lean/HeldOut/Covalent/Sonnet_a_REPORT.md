# Report: proposal for the `covalent` posting (condition a)

## The e-variable

Let `wᵢ = -1/n0` for `i` in group 0 (direct laryngoscopy, `n0 = 799`) and `wᵢ = 1/n1` for `i` in
group 1 (video laryngoscopy, `n1 = 812`). The weighted sum

    T(y) = Σᵢ wᵢ yᵢ = Ȳ₁ - Ȳ₀

is exactly the posting's contrast `aᵀβ̂` evaluated on the *sample* (`a = (-1, 1)`), since the
two-indicator design makes OLS reduce to the two group sample means (`Proposal.lean`,
`olsEstimator_twoGroup`, `contrast_eq_weightedSum`).

The proposed e-variable is an equally-weighted mixture of 8 exponential test-martingale
e-values, targeting different signed standardized effect sizes:

    e(y) = (1/8) Σⱼ exp( λⱼ T(y) - c·λⱼ²/2 ),   c = 1/n0 + 1/n1,
    λ ∈ {15, 30, 50, 80, -15, -30, -50, -80}.

In units of the natural scale `√c ≈ 0.0498` of the contrast, these `λⱼ` target standardized
effects of about `±0.75, ±1.5, ±2.5, ±4` standard errors. Mixing over a grid of both signs and
several magnitudes hedges against not knowing the direction or size of the true effect: whichever
alternative is closest to one of the grid points gets most of the growth rate, at a modest `log 8`
cost in calibration relative to the (unknown, data-dependent) best single choice.

## The inequality it rests on

For a single `λ`, validity of `exp(λT - cλ²/2)` as an e-variable rests on `T` having a
sub-Gaussian moment generating function with proxy variance `c` under the null: `E[exp(λT)] ≤
exp(cλ²/2)` for all `λ`. This is established via:

1. **Hoeffding's lemma** (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` in
   Mathlib): each centred, weighted term `Zᵢ = wᵢ(Yᵢ - E Yᵢ)` has mean zero and lies a.s. in
   `[-|wᵢ|, |wᵢ|]` (from the declared bound `|Yᵢ - E Yᵢ| ≤ 1`), hence has sub-Gaussian mgf with
   parameter `wᵢ²`.
2. **Independence** (`iIndepFun.comp`): the `Zᵢ` are independent since the `Yᵢ` are and each `Zᵢ`
   is a measurable pointwise function of `Yᵢ` alone.
3. **Summation** (`HasSubgaussianMGF.sum_of_iIndepFun`): the sum of independent sub-Gaussian
   variables is sub-Gaussian with proxy variance the sum of the parameters, `Σ wᵢ² = 1/n0 + 1/n1
   = c`.
4. Under the null (`NullHolds`, i.e. `aᵀβ⋆ = 0`), `Σ wᵢ E[Yᵢ] = 0` exactly (this is the content of
   `contrast_eq_weightedSum` applied to the population mean vector), so `Σ Zᵢ = T` exactly, not
   just approximately.

Combining these: `E[exp(λT)] ≤ exp(cλ²/2)` for every real `λ`, for every law in the assumption
class satisfying the null. Hence each `exp(λⱼT - cλⱼ²/2)` has expectation `≤ 1`, and the average
of 8 such terms — a convex combination — also has expectation `≤ 1` (linearity of the integral).
Nonnegativity and measurability of `e` are immediate from its closed form (a finite sum of
exponentials).

## What is *not* used, and what remains

The declared assumption class also bounds `Var(Yᵢ) ≤ 1/4` (`Bᵢ = 1`, `sᵢ = 1/2`). The proposal
above only uses the range bound `|Yᵢ - E Yᵢ| ≤ 1`, not the variance bound. A Bernstein/Bennett-type
sub-exponential moment bound using *both* the range and the variance would give a strictly
tighter (smaller) proxy than Hoeffding's generic `wᵢ²`, and hence a more powerful e-variable
(for the Bernoulli-like outcomes of this trial, `Var ≤ 1/4` is very close to the diameter-based
Hoeffding bound anyway, so the loss here is modest). Mathlib currently has no Bernstein/Bennett
sub-exponential concentration lemma, only the sub-Gaussian (Hoeffding) machinery in
`Mathlib.Probability.Moments.SubGaussian`; formalizing a Bernstein-type inequality from scratch
was judged out of scope here. A continuous (e.g. Gaussian) mixture over `λ` — the GRO/universal
e-value construction — would also likely dominate the fixed 8-point grid used here, but requires
a Fubini-type exchange of integrals (over `Ω` and over `λ`) with nontrivial joint-integrability
side conditions; the finite-mixture construction used here achieves similar robustness (hedging
over sign and magnitude of the effect) while only requiring linearity of a finite sum, which is
much simpler to formalize rigorously.

Everything in `Proposal.lean` is fully proved: `lake build Proposal` succeeds with no `sorry`,
and `#print axioms proposal` reports only `[propext, Classical.choice, Quot.sound]` (the standard
Mathlib axioms, no `sorryAx` and no new axioms).
