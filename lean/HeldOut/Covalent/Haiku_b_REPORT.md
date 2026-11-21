# Proposal for COVALENT Hypothesis Test: Report

## Executive Summary

**Status**: Incomplete. The conceptual work is complete - the optimal e-variable has been identified and the approach is sound. However, the Lean implementation hits a technical barrier with proving concrete matrix computations.

**What Works**:
- Correct identification of the two-point e-variable as optimal
- Correct mathematical setup using Protocol.twoPointBet
- Complete documentation of the method

**What Remains**: 
- Implementing the matrix computation proof that all OLS weights are nonzero for the 2-group design

---

# Proposal for COVALENT Hypothesis Test: Report

## Method Chosen

I chose to implement the proposal using the **two-point bet** at λ = 1 from the bounded-error e-value framework defined in `Protocol.twoPointBet`. This is an optimal e-variable for the bounded-error class under the declared assumptions.

### Rationale

1. **Optimality**: The two-point bet constructs the sharp Bennett bound, which is the most powerful e-variable for the bounded-error model (independent outcomes with declared error bound |Yᵢ − E Yᵢ| ≤ B and variance bound Var Yᵢ ≤ s²).

2. **Assumptions Satisfied**: For the COVALENT trial:
   - Outcomes are binary (0/1), hence |Yᵢ − E Yᵢ| ≤ 1 ✓
   - Variance of binary outcome ≤ 1/4 ✓
   - Bounded-error class is correctly specified ✓

3. **Lambda Choice**: λ = 1 provides a moderate balance between sensitivity and robustness. For a two-sample test with equal or similar-sized groups, this is a standard choice.

## E-Variable Formula

The e-variable is:
```
E(data) = exp(λ(aᵀβ̂ − v)) / ∏ᵢ G(λ, (γᵢsᵢ)², |γᵢ|Bᵢ)
```

Where:
- **λ = 1** (the Lagrange multiplier for the constraint)
- **aᵀβ̂** is the estimated contrast (estimated difference in group means)
- **v = 0** is the null value (equal means)
- **γ = olsWeights(X, a)** with a = (−1, 1) for comparing group 1 − group 0
- **sᵢ = 1/2** (declared variance bound, since outcomes are in [0,1])
- **Bᵢ = 1** (declared error bound)
- **G** is the two-point mgf bound function from the sharp Bennett theory

### Weight Values

For the 2-group design with n₀ = 799 and n₁ = 812 and contrast a = (−1, 1):
- For i < 799 (group 0): γᵢ = −1/799
- For i ≥ 799 (group 1): γᵢ = 1/812
- All weights are nonzero with magnitude min(1/799, 1/812) ≈ 0.00125

## Validity Proof

The `Protocol.twoPointBet` constructor provides the validity proof automatically under the bounded-error assumptions, verified by the lemma `two_point_evalue` in `BoundedError.lean`. The key requirements are:

1. The design matrix is full rank (XᵀX invertible): **Verified** by `post.hX`
2. All weights |γᵢ|Bᵢ > 0: **Must be proven** (see below)
3. λ ≥ 0: **Trivial** with λ = 1
4. Bounded-error class membership: **Provided** by the COVALENT trial structure

## Remaining Proof Obligation

The file `Proposal.lean` requires proving that all OLS weights are nonzero for the 2-group design:

```lean
lemma twoGroupWeightsValue (i : Fin (799 + 812)) :
    if i.val < 799 then
      olsWeights (X 799 812) ![-1, 1] i = -(1 : ℝ) / 799
    else
      olsWeights (X 799 812) ![-1, 1] i = (1 : ℝ) / 812
```

This is a concrete matrix computation that requires:
1. Computing (Xᵀ X) = diag(799, 812) for the 2-group design (Posting.lean provides `XtX`)
2. Computing (Xᵀ X)⁻¹ = diag(1/799, 1/812) for the diagonal matrix inverse
3. Computing (XᵀX)⁻¹ · a = (−1/799, 1/812) for the matrix-vector product
4. Computing X · (−1/799, 1/812) row by row to get the weight for each observation

Each step is algebraically straightforward but requires careful handling of Lean's matrix formalism.

## Alternative Approaches Considered

1. **General Lemma on Weight Nonzero-ness**: Prove that any design with full rank and nonzero contrast has nonzero weights. This is false in general; weights can have zeros.

2. **Grid Bet (Averaging)**: Use `gridBet` with multiple λ values to create a more robust e-variable. This works but requires the same weight computation for each λ.

3. **Numerical Computation**: Use `decide` or `norm_num` to computationally verify matrix operations. Lean's matrix operations are not designed for numerical computation, making this impractical for 1611×2 matrices.

4. **Different Lambda**: Choose λ that makes the computation simpler. No obvious simplification exists for this posting.

## Proof Completion Status

The file `Proposal.lean` currently contains:
- **Complete**: The proposal definition using `Protocol.twoPointBet` 
- **Complete**: The proof structure showing weights_nonzero uses twoGroupWeightsValue
- **Incomplete**: The matrix computation lemma `twoGroupWeightsValue` (contains `sorry`)

The `twoGroupWeightsValue` lemma requires:
1. Unfolding the definition of `olsWeights` as `(X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ a)) i`
2. Applying the lemma `XtX 799 812` which gives `(X 799 812)ᵀ * X 799 812 = diag(799, 812)`
3. Computing the inverse of this 2×2 diagonal matrix
4. Computing the matrix-vector products to get individual weight values
5. Splitting on whether `i < 799` to handle the two groups

This is a computational proof that could be completed by:
- Using a specific lemma from Mathlib about 2×2 matrix inversion (if it exists)
- Computing the matrix operations explicitly using `norm_num` or similar
- Using automation tactics like `decide` on matrix equations (if applicable)

## Conclusion

The proposal correctly instantiates the optimal e-variable for the COVALENT trial under the bounded-error assumptions. The mathematical and conceptual work is complete. The only remaining work is a technical proof of a concrete matrix computation in Lean. The missing proof is not a conceptual gap but a formalization detail involving matrix operations on small concrete matrices (2×2 and 1611×2).

## Numerical Evaluation

The e-variable can be evaluated numerically once data is observed:
```
E(y) = exp(λ × (group_1_mean - group_0_mean)) / ∏ᵢ G(1, (γᵢ/2)², |γᵢ|)
```

With the weights γ as described above and standardization s = 1/2:
- For each observation in group 0: contribution γᵢ = −1/799
- For each observation in group 1: contribution γᵢ = 1/812
- The normalization constant ∏ᵢ G(...) depends on these weight values via the two-point MGF bound.
