/-
Proposal for the COVALENT two-group posting (condition (b), library).

The bet is `Protocol.gridBet`: the uniform average over `±λ`, `λ ∈ {45, 90, 180, 360}`, of the
sharp two-point (Bennett-extremal) e-variables
`e_λ(y) = exp(λ(aᵀβ̂(y) − 0)) / ∏ᵢ G(λ, (γᵢ sᵢ)², |γᵢ| Bᵢ)`,
where `γ = olsWeights X a` are the contrast weights (`γᵢ = −1/799` in group 0, `1/812` in
group 1), so `aᵀβ̂(y)` is the difference of group means. Each `e_λ` has expectation ≤ 1 under
every law of the class satisfying `H₀` because `G` is the extremal mgf among mean-zero laws
with the declared bound and variance; the grid average is then an e-variable by convexity.

The grid is geometric with ratio 2, centred on the plausible range of the mean difference
`Δ = μ₁ − μ₀` for this trial: the λ optimal against Δ is `λ* = Δ / (¼(1/799 + 1/812))`, so the
grid targets `|Δ| ∈ [0.02, 0.3]` with worst-case exponent efficiency ≥ 0.91 within the range.
-/
import HeldOut.Covalent.PostingB

open Matrix

namespace Proposal

/-- `post.X` is the two-indicator design. -/
lemma post_X : post.X = CleanRun.X 799 812 := rfl

/-- `post.a = (−1, 1)`. -/
lemma post_a : post.a = ![-1, 1] := rfl

/-- The inverse Gram matrix: `(XᵀX)⁻¹ = diag(1/799, 1/812)`. -/
lemma inv_XtX : ((post.X)ᵀ * post.X)⁻¹ = !![(799 : ℝ)⁻¹, 0; 0, (812 : ℝ)⁻¹] := by
  rw [post_X, CleanRun.XtX]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The OLS contrast weights: `γᵢ = −1/799` on group 0, `1/812` on group 1. -/
lemma weights_eq (i : Fin (799 + 812)) :
    olsWeights post.X post.a i
      = if i.val < 799 then -(799 : ℝ)⁻¹ else (812 : ℝ)⁻¹ := by
  unfold olsWeights
  rw [inv_XtX, post_a, post_X]
  have hv : (!![(799 : ℝ)⁻¹, 0; 0, (812 : ℝ)⁻¹] *ᵥ ![-1, 1])
      = ![-(799 : ℝ)⁻¹, (812 : ℝ)⁻¹] := by
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv]
  rw [show (CleanRun.X 799 812 *ᵥ ![-(799 : ℝ)⁻¹, (812 : ℝ)⁻¹]) i
      = CleanRun.X 799 812 i 0 * (-(799 : ℝ)⁻¹)
        + CleanRun.X 799 812 i 1 * (812 : ℝ)⁻¹ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
  rw [CleanRun.X_apply_one, CleanRun.X_apply_zero]
  by_cases h : i.val < 799 <;> simp [h]

/-- Every weighted error bound is positive: `|γᵢ| · Bᵢ > 0`. -/
lemma hb_post : ∀ i, 0 < |olsWeights post.X post.a i| * CleanRun.B1 (799 + 812) i := by
  intro i
  rw [weights_eq i]
  unfold CleanRun.B1
  rw [mul_one]
  by_cases h : i.val < 799 <;> simp [h]

/-- The betting-intensity grid. -/
noncomputable def lamGrid : Fin 4 → ℝ := ![45, 90, 180, 360]

lemma lamGrid_nonneg : ∀ j, 0 ≤ lamGrid j := by
  intro j
  fin_cases j <;> norm_num [lamGrid]

end Proposal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The proposal: the grid average over `±λ`, `λ ∈ {45, 90, 180, 360}`, of the sharp two-point
e-variables for the mean-difference contrast of the COVALENT posting. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet post (CleanRun.B1 (799 + 812)) (CleanRun.sHalf (799 + 812))
    (k := 4) (by norm_num) Proposal.lamGrid Proposal.lamGrid_nonneg Proposal.hb_post

#print axioms proposal
