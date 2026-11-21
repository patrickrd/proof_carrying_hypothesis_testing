import HeldOut.Mwezi.PostingB

/-!
# Proposal for the `mwezi_trend` posting (condition (b), library)

A two-sided grid average of the sharp two-point (Bennett) e-variables, over a geometric grid of
`λ` values.  See `REPORT.md` for the statistical reasoning.
-/

open Matrix Protocol CleanRunTrend

variable {Ω : Type*} [MeasurableSpace Ω]

namespace ProposalDetails

/-- The solution of the normal equations `(XᵀX) c = a` for this posting: `c = (XᵀX)⁻¹ a`. -/
noncomputable def c : Fin 2 → ℝ := ![-1 / 667, 25 / 12006]

/-- `(XᵀX) c = a`: `c` solves the normal equations for the slope contrast. -/
lemma XtX_mulVec_c : (post.Xᵀ * post.X) *ᵥ c = post.a := by
  show ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses) *ᵥ c = post.a
  rw [CleanRunTrend.XtX, sum_doses, sum_doses_sq]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, post] <;> norm_num

/-- Hence `(XᵀX)⁻¹ a = c`. -/
lemma inv_XtX_mulVec_a : (post.Xᵀ * post.X)⁻¹ *ᵥ post.a = c := by
  rw [← XtX_mulVec_c, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ post.hX, Matrix.one_mulVec]

/-- The OLS weight of unit `i` is `-1/667 + doseᵢ · (25/12006)`. -/
lemma olsWeights_eq (i : Fin (5 * 180)) :
    olsWeights post.X post.a i = -1 / 667 + doses (blk 180 i) * (25 / 12006) := by
  have hpX : post.X = CleanRunTrend.X 180 doses := rfl
  simp only [olsWeights]
  rw [inv_XtX_mulVec_a]
  simp only [hpX, Matrix.mulVec, dotProduct, Fin.sum_univ_two, CleanRunTrend.X_apply_zero,
    CleanRunTrend.X_apply_one, c, CleanRunTrend.dose, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Every OLS weight is nonzero (no dose equals the pivot `0.72`). -/
lemma olsWeights_ne_zero (i : Fin (5 * 180)) : olsWeights post.X post.a i ≠ 0 := by
  rw [olsWeights_eq]
  have hk : ∀ k : Fin 5, -1 / 667 + doses k * (25 / 12006) ≠ 0 := by
    intro k
    fin_cases k <;> simp [doses] <;> norm_num
  exact hk (blk 180 i)

/-- The positivity hypothesis `hb` required by the two-point and grid bets. -/
lemma hb : ∀ i, 0 < |olsWeights post.X post.a i| * CleanRunTrend.B1 (5 * 180) i := by
  intro i
  simp only [CleanRunTrend.B1, mul_one]
  exact abs_pos.mpr (olsWeights_ne_zero i)

/-- A geometric grid of `λ`-values: `λⱼ = 2^(j+3)`, i.e. `8, 16, …, 512`. -/
noncomputable def lam : Fin 7 → ℝ := fun j => 2 ^ (j.val + 3)

lemma lam_nonneg : ∀ j, 0 ≤ lam j := fun j => by unfold lam; positivity

end ProposalDetails

/-- **The proposal.** The paper's two-sided grid average of the sharp two-point e-variables
`e_λ(w) = exp(λ (aᵀβ̂(w))) / ∏ᵢ G(λ, (γᵢ/2)², |γᵢ|)`, over the geometric grid
`λ ∈ {8, 16, 32, 64, 128, 256, 512}` and both signs `±λ`, with equal weights `1/(2·7)`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet post (CleanRunTrend.B1 (5 * 180)) (CleanRunTrend.sHalf (5 * 180))
    (k := 7) (by norm_num) ProposalDetails.lam ProposalDetails.lam_nonneg ProposalDetails.hb

#print axioms proposal

