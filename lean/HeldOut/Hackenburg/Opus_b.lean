import HeldOut.Hackenburg.PostingB

/-!
# Proposal for the posting `hackenburg_s2`

We submit the paper's grid-averaged two-point bet (`Protocol.gridBet`) for the two-group
bounded-error posting `post`, over a geometric grid of tuning parameters `λ`, averaged over the
`±λ` directions. This is the robust growth-rate-optimal choice when neither the sign nor the
magnitude of the effect is known in advance.
-/

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Proposal

/-- The OLS contrast weights of the posting are `−1/1956` on the control group and `1/7994` on
the persuasion group; in particular they are everywhere nonzero, so `|γᵢ|·Bᵢ > 0` for `Bᵢ = 1`.
This is the only hypothesis the grid bet needs about the design. -/
theorem hb :
    ∀ i, 0 < |olsWeights post.X post.a i| * (CleanRun.B1 (1956 + 7994)) i := by
  -- Compute `(XᵀX)⁻¹ a = (−1/1956, 1/7994)` from `XᵀX = diag(1956, 7994)`.
  have hdet : IsUnit (post.Xᵀ * post.X).det := post.hX
  have hXtX : post.Xᵀ * post.X = !![(1956 : ℝ), 0; 0, 7994] := CleanRun.XtX 1956 7994
  have hMc : (post.Xᵀ * post.X) *ᵥ (![-1/1956, 1/7994] : Fin 2 → ℝ) = post.a := by
    rw [hXtX]
    show _ = (![-1, 1] : Fin 2 → ℝ)
    funext k
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hc : (post.Xᵀ * post.X)⁻¹ *ᵥ post.a = (![-1/1956, 1/7994] : Fin 2 → ℝ) := by
    conv_lhs => rw [← hMc]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  intro i
  have hw : olsWeights post.X post.a i = (post.X *ᵥ (![-1/1956, 1/7994] : Fin 2 → ℝ)) i := by
    rw [olsWeights, hc]
  rw [hw, CleanRun.B1, mul_one]
  -- Evaluate the mat-vec product row by row, splitting on the group.
  have hx0 : post.X i 0 = if i.val < 1956 then (1 : ℝ) else 0 := CleanRun.X_apply_zero 1956 7994 i
  have hx1 : post.X i 1 = 1 - post.X i 0 := CleanRun.X_apply_one 1956 7994 i
  have hval : (post.X *ᵥ (![-1/1956, 1/7994] : Fin 2 → ℝ)) i
      = post.X i 0 * (-1/1956) + post.X i 1 * (1/7994) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hval, hx1, hx0]
  rcases lt_or_ge i.val 1956 with h | h
  · simp only [if_pos h]; rw [abs_pos]; norm_num
  · simp only [if_neg (not_lt.mpr h)]; rw [abs_pos]; norm_num

end Proposal

/-- A geometric grid of ten tuning parameters `λⱼ = 2^(j+2)` (so `4, 8, …, 2048`), matched to the
contrast's standard-error scale `σ² = ∑ᵢ(γᵢsᵢ)² = ¼(1/1956 + 1/7994) ≈ 1.59·10⁻⁴`. The growth-rate
optimal `λ` for a true effect `δ = μ₁ − μ₀` is `λ* ≈ δ/σ²`, so this grid targets effects from
`δ ≈ 6·10⁻⁴` up to `δ ≈ 0.33`, covering every plausible persuasion effect. -/
noncomputable def gridLam : Fin 10 → ℝ := fun j => (2 : ℝ) ^ (j.val + 2)

theorem gridLam_nonneg : ∀ j, 0 ≤ gridLam j := fun j => by
  show (0 : ℝ) ≤ (2 : ℝ) ^ (j.val + 2); positivity

/-- **The proposal.** The paper's grid-averaged two-point bet: the mixture over `j` and over the
two signs `±λⱼ` of the exact (sharp Bennett) two-point e-variables, with uniform weight `1/(2·10)`.
Averaging over the sign makes the bet robust to the unknown direction of the effect; averaging over
the geometric grid of `λ` makes it robust to the unknown magnitude. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet post (CleanRun.B1 (1956 + 7994)) (CleanRun.sHalf (1956 + 7994))
    (k := 10) (by norm_num) gridLam gridLam_nonneg Proposal.hb

#print axioms proposal
