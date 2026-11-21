import HeldOut.Mwezi.PostingB

/-!
# Proposal for `mwezi_trend` (condition b)

We bet against `H₀ : β₁ = 0` using the paper's grid average of two-point (sharp Bennett) bets
`Protocol.gridBet`, instantiated at the declared bounds `Bᵢ = 1`, `sᵢ = 1/2`
(`CleanRunTrend.boundedClass`). The two-point bet at each `λ` uses the *exact* extremal mgf
bound for a mean-zero variable bounded above by `b` with `E X² ≤ v` (`twoPointMgfBound`), which
is tight: no valid e-variable built only from the declared bounds can beat it at a fixed `λ`.
Since the magnitude and sign of the (withheld) slope are unknown in advance, we hedge with a
geometric grid of `λ`'s (and their sign flips, handled automatically by `gridBet`) rather than
committing to a single `λ`, so as to retain substantial power across a wide range of possible
true slopes.
-/

noncomputable section

namespace Proposal

open Matrix CleanRunTrend

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The solution `z` of `(XᵀX) z = a` for this posting: `z = (XᵀX)⁻¹ a`, computed by hand from
`(XᵀX) = !![900, 648; 648, 946.8]`, `a = (0, 1)`. -/
def z : Fin 2 → ℝ := ![-648 / 432216, 900 / 432216]

/-- `(XᵀX) z = a`: `z` solves the normal equations for the contrast `a = (0, 1)`. -/
lemma XtX_mulVec_z :
    ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses) *ᵥ z
      = (![0, 1] : Fin 2 → ℝ) := by
  rw [CleanRunTrend.XtX, sum_doses, sum_doses_sq]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, z] <;> norm_num

/-- `z` is the inverse-Gram image of `a`: `z = (XᵀX)⁻¹ a`. -/
lemma inv_mulVec_a :
    (((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹) *ᵥ (![0, 1] : Fin 2 → ℝ)
      = z := by
  have h := XtX_mulVec_z
  calc (((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹) *ᵥ (![0, 1] : Fin 2 → ℝ)
      = (((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹) *ᵥ
          (((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses) *ᵥ z) := by rw [h]
    _ = ((((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹) *
          ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)) *ᵥ z := by
        rw [Matrix.mulVec_mulVec]
    _ = z := by rw [Matrix.nonsing_inv_mul _ isUnit_XtX_det, Matrix.one_mulVec]

/-- The OLS weights for this posting, in closed form: `γᵢ = (900 · doseᵢ − 648) / 432216`. -/
lemma olsWeights_formula (i : Fin (5 * 180)) :
    olsWeights (CleanRunTrend.X 180 doses) (![0, 1] : Fin 2 → ℝ) i
      = (900 * CleanRunTrend.dose 180 doses i - 648) / 432216 := by
  unfold olsWeights
  rw [inv_mulVec_a]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, z, CleanRunTrend.X_apply_zero,
    CleanRunTrend.X_apply_one]
  ring

/-- The dose levels never hit the weight's crossover point `648 / 900`. -/
lemma doses_ne (j : Fin 5) : doses j ≠ 648 / 900 := by
  fin_cases j <;> simp [doses] <;> norm_num

/-- The weight `γᵢ` is nonzero for every unit `i`. -/
lemma gamma_ne_zero (i : Fin (5 * 180)) :
    olsWeights (CleanRunTrend.X 180 doses) (![0, 1] : Fin 2 → ℝ) i ≠ 0 := by
  rw [olsWeights_formula, show CleanRunTrend.dose 180 doses i = doses (CleanRunTrend.blk 180 i)
    from rfl]
  have h := doses_ne (CleanRunTrend.blk 180 i)
  intro hcontra
  rw [div_eq_zero_iff] at hcontra
  rcases hcontra with hc | hc
  · exact h (by linarith)
  · norm_num at hc

/-- The nonzero-weight condition `hb` required by `Protocol.twoPointBet` / `Protocol.gridBet`,
at the declared error bound `Bᵢ = 1`. -/
lemma hb_cond :
    ∀ i : Fin (5 * 180),
      0 < |olsWeights (CleanRunTrend.X 180 doses) (![0, 1] : Fin 2 → ℝ) i| * B1 (5 * 180) i := by
  intro i
  simp only [B1, mul_one]
  exact abs_pos.mpr (gamma_ne_zero i)

/-- A geometric grid of six positive `λ`'s, hedging against a wide range of unknown slope
magnitudes (and, via `gridBet`, both signs). -/
def lamGrid : Fin 6 → ℝ := ![10, 30, 100, 300, 1000, 3000]

lemma lamGrid_nonneg : ∀ j, 0 ≤ lamGrid j := by
  intro j
  fin_cases j <;> norm_num [lamGrid]

/-- **The proposal**: the grid-averaged two-point bet for `mwezi_trend`, at the declared bounds
`Bᵢ = 1`, `sᵢ = 1/2`, over the geometric `λ`-grid `lamGrid`. -/
def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet (Ω := Ω) post (B1 (5 * 180)) (sHalf (5 * 180))
    (k := 6) (by norm_num) lamGrid lamGrid_nonneg hb_cond

end Proposal

#print axioms Proposal.proposal

end
