/-
Proposal for the `covalent` posting (condition (b), library).
-/
import HeldOut.Covalent.PostingB

/-!
# Proposal: a grid of sharp two-point (Bennett) e-variables

The posting's assumption class `𝒜 Ω` is exactly `Protocol.boundedErrorClass B1 sHalf`
(independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`). For this class the sharpest
possible exponential e-variable at a fixed tilt `λ ≥ 0` is `Protocol.twoPointBet`: it divides
`exp(λ(aᵀβ̂ − v))` by the *exact* extremal mgf bound `∏ᵢ G(λ, (γᵢsᵢ)², |γᵢ|Bᵢ)` of
`Ols/BoundedError.lean` (the two-point law on `{b, −v/b}` is the extremal law among mean-zero,
`X ≤ b`, `E X² ≤ v` laws, so this bound cannot be improved without further assumptions). Since
the true effect size and its sign are withheld, no single `λ` can be guaranteed optimal; we use
`Protocol.gridBet`, the paper's equal-weight average of the `±λⱼ` two-point bets over a
geometric grid of `λⱼ`, which stays close to the growth-optimal e-variable across a wide range
of unknown effect magnitudes and either direction, while remaining valid under every law in the
class satisfying `H₀`.
-/

noncomputable section

open Protocol CleanRun Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The OLS weights of the two-group contrast, in closed form -/

/-- `(XᵀX)⁻¹` for the two-group design: the inverse of `diag(n0, n1)`. -/
lemma XtX_inv_eq :
    ((CleanRun.X 799 812)ᵀ * CleanRun.X 799 812)⁻¹
      = !![(799 : ℝ)⁻¹, 0; 0, (812 : ℝ)⁻¹] := by
  rw [CleanRun.XtX]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- `olsWeights post.X post.a i = −1/n0` for `i` in group 0, `1/n1` for `i` in group 1. -/
lemma olsWeights_post (i : Fin (799 + 812)) :
    olsWeights post.X post.a i = if i.val < 799 then -(1 / 799 : ℝ) else 1 / 812 := by
  show olsWeights (CleanRun.X 799 812) ![(-1 : ℝ), 1] i = _
  unfold olsWeights
  rw [XtX_inv_eq]
  have hv : (!![(799 : ℝ)⁻¹, 0; 0, (812 : ℝ)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![(-1 : ℝ), 1]
      = ![-(1 / 799 : ℝ), 1 / 812] := by
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [CleanRun.X_apply_zero, CleanRun.X_apply_one, CleanRun.X_apply_zero]
  split_ifs with h <;> simp

/-- The weights are nonzero, with absolute value `1/799` or `1/812`. -/
lemma abs_olsWeights_post (i : Fin (799 + 812)) :
    |olsWeights post.X post.a i| = if i.val < 799 then (1 / 799 : ℝ) else 1 / 812 := by
  rw [olsWeights_post]
  split_ifs with h <;> norm_num

/-! ### The grid of tilts -/

/-- A geometric grid of six tilt parameters, chosen (via the Gaussian heuristic
`λ ≈ δ / σ²` with `σ² = ∑ᵢ (γᵢ sᵢ)² ≈ 0.00062`) to target group-mean-difference
magnitudes `δ` ranging from about `0.6` to about `20` percentage points. -/
def lamGrid : Fin 6 → ℝ := ![10, 20, 40, 80, 160, 320]

lemma lamGrid_nonneg (j : Fin 6) : 0 ≤ lamGrid j := by
  fin_cases j <;> norm_num [lamGrid]

/-- The weighted error bound `|γᵢ| · Bᵢ` is positive for every `i` (`Bᵢ = 1`, `γᵢ ≠ 0`). -/
lemma hb_post : ∀ i : Fin (799 + 812),
    0 < |olsWeights post.X post.a i| * CleanRun.B1 (799 + 812) i := by
  intro i
  rw [abs_olsWeights_post]
  simp only [CleanRun.B1, mul_one]
  split_ifs <;> norm_num

/-! ### The proposal -/

/-- The bet: the equal-weight grid average of the mirrored sharp two-point e-variables at
`λⱼ ∈ {10, 20, 40, 80, 160, 320}`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet (Ω := Ω) post (CleanRun.B1 (799 + 812)) (CleanRun.sHalf (799 + 812))
    (k := 6) (by norm_num) lamGrid lamGrid_nonneg hb_post

#print axioms proposal

