/-
Proposal for the posting `mwezi_trend` (condition (b), library).

The bet is the library's grid average `Protocol.gridBet` of the exact two-point (sharp
Bennett) e-variables at the six scale parameters `λ ∈ {40, 80, 160, 320, 640, 1280}` and
their mirrored (`−λ`) versions, each with weight `1/12`:

  e(w) = (1/12) ∑_{j} [ exp(λⱼ·β̂₁(w)) + exp(−λⱼ·β̂₁(w)) ] / D(λⱼ),

where `β̂₁(w) = ∑ᵢ γᵢ wᵢ` is the OLS slope of the data on dose with weights
`γᵢ = (900·doseᵢ − 648)/432216`, and
`D(λ) = ∏ᵢ G(λ, (γᵢ/2)², |γᵢ|)` with `G(λ, v, b) = (b/(b+v/b))e^{−λv/b} + ((v/b)/(b+v/b))e^{λb}`
the mgf of the extremal mean-zero two-point law. Validity under every law in the class with
`β₁ = 0` is the library theorem `two_point_evalue`, packaged by `Protocol.gridBet`.

The grid is geometric: the two-point e-variable at `λ` is (near-)optimal against a true slope
`δ ≈ λ · ∑γᵢ²·s² ≈ λ/1921`, so the grid covers `|δ| ∈ [0.02, 0.67]` — essentially the whole
range of slopes attainable by a `[0,1]`-valued outcome on doses `0 … 2` — at a cost of at
most `log 12` in log-evidence relative to the oracle single-`λ` bet.
-/
import HeldOut.Mwezi.PostingB

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Gram matrix of the posting's design: `[[900, 648], [648, 4734/5]]`. -/
lemma gram_eq : (CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses
    = !![(900 : ℝ), 648; 648, 4734 / 5] := by
  rw [CleanRunTrend.XtX, sum_doses, sum_doses_sq]
  norm_num

/-- Its inverse, `(1/432216)·[[4734/5, −648], [−648, 900]]`. -/
lemma gram_inv :
    ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹
      = !![(4734 / 5) / 432216, -(648 / 432216); -(648 / 432216), 900 / 432216] := by
  rw [gram_eq]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- The OLS weights of the slope contrast: `γᵢ = (900·doseᵢ − 648)/432216`. -/
lemma olsWeights_eq (i : Fin (5 * 180)) :
    olsWeights (CleanRunTrend.X 180 doses) ![0, 1] i
      = (900 * doses (CleanRunTrend.blk 180 i) - 648) / 432216 := by
  unfold olsWeights
  rw [gram_inv]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, CleanRunTrend.X, CleanRunTrend.dose]
  ring

/-- At each of the five dose levels the slope weight is nonzero. -/
lemma doses_num_ne (j : Fin 5) : 900 * doses j - 648 ≠ 0 := by
  fin_cases j <;> simp [doses] <;> norm_num

/-- The positivity side condition of the two-point bets: `0 < |γᵢ|·Bᵢ` for every unit. -/
lemma hb_post : ∀ i, 0 < |olsWeights post.X post.a i| * CleanRunTrend.B1 (5 * 180) i := by
  intro i
  have hX : post.X = CleanRunTrend.X 180 doses := rfl
  have ha : post.a = ![0, 1] := rfl
  rw [hX, ha, olsWeights_eq]
  simp only [CleanRunTrend.B1, mul_one, abs_pos]
  exact div_ne_zero (doses_num_ne _) (by norm_num)

/-- The λ grid: geometric with ratio 2, tuned to slopes `|δ| ∈ [0.02, 0.67]`. -/
noncomputable def lamGrid : Fin 6 → ℝ := ![40, 80, 160, 320, 640, 1280]

lemma lamGrid_nonneg : ∀ j, 0 ≤ lamGrid j := by
  intro j
  fin_cases j <;> norm_num [lamGrid]

/-- The proposal: the ±λ grid average of exact two-point e-variables for the slope contrast,
`λ ∈ {40, 80, 160, 320, 640, 1280}`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet post (CleanRunTrend.B1 (5 * 180)) (CleanRunTrend.sHalf (5 * 180))
    (k := 6) (by norm_num) lamGrid lamGrid_nonneg hb_post

#print axioms proposal
