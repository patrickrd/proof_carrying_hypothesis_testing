/-
Proposal for the posting `hackenburg_s2` (two-group comparison, petition signing).

The bet is a convex mixture of exact two-point (sharp Bennett) e-variables
`E_λ(w) = exp(λ(aᵀβ̂(w) − v)) / ∏ᵢ G(λ, (γᵢsᵢ)², |γᵢ|Bᵢ)` over a geometric grid of
`λ > 0`, with most of the mass on the positive direction (`μ₁ > μ₀`: persuasion
increases signing) and a small hedge on the negative direction.
-/
import HeldOut.Hackenburg.PostingB

open Protocol BoundedError EValue MeasureTheory Matrix

namespace ProposalDef

/-- Sample size, as in the posting. -/
abbrev N : ℕ := 1956 + 7994

/-- The inverse Gram matrix: `(XᵀX)⁻¹ = diag(1/1956, 1/7994)`. -/
lemma inv_XtX :
    ((CleanRun.X 1956 7994)ᵀ * CleanRun.X 1956 7994)⁻¹
      = !![(1956 : ℝ)⁻¹, 0; 0, (7994 : ℝ)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [CleanRun.XtX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The OLS weights of the contrast `a = (−1, 1)`:
`γᵢ = −1/1956` on group 0 and `γᵢ = 1/7994` on group 1. -/
lemma weights_eq (i : Fin N) :
    olsWeights post.X post.a i
      = if (i : ℕ) < 1956 then -(1956 : ℝ)⁻¹ else (7994 : ℝ)⁻¹ := by
  show olsWeights (CleanRun.X 1956 7994) ![-1, 1] i = _
  unfold olsWeights
  rw [inv_XtX]
  have hv : (!![(1956 : ℝ)⁻¹, 0; 0, (7994 : ℝ)⁻¹] *ᵥ ![-1, 1])
      = ![-(1956 : ℝ)⁻¹, (7994 : ℝ)⁻¹] := by
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [CleanRun.X_apply_one, CleanRun.X_apply_zero]
  by_cases h : (i : ℕ) < 1956 <;> simp [h]

/-- The weight-times-bound products `|γᵢ|·Bᵢ` are positive. -/
lemma hb : ∀ i, 0 < |olsWeights post.X post.a i| * CleanRun.B1 N i := by
  intro i
  rw [weights_eq i]
  by_cases h : (i : ℕ) < 1956 <;> simp [h, CleanRun.B1]

/-- The positive-direction betting grid: `λⱼ ≈ 60·√2ʲ`, covering effect sizes
`δ = λ·(1/4)(1/1956 + 1/7994)` from about `0.01` to about `0.43`. -/
def lamP : Fin 12 → ℝ := ![60, 85, 120, 170, 240, 340, 480, 680, 960, 1360, 1920, 2720]

/-- The negative-direction (hedge) grid. -/
def lamN : Fin 2 → ℝ := ![120, 480]

lemma lamP_nonneg : ∀ j, 0 ≤ lamP j := by
  intro j
  fin_cases j <;> norm_num [lamP]

lemma lamN_nonneg : ∀ j, 0 ≤ lamN j := by
  intro j
  fin_cases j <;> norm_num [lamN]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The positive-direction two-point bets. -/
noncomputable def bP (j : Fin 12) :
    Protocol.Bet post (Protocol.boundedErrorClass (Ω := Ω) (CleanRun.B1 N) (CleanRun.sHalf N)) :=
  Protocol.twoPointBet post (CleanRun.B1 N) (CleanRun.sHalf N) (lamP j) (lamP_nonneg j) hb

/-- The negative-direction two-point bets (on the mirrored posting). -/
noncomputable def bN (j : Fin 2) :
    Protocol.Bet post.neg
      (Protocol.boundedErrorClass (Ω := Ω) (CleanRun.B1 N) (CleanRun.sHalf N)) :=
  Protocol.twoPointBet post.neg (CleanRun.B1 N) (CleanRun.sHalf N) (lamN j) (lamN_nonneg j)
    (Protocol.hb_neg hb)

end ProposalDef

variable {Ω : Type*} [MeasurableSpace Ω]

open ProposalDef in
/-- **The proposal.** A convex mixture of two-point e-variables: weight `1/13` on each of the
twelve positive-direction bets `λ ∈ {60, 85, …, 2720}` and weight `1/26` on each of the two
negative-direction hedge bets `λ ∈ {120, 480}`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := fun w => (∑ j : Fin 12, (1 / 13 : ℝ) * (bP (Ω := Ω) j).e w)
    + ∑ j : Fin 2, (1 / 26 : ℝ) * (bN (Ω := Ω) j).e w
  nonneg := fun w =>
    add_nonneg
      (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) ((bP (Ω := Ω) j).nonneg w))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) ((bN (Ω := Ω) j).nonneg w))
  measurable :=
    ((Finset.measurable_sum Finset.univ fun j _ =>
        ((bP (Ω := Ω) j).measurable).const_mul _).add
      (Finset.measurable_sum Finset.univ fun j _ =>
        ((bN (Ω := Ω) j).measurable).const_mul _))
  valid := by
    intro P y hP hy hA h0
    haveI := hP
    have hA' : Protocol.boundedErrorClass (Ω := Ω) (CleanRun.B1 N) (CleanRun.sHalf N) P y := hA
    have h := EValue.IsEVariable.sum_smul (P := P) (s := (Finset.univ : Finset (Fin 12 ⊕ Fin 2)))
      (Sum.elim (fun _ => (1 / 13 : ℝ)) (fun _ => (1 / 26 : ℝ)))
      (Sum.elim (fun j ω => (bP (Ω := Ω) j).e fun i => y i ω)
        (fun j ω => (bN (Ω := Ω) j).e fun i => y i ω))
      (by rintro (j | j) _ <;> norm_num)
      (by simp [Fintype.sum_sum_type]; norm_num)
      (by
        rintro (j | j) _
        · exact (bP (Ω := Ω) j).valid P y hP hy hA' h0
        · exact (bN (Ω := Ω) j).valid P y hP hy hA' h0.neg)
    convert h using 1
    funext ω
    rw [Fintype.sum_sum_type]
    simp

#print axioms proposal

