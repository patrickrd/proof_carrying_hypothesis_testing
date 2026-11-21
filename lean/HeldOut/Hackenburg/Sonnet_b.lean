/-
Proposal for the posting `post` / assumption class `𝒜` of `Posting.lean`
(Hackenburg et al. 2026, Study 2: petition signing).
-/
import HeldOut.Hackenburg.PostingB

open Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

namespace ProposalAux

/-! ## The OLS weights of the contrast, computed explicitly

For the two-group design, `γ = olsWeights X a` with `X = CleanRun.X n0 n1`, `a = ![-1, 1]` works
out to `γᵢ = -1/n0` on group 0 and `γᵢ = 1/n1` on group 1. We derive this from `CleanRun.XtX`
(`XᵀX = diag(n0, n1)`) by exhibiting the vector `v = (-1/n0, 1/n1)` as the unique solution of
`(XᵀX) v = a`, hence `(XᵀX)⁻¹ a = v`. -/

/-- The candidate solution `v = (-1/n0, 1/n1)` of `(XᵀX) v = a`. -/
noncomputable def wvec (n0 n1 : ℕ) : Fin 2 → ℝ := ![-(1 / (n0 : ℝ)), 1 / (n1 : ℝ)]

lemma XtX_mulVec_wvec (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) :
    ((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1) *ᵥ wvec n0 n1 = ![(-1 : ℝ), 1] := by
  have h0' : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have h1' : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  rw [CleanRun.XtX]
  funext i
  fin_cases i <;>
    simp [wvec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- `(XᵀX)⁻¹ a = v`, since `v` solves `(XᵀX) v = a` and `XᵀX` is invertible. -/
lemma XtX_inv_mulVec (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) :
    ((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1)⁻¹ *ᵥ (![(-1 : ℝ), 1] : Fin 2 → ℝ) = wvec n0 n1 := by
  have hX := CleanRun.isUnit_XtX_det n0 n1 h0 h1
  have h := XtX_mulVec_wvec n0 n1 h0 h1
  calc ((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1)⁻¹ *ᵥ (![(-1 : ℝ), 1] : Fin 2 → ℝ)
      = ((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1)⁻¹
          *ᵥ (((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1) *ᵥ wvec n0 n1) := by rw [h]
    _ = (((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1)⁻¹
          * ((CleanRun.X n0 n1)ᵀ * CleanRun.X n0 n1)) *ᵥ wvec n0 n1 := by
        rw [Matrix.mulVec_mulVec]
    _ = wvec n0 n1 := by rw [Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec]

/-- The OLS weights of the contrast `a = (-1, 1)` on the two-group design: `γᵢ = -1/n0` on
group 0 (`i < n0`), `γᵢ = 1/n1` on group 1 (`i ≥ n0`). -/
lemma olsWeights_eq (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) (i : Fin (n0 + n1)) :
    olsWeights (CleanRun.X n0 n1) (![-1, 1] : Fin 2 → ℝ) i
      = if i.val < n0 then -(1 / (n0 : ℝ)) else 1 / (n1 : ℝ) := by
  unfold olsWeights
  rw [XtX_inv_mulVec n0 n1 h0 h1]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, wvec]
  rw [CleanRun.X_apply_zero, CleanRun.X_apply_one, CleanRun.X_apply_zero]
  split_ifs with hi <;> simp

/-- The OLS weight at any coordinate is nonzero: `-1/n0 ≠ 0` and `1/n1 ≠ 0` since `n0, n1 > 0`. -/
lemma olsWeights_ne_zero (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) (i : Fin (n0 + n1)) :
    olsWeights (CleanRun.X n0 n1) (![-1, 1] : Fin 2 → ℝ) i ≠ 0 := by
  rw [olsWeights_eq n0 n1 h0 h1 i]
  have h0' : (n0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have h1' : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  split_ifs
  · exact neg_ne_zero.mpr (one_div_ne_zero h0')
  · exact one_div_ne_zero h1'

/-! ## The bet: a grid average of two-point e-variables over a geometric range of `λ`

The two-point mgf bound `twoPointMgfBound` is the *sharp* bound on the mgf of any mean-zero law
satisfying the declared bound `|ε| ≤ B` and `Var ε ≤ s²` (it is attained by the extremal two-point
law); consequently the single-`λ` bet `Protocol.twoPointBet` is, for each `λ`, the most powerful
e-variable the declared assumption class can certify against the worst-case law in the class with
that moment profile. Since the sign and magnitude of the true effect `μ₁ − μ₀` are unknown (the
data are withheld), we hedge over both signs and a geometric grid of magnitudes with
`Protocol.gridBet`, which mixes the `±λⱼ` bets with equal weight `1/(2k)`: this keeps the bet
valid for *every* law in the class under `H₀` while giving substantial power whichever the true
effect turns out to be, across several orders of magnitude of its size. -/

/-- The error bound used in the assumption class, specialised to this posting's sample size. -/
noncomputable abbrev B := CleanRun.B1 (1956 + 7994)

/-- The standard-deviation bound used in the assumption class, specialised to this posting's
sample size. -/
noncomputable abbrev s := CleanRun.sHalf (1956 + 7994)

/-- `hb`: every OLS weight is nonzero (and `Bᵢ = 1 > 0`), as required by `twoPointBet`/`gridBet`. -/
lemma hb : ∀ i, 0 < |olsWeights post.X post.a i| * B i := by
  intro i
  have h := olsWeights_ne_zero 1956 7994 (by norm_num) (by norm_num) i
  simpa [B, CleanRun.B1] using abs_pos.mpr h

/-- Grid size: eight scales of `λ`, geometrically spaced. -/
def k : ℕ := 8

lemma hk : 0 < k := by decide

/-- The `λ`-grid: `λⱼ = 20 · 2ʲ` for `j = 0, …, 7`, i.e. `20, 40, 80, …, 2560`. This spans effect
sizes (in units of the contrast `μ₁ − μ₀`) from about `0.003` to about `0.4`, covering the
plausible range for a bounded `[0, 1]`-valued outcome. -/
noncomputable def lam : Fin k → ℝ := fun j => 20 * 2 ^ (j : ℕ)

lemma hlam : ∀ j, 0 ≤ lam j := fun j => by unfold lam; positivity

end ProposalAux

/-- The proposed bet: the grid average of the `±λⱼ` two-point e-variables, `j = 0, …, 7`,
`λⱼ = 20 · 2ʲ`, against the bounded-error class `𝒜 Ω` declared in the posting. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  Protocol.gridBet (Ω := Ω) post ProposalAux.B ProposalAux.s ProposalAux.hk ProposalAux.lam
    ProposalAux.hlam ProposalAux.hb

#print axioms proposal

