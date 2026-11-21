/-
Proposal for the clean protocol run, condition (b) (library), posting `covalent`.

The deliverable is a `Protocol.Bet post (𝒜 Ω)`: an e-variable of the data vector together with
a proof that it is a valid e-variable under every law in the bounded-error class `𝒜 Ω` that
satisfies the null `H₀ : μ₁ − μ₀ = 0`.

We use the library's `Protocol.gridBet`: the two-sided grid average, over a geometric grid of
`λ`-values, of the sharp two-point (Bennett) e-variables `twoPointBet` and their sign-flipped
mirrors.  See `REPORT.md` for the method, the explicit formula, and the rationale.
-/
import HeldOut.Covalent.PostingB

open Matrix Protocol MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The OLS contrast weights of this posting are everywhere nonzero: for the two-indicator
design with `a = (−1, 1)` they are `γᵢ = −1/n₀` on group 0 and `γᵢ = +1/n₁` on group 1, and
`Bᵢ = 1`, so `|γᵢ|·Bᵢ = 1/799` or `1/812`, both positive.  This is the positivity hypothesis
`gridBet` needs to form its denominators. -/
private lemma hb_post :
    ∀ i, 0 < |olsWeights post.X post.a i| * CleanRun.B1 (799 + 812) i := by
  intro i
  -- `(XᵀX)⁻¹ = diag(1/799, 1/812)`.
  have hinv : (post.Xᵀ * post.X)⁻¹ = !![(1 / 799 : ℝ), 0; 0, 1 / 812] := by
    rw [show post.Xᵀ * post.X = !![(799 : ℝ), 0; 0, 812] from CleanRun.XtX 799 812]
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  -- Hence `γᵢ = (Xᵢ·) applied to (−1/799, 1/812)`.
  have hw : olsWeights post.X post.a i
      = post.X i 0 * (-1 / 799) + post.X i 1 * (1 / 812) := by
    unfold olsWeights
    rw [hinv]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show post.a = ![(-1 : ℝ), 1] from rfl]
    simp
    ring
  have hx0 : post.X i 0 = if i.val < 799 then (1 : ℝ) else 0 :=
    CleanRun.X_apply_zero 799 812 i
  have hx1 : post.X i 1 = 1 - post.X i 0 := CleanRun.X_apply_one 799 812 i
  rw [CleanRun.B1, mul_one, hw, hx1, hx0]
  by_cases h : i.val < 799 <;> simp [h]

/-- **The proposal.**  The two-sided geometric-grid average of the sharp two-point
(Bennett) e-variables, at `λ ∈ {30, 60, 120, 240}` (and their sign flips), for the
bounded-error class `𝒜 Ω` (`Bᵢ = 1`, `sᵢ = 1/2`).

Explicitly, with `γ = olsWeights post.X post.a`, `N(y) = aᵀβ̂(y) = ∑ᵢ γᵢ yᵢ` the contrast
estimate, and `G(λ,v,b) = (b/(b+v/b)) e^{−λv/b} + ((v/b)/(b+v/b)) e^{λb}` the two-point mgf
bound,
  `e(y) = (1/8) ∑_{j=1}^{4} [ e^{λⱼ N(y)} / Dⱼ(+) + e^{−λⱼ N(y)} / Dⱼ(−) ]`,
where `Dⱼ(±) = ∏ᵢ G(λⱼ, (γᵢ/2)², |γᵢ|)` (the `±` factors are equal here since `G` depends on
`γ` only through `γ²` and `|γ|`).  See `REPORT.md`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  gridBet (Ω := Ω) post (CleanRun.B1 (799 + 812)) (CleanRun.sHalf (799 + 812))
    (k := 4) (by norm_num) ![30, 60, 120, 240]
    (by intro j; fin_cases j <;> norm_num) hb_post

#print axioms proposal
