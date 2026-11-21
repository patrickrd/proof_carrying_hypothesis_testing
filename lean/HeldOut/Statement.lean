/-
Statement file for the clean protocol runs, condition a (no library).
It re-declares, with attribution, exactly the definitions needed to STATE a posting and a bet,
copied from the paper's Lean library (supplementary material of the submission,
`lean/Ols/`, Apache 2.0, anonymous authors). No theorems from that library
are included; the only proofs below are those the definitions need (invertibility of `XᵀX`).
Do not modify.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

/-! ### OLS estimator and estimand (from `Ols/Optimality.lean` and `Ols/ProjectionCLT.lean`) -/

/-- The OLS estimator `β̂ = (XᵀX)⁻¹Xᵀy`, defined when `XᵀX` is invertible.
(`Ols/Optimality.lean`) -/
def olsEstimator (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : Fin p → ℝ := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- The vector of pointwise means `E[yᵢ]` of a family of random variables `y : ι → Ω → ℝ`.
(`Ols/ProjectionCLT.lean`) -/
def meanVec {ι : Type*} (y : ι → Ω → ℝ) (P : Measure Ω) : ι → ℝ :=
  fun i => P[y i]

/-- The estimand `β⋆ = (XᵀX)⁻¹ Xᵀ E[y]`. (`Ols/ProjectionCLT.lean`) -/
def olsEstimand (P : Measure Ω) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → Ω → ℝ) : Fin p → ℝ :=
  olsEstimator X (meanVec y P)

/-! ### E-variables (from `Ols/EValueAlgebra.lean`) -/

namespace EValue

/-- A valid (real-valued) e-variable for the law `P`: nonnegative, integrable, expectation ≤ 1. -/
structure IsEVariable (P : Measure Ω) (e : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ e ω
  integrable : Integrable e P
  expect_le_one : ∫ ω, e ω ∂P ≤ 1

end EValue

/-! ### The protocol (from `Ols/Protocol.lean`) -/

namespace Protocol

/-- The scientist's posting: design, contrast, null value. -/
structure Posting (n p : ℕ) where
  X : Matrix (Fin n) (Fin p) ℝ
  hX : IsUnit (Xᵀ * X).det
  a : Fin p → ℝ
  v : ℝ

/-- An assumption class: a predicate on models `(P, y)`. The bookmaker may post any predicate. -/
abbrev AssumptionClass (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) : Type _ :=
  Measure Ω → (Fin n → Ω → ℝ) → Prop

/-- The null hypothesis `H₀ : aᵀβ⋆ = v` for the model `(P, y)`. -/
def NullHolds (post : Posting n p) (P : Measure Ω) (y : Fin n → Ω → ℝ) : Prop :=
  post.a ⬝ᵥ olsEstimand P post.X y = post.v

/-- A bet against `H₀`: an e-variable of the data, valid under every law in the class that
satisfies `H₀`. The AI provides `e` and the proof `valid`. -/
structure Bet (post : Posting n p) (𝒜 : AssumptionClass Ω n) where
  e : (Fin n → ℝ) → ℝ
  nonneg : ∀ y, 0 ≤ e y
  measurable : Measurable e
  valid : ∀ (P : Measure Ω) (y : Fin n → Ω → ℝ), IsProbabilityMeasure P →
    (∀ i, Measurable (y i)) → 𝒜 P y → NullHolds post P y →
    EValue.IsEVariable P (fun ω => e (fun i => y i ω))

/-- Independent outcomes with declared error bound `Bᵢ` and standard-deviation bound `sᵢ`. -/
def boundedErrorClass (B s : Fin n → ℝ) : AssumptionClass Ω n := fun P y =>
  iIndepFun y P ∧ (∀ i ω, |y i ω - P[y i]| ≤ B i) ∧
    (∀ i, ∫ ω, (y i ω - P[y i]) ^ 2 ∂P ≤ (s i) ^ 2)

end Protocol

/-! ### The two-group posting (new for the clean runs)

For two groups of sizes `n0` and `n1`, the design `X : Matrix (Fin (n0 + n1)) (Fin 2) ℝ` has
two indicator columns: `X i 0 = 1` if `i < n0` (group 0) and `0` otherwise, `X i 1 = 1 − X i 0`
(group 1). Then `XᵀX = diag(n0, n1)`, invertible when both groups are nonempty, and with the
contrast `a = (−1, 1)` the estimand `aᵀβ⋆` is the mean of group 1 minus the mean of group 0.
The null value is `v = 0`: equal group means. -/

namespace CleanRun

open Matrix

/-- Group-0 indicator: `1` on the first `n0` rows, `0` on the remaining `n1`. -/
def grp0 (n0 n1 : ℕ) (i : Fin (n0 + n1)) : ℝ := if i.val < n0 then 1 else 0

/-- The two-indicator design matrix. -/
def X (n0 n1 : ℕ) : Matrix (Fin (n0 + n1)) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then grp0 n0 n1 i else 1 - grp0 n0 n1 i

lemma X_apply_zero (n0 n1 : ℕ) (i : Fin (n0 + n1)) :
    X n0 n1 i 0 = if i.val < n0 then 1 else 0 := by
  simp [X, grp0]

lemma X_apply_one (n0 n1 : ℕ) (i : Fin (n0 + n1)) :
    X n0 n1 i 1 = 1 - X n0 n1 i 0 := by
  simp [X, grp0]

/-- `XᵀX = diag(n0, n1)`. -/
lemma XtX (n0 n1 : ℕ) : (X n0 n1)ᵀ * X n0 n1 = !![(n0 : ℝ), 0; 0, (n1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, X, grp0, Fin.sum_univ_add]

lemma XtX_det (n0 n1 : ℕ) : ((X n0 n1)ᵀ * X n0 n1).det = (n0 : ℝ) * n1 := by
  rw [XtX, Matrix.det_fin_two_of]
  ring

/-- `XᵀX` is invertible when both groups are nonempty. -/
lemma isUnit_XtX_det (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) :
    IsUnit ((X n0 n1)ᵀ * X n0 n1).det := by
  rw [XtX_det, isUnit_iff_ne_zero]
  have h0' : (0 : ℝ) < n0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < n1 := by exact_mod_cast h1
  positivity

/-- The two-group posting: design `X`, contrast `a = (−1, 1)`, null value `v = 0`
(`H₀`: the two group means are equal). -/
def twoGroupPosting (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) : Protocol.Posting (n0 + n1) 2 where
  X := X n0 n1
  hX := isUnit_XtX_det n0 n1 h0 h1
  a := ![-1, 1]
  v := 0

/-- Error bound `Bᵢ = 1`. -/
def B1 (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Standard-deviation bound `sᵢ = 1/2`. -/
noncomputable def sHalf (n : ℕ) : Fin n → ℝ := fun _ => 1 / 2

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def boundedClass (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) : Protocol.AssumptionClass Ω n :=
  Protocol.boundedErrorClass (Ω := Ω) (B1 n) (sHalf n)

end CleanRun

end
