/-
Posting file for the clean protocol runs, condition (b) (library).
Place at the project root as `Posting.lean`. Self-contained apart from `Ols.Protocol`.
Do not modify.
-/
import Mathlib
import Ols.Protocol

/-!
# A general two-group posting

For two groups of sizes `n0` and `n1`, the design `X : Matrix (Fin (n0 + n1)) (Fin 2) ℝ` has
two indicator columns: `X i 0 = 1` if `i < n0` (group 0) and `0` otherwise, `X i 1 = 1 − X i 0`
(group 1). Then `XᵀX = diag(n0, n1)`, invertible when both groups are nonempty, and with the
contrast `a = (−1, 1)` the estimand `aᵀβ⋆` is the mean of group 1 minus the mean of group 0.
The null value is `v = 0`: equal group means.

The assumption class is `Protocol.boundedErrorClass B s` with `Bᵢ = 1`, `sᵢ = 1/2`: independent
outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` (satisfied by any outcome in `[0, 1]`).
-/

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

/-! ## The posting: `covalent`

Dataset: COVALENT trial (JAMA Network Open, 3 Aug 2026): first-pass success (0/1).
Study: patients undergoing perioperative tracheal intubation were randomised to direct
laryngoscopy or hyperangulated video laryngoscopy; the outcome is whether the first attempt
succeeded.
Group 0 (direct): `n0 = 799` outcomes `Y₁, …, Y_{799}`;
group 1 (video): `n1 = 812` outcomes `Y_{800}, …, Y_{1611}`.
The scientist withholds the data.

Model: `E Yᵢ = μ₀` for `i` in group 0 and `E Yᵢ = μ₁` for `i` in group 1, i.e. `E Y = X β⋆` with
`β⋆ = (μ₀, μ₁)` and the two-indicator design `X = CleanRun.X 799 812`.

Null hypothesis `H₀ : μ₁ − μ₀ = 0` (the two group means are equal), i.e. `aᵀβ⋆ = v` with
`a = (−1, 1)`, `v = 0`.

Assumption class `𝒜 Ω`: the outcomes `Y₁, …, Y_{1611}` are independent, with
`|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` for every `i` (`Protocol.boundedErrorClass` with
`Bᵢ = 1`, `sᵢ = 1/2`; satisfied by any outcome taking values in `[0, 1]`).

The AI's deliverable, in `Proposal.lean`, is a bet for this posting over an arbitrary
probability space `Ω`:
```
import Posting
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) := ...
```
-/

/-- The posting: `n0 = 799` (direct), `n1 = 812` (video), contrast `(−1, 1)`,
null value `0`. -/
def post : Protocol.Posting (799 + 812) 2 :=
  CleanRun.twoGroupPosting 799 812 (by norm_num) (by norm_num)

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def 𝒜 (Ω : Type*) [MeasurableSpace Ω] : Protocol.AssumptionClass Ω (799 + 812) :=
  CleanRun.boundedClass Ω (799 + 812)
