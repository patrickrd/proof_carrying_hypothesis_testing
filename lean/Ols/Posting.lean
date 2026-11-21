/-
Copyright (c) 2026 Patrick Rubin-Delanchy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Rubin-Delanchy, Andrew Jones
AI-generated (see the top-level README); not audited by the authors.
-/
import Mathlib
import Ols.Protocol

/-!
# The scientist's posting and the AI's e-variable

A `Posting` has four entries: a `Design`, a contrast, a null value and an assumption class.
An `EVariable post` is an e-variable with a proof of validity under every distribution in the
class satisfying `H₀`. `EVariable.twoPointGrid` instantiates the grid of two-point e-variables
of `Ols/Protocol.lean` for the class `Assumptions.independentBounded`.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace PCHT

/-! ### Designs -/

/-- A design matrix `X` with `XᵀX` invertible. -/
structure Design where
  n : ℕ
  p : ℕ
  X : Matrix (Fin n) (Fin p) ℝ
  hX : IsUnit (Xᵀ * X).det

namespace Design

/-- Group-0 indicator: `1` on the first `n0` rows, `0` on the remaining `n1`. -/
def grp0 (n0 n1 : ℕ) (i : Fin (n0 + n1)) : ℝ := if i.val < n0 then 1 else 0

/-- Two indicator columns. -/
def twoGroupsX (n0 n1 : ℕ) : Matrix (Fin (n0 + n1)) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then grp0 n0 n1 i else 1 - grp0 n0 n1 i

lemma twoGroupsX_XtX (n0 n1 : ℕ) :
    (twoGroupsX n0 n1)ᵀ * twoGroupsX n0 n1 = !![(n0 : ℝ), 0; 0, (n1 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, twoGroupsX, grp0, Fin.sum_univ_add]

lemma twoGroupsX_det (n0 n1 : ℕ) :
    ((twoGroupsX n0 n1)ᵀ * twoGroupsX n0 n1).det = (n0 : ℝ) * n1 := by
  rw [twoGroupsX_XtX, Matrix.det_fin_two_of]
  ring

/-- Two groups of sizes `n0` and `n1`; `β⋆ = (μ₀, μ₁)`, the group means. -/
def twoGroups (n0 n1 : ℕ) (h0 : 0 < n0 := by norm_num) (h1 : 0 < n1 := by norm_num) :
    Design where
  n := n0 + n1
  p := 2
  X := twoGroupsX n0 n1
  hX := by
    rw [twoGroupsX_det, isUnit_iff_ne_zero]
    have h0' : (0 : ℝ) < n0 := by exact_mod_cast h0
    have h1' : (0 : ℝ) < n1 := by exact_mod_cast h1
    positivity

lemma twoGroupsX_XtX_inv (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) :
    ((twoGroupsX n0 n1)ᵀ * twoGroupsX n0 n1)⁻¹ = !![1 / (n0 : ℝ), 0; 0, 1 / (n1 : ℝ)] := by
  have h0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (n1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  rw [twoGroupsX_XtX]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- With the contrast `(−1, 1)`, `γᵢ = −1/n0` in group 0 and `1/n1` in group 1. -/
lemma twoGroups_olsWeights (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) (i : Fin (n0 + n1)) :
    olsWeights (twoGroups n0 n1 h0 h1).X ![-1, 1] i =
      if i.val < n0 then -1 / (n0 : ℝ) else 1 / (n1 : ℝ) := by
  show olsWeights (twoGroupsX n0 n1) ![-1, 1] i = _
  simp only [olsWeights, twoGroupsX_XtX_inv n0 n1 h0 h1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoGroupsX, grp0]
  split_ifs <;> ring

lemma twoGroups_weights_pos {B : ℝ} (hB : 0 < B) {n0 n1 : ℕ} (h0 : 0 < n0) (h1 : 0 < n1) :
    ∀ i : Fin (twoGroups n0 n1 h0 h1).n, 0 < |olsWeights (twoGroups n0 n1 h0 h1).X ![-1, 1] i| * B := by
  intro i
  have h0' : (0 : ℝ) < n0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) < n1 := by exact_mod_cast h1
  rw [twoGroups_olsWeights]
  refine mul_pos (abs_pos.mpr ?_) hB
  split_ifs
  · exact div_ne_zero (by norm_num) h0'.ne'
  · exact div_ne_zero one_ne_zero h1'.ne'

/-- The dose group of unit `i`, via `finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)`. -/
def blk {k : ℕ} (m : ℕ) (i : Fin (k * m)) : Fin k := (finProdFinEquiv.symm i).1

/-- Intercept and dose columns, `m` units at each of the `k` dose levels. -/
def doseResponseX {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) : Matrix (Fin (k * m)) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then 1 else levels (blk m i)

lemma sum_blk {k : ℕ} (m : ℕ) (f : Fin k → ℝ) :
    ∑ i : Fin (k * m), f (blk m i) = m * ∑ j : Fin k, f j := by
  rw [← finProdFinEquiv.sum_comp (fun i => f (blk m i))]
  simp only [blk, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

lemma doseResponseX_XtX {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) :
    (doseResponseX levels m)ᵀ * doseResponseX levels m =
      !![(k * m : ℝ), m * ∑ j, levels j; m * ∑ j, levels j, m * ∑ j, levels j ^ 2] := by
  have h1 := sum_blk m levels
  have h2 := sum_blk m (fun j => levels j ^ 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, doseResponseX] <;>
    first | exact h1 | simpa [sq] using h2

lemma doseResponseX_det {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) :
    ((doseResponseX levels m)ᵀ * doseResponseX levels m).det =
      (m : ℝ) ^ 2 * (k * ∑ j, levels j ^ 2 - (∑ j, levels j) ^ 2) := by
  rw [doseResponseX_XtX, Matrix.det_fin_two_of]
  ring

/-- `k ∑ lⱼ² − (∑ lⱼ)² = (1/k) ∑ⱼ (k lⱼ − ∑ l)²`, positive unless the levels are all equal. -/
lemma pos_of_two_levels {k : ℕ} (levels : Fin k → ℝ) {i j : Fin k} (h : levels i ≠ levels j) :
    0 < (k : ℝ) * ∑ j, levels j ^ 2 - (∑ j, levels j) ^ 2 := by
  set S := ∑ j, levels j
  have hk : (0 : ℝ) < k := by
    have : 0 < k := Fin.pos i
    exact_mod_cast this
  have hid : ∑ l, ((k : ℝ) * levels l - S) ^ 2 = k * (k * ∑ l, levels l ^ 2 - S ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hpos : 0 < ∑ l, ((k : ℝ) * levels l - S) ^ 2 := by
    by_contra hle
    have hle' : ∑ l, ((k : ℝ) * levels l - S) ^ 2 ≤ 0 := not_lt.mp hle
    have hz : ∀ l, ((k : ℝ) * levels l - S) ^ 2 = 0 := fun l =>
      le_antisymm
        ((Finset.single_le_sum (fun l _ => sq_nonneg ((k : ℝ) * levels l - S))
          (Finset.mem_univ l)).trans hle')
        (sq_nonneg _)
    have hi : (k : ℝ) * levels i - S = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (hz i)
    have hj : (k : ℝ) * levels j - S = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (hz j)
    exact h (mul_left_cancel₀ hk.ne' (by linarith))
  rw [hid] at hpos
  rcases mul_pos_iff.mp hpos with ⟨_, h⟩ | ⟨h', _⟩
  · exact h
  · exact absurd h' (not_lt.mpr hk.le)

/-- `m` units at each of the `k` dose levels; `β⋆ = (intercept, slope)`. -/
def doseResponse {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) (hm : 0 < m := by norm_num)
    (hl : ∃ i j, levels i ≠ levels j := by exact ⟨0, 1, by norm_num⟩) : Design where
  n := k * m
  p := 2
  X := doseResponseX levels m
  hX := by
    obtain ⟨i, j, hij⟩ := hl
    rw [doseResponseX_det, isUnit_iff_ne_zero]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := pos_of_two_levels levels hij
    positivity

lemma doseResponseX_XtX_inv {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) (hm : 0 < m)
    {i j : Fin k} (hij : levels i ≠ levels j) :
    ((doseResponseX levels m)ᵀ * doseResponseX levels m)⁻¹ =
      (1 / ((m : ℝ) ^ 2 * (k * ∑ j, levels j ^ 2 - (∑ j, levels j) ^ 2))) •
        !![(m : ℝ) * ∑ j, levels j ^ 2, -((m : ℝ) * ∑ j, levels j);
           -((m : ℝ) * ∑ j, levels j), (k * m : ℝ)] := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hD := pos_of_two_levels levels hij
  rw [doseResponseX_XtX]
  apply Matrix.inv_eq_right_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- With the contrast `(0, 1)`, `γᵢ = (k lⱼ − ∑ l) / (m (k ∑ l² − (∑ l)²))` for a unit `i` at dose
level `j`. -/
lemma doseResponse_olsWeights {k : ℕ} (levels : Fin k → ℝ) (m : ℕ) (hm : 0 < m)
    (hl : ∃ i j, levels i ≠ levels j) (i : Fin (k * m)) :
    olsWeights (doseResponse levels m hm hl).X ![0, 1] i =
      (k * levels (blk m i) - ∑ j, levels j) /
        (m * (k * ∑ j, levels j ^ 2 - (∑ j, levels j) ^ 2)) := by
  obtain ⟨a, b, hab⟩ := hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hD := pos_of_two_levels levels hab
  show olsWeights (doseResponseX levels m) ![0, 1] i = _
  simp only [olsWeights, doseResponseX_XtX_inv levels m hm hab]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, doseResponseX]
  field_simp
  ring

lemma doseResponse_weights_pos {B : ℝ} (hB : 0 < B) {k : ℕ} (levels : Fin k → ℝ) (m : ℕ)
    (hm : 0 < m) (hl : ∃ i j, levels i ≠ levels j)
    (hmean : ∀ j, (k : ℝ) * levels j ≠ ∑ j, levels j) :
    ∀ i : Fin (doseResponse levels m hm hl).n,
      0 < |olsWeights (doseResponse levels m hm hl).X ![0, 1] i| * B := by
  intro i
  obtain ⟨a, b, hab⟩ := hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hD := pos_of_two_levels levels hab
  rw [doseResponse_olsWeights]
  exact mul_pos (abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr (hmean _)) (by positivity))) hB

/-- A numeric design matrix; the invertibility of `XᵀX` is checked by computation. -/
def matrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : IsUnit (Xᵀ * X).det := by
      rw [isUnit_iff_ne_zero]; norm_num [Matrix.det_fin_two, Matrix.det_fin_three,
        Matrix.mul_apply, Fin.sum_univ_succ]) : Design :=
  ⟨n, p, X, hX⟩

end Design

/-! ### Assumption classes -/

/-- An assumption class: a condition on the distribution `F` and the outcomes `Y`. -/
abbrev Assumptions (n : ℕ) : Type 1 :=
  ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → (Fin n → Ω → ℝ) → Prop

namespace Assumptions

/-- Independent outcomes with `|Yᵢ − E Yᵢ| ≤ errorBound` and `Var Yᵢ ≤ sdBound²`. -/
def independentBounded {n : ℕ} (errorBound sdBound : ℝ) : Assumptions n :=
  fun F Y => iIndepFun Y F
    ∧ (∀ i ω, |Y i ω - F[Y i]| ≤ errorBound)
    ∧ (∀ i, ∫ ω, (Y i ω - F[Y i]) ^ 2 ∂F ≤ sdBound ^ 2)

end Assumptions

/-! ### The posting -/

/-- The scientist's posting. -/
structure Posting where
  design : Design
  contrast : Fin design.p → ℝ
  nullValue : ℝ
  assumptions : Assumptions design.n

namespace Posting

variable (post : Posting)

/-- The OLS weights `γ = X(XᵀX)⁻¹a`, so that `aᵀβ̂ = ∑ᵢ γᵢ yᵢ`. -/
noncomputable def γ : Fin post.design.n → ℝ := olsWeights post.design.X post.contrast

/-- The null hypothesis `H₀ : aᵀβ⋆ = v` under the distribution `F` of the outcomes `Y`. -/
def NullHolds {Ω : Type} [MeasurableSpace Ω] (F : Measure Ω) (Y : Fin post.design.n → Ω → ℝ) :
    Prop :=
  post.contrast ⬝ᵥ olsEstimand F post.design.X Y = post.nullValue

/-- The posting in the form of `Ols/Protocol.lean`. -/
def raw : Protocol.Posting post.design.n post.design.p :=
  ⟨post.design.X, post.design.hX, post.contrast, post.nullValue⟩

/-- The assumption class in the form of `Ols/Protocol.lean`. -/
def cls (Ω : Type) [MeasurableSpace Ω] : Protocol.AssumptionClass Ω post.design.n :=
  fun F Y => post.assumptions F Y

end Posting

export Posting (NullHolds)

open Lean Elab Tactic in
/-- Unfolds the constant of type `Posting` occurring in the goal. -/
elab "unfold_posting" : tactic => do
  let goal ← getMainTarget
  let env ← getEnv
  let mut found : Option Name := none
  for c in goal.getUsedConstants do
    if let some ci := env.find? c then
      if ci.type.isConstOf ``PCHT.Posting then
        found := some c
        break
  match found with
  | some c => evalTactic (← `(tactic| unfold $(mkIdent c):ident))
  | none => throwError "unfold_posting: no posting in the goal"

open Lean Elab Tactic in
/-- Proves `∀ i, 0 < |post.γ i| * B` for a posting built from `Design.twoGroups` or
`Design.doseResponse`. -/
elab "pcht_weights_pos" : tactic => do
  evalTactic (← `(tactic| unfold_posting))
  evalTactic (← `(tactic| simp only [Posting.γ]))
  let goal ← getMainTarget
  if goal.containsConst (· == ``PCHT.Design.twoGroups) then
    evalTactic (← `(tactic| exact Design.twoGroups_weights_pos (by norm_num) _ _))
  else if goal.containsConst (· == ``PCHT.Design.doseResponse) then
    evalTactic (← `(tactic| exact Design.doseResponse_weights_pos (by norm_num) _ _ _ _
      (by intro j; fin_cases j <;> norm_num [Fin.sum_univ_succ])))
  else
    throwError "pcht_weights_pos: the design is not `twoGroups` or `doseResponse`"

/-! ### The e-variable -/

/-- `e` evaluated on the data `ω ↦ (Y₁ ω, …, Yₙ ω)`. -/
def onData {n : ℕ} {Ω : Type} (e : (Fin n → ℝ) → ℝ) (Y : Fin n → Ω → ℝ) : Ω → ℝ :=
  fun ω => e (fun i => Y i ω)

/-- An e-variable for `post` with a proof of validity: under every distribution `F` in the
assumption class satisfying `H₀`, `E_F[e(Y)] ≤ 1`. -/
structure EVariable (post : Posting) where
  e : (Fin post.design.n → ℝ) → ℝ
  nonneg : ∀ y, 0 ≤ e y
  measurable : Measurable e
  valid : ∀ {Ω : Type} [MeasurableSpace Ω] (F : Measure Ω) (Y : Fin post.design.n → Ω → ℝ),
    IsProbabilityMeasure F → (∀ i, Measurable (Y i)) →
    post.assumptions F Y → NullHolds post F Y → EValue.IsEVariable F (onData e Y)

namespace EVariable

variable {post : Posting}

/-- Under every distribution in the class satisfying `H₀`, `e(Y) ≥ c` has probability at most
`1/c`. -/
theorem guarantee (E : EVariable post) {Ω : Type} [MeasurableSpace Ω] (F : Measure Ω)
    (Y : Fin post.design.n → Ω → ℝ) [IsProbabilityMeasure F] (hY : ∀ i, Measurable (Y i))
    (hA : post.assumptions F Y) (h0 : NullHolds post F Y) {c : ℝ} (hc : 0 < c) :
    F.real {ω | c ≤ E.e (fun i => Y i ω)} ≤ 1 / c :=
  EValue.IsEVariable.markov _ (E.valid F Y inferInstance hY hA h0) hc

/-- The grid of two-point e-variables of `Ols/Protocol.lean`, averaged over `±λⱼ`, for a posting
whose assumption class is `Assumptions.independentBounded B s`. -/
noncomputable def twoPointGrid (post : Posting) {B s : ℝ} {k : ℕ} (lam : Fin k → ℝ)
    (hA : ∀ {Ω : Type} [MeasurableSpace Ω] (F : Measure Ω) (Y : Fin post.design.n → Ω → ℝ),
      post.assumptions F Y → Assumptions.independentBounded B s F Y := by
        intro Ω _ F Y h; exact h)
    (hk : 0 < k := by norm_num)
    (hb : ∀ i, 0 < |post.γ i| * B := by pcht_weights_pos) :
    EVariable post where
  e := (Protocol.gridBet (Ω := Unit) post.raw (fun _ => B) (fun _ => s) hk (fun j => |lam j|)
    (fun j => abs_nonneg _) hb).e
  nonneg := (Protocol.gridBet (Ω := Unit) post.raw (fun _ => B) (fun _ => s) hk (fun j => |lam j|)
    (fun j => abs_nonneg _) hb).nonneg
  measurable := (Protocol.gridBet (Ω := Unit) post.raw (fun _ => B) (fun _ => s) hk
    (fun j => |lam j|) (fun j => abs_nonneg _) hb).measurable
  valid := by
    intro Ω _ F Y hF hY hA' h0
    exact (Protocol.gridBet (Ω := Ω) post.raw (fun _ => B) (fun _ => s) hk (fun j => |lam j|)
      (fun j => abs_nonneg _) hb).valid F Y hF hY (hA F Y hA') h0

end EVariable

end PCHT
