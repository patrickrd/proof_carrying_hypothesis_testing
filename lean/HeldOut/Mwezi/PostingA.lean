/-
Posting file for the clean protocol runs, condition (a) (no library).
Place at the project root as `Posting.lean`, next to `Statement.lean`. Self-contained apart from
the definitions of `Statement.lean`. Do not modify.
-/
import Mathlib
import HeldOut.Statement

noncomputable section

/-!
# A dose-trend posting

Five dose groups of `m` units each, doses `d₀ < d₁ < d₂ < d₃ < d₄`; the design
`X : Matrix (Fin (5 * m)) (Fin 2) ℝ` has an intercept column and a dose column: `X i 0 = 1` and
`X i 1 = dose i`, where unit `i` is in dose group `blk i = i / m` (rows `0, …, m−1` at dose `d₀`,
rows `m, …, 2m−1` at dose `d₁`, and so on). Then
`XᵀX = [[5m, m Σⱼ dⱼ], [m Σⱼ dⱼ, m Σⱼ dⱼ²]]`, invertible when `m > 0` and the doses are not all
equal; with the contrast `a = (0, 1)` the estimand `aᵀβ⋆` is the slope of the least-squares line
of `E Yᵢ` on dose. The null value is `v = 0`: no linear trend of the mean outcome in dose.

The assumption class is `Protocol.boundedErrorClass B s` with `Bᵢ = 1`, `sᵢ = 1/2`: independent
outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` (satisfied by any outcome in `[0, 1]`).
-/

namespace CleanRunTrend

open Matrix

/-- The dose group of unit `i`: `i / m`, via `finProdFinEquiv : Fin 5 × Fin m ≃ Fin (5 * m)`,
which sends `(j, k)` to `j * m + k`. -/
def blk (m : ℕ) (i : Fin (5 * m)) : Fin 5 := (finProdFinEquiv.symm i).1

lemma blk_val (m : ℕ) (i : Fin (5 * m)) : (blk m i).val = i.val / m := by
  simp [blk, finProdFinEquiv_symm_apply, Fin.divNat]

/-- The dose of unit `i`, from the dose levels `d : Fin 5 → ℝ`. -/
def dose (m : ℕ) (d : Fin 5 → ℝ) (i : Fin (5 * m)) : ℝ := d (blk m i)

/-- The design matrix: intercept and dose. -/
def X (m : ℕ) (d : Fin 5 → ℝ) : Matrix (Fin (5 * m)) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then 1 else dose m d i

lemma X_apply_zero (m : ℕ) (d : Fin 5 → ℝ) (i : Fin (5 * m)) : X m d i 0 = 1 := by
  simp [X]

lemma X_apply_one (m : ℕ) (d : Fin 5 → ℝ) (i : Fin (5 * m)) : X m d i 1 = dose m d i := by
  simp [X]

/-- A sum over the `5 * m` units of a function of the dose group is `m` times the sum over the
five groups. -/
lemma sum_blk (m : ℕ) (f : Fin 5 → ℝ) :
    ∑ i : Fin (5 * m), f (blk m i) = m * ∑ j : Fin 5, f j := by
  rw [← finProdFinEquiv.sum_comp (fun i => f (blk m i))]
  simp only [blk, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]

/-- `XᵀX = [[5m, m Σ dⱼ], [m Σ dⱼ, m Σ dⱼ²]]`. -/
lemma XtX (m : ℕ) (d : Fin 5 → ℝ) : (X m d)ᵀ * X m d =
    !![(5 * m : ℝ), m * ∑ j, d j; m * ∑ j, d j, m * ∑ j, d j ^ 2] := by
  have h1 := sum_blk m d
  have h2 := sum_blk m (fun j => d j ^ 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, X, dose] <;>
    first | exact h1 | simpa [sq] using h2

lemma XtX_det (m : ℕ) (d : Fin 5 → ℝ) :
    ((X m d)ᵀ * X m d).det = (5 * m : ℝ) * (m * ∑ j, d j ^ 2) - (m * ∑ j, d j) ^ 2 := by
  rw [XtX, Matrix.det_fin_two_of]
  ring

/-- Error bound `Bᵢ = 1`. -/
def B1 (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- Standard-deviation bound `sᵢ = 1/2`. -/
noncomputable def sHalf (n : ℕ) : Fin n → ℝ := fun _ => 1 / 2

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def boundedClass (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) : Protocol.AssumptionClass Ω n :=
  Protocol.boundedErrorClass (Ω := Ω) (B1 n) (sHalf n)

end CleanRunTrend

open Matrix

/-! ## The posting: `mwezi_trend`

Dataset: Mwezi et al. 2026 (Frontiers in Toxicology, doi 10.3389/ftox.2026.1930770), Table 1:
7-day mortality (0/1) of adult *Drosophila melanogaster* fed a plant extract at five concentrations.
Study: flies were kept in vials of 20 on a diet containing 0, 0.1, 0.5, 1.0 or 2.0 % w/v of the
extract, 180 flies per concentration (3 phases × 3 vials × 20 flies); the outcome is whether a fly
had died by day 7.
Units `i = 0, …, 899` in five dose groups of `m = 180`: rows `0, …, 179` at dose `0`,
rows `180, …, 359` at dose `0.1`, rows `360, …, 539` at dose `0.5`, rows `540, …, 719` at dose `1`,
rows `720, …, 899` at dose `2` (`CleanRunTrend.blk 180 i = i / 180`, doses `doses (blk i)`).
The scientist withholds the data.

Model: `E Yᵢ = β₀ + β₁ · doseᵢ`, i.e. `E Y = X β⋆` with `β⋆ = (β₀, β₁)` and the intercept-and-dose
design `X = CleanRunTrend.X 180 doses`. Under the null the model says only that the mean outcome
is the same at every dose; the linear form matters for the alternative.

Null hypothesis `H₀ : β₁ = 0` (no linear trend of mortality in dose, per % w/v), i.e. `aᵀβ⋆ = v`
with `a = (0, 1)`, `v = 0`.

Assumption class `𝒜 Ω`: the outcomes `Y₀, …, Y_{899}` are independent, with
`|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` for every `i` (`Protocol.boundedErrorClass` with
`Bᵢ = 1`, `sᵢ = 1/2`; satisfied by any outcome taking values in `[0, 1]`). Independence between
flies, including flies in the same vial, is the scientist's declared judgement.

The AI's deliverable, in `Proposal.lean`, is a bet for this posting over an arbitrary
probability space `Ω`:
```
import Posting
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) := ...
```
-/

/-- The five dose levels, in % w/v. -/
noncomputable def doses : Fin 5 → ℝ := ![0, 1 / 10, 1 / 2, 1, 2]

lemma sum_doses : ∑ j, doses j = 18 / 5 := by
  simp [doses, Fin.sum_univ_five]; norm_num

lemma sum_doses_sq : ∑ j, doses j ^ 2 = 263 / 50 := by
  simp [doses, Fin.sum_univ_five]; norm_num

/-- `XᵀX = [[900, 648], [648, 946.8]]`, determinant `432216`. -/
lemma isUnit_XtX_det : IsUnit ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses).det := by
  rw [CleanRunTrend.XtX_det, sum_doses, sum_doses_sq, isUnit_iff_ne_zero]
  norm_num

/-- The posting: `m = 180` flies at each of the doses `0, 0.1, 0.5, 1, 2`, contrast `(0, 1)`
(the slope), null value `0`. -/
noncomputable def post : Protocol.Posting (5 * 180) 2 where
  X := CleanRunTrend.X 180 doses
  hX := isUnit_XtX_det
  a := ![0, 1]
  v := 0

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def 𝒜 (Ω : Type*) [MeasurableSpace Ω] : Protocol.AssumptionClass Ω (5 * 180) :=
  CleanRunTrend.boundedClass Ω (5 * 180)

end
