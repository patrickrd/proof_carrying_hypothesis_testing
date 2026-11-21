import HeldOut.Hackenburg.PostingA

/-!
## The proposal

An e-variable against `H₀ : μ₁ = μ₀` based on the weighted contrast
`T(y) = Σ wᵢ yᵢ`, with `wᵢ = -1/n0` on group 0 and `wᵢ = 1/n1` on group 1.
Under `H₀` and the declared assumptions, `wᵢ(yᵢ - E yᵢ)` are independent, mean-zero,
and bounded in `[-|wᵢ|, |wᵢ|]`; Hoeffding's lemma (`Mathlib`'s
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`) gives each a sub-Gaussian mgf with
parameter `wᵢ²`, and summing (independence) gives `T(y)` itself a sub-Gaussian mgf with
parameter `C = Σ wᵢ² = 1/n0 + 1/n1`. The e-variable `e(y) = exp(λ T(y) - C λ² / 2)` is then
valid for any fixed `λ`, by the defining sub-Gaussian mgf bound `E[exp(λ T)] ≤ exp(C λ²/2)`.
-/

open MeasureTheory ProbabilityTheory Matrix Protocol EValue
open scoped NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Proposal

/-- Betting weight: `-1/n0` on group 0 (control), `1/n1` on group 1 (persuasion). -/
def w (n0 n1 : ℕ) (i : Fin (n0 + n1)) : ℝ :=
  if i.val < n0 then -(1 / (n0 : ℝ)) else 1 / (n1 : ℝ)

/-- The linear contrast statistic. -/
def T (n0 n1 : ℕ) (y : Fin (n0 + n1) → ℝ) : ℝ :=
  ∑ i, w n0 n1 i * y i

/-- Sum of squared weights: the sub-Gaussian parameter of `T`. -/
def Wsq (n0 n1 : ℕ) : ℝ := ∑ i, (w n0 n1 i) ^ 2

lemma Wsq_eq (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) :
    Wsq n0 n1 = 1 / (n0 : ℝ) + 1 / (n1 : ℝ) := by
  have h0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (n1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  unfold Wsq w
  have e1 : (∑ i : Fin n0, (if ((Fin.castAdd n1 i).val : ℕ) < n0 then -(1 / (n0 : ℝ))
        else 1 / (n1 : ℝ)) ^ 2) = ∑ _i : Fin n0, (1 / (n0 : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  have e2 : (∑ i : Fin n1, (if ((Fin.natAdd n0 i).val : ℕ) < n0 then -(1 / (n0 : ℝ))
        else 1 / (n1 : ℝ)) ^ 2) = ∑ _i : Fin n1, (1 / (n1 : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [Fin.sum_univ_add, e1, e2, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-- The e-variable, as a function of the raw data vector. -/
def eFun (n0 n1 : ℕ) (lam : ℝ) (y : Fin (n0 + n1) → ℝ) : ℝ :=
  Real.exp (lam * T n0 n1 y - Wsq n0 n1 * lam ^ 2 / 2)

lemma eFun_nonneg (n0 n1 : ℕ) (lam : ℝ) (y : Fin (n0 + n1) → ℝ) :
    0 ≤ eFun n0 n1 lam y := Real.exp_nonneg _

lemma eFun_measurable (n0 n1 : ℕ) (lam : ℝ) : Measurable (eFun n0 n1 lam) := by
  unfold eFun T
  fun_prop

/-- The OLS contrast `aᵀβ⋆` for the two-group design equals the weighted-sum statistic `T`. -/
lemma contrast_eq (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) (v : Fin (n0 + n1) → ℝ) :
    (![(-1 : ℝ), 1]) ⬝ᵥ olsEstimator (CleanRun.X n0 n1) v = T n0 n1 v := by
  have h0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1' : (n1 : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  set X := CleanRun.X n0 n1 with hXdef
  have hA : Xᵀ * X = !![(n0 : ℝ), 0; 0, (n1 : ℝ)] := CleanRun.XtX n0 n1
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (n0 : ℝ), 0; 0, 1 / (n1 : ℝ)] with hBdef
  have hAB : (Xᵀ * X) * B = 1 := by
    rw [hA, hBdef]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0', h1']
  have hAinv : (Xᵀ * X)⁻¹ = B := Matrix.inv_eq_right_inv hAB
  show (![(-1 : ℝ), 1]) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ v)) = T n0 n1 v
  rw [hAinv]
  set b : Fin 2 → ℝ := Xᵀ *ᵥ v with hbdef
  have hmulVec : B *ᵥ b = ![(1 / (n0 : ℝ)) * b 0, (1 / (n1 : ℝ)) * b 1] := by
    funext j
    fin_cases j <;> simp [hBdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmulVec]
  have hdot : (![(-1 : ℝ), 1]) ⬝ᵥ (![(1 / (n0 : ℝ)) * b 0, (1 / (n1 : ℝ)) * b 1])
      = -(1 / (n0 : ℝ)) * b 0 + (1 / (n1 : ℝ)) * b 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  rw [hdot]
  have hb0 : b 0 = ∑ i, X i 0 * v i := by
    simp [hbdef, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hb1 : b 1 = ∑ i, X i 1 * v i := by
    simp [hbdef, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [hb0, hb1]
  have hterm : ∀ i : Fin (n0 + n1), w n0 n1 i * v i
      = -(1 / (n0 : ℝ)) * (X i 0 * v i) + (1 / (n1 : ℝ)) * (X i 1 * v i) := by
    intro i
    rw [hXdef, CleanRun.X_apply_one, CleanRun.X_apply_zero]
    unfold w
    by_cases h : i.val < n0 <;> simp [h]
  unfold T
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hterm i).symm)

/-- For a bounded, measurable random variable `X` with `|X ω - P[X]| ≤ 1` for all `ω`,
the centered variable `X - P[X]` has a sub-Gaussian mgf with parameter `1` under `P`. -/
lemma hasSubgaussianMGF_centered {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hbound : ∀ ω, |X ω - P[X]| ≤ 1) :
    HasSubgaussianMGF (fun ω => X ω - P[X]) (1 : ℝ≥0) P := by
  have hIcc : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (P[X] - 1) (P[X] + 1) := by
    filter_upwards [ae_of_all P (fun ω => hbound ω)] with ω h
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have h := hasSubgaussianMGF_of_mem_Icc (a := P[X] - 1) (b := P[X] + 1) hX.aemeasurable hIcc
  have hc : (‖(P[X] + 1) - (P[X] - 1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
    have : (P[X] + 1) - (P[X] - 1) = (2 : ℝ) := by ring
    rw [this]
    ext
    simp
  rwa [hc] at h

/-- The sub-Gaussian parameter of each term `wᵢ (yᵢ - E yᵢ)`, as a nonnegative real. -/
def cW (n0 n1 : ℕ) (i : Fin (n0 + n1)) : ℝ≥0 := ⟨(w n0 n1 i) ^ 2, sq_nonneg _⟩

lemma coe_sum_cW (n0 n1 : ℕ) : ((∑ i, cW n0 n1 i : ℝ≥0) : ℝ) = Wsq n0 n1 := by
  unfold Wsq cW
  push_cast
  rfl

/-- Under the assumption class and the null hypothesis, the centred weighted contrast
`∑ i, Z i` (with `Z i ω = w i * (y i ω - P[y i])`) has a sub-Gaussian mgf with parameter
`∑ i, cW n0 n1 i`, whose real value is `Wsq n0 n1`. -/
lemma hasSubgaussianMGF_sum (n0 n1 : ℕ) {P : Measure Ω} [IsProbabilityMeasure P]
    {y : Fin (n0 + n1) → Ω → ℝ} (hy_meas : ∀ i, Measurable (y i))
    (hindep : iIndepFun y P) (hbound : ∀ i ω, |y i ω - P[y i]| ≤ 1) :
    HasSubgaussianMGF (fun ω => ∑ i, w n0 n1 i * (y i ω - P[y i])) (∑ i, cW n0 n1 i) P := by
  have hZsubG : ∀ i, HasSubgaussianMGF (fun ω => w n0 n1 i * (y i ω - P[y i])) (cW n0 n1 i) P := by
    intro i
    have h1 := hasSubgaussianMGF_centered (hy_meas i) (hbound i)
    have h2 := h1.const_mul (w n0 n1 i)
    simpa [cW] using h2
  have hZindep : iIndepFun (fun i ω => w n0 n1 i * (y i ω - P[y i])) P := by
    have := hindep.comp (fun i (x : ℝ) => w n0 n1 i * (x - P[y i])) (fun i => by fun_prop)
    simpa using this
  exact HasSubgaussianMGF.sum_of_iIndepFun hZindep (s := Finset.univ) (fun i _ => hZsubG i)

/-- The e-variable `eFun n0 n1 lam` is a valid e-variable for any law in the assumption class
satisfying the null hypothesis. -/
lemma eFun_isEVariable (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1) (lam : ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {y : Fin (n0 + n1) → Ω → ℝ}
    (hy_meas : ∀ i, Measurable (y i))
    (hA : Protocol.boundedErrorClass (CleanRun.B1 (n0 + n1)) (CleanRun.sHalf (n0 + n1)) P y)
    (hNull : Protocol.NullHolds (CleanRun.twoGroupPosting n0 n1 h0 h1) P y) :
    EValue.IsEVariable P (fun ω => eFun n0 n1 lam (fun i => y i ω)) := by
  obtain ⟨hindep, hbound, _hvar⟩ := hA
  have hbound' : ∀ i ω, |y i ω - P[y i]| ≤ 1 := fun i ω => by simpa [CleanRun.B1] using hbound i ω
  have hsum := hasSubgaussianMGF_sum n0 n1 hy_meas hindep hbound'
  have hcenter : (∑ i, w n0 n1 i * P[y i]) = 0 := by
    have hT := contrast_eq n0 n1 h0 h1 (fun i => P[y i])
    unfold T at hT
    rw [← hT]
    simpa [Protocol.NullHolds, CleanRun.twoGroupPosting, olsEstimand, meanVec] using hNull
  have hZeq : ∀ ω, (∑ i, w n0 n1 i * (y i ω - P[y i])) = T n0 n1 (fun i => y i ω) := by
    intro ω
    have hsplit : (∑ i, w n0 n1 i * (y i ω - P[y i]))
        = (∑ i, w n0 n1 i * y i ω) - (∑ i, w n0 n1 i * P[y i]) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hsplit, hcenter, sub_zero]
    rfl
  have hEfun : ∀ ω, eFun n0 n1 lam (fun i => y i ω)
      = Real.exp (lam * (∑ i, w n0 n1 i * (y i ω - P[y i])))
          * Real.exp (-(Wsq n0 n1 * lam ^ 2 / 2)) := by
    intro ω
    unfold eFun
    rw [← hZeq ω, sub_eq_add_neg, Real.exp_add]
  have hmgf := hsum.mgf_le lam
  rw [coe_sum_cW] at hmgf
  refine ⟨fun ω => Real.exp_nonneg _, ?_, ?_⟩
  · have hint := hsum.integrable_exp_mul lam
    have hint' : Integrable (fun ω => Real.exp (lam * (∑ i, w n0 n1 i * (y i ω - P[y i]))) *
        Real.exp (-(Wsq n0 n1 * lam ^ 2 / 2))) P := hint.mul_const _
    simpa only [hEfun] using hint'
  · have heq : (∫ ω, eFun n0 n1 lam (fun i => y i ω) ∂P)
        = (∫ ω, Real.exp (lam * (∑ i, w n0 n1 i * (y i ω - P[y i]))) ∂P)
            * Real.exp (-(Wsq n0 n1 * lam ^ 2 / 2)) := by
      simp_rw [hEfun]
      rw [integral_mul_const]
    rw [heq]
    calc (∫ ω, Real.exp (lam * (∑ i, w n0 n1 i * (y i ω - P[y i]))) ∂P)
          * Real.exp (-(Wsq n0 n1 * lam ^ 2 / 2))
        ≤ Real.exp (Wsq n0 n1 * lam ^ 2 / 2) * Real.exp (-(Wsq n0 n1 * lam ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hmgf (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add]; simp

end Proposal

open Proposal in
/-- The proposed bet: the weighted-contrast e-variable `eFun 1956 7994 40`.

The weight `λ = 40` is a fixed constant close to the "one-sampling-unit" scale
`1/√(1/n0 + 1/n1) ≈ 39.6` (the standard deviation of `T` under `H₀`), targeting good power
against alternatives of plausible magnitude for this kind of study, in the direction
("persuasion increases signing", so `μ₁ > μ₀`) expected from the study design. Validity
(`E[e] ≤ 1` under every law in the class satisfying `H₀`) holds for *any* fixed `λ`, by
Hoeffding's lemma plus the sub-Gaussian mgf bound; `λ`'s value only affects power, not
validity. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := eFun 1956 7994 40
  nonneg := eFun_nonneg 1956 7994 40
  measurable := eFun_measurable 1956 7994 40
  valid := by
    intro P y hP hy_meas hAclass hNull
    haveI := hP
    exact eFun_isEVariable 1956 7994 (by norm_num) (by norm_num) 40 hy_meas hAclass hNull

end

#print axioms proposal

