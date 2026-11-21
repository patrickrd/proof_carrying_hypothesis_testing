import HeldOut.Hackenburg.PostingA

open MeasureTheory ProbabilityTheory Matrix Real
open scoped NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Proposal

/-- Per-coordinate contrast coefficient: `-1/n0` on group 0, `1/n1` on group 1. -/
def cc (i : Fin (1956 + 7994)) : ℝ := if (i : ℕ) < 1956 then -(1 / 1956) else 1 / 7994

/-- The test statistic: the linear combination `∑ cᵢ yᵢ = ȳ₁ − ȳ₀`. -/
def SS (y : Fin (1956 + 7994) → ℝ) : ℝ := ∑ i, cc i * y i

/-- The sub-Gaussian variance proxy constant `C = ∑ cᵢ² = 1/n0 + 1/n1`. -/
def Cval : ℝ := ∑ i, (cc i) ^ 2

/-- Hoeffding sub-Gaussian constant for a centered variable in `[-1,1]`. -/
def hoeff : ℝ≥0 := (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2

lemma hoeff_eq_one : hoeff = 1 := by
  have h2 : ‖(1 : ℝ) - (-1)‖₊ = 2 := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num]; exact nnnorm_two
  simp only [hoeff, h2]
  norm_num

/-- The total sub-Gaussian parameter `∑ cᵢ²` as a nonnegative real. -/
def cpar : ℝ≥0 := ∑ i, ⟨(cc i) ^ 2, sq_nonneg (cc i)⟩

lemma cpar_coe : (cpar : ℝ) = Cval := by
  rw [cpar, NNReal.coe_sum]; rfl

/-- The inverse of `XᵀX = diag(n0, n1)` is `diag(1/n0, 1/n1)`. -/
lemma XtX_inv :
    ((CleanRun.X 1956 7994)ᵀ * CleanRun.X 1956 7994)⁻¹
      = !![1 / 1956, 0; 0, 1 / 7994] := by
  rw [CleanRun.XtX]
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Key algebraic identity: the contrast applied to the OLS estimand equals `∑ cᵢ E[yᵢ]`,
i.e. `ȳ₁ − ȳ₀` in expectation. -/
lemma contrast_estimand (P : Measure Ω) (y : Fin (1956 + 7994) → Ω → ℝ) :
    post.a ⬝ᵥ olsEstimand P post.X y = ∑ i, cc i * (P[y i]) := by
  show (![(-1 : ℝ), 1]) ⬝ᵥ ((CleanRun.X 1956 7994)ᵀ * CleanRun.X 1956 7994)⁻¹ *ᵥ
      (CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P = _
  rw [XtX_inv]
  have hu0 : ((CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P) 0
      = ∑ i, CleanRun.X 1956 7994 i 0 * (P[y i]) := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, meanVec]
  have hu1 : ((CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P) 1
      = ∑ i, CleanRun.X 1956 7994 i 1 * (P[y i]) := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, meanVec]
  have key : ![(-1 : ℝ), 1] ⬝ᵥ !![1 / 1956, 0; 0, 1 / 7994] *ᵥ
      (CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P
      = -(1 / 1956) * ((CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P) 0
        + (1 / 7994) * ((CleanRun.X 1956 7994)ᵀ *ᵥ meanVec y P) 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mulVec, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.of_apply]
    ring
  rw [key, hu0, hu1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [CleanRun.X_apply_one, CleanRun.X_apply_zero, cc]
  split_ifs <;> ring

/-- Under the assumption class and the null, the statistic `SS` is sub-Gaussian with
parameter `cpar = ∑ cᵢ²`. -/
lemma subG_SS (P : Measure Ω) [IsProbabilityMeasure P] (y : Fin (1956 + 7994) → Ω → ℝ)
    (hymeas : ∀ i, Measurable (y i))
    (hindep : iIndepFun y P)
    (hbound : ∀ i ω, |y i ω - P[y i]| ≤ 1)
    (hnull0 : ∑ i, cc i * P[y i] = 0) :
    HasSubgaussianMGF (fun ω => SS (fun i => y i ω)) cpar P := by
  have hyint : ∀ i, Integrable (y i) P := fun i =>
    Integrable.of_mem_Icc (P[y i] - 1) (P[y i] + 1) (hymeas i).aemeasurable
      (ae_of_all _ fun ω => by
        have h := abs_le.1 (hbound i ω); exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hmean0 : ∀ i, P[fun ω => y i ω - P[y i]] = 0 := fun i => by
    rw [integral_sub (hyint i) (integrable_const _), integral_const]
    simp
  have hA : ∀ i, HasSubgaussianMGF (fun ω => y i ω - P[y i]) hoeff P := fun i =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero ((hymeas i).sub_const _).aemeasurable
      (ae_of_all _ fun ω => abs_le.1 (hbound i ω)) (hmean0 i)
  have hZ : ∀ i, HasSubgaussianMGF (fun ω => cc i * (y i ω - P[y i]))
      (⟨(cc i) ^ 2, sq_nonneg (cc i)⟩) P := fun i => by
    have h := (hA i).const_mul (cc i)
    rwa [hoeff_eq_one, mul_one] at h
  have hindepZ : iIndepFun (fun i ω => cc i * (y i ω - P[y i])) P := by
    have h := hindep.comp (fun i (u : ℝ) => cc i * (u - ∫ x, y i x ∂P))
      (fun i => measurable_const.mul (measurable_id.sub measurable_const))
    simpa only [Function.comp] using h
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindepZ (s := Finset.univ)
    (fun i _ => hZ i)
  apply hsum.congr
  filter_upwards with ω
  show (∑ i, cc i * (y i ω - P[y i])) = SS (fun i => y i ω)
  simp only [mul_sub, Finset.sum_sub_distrib, SS, hnull0, sub_zero]

/-- A single exponential e-term `exp(t·SS − C·t²/2)`. -/
def eterm (t : ℝ) (z : Fin (1956 + 7994) → ℝ) : ℝ :=
  Real.exp (t * SS z - Cval * t ^ 2 / 2)

lemma eterm_factor (t : ℝ) (z : Fin (1956 + 7994) → ℝ) :
    eterm t z = Real.exp (-(Cval * t ^ 2 / 2)) * Real.exp (t * SS z) := by
  rw [eterm, ← Real.exp_add]; congr 1; ring

lemma term_integrable (t : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Fin (1956 + 7994) → Ω → ℝ)
    (hymeas : ∀ i, Measurable (y i)) (hindep : iIndepFun y P)
    (hbound : ∀ i ω, |y i ω - P[y i]| ≤ 1) (hnull0 : ∑ i, cc i * P[y i] = 0) :
    Integrable (fun ω => eterm t (fun i => y i ω)) P := by
  have hG := subG_SS P y hymeas hindep hbound hnull0
  have hint := hG.integrable_exp_mul t
  simp only [eterm_factor]
  exact hint.const_mul _

lemma term_le_one (t : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Fin (1956 + 7994) → Ω → ℝ)
    (hymeas : ∀ i, Measurable (y i)) (hindep : iIndepFun y P)
    (hbound : ∀ i ω, |y i ω - P[y i]| ≤ 1) (hnull0 : ∑ i, cc i * P[y i] = 0) :
    ∫ ω, eterm t (fun i => y i ω) ∂P ≤ 1 := by
  have hG := subG_SS P y hymeas hindep hbound hnull0
  have hmgf := hG.mgf_le t
  rw [mgf] at hmgf
  simp only [eterm_factor]
  rw [integral_const_mul]
  calc Real.exp (-(Cval * t ^ 2 / 2)) * ∫ ω, Real.exp (t * SS (fun i => y i ω)) ∂P
      ≤ Real.exp (-(Cval * t ^ 2 / 2)) * Real.exp ((cpar : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (le_of_lt (Real.exp_pos _))
    _ = 1 := by rw [cpar_coe, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### The mixture e-variable

To give evidence against the null across a range of possible effect sizes and both signs,
we use a uniform mixture of the `exp(t·SS − C·t²/2)` e-terms over a grid of `t` values.
A finite convex mixture of e-variables is an e-variable. -/

/-- Grid of tilting parameters `t`, covering both signs and several magnitudes. -/
def tgrid : Fin 6 → ℝ := ![50, -50, 150, -150, 400, -400]

/-- The mixture e-variable: uniform average of the e-terms over the grid. -/
def emix (z : Fin (1956 + 7994) → ℝ) : ℝ := (1 / 6) * ∑ k, eterm (tgrid k) z

lemma measurable_SS : Measurable (SS : (Fin (1956 + 7994) → ℝ) → ℝ) := by
  unfold SS
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)

lemma measurable_eterm (t : ℝ) : Measurable (eterm t) := by
  unfold eterm
  exact Real.measurable_exp.comp ((measurable_SS.const_mul t).sub measurable_const)

lemma measurable_emix : Measurable (emix : (Fin (1956 + 7994) → ℝ) → ℝ) := by
  unfold emix
  exact (Finset.measurable_sum _ (fun k _ => measurable_eterm (tgrid k))).const_mul _

lemma emix_nonneg (z : Fin (1956 + 7994) → ℝ) : 0 ≤ emix z := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun k _ => le_of_lt (Real.exp_pos _))

/-- The proposal bet, defined in the `Proposal` namespace. -/
noncomputable def proposalBet : Protocol.Bet post (𝒜 Ω) where
  e := emix
  nonneg := emix_nonneg
  measurable := measurable_emix
  valid := by
    intro P y hP hymeas h𝒜 hnull
    obtain ⟨hindep, hbound, _hvar⟩ := h𝒜
    have hbound' : ∀ i ω, |y i ω - P[y i]| ≤ 1 := hbound
    have hnull0 : ∑ i, cc i * P[y i] = 0 := by
      rw [← contrast_estimand P y]; exact hnull
    refine ⟨fun ω => emix_nonneg _, ?_, ?_⟩
    · -- integrability
      show Integrable (fun ω => emix (fun i => y i ω)) P
      unfold emix
      apply Integrable.const_mul
      exact integrable_finsetSum _
        (fun k _ => term_integrable (tgrid k) P y hymeas hindep hbound' hnull0)
    · -- expectation ≤ 1
      show ∫ ω, emix (fun i => y i ω) ∂P ≤ 1
      unfold emix
      rw [integral_const_mul,
        integral_finsetSum _ (fun k _ => term_integrable (tgrid k) P y hymeas hindep hbound' hnull0)]
      have hsum : ∑ k, ∫ ω, eterm (tgrid k) (fun i => y i ω) ∂P ≤ ∑ _k : Fin 6, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => term_le_one (tgrid k) P y hymeas hindep hbound' hnull0)
      calc (1 / 6) * ∑ k, ∫ ω, eterm (tgrid k) (fun i => y i ω) ∂P
          ≤ (1 / 6) * ∑ _k : Fin 6, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ = 1 := by simp

end Proposal

/-- The AI's deliverable: the mixture e-variable bet for the posting `post` under `𝒜 Ω`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) := Proposal.proposalBet

#print axioms proposal

