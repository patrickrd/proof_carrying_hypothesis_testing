/-
Proposal for the posting `covalent` (clean runs, condition (a)).

We bet against H₀ : μ₁ − μ₀ = 0 with a (one-sided-leaning) chi-square-type e-variable
built from the OLS contrast statistic.  See `REPORT.md`.
-/
import HeldOut.Covalent.PostingA

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace PCHT

/-- The OLS contrast coefficient vector `c = aᵀ (XᵀX)⁻¹ Xᵀ`, so that `c ⬝ᵥ μ = aᵀβ⋆`.
Concretely `cᵢ = 1/n₁` on group 1 and `cᵢ = −1/n₀` on group 0, hence
`∑ᵢ cᵢ Yᵢ = Ȳ₁ − Ȳ₀`. -/
noncomputable def cVec : Fin (799 + 812) → ℝ :=
  (post.a ᵥ* ((post.X)ᵀ * post.X)⁻¹) ᵥ* (post.X)ᵀ

/-- The "learning rate" / shift of the e-variable; `1/40 ≈ σ`. -/
noncomputable def tParam : ℝ := 1 / 40

/-- The variance bound `σ² = (1/4) ∑ᵢ cᵢ²` on the contrast statistic. -/
noncomputable def sigmaSq : ℝ := (1 / 4) * ∑ i, (cVec i) ^ 2

/-- Denominator of the e-variable. -/
noncomputable def denom : ℝ := tParam ^ 2 + sigmaSq

/-- The e-variable as a function of the data vector:
`e(y) = (t + ∑ᵢ cᵢ yᵢ)² / (t² + σ²)`. -/
noncomputable def eFun (w : Fin (799 + 812) → ℝ) : ℝ :=
  (tParam + ∑ i, cVec i * w i) ^ 2 / denom

/-- The contrast statistic as a random variable: `S = ∑ᵢ cᵢ Yᵢ`. -/
noncomputable def Sdata (y : Fin (799 + 812) → Ω → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, cVec i * y i ω

lemma denom_pos : (0 : ℝ) < denom := by
  unfold denom tParam sigmaSq
  positivity

lemma eFun_nonneg (w : Fin (799 + 812) → ℝ) : 0 ≤ eFun w := by
  unfold eFun
  exact div_nonneg (sq_nonneg _) (le_of_lt denom_pos)

lemma eFun_meas : Measurable (eFun : (Fin (799 + 812) → ℝ) → ℝ) := by
  unfold eFun
  apply Measurable.div_const
  apply Measurable.pow_const
  apply Measurable.const_add
  apply Finset.measurable_sum
  intro i _
  fun_prop

/-- The key algebraic identity relating the OLS contrast to `c ⬝ᵥ μ`. -/
lemma key_identity (P : Measure Ω) (y : Fin (799 + 812) → Ω → ℝ) :
    post.a ⬝ᵥ olsEstimand P post.X y
      = (post.a ᵥ* ((post.X)ᵀ * post.X)⁻¹) ᵥ* (post.X)ᵀ ⬝ᵥ meanVec y P := by
  show post.a ⬝ᵥ (((post.X)ᵀ * post.X)⁻¹ *ᵥ ((post.X)ᵀ *ᵥ meanVec y P)) = _
  rw [dotProduct_mulVec, dotProduct_mulVec]

end PCHT

open PCHT

/-- The proposed bet against `H₀`. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := eFun
  nonneg := eFun_nonneg
  measurable := eFun_meas
  valid := by
    intro P y hP hy hclass hnull
    haveI := hP
    -- Unpack the assumption class.
    simp only [𝒜, CleanRun.boundedClass, Protocol.boundedErrorClass,
      CleanRun.B1, CleanRun.sHalf] at hclass
    obtain ⟨hindep, hbound, hvar⟩ := hclass
    -- Boundedness of each coordinate, hence MemLp and integrability.
    have hyi_memLp2 : ∀ i, MemLp (y i) 2 P := by
      intro i
      have hb : ∀ ω, ‖y i ω‖ ≤ |P[y i]| + 1 := by
        intro ω
        rw [Real.norm_eq_abs]
        have h1 : |y i ω| ≤ |y i ω - P[y i]| + |P[y i]| := by
          calc |y i ω| = |(y i ω - P[y i]) + P[y i]| := by congr 1; ring
            _ ≤ |y i ω - P[y i]| + |P[y i]| := abs_add_le _ _
        linarith [h1, hbound i ω]
      exact (memLp_top_of_bound (hy i).aestronglyMeasurable _
        (ae_of_all P hb)).mono_exponent le_top
    have hyi_int : ∀ i, Integrable (y i) P := fun i => (hyi_memLp2 i).integrable one_le_two
    have hvar_i : ∀ i, variance (y i) P ≤ 1 / 4 := by
      intro i
      rw [variance_eq_integral (hy i).aemeasurable]
      have hsq : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
      linarith [hvar i, hsq]
    -- Facts about S = ∑ cᵢ yᵢ.
    have hS_memLp : MemLp (Sdata y) 2 P :=
      memLp_finsetSum Finset.univ (fun i _ => (hyi_memLp2 i).const_mul (cVec i))
    have hS_int : Integrable (Sdata y) P := hS_memLp.integrable one_le_two
    have hS_aesm : AEStronglyMeasurable (Sdata y) P := hS_memLp.aestronglyMeasurable
    have hS_aemeas : AEMeasurable (Sdata y) P := hS_aesm.aemeasurable
    have hintsq : Integrable (fun ω => (Sdata y ω) ^ 2) P := hS_memLp.integrable_sq
    -- Mean zero under the null.
    have hmean0 : ∫ ω, Sdata y ω ∂P = 0 := by
      have hint : ∀ i, Integrable (fun ω => cVec i * y i ω) P :=
        fun i => (hyi_int i).const_mul (cVec i)
      have e1 : ∫ ω, Sdata y ω ∂P = ∑ i, ∫ ω, cVec i * y i ω ∂P :=
        integral_finsetSum Finset.univ (fun i _ => hint i)
      have e2 : ∑ i, ∫ ω, cVec i * y i ω ∂P
          = (post.a ᵥ* ((post.X)ᵀ * post.X)⁻¹) ᵥ* (post.X)ᵀ ⬝ᵥ meanVec y P := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [integral_const_mul]
        rfl
      rw [e1, e2, ← key_identity P y]
      exact hnull
    -- Variance bound via independence.
    have hvarS : variance (Sdata y) P ≤ sigmaSq := by
      have hSsum : Sdata y = ∑ i, (fun ω => cVec i * y i ω) := by
        funext ω; simp [Sdata, Finset.sum_apply]
      have hs : ∀ i ∈ (Finset.univ : Finset (Fin (799 + 812))),
          MemLp (fun ω => cVec i * y i ω) 2 P :=
        fun i _ => (hyi_memLp2 i).const_mul (cVec i)
      have hpair : (↑(Finset.univ : Finset (Fin (799 + 812))) : Set _).Pairwise
          (fun i j => IndepFun (fun ω => cVec i * y i ω) (fun ω => cVec j * y j ω) P) := by
        intro i _ j _ hij
        exact (hindep.indepFun hij).comp (measurable_id.const_mul (cVec i))
          (measurable_id.const_mul (cVec j))
      rw [hSsum, IndepFun.variance_sum hs hpair]
      have step : ∀ i ∈ (Finset.univ : Finset (Fin (799 + 812))),
          variance (fun ω => cVec i * y i ω) P = (cVec i) ^ 2 * variance (y i) P :=
        fun i _ => variance_const_mul (cVec i) (y i) P
      rw [Finset.sum_congr rfl step]
      calc ∑ i, (cVec i) ^ 2 * variance (y i) P
          ≤ ∑ i, (cVec i) ^ 2 * (1 / 4) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hvar_i i) (sq_nonneg _))
        _ = sigmaSq := by
            unfold sigmaSq
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
    have hS2 : ∫ ω, (Sdata y ω) ^ 2 ∂P = variance (Sdata y) P := by
      rw [variance_eq_integral hS_aemeas]
      have hz : P[Sdata y] = 0 := hmean0
      rw [hz]
      simp
    -- Assemble the e-variable.
    refine ⟨fun ω => eFun_nonneg _, ?_, ?_⟩
    · -- Integrability
      have hfun : (fun ω => eFun (fun i => y i ω))
          = (fun ω => (tParam + Sdata y ω) ^ 2 / denom) := by
        funext ω; rfl
      rw [hfun]
      have hW : Integrable (fun ω => (tParam + Sdata y ω) ^ 2) P := by
        have : MemLp (fun ω => tParam + Sdata y ω) 2 P :=
          (memLp_const tParam).add hS_memLp
        exact this.integrable_sq
      exact hW.div_const denom
    · -- Expectation ≤ 1
      have hfun : (fun ω => eFun (fun i => y i ω))
          = (fun ω => (tParam + Sdata y ω) ^ 2 / denom) := by
        funext ω; rfl
      rw [hfun, integral_div, div_le_one denom_pos]
      have hExpand : (fun ω => (tParam + Sdata y ω) ^ 2)
          = (fun ω => (2 * tParam) * Sdata y ω + ((Sdata y ω) ^ 2 + tParam ^ 2)) := by
        funext ω; ring
      have hg1 : Integrable (fun ω => (Sdata y ω) ^ 2 + tParam ^ 2) P :=
        hintsq.add (integrable_const _)
      rw [hExpand,
        integral_add (hS_int.const_mul (2 * tParam)) hg1,
        integral_const_mul,
        integral_add hintsq (integrable_const (tParam ^ 2)),
        hmean0, integral_const, probReal_univ]
      simp only [mul_zero, zero_add, smul_eq_mul, one_mul]
      rw [hS2]
      show variance (Sdata y) P + tParam ^ 2 ≤ tParam ^ 2 + sigmaSq
      linarith [hvarS]

#print axioms proposal
