import HeldOut.Mwezi.PostingA

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The contrast (row) vector `c = X ((XᵀX)⁻¹)ᵀ a`.  By the adjunction
`(X *ᵥ (Aᵀ *ᵥ a)) ⬝ᵥ μ = a ⬝ᵥ (A *ᵥ (Xᵀ *ᵥ μ))` it satisfies
`c ⬝ᵥ μ = aᵀ (XᵀX)⁻¹ Xᵀ μ = aᵀβ⋆`, the OLS slope contrast of the mean vector `μ`. -/
noncomputable def cvec : Fin (5 * 180) → ℝ :=
  post.X *ᵥ (((post.Xᵀ * post.X)⁻¹)ᵀ *ᵥ post.a)

/-- The variance proxy `V = (1/4) Σ cᵢ²`: the worst-case variance of `c ⬝ᵥ y` under the class. -/
noncomputable def Vval : ℝ := (1 / 4) * ∑ i, (cvec i) ^ 2

/-- The e-variable: `e(y) = (c ⬝ᵥ y)² / V`.  It is the standardized squared slope statistic;
large when the estimated slope is far from the null value `0`. -/
noncomputable def evar (z : Fin (5 * 180) → ℝ) : ℝ := (cvec ⬝ᵥ z) ^ 2 / Vval

lemma Vval_nonneg : 0 ≤ Vval := by
  unfold Vval; positivity

lemma evar_nonneg (z : Fin (5 * 180) → ℝ) : 0 ≤ evar z :=
  div_nonneg (sq_nonneg _) Vval_nonneg

/-- `c ⬝ᵥ μ = aᵀ (XᵀX)⁻¹ Xᵀ μ`, the OLS slope contrast applied to `μ`. -/
lemma cvec_dotProduct (μ : Fin (5 * 180) → ℝ) :
    cvec ⬝ᵥ μ = post.a ⬝ᵥ ((post.Xᵀ * post.X)⁻¹ *ᵥ (post.Xᵀ *ᵥ μ)) := by
  unfold cvec
  rw [mulVec_mulVec, mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_mul, transpose_transpose]

noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := evar
  nonneg := evar_nonneg
  measurable := by
    unfold evar
    apply Measurable.div_const
    apply Measurable.pow_const
    change Measurable (fun z : Fin (5 * 180) → ℝ => ∑ i, cvec i * z i)
    exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)
  valid := by
    intro P y hP hmeas hclass hnull
    simp only [𝒜, CleanRunTrend.boundedClass, Protocol.boundedErrorClass,
      CleanRunTrend.B1, CleanRunTrend.sHalf] at hclass
    obtain ⟨hindep, hbd, hvb⟩ := hclass
    -- Each outcome is bounded, hence `MemLp` of order 2.
    have hmemy : ∀ i, MemLp (y i) 2 P := by
      intro i
      apply memLp_of_bounded (a := P[y i] - 1) (b := P[y i] + 1) ?_
        (hmeas i).aestronglyMeasurable
      filter_upwards with ω
      have h := hbd i ω
      rw [abs_le] at h
      constructor <;> linarith [h.1, h.2]
    -- The scaled, centred components.
    set Z : Fin (5 * 180) → Ω → ℝ := fun i ω => cvec i * y i ω with hZ
    have hmemZ : ∀ i, MemLp (Z i) 2 P := fun i => (hmemy i).const_mul (cvec i)
    have hintZ : ∀ i, Integrable (Z i) P := fun i => (hmemZ i).integrable one_le_two
    -- The test statistic `S ω = c ⬝ᵥ y(ω)`.
    set S : Ω → ℝ := fun ω => cvec ⬝ᵥ (fun i => y i ω) with hS
    have hSsum : S = ∑ i, Z i := by
      funext ω; rw [Finset.sum_apply]; rfl
    have hmemS : MemLp S 2 P := by
      rw [hSsum]; exact memLp_finsetSum' _ (fun i _ => hmemZ i)
    -- Under the null, `E[S] = c ⬝ᵥ μ = aᵀβ⋆ = 0`.
    have hc0 : cvec ⬝ᵥ (meanVec y P) = 0 := by
      rw [cvec_dotProduct]
      have hn : post.a ⬝ᵥ ((post.Xᵀ * post.X)⁻¹ *ᵥ (post.Xᵀ *ᵥ meanVec y P)) = post.v := hnull
      rw [hn]; rfl
    have hmeanS : P[S] = 0 := by
      have e1 : P[S] = ∫ ω, ∑ i, Z i ω ∂P := rfl
      rw [e1, integral_finsetSum _ (fun i _ => hintZ i)]
      have e2 : (∑ i, ∫ ω, Z i ω ∂P) = cvec ⬝ᵥ (meanVec y P) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hZ]
        rw [integral_const_mul]
        rfl
      rw [e2, hc0]
    -- `∫ S² = Var S`.
    have hvarS : ∫ ω, (S ω) ^ 2 ∂P = variance S P := by
      rw [variance_eq_integral hmemS.aemeasurable, hmeanS]
      simp
    -- `Var S = Σ Var Zᵢ` by independence.
    have hvarsum : variance S P = ∑ i, variance (Z i) P := by
      rw [hSsum]
      apply IndepFun.variance_sum (fun i _ => hmemZ i)
      intro i _ j _ hij
      simp only [hZ]
      exact (hindep.indepFun hij).comp (φ := (cvec i * ·)) (ψ := (cvec j * ·))
        (by fun_prop) (by fun_prop)
    -- Each `Var Zᵢ = cᵢ² Var yᵢ ≤ cᵢ² · (1/2)²`.
    have hvarZle : ∀ i, variance (Z i) P ≤ (cvec i) ^ 2 * (1 / 2) ^ 2 := by
      intro i
      have h1 : variance (Z i) P = (cvec i) ^ 2 * variance (y i) P := by
        simp only [hZ]; rw [variance_const_mul]
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [variance_eq_integral (hmeas i).aemeasurable]
      exact hvb i
    -- Combine: `∫ S² ≤ V`.
    have hbnd : ∫ ω, (S ω) ^ 2 ∂P ≤ Vval := by
      rw [hvarS, hvarsum]
      calc ∑ i, variance (Z i) P
          ≤ ∑ i, (cvec i) ^ 2 * (1 / 2) ^ 2 := Finset.sum_le_sum (fun i _ => hvarZle i)
        _ = Vval := by
            unfold Vval
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
    -- Assemble the e-variable.
    refine ⟨fun ω => evar_nonneg _, ?_, ?_⟩
    · have heq : (fun ω => evar (fun i => y i ω)) = fun ω => (S ω) ^ 2 / Vval := rfl
      rw [heq]
      exact (hmemS.integrable_sq).div_const Vval
    · have heq : (fun ω => evar (fun i => y i ω)) = fun ω => (S ω) ^ 2 / Vval := rfl
      rw [heq, integral_div]
      exact div_le_one_of_le₀ hbnd Vval_nonneg

#print axioms proposal
