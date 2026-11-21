import HeldOut.Mwezi.PostingA

open MeasureTheory ProbabilityTheory Matrix Real
open scoped NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `XᵀX`, as a `2 × 2` matrix. -/
abbrev Mmat : Matrix (Fin 2) (Fin 2) ℝ := (post.X)ᵀ * post.X

lemma hM : IsUnit Mmat.det := post.hX

/-- `w := (XᵀX)⁻¹ a`. -/
def wvec : Fin 2 → ℝ := Mmat⁻¹ *ᵥ post.a

/-- `c := X (XᵀX)⁻¹ a`, the coefficient vector expressing the contrast estimate `aᵀβ̂` as a
linear functional `c ⬝ᵥ y` of the data. -/
def cvec : Fin (5 * 180) → ℝ := post.X *ᵥ wvec

/-- `aᵀ(XᵀX)⁻¹a`, the (squared) sub-Gaussian scale of the contrast estimate. -/
def cParam : ℝ := post.a ⬝ᵥ wvec

lemma Mmat_symm : Mmatᵀ = Mmat := by
  simp [Mmat, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma Mmat_inv_symm : Mmat⁻¹ᵀ = Mmat⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Mmat_symm]

lemma cvec_sq_sum : ∑ i, (cvec i) ^ 2 = cParam := by
  have h1 : cvec ⬝ᵥ cvec = cParam := by
    simp only [cvec, cParam]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, Mmat_symm]
    show (Mmat *ᵥ wvec) ⬝ᵥ wvec = post.a ⬝ᵥ wvec
    unfold wvec
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  rw [← h1, dotProduct]
  simp [sq]

lemma hMmat : Mmat = !![(900 : ℝ), 648; 648, 4734 / 5] := by
  show ((post.X)ᵀ * post.X) = !![(900 : ℝ), 648; 648, 4734 / 5]
  rw [show post.X = CleanRunTrend.X 180 doses from rfl, CleanRunTrend.XtX, sum_doses, sum_doses_sq]
  norm_num

lemma hMmat_inv :
    Mmat⁻¹ = !![(4734 / 5) / 432216, -648 / 432216; -648 / 432216, 900 / 432216] := by
  rw [Matrix.inv_eq_right_inv]
  rw [hMmat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma cParam_eq : cParam = 900 / 432216 := by
  show post.a ⬝ᵥ wvec = 900 / 432216
  unfold wvec
  rw [show post.a = (![0, 1] : Fin 2 → ℝ) from rfl, hMmat_inv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

lemma cParam_pos : 0 < cParam := by
  rw [cParam_eq]; norm_num

/-- The contrast estimate `aᵀβ̂` is the linear functional `c ⬝ᵥ y` of the data. -/
lemma olsEstimator_dot (yv : Fin (5 * 180) → ℝ) :
    post.a ⬝ᵥ olsEstimator post.X yv = cvec ⬝ᵥ yv := by
  show post.a ⬝ᵥ (Mmat⁻¹ *ᵥ (post.Xᵀ *ᵥ yv)) = cvec ⬝ᵥ yv
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Mmat_inv_symm]
  show wvec ⬝ᵥ (post.Xᵀ *ᵥ yv) = cvec ⬝ᵥ yv
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

/-- The contrast statistic `aᵀβ̂ − v`, as a (continuous, linear) function of the data vector. -/
def Tstat (yv : Fin (5 * 180) → ℝ) : ℝ := post.a ⬝ᵥ olsEstimator post.X yv - post.v

lemma Tstat_eq (yv : Fin (5 * 180) → ℝ) : Tstat yv = cvec ⬝ᵥ yv - post.v := by
  unfold Tstat
  rw [olsEstimator_dot]

lemma Tstat_continuous : Continuous Tstat := by
  unfold Tstat olsEstimator
  fun_prop

/-- The scale of the e-variable: `λ = 1 / √cParam`. -/
noncomputable def lam : ℝ := (Real.sqrt cParam)⁻¹

lemma lam_sq_mul_cParam : cParam * lam ^ 2 = 1 := by
  unfold lam
  rw [inv_pow, Real.sq_sqrt cParam_pos.le]
  field_simp [cParam_pos.ne']

/-- The proposed e-variable: a hedged (two-sided) exponential tilt of the contrast statistic,
`exp(−1/2) · cosh(λ · (aᵀβ̂ − v))`. -/
def eFun (yv : Fin (5 * 180) → ℝ) : ℝ := Real.exp (-1/2) * Real.cosh (lam * Tstat yv)

lemma eFun_nonneg (yv : Fin (5 * 180) → ℝ) : 0 ≤ eFun yv := by
  unfold eFun
  have := Real.one_le_cosh (lam * Tstat yv)
  positivity

lemma eFun_measurable : Measurable eFun := by
  have : Continuous eFun := by
    unfold eFun
    exact continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul Tstat_continuous))
  exact this.measurable

lemma main_valid (P : Measure Ω) (y : Fin (5 * 180) → Ω → ℝ) (hP : IsProbabilityMeasure P)
    (hy : ∀ i, Measurable (y i)) (hA : 𝒜 Ω P y) (hNull : Protocol.NullHolds post P y) :
    EValue.IsEVariable P (fun ω => eFun (fun i => y i ω)) := by
  obtain ⟨hIndep, hBound, _⟩ := hA
  have hBound1 : ∀ i ω, |y i ω - ∫ x, y i x ∂P| ≤ 1 := by
    intro i ω; simpa [CleanRunTrend.B1] using hBound i ω
  -- Each centred outcome is sub-Gaussian with parameter `1` (Hoeffding's lemma).
  have hSub1 : ∀ i, HasSubgaussianMGF (fun ω => y i ω - ∫ x, y i x ∂P) 1 P := by
    intro i
    have hb : ∀ᵐ ω ∂P,
        y i ω ∈ Set.Icc ((∫ x, y i x ∂P) - 1) ((∫ x, y i x ∂P) + 1) := by
      filter_upwards with ω
      obtain ⟨h1, h2⟩ := abs_le.mp (hBound1 i ω)
      exact ⟨by linarith, by linarith⟩
    have h := hasSubgaussianMGF_of_mem_Icc (hy i).aemeasurable hb
    have hnorm : (‖((∫ x, y i x ∂P) + 1) - ((∫ x, y i x ∂P) - 1)‖₊ / 2) ^ 2 = 1 := by
      have he : ((∫ x, y i x ∂P) + 1) - ((∫ x, y i x ∂P) - 1) = 2 := by ring
      rw [he]; norm_num
    rwa [hnorm] at h
  -- Scaling by `cvec i` gives parameter `(cvec i)^2`.
  set ci2 : Fin (5 * 180) → ℝ≥0 := fun i => ⟨(cvec i) ^ 2, sq_nonneg _⟩ with hci2_def
  have hSub2 : ∀ i, HasSubgaussianMGF (fun ω => cvec i * (y i ω - ∫ x, y i x ∂P)) (ci2 i) P := by
    intro i
    have h := (hSub1 i).const_mul (cvec i)
    simpa [hci2_def] using h
  -- The scaled, centred outcomes remain independent.
  have hIndepZ : iIndepFun (fun i ω => cvec i * (y i ω - ∫ x, y i x ∂P)) P := by
    have := hIndep.comp (fun i (v : ℝ) => cvec i * (v - ∫ x, y i x ∂P))
      (fun i => by fun_prop)
    exact this
  -- Summing: the contrast statistic is sub-Gaussian with parameter `cParam`.
  have hSumSub : HasSubgaussianMGF
      (fun ω => ∑ i, cvec i * (y i ω - ∫ x, y i x ∂P)) (∑ i, ci2 i) P := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hIndepZ (c := ci2)
      (fun i _ => hSub2 i)
    simpa using h
  -- Under the null hypothesis, the contrast statistic equals the centred sum.
  have hTeq : ∀ ω, Tstat (fun i => y i ω) = ∑ i, cvec i * (y i ω - ∫ x, y i x ∂P) := by
    intro ω
    rw [Tstat_eq]
    have h2 := olsEstimator_dot (fun i => ∫ x, y i x ∂P)
    have h3 : post.a ⬝ᵥ olsEstimator post.X (fun i => ∫ x, y i x ∂P) = post.v := hNull
    rw [h2] at h3
    rw [← h3]
    simp only [dotProduct, mul_sub]
    rw [Finset.sum_sub_distrib]
  have hSumSub' : HasSubgaussianMGF (fun ω => Tstat (fun i => y i ω)) (∑ i, ci2 i) P := by
    have heq : (fun ω => Tstat (fun i => y i ω))
        = (fun ω => ∑ i, cvec i * (y i ω - ∫ x, y i x ∂P)) := funext hTeq
    rw [heq]; exact hSumSub
  have hParamEq : ((∑ i, ci2 i : ℝ≥0) : ℝ) = cParam := by
    rw [hci2_def, NNReal.coe_sum]
    exact cvec_sq_sum
  have h1 := hSumSub'.mgf_le lam
  have h2 := hSumSub'.mgf_le (-lam)
  rw [hParamEq, lam_sq_mul_cParam] at h1
  rw [hParamEq, neg_sq, lam_sq_mul_cParam] at h2
  set S : Ω → ℝ := fun ω => Tstat (fun i => y i ω) with hS_def
  have hIntPos : Integrable (fun ω => Real.exp (lam * S ω)) P := hSumSub'.integrable_exp_mul lam
  have hIntNeg : Integrable (fun ω => Real.exp (-lam * S ω)) P :=
    hSumSub'.integrable_exp_mul (-lam)
  have heqf : (fun ω => eFun (fun i => y i ω))
      = fun ω => (Real.exp (-1/2) / 2) * Real.exp (lam * S ω)
                + (Real.exp (-1/2) / 2) * Real.exp (-lam * S ω) := by
    funext ω
    show Real.exp (-1/2) * Real.cosh (lam * S ω) = _
    rw [Real.cosh_eq, neg_mul]
    ring
  refine ⟨fun ω => eFun_nonneg _, ?_, ?_⟩
  · rw [heqf]
    exact (hIntPos.const_mul _).add (hIntNeg.const_mul _)
  · rw [heqf, integral_add (hIntPos.const_mul _) (hIntNeg.const_mul _),
      integral_const_mul, integral_const_mul]
    have e1 : ∫ ω, Real.exp (lam * S ω) ∂P = mgf S P lam := rfl
    have e2 : ∫ ω, Real.exp (-lam * S ω) ∂P = mgf S P (-lam) := rfl
    rw [e1, e2]
    have key : Real.exp (-1/2) / 2 * mgf S P lam + Real.exp (-1/2) / 2 * mgf S P (-lam)
        ≤ Real.exp (-1/2) / 2 * Real.exp (1/2) + Real.exp (-1/2) / 2 * Real.exp (1/2) := by
      gcongr
    have hexp : Real.exp (-1/2) * Real.exp (1/2) = 1 := by
      rw [← Real.exp_add]; norm_num
    calc Real.exp (-1/2) / 2 * mgf S P lam + Real.exp (-1/2) / 2 * mgf S P (-lam)
        ≤ Real.exp (-1/2) / 2 * Real.exp (1/2) + Real.exp (-1/2) / 2 * Real.exp (1/2) := key
      _ = Real.exp (-1/2) * Real.exp (1/2) := by ring
      _ = 1 := hexp

/-- The proposed bet: a hedged (two-sided) exponential e-variable for the OLS slope contrast,
built from Hoeffding's lemma for the sub-Gaussian moment-generating function of each outcome. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := eFun
  nonneg := eFun_nonneg
  measurable := eFun_measurable
  valid := main_valid

#print axioms proposal

