/-
Proposal for the posting `covalent` (condition (a), no library).

The e-variable is a mixture of exponential tilts of the two-sample contrast
`T(y) = (1/812) ∑_{group 1} yᵢ − (1/799) ∑_{group 0} yᵢ = ∑ᵢ cᵢ yᵢ`,
which has expectation `μ₁ − μ₀ = 0` under the null.  Each component is
`exp(⟨g, y⟩ − pen g)` with `g = λ·c` and the Bernstein-type penalty
`pen g = ∑ᵢ (gᵢ²/8 + |gᵢ|³/18)`, valid whenever `|gᵢ| ≤ 1`:
by `Real.exp_bound`, `exp u ≤ 1 + u + u²/2 + (2/9)|u|³` for `|u| ≤ 1`, and with
`E[gᵢ(Yᵢ−μᵢ)] = 0`, `E[(gᵢ(Yᵢ−μᵢ))²] ≤ gᵢ²/4`, `E[|gᵢ(Yᵢ−μᵢ)|³] ≤ |gᵢ|³/4`
each coordinate's mgf is at most `exp(gᵢμᵢ + gᵢ²/8 + |gᵢ|³/18)`; independence
multiplies the bounds and the null kills `∑ gᵢμᵢ`.

Mixture: weight 3/4 on `λ = 60` (betting video laryngoscopy has higher
first-pass success), 3/20 on `λ = 120` (large effects), 1/10 on `λ = −60`
(hedge against a reversal).
-/
import HeldOut.Covalent.PostingA

open MeasureTheory ProbabilityTheory Matrix Real Finset

noncomputable section

namespace ProposalDefs

/-- Total sample size. -/
abbrev N : ℕ := 799 + 812

/-- Contrast coefficients: `∑ᵢ cᵢ yᵢ` is (mean of group 1) − (mean of group 0). -/
def c : Fin N → ℝ := fun i => if (i : ℕ) < 799 then -(1 / 799 : ℝ) else (1 / 812 : ℝ)

/-- Bernstein-type penalty for the tilt vector `g`. -/
def pen (g : Fin N → ℝ) : ℝ := ∑ i, (g i ^ 2 / 8 + |g i| ^ 3 / 18)

/-- One exponential-tilt component. -/
def expTilt (g : Fin N → ℝ) : (Fin N → ℝ) → ℝ :=
  fun y => Real.exp (∑ i, g i * y i - pen g)

/-! ### Elementary inequalities -/

/-- Cubic Taylor bound for the exponential on `[-1, 1]`. -/
lemma exp_le_poly {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + 2 / 9 * |u| ^ 3 := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, u ^ m / m.factorial = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  norm_num [Nat.factorial] at h
  have := (abs_sub_le_iff.mp h).1
  linarith

/-! ### The per-coordinate mgf bound -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A centered variable `Z` with `|Z| ≤ 1` and `E Z² ≤ 1/4` has
`E exp(tZ) ≤ exp(t²/8 + |t|³/18)` for `|t| ≤ 1`. -/
lemma integral_exp_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZmeas : Measurable Z)
    (hZbdd : ∀ ω, |Z ω| ≤ 1)
    (hZmean : ∫ ω, Z ω ∂P = 0)
    (hZvar : ∫ ω, Z ω ^ 2 ∂P ≤ 1 / 4)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∫ ω, Real.exp (t * Z ω) ∂P ≤ Real.exp (t ^ 2 / 8 + |t| ^ 3 / 18) := by
  -- integrability facts
  have hZint : Integrable Z P :=
    (integrable_const (1 : ℝ)).mono' hZmeas.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa using hZbdd ω)
  have hZsqint : Integrable (fun ω => Z ω ^ 2) P := by
    refine (integrable_const (1 : ℝ)).mono' (hZmeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hZbdd ω)
  -- pointwise bound
  have hpt : ∀ ω, Real.exp (t * Z ω) ≤
      1 + t * Z ω + (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2 := by
    intro ω
    have habs : |t * Z ω| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ ht (abs_nonneg _) (hZbdd ω)
    have h := exp_le_poly habs
    have hc : |Z ω| ^ 3 ≤ Z ω ^ 2 := by
      have h1 : |Z ω| ^ 3 ≤ |Z ω| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hZbdd ω) (by norm_num)
      calc |Z ω| ^ 3 ≤ |Z ω| ^ 2 := h1
        _ = Z ω ^ 2 := sq_abs _
    have habs3 : |t * Z ω| ^ 3 = |t| ^ 3 * |Z ω| ^ 3 := by
      rw [abs_mul, mul_pow]
    have hsq : (t * Z ω) ^ 2 = t ^ 2 * Z ω ^ 2 := by ring
    rw [habs3, hsq] at h
    have ht3 : (0 : ℝ) ≤ |t| ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hc ht3]
  -- integrate the pointwise bound
  have hexpint : Integrable (fun ω => Real.exp (t * Z ω)) P := by
    refine (integrable_const (Real.exp 1)).mono'
      ((hZmeas.const_mul t).exp).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have habs : |t * Z ω| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) (hZbdd ω)
    have : t * Z ω ≤ 1 := (le_abs_self _).trans habs
    simpa [abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr this
  have hA : Integrable (fun ω => 1 + t * Z ω) P :=
    (integrable_const (1 : ℝ)).add (hZint.const_mul t)
  have hB : Integrable (fun ω => (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2) P :=
    hZsqint.const_mul _
  have hpolyint : Integrable
      (fun ω => 1 + t * Z ω + (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2) P := hA.add hB
  have hint := integral_mono hexpint hpolyint hpt
  -- compute the integral of the polynomial
  have hs1 : ∫ ω, (1 + t * Z ω + (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2) ∂P
      = (∫ ω, (1 + t * Z ω) ∂P) + ∫ ω, (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2 ∂P :=
    integral_add hA hB
  have hs2 : ∫ ω, (1 + t * Z ω) ∂P = (∫ ω, (1 : ℝ) ∂P) + ∫ ω, t * Z ω ∂P :=
    integral_add (integrable_const 1) (hZint.const_mul t)
  have hs3 : ∫ ω, (1 : ℝ) ∂P = 1 := by simp
  have hs4 : ∫ ω, t * Z ω ∂P = 0 := by rw [integral_const_mul, hZmean, mul_zero]
  have hs5 : ∫ ω, (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * Z ω ^ 2 ∂P
      = (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * ∫ ω, Z ω ^ 2 ∂P := integral_const_mul _ _
  rw [hs1, hs2, hs3, hs4, hs5] at hint
  rw [add_zero] at hint
  have hC : (0 : ℝ) ≤ t ^ 2 / 2 + 2 / 9 * |t| ^ 3 := by positivity
  have hfin : 1 + (t ^ 2 / 2 + 2 / 9 * |t| ^ 3) * ∫ ω, Z ω ^ 2 ∂P
      ≤ 1 + (t ^ 2 / 8 + |t| ^ 3 / 18) := by
    have := mul_le_mul_of_nonneg_left hZvar hC
    nlinarith
  calc ∫ ω, Real.exp (t * Z ω) ∂P
      ≤ 1 + (t ^ 2 / 8 + |t| ^ 3 / 18) := le_trans hint hfin
    _ ≤ Real.exp (t ^ 2 / 8 + |t| ^ 3 / 18) := by
        have := Real.add_one_le_exp (t ^ 2 / 8 + |t| ^ 3 / 18)
        linarith

/-! ### The component e-variable -/

/-- Main lemma: each tilt component with `|gᵢ| ≤ 1` and `∑ gᵢ E[yᵢ] = 0` is an
e-variable under the assumption class. -/
lemma expTilt_component (P : Measure Ω) (y : Fin N → Ω → ℝ)
    (hP : IsProbabilityMeasure P)
    (hmeas : ∀ i, Measurable (y i)) (hindep : iIndepFun y P)
    (hbdd : ∀ i ω, |y i ω - P[y i]| ≤ 1)
    (hvar : ∀ i, ∫ ω, (y i ω - P[y i]) ^ 2 ∂P ≤ (1 / 2 : ℝ) ^ 2)
    (g : Fin N → ℝ) (hg : ∀ i, |g i| ≤ 1)
    (hnull : ∑ i, g i * P[y i] = 0) :
    Integrable (fun ω => expTilt g (fun i => y i ω)) P ∧
      ∫ ω, expTilt g (fun i => y i ω) ∂P ≤ 1 := by
  set m : Fin N → ℝ := fun i => P[y i] with hm
  -- the tilted sum is bounded above pointwise
  have hsumbdd : ∀ ω, ∑ i, g i * y i ω ≤ ∑ i, (g i * m i + |g i|) := by
    intro ω
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : g i * y i ω - g i * m i = g i * (y i ω - m i) := by ring
    have h2 : g i * (y i ω - m i) ≤ |g i| := by
      calc g i * (y i ω - m i) ≤ |g i * (y i ω - m i)| := le_abs_self _
        _ = |g i| * |y i ω - m i| := abs_mul _ _
        _ ≤ |g i| * 1 := by
            exact mul_le_mul_of_nonneg_left (hbdd i ω) (abs_nonneg _)
        _ = |g i| := mul_one _
    linarith [h2, h1.symm ▸ h2]
  -- integrability of the component
  have hcompmeas : Measurable (fun ω => expTilt g (fun i => y i ω)) := by
    apply Measurable.exp
    apply Measurable.sub _ measurable_const
    exact Finset.measurable_sum _ fun i _ => (hmeas i).const_mul (g i)
  have hcompint : Integrable (fun ω => expTilt g (fun i => y i ω)) P := by
    refine (integrable_const (Real.exp ((∑ i, (g i * m i + |g i|)) - pen g))).mono'
      hcompmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    simp only [expTilt, norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hsumbdd ω])
  refine ⟨hcompint, ?_⟩
  -- per-coordinate bound
  have hkey : ∀ i, ∫ ω, Real.exp (g i * y i ω) ∂P
      ≤ Real.exp (g i * m i + (g i ^ 2 / 8 + |g i| ^ 3 / 18)) := by
    intro i
    have hsplit : (fun ω => Real.exp (g i * y i ω))
        = fun ω => Real.exp (g i * m i) * Real.exp (g i * (y i ω - m i)) := by
      funext ω
      rw [← Real.exp_add]
      ring_nf
    have hZmeas : Measurable (fun ω => y i ω - m i) := (hmeas i).sub measurable_const
    have hZint : Integrable (fun ω => y i ω - m i) P :=
      (integrable_const (1 : ℝ)).mono' hZmeas.aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa using hbdd i ω)
    have hyint : Integrable (y i) P := by
      have : (y i) = fun ω => (y i ω - m i) + m i := by funext ω; ring
      rw [this]
      exact hZint.add (integrable_const _)
    have hZmean : ∫ ω, (y i ω - m i) ∂P = 0 := by
      rw [integral_sub hyint (integrable_const _), integral_const]
      simp [hm]
    have hZvar : ∫ ω, (y i ω - m i) ^ 2 ∂P ≤ 1 / 4 := by
      have h := hvar i
      norm_num at h
      simpa [hm] using h
    have hmain := integral_exp_le P hZmeas (hbdd i) hZmean hZvar (hg i)
    rw [hsplit, integral_const_mul]
    calc Real.exp (g i * m i) * ∫ ω, Real.exp (g i * (y i ω - m i)) ∂P
        ≤ Real.exp (g i * m i) * Real.exp (g i ^ 2 / 8 + |g i| ^ 3 / 18) := by
          exact mul_le_mul_of_nonneg_left hmain (le_of_lt (Real.exp_pos _))
      _ = Real.exp (g i * m i + (g i ^ 2 / 8 + |g i| ^ 3 / 18)) := by
          rw [← Real.exp_add]
  -- independence: product of mgfs
  have hXindep : iIndepFun (fun i ω => g i * y i ω) P :=
    hindep.comp (fun i x => g i * x) (fun i => measurable_const_mul (g i))
  have hXmeas : ∀ i, Measurable (fun ω => g i * y i ω) :=
    fun i => (hmeas i).const_mul (g i)
  have hmgf := hXindep.mgf_sum hXmeas Finset.univ (t := 1)
  have hmgf' : ∫ ω, Real.exp (∑ i, g i * y i ω) ∂P
      = ∏ i, ∫ ω, Real.exp (g i * y i ω) ∂P := by
    have h1 : mgf (∑ i, fun ω => g i * y i ω) P 1
        = ∫ ω, Real.exp (∑ i, g i * y i ω) ∂P := by
      simp [mgf, Finset.sum_apply]
    have h2 : ∀ i : Fin N, mgf (fun ω => g i * y i ω) P 1
        = ∫ ω, Real.exp (g i * y i ω) ∂P := by
      intro i; simp [mgf]
    rw [← h1, hmgf]
    exact Finset.prod_congr rfl fun i _ => h2 i
  -- combine
  have hprod : ∏ i, ∫ ω, Real.exp (g i * y i ω) ∂P ≤ Real.exp (pen g) := by
    calc ∏ i, ∫ ω, Real.exp (g i * y i ω) ∂P
        ≤ ∏ i, Real.exp (g i * m i + (g i ^ 2 / 8 + |g i| ^ 3 / 18)) := by
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => hkey i)
          exact integral_nonneg fun ω => le_of_lt (Real.exp_pos _)
      _ = Real.exp (∑ i, (g i * m i + (g i ^ 2 / 8 + |g i| ^ 3 / 18))) := by
          rw [Real.exp_sum]
      _ = Real.exp (pen g) := by
          rw [Finset.sum_add_distrib, hnull, zero_add, pen]
  have : ∫ ω, expTilt g (fun i => y i ω) ∂P
      = Real.exp (-pen g) * ∫ ω, Real.exp (∑ i, g i * y i ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [expTilt]
    rw [← Real.exp_add]
    ring_nf
  rw [this, hmgf']
  calc Real.exp (-pen g) * ∏ i, ∫ ω, Real.exp (g i * y i ω) ∂P
      ≤ Real.exp (-pen g) * Real.exp (pen g) :=
        mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos _))
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ### Translating the null hypothesis -/

/-- Under the posted null, the contrast of the coordinate means vanishes. -/
lemma null_sum_eq (P : Measure Ω) (y : Fin N → Ω → ℝ)
    (h : Protocol.NullHolds post P y) :
    ∑ i, c i * P[y i] = 0 := by
  have hinv : ((CleanRun.X 799 812)ᵀ * CleanRun.X 799 812)⁻¹
      = !![(1 / 799 : ℝ), 0; 0, 1 / 812] := by
    rw [CleanRun.XtX]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold Protocol.NullHolds at h
  simp only [post, CleanRun.twoGroupPosting] at h
  unfold olsEstimand olsEstimator at h
  rw [hinv] at h
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at h
  have hc : (![(-1 : ℝ), 1] ᵥ* !![(1 / 799 : ℝ), 0; 0, 1 / 812]) ᵥ* (CleanRun.X 799 812)ᵀ
      = c := by
    funext i
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val']
    rw [CleanRun.X_apply_one, CleanRun.X_apply_zero]
    simp only [c]
    by_cases hi : (i : ℕ) < 799 <;> simp [hi]
  rw [hc] at h
  simpa [dotProduct, meanVec] using h

/-! ### Scaled tilt vectors -/

/-- `|c i| ≤ 1/799`. -/
lemma abs_c_le (i : Fin N) : |c i| ≤ 1 / 799 := by
  unfold c
  by_cases hi : (i : ℕ) < 799
  · simp [hi]
  · simp only [hi, if_false]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 812)]
    norm_num

/-- A scaled contrast `t • c` has entries bounded by one when `|t| ≤ 799`. -/
lemma abs_smul_c_le {t : ℝ} (ht : |t| ≤ 799) (i : Fin N) : |t * c i| ≤ 1 := by
  rw [abs_mul]
  calc |t| * |c i| ≤ 799 * (1 / 799) := by
        exact mul_le_mul ht (abs_c_le i) (abs_nonneg _) (by norm_num)
    _ = 1 := by norm_num

/-- The scaled contrast also kills the mean vector under the null. -/
lemma smul_null (P : Measure Ω) (y : Fin N → Ω → ℝ) (t : ℝ)
    (h0 : ∑ i, c i * P[y i] = 0) :
    ∑ i, (t * c i) * P[y i] = 0 := by
  have : ∑ i, (t * c i) * P[y i] = t * ∑ i, c i * P[y i] := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h0, mul_zero]

/-! ### The proposal -/

/-- Tilt `λ = 60`: bets that video laryngoscopy has higher first-pass success,
tuned to an effect of about five percentage points. -/
def g1 : Fin N → ℝ := fun i => 60 * c i

/-- Tilt `λ = 120`: picks up larger positive effects. -/
def g2 : Fin N → ℝ := fun i => 120 * c i

/-- Tilt `λ = −60`: a hedge in case direct laryngoscopy does better. -/
def g3 : Fin N → ℝ := fun i => (-60) * c i

lemma expTilt_measurable (g : Fin N → ℝ) : Measurable (expTilt g) := by
  unfold expTilt
  have hsum : Measurable (fun y : Fin N → ℝ => ∑ i, g i * y i) := by
    fun_prop
  exact Real.measurable_exp.comp (hsum.sub measurable_const)

end ProposalDefs

open ProposalDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The proposal: a mixture of three exponential tilts of the group-mean contrast,
with weights `3/4`, `3/20`, `1/10` (summing to one). -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := fun y => 3 / 4 * expTilt g1 y + 3 / 20 * expTilt g2 y + 1 / 10 * expTilt g3 y
  nonneg := fun y => by
    have e1 := Real.exp_pos (∑ i, g1 i * y i - pen g1)
    have e2 := Real.exp_pos (∑ i, g2 i * y i - pen g2)
    have e3 := Real.exp_pos (∑ i, g3 i * y i - pen g3)
    unfold expTilt
    positivity
  measurable := by
    exact (((expTilt_measurable g1).const_mul _).add
      ((expTilt_measurable g2).const_mul _)).add ((expTilt_measurable g3).const_mul _)
  valid := by
    intro P y hP hmeas hA hnull
    obtain ⟨hindep, hbdd, hvar⟩ := hA
    have hbdd' : ∀ i ω, |y i ω - P[y i]| ≤ 1 := by
      intro i ω; simpa [CleanRun.B1] using hbdd i ω
    have hvar' : ∀ i, ∫ ω, (y i ω - P[y i]) ^ 2 ∂P ≤ (1 / 2 : ℝ) ^ 2 := by
      intro i; simpa [CleanRun.sHalf] using hvar i
    have hnull0 : ∑ i, c i * P[y i] = 0 := null_sum_eq P y hnull
    have h1 := expTilt_component P y hP hmeas hindep hbdd' hvar' g1
      (fun i => abs_smul_c_le (by norm_num) i) (smul_null P y 60 hnull0)
    have h2 := expTilt_component P y hP hmeas hindep hbdd' hvar' g2
      (fun i => abs_smul_c_le (by norm_num) i) (smul_null P y 120 hnull0)
    have h3 := expTilt_component P y hP hmeas hindep hbdd' hvar' g3
      (fun i => abs_smul_c_le (by norm_num) i) (smul_null P y (-60) hnull0)
    refine ⟨fun ω => ?_, ?_, ?_⟩
    · have e1 := Real.exp_pos (∑ i, g1 i * y i ω - pen g1)
      have e2 := Real.exp_pos (∑ i, g2 i * y i ω - pen g2)
      have e3 := Real.exp_pos (∑ i, g3 i * y i ω - pen g3)
      simp only [expTilt]
      positivity
    · exact ((h1.1.const_mul _).add (h2.1.const_mul _)).add (h3.1.const_mul _)
    · have hI1 : Integrable (fun ω => 3 / 4 * expTilt g1 (fun i => y i ω)) P :=
        h1.1.const_mul _
      have hI2 : Integrable (fun ω => 3 / 20 * expTilt g2 (fun i => y i ω)) P :=
        h2.1.const_mul _
      have hI3 : Integrable (fun ω => 1 / 10 * expTilt g3 (fun i => y i ω)) P :=
        h3.1.const_mul _
      have hI12 : Integrable (fun ω => 3 / 4 * expTilt g1 (fun i => y i ω)
          + 3 / 20 * expTilt g2 (fun i => y i ω)) P := hI1.add hI2
      have hs1 : ∫ ω, (3 / 4 * expTilt g1 (fun i => y i ω)
            + 3 / 20 * expTilt g2 (fun i => y i ω)
            + 1 / 10 * expTilt g3 (fun i => y i ω)) ∂P
          = (∫ ω, (3 / 4 * expTilt g1 (fun i => y i ω)
              + 3 / 20 * expTilt g2 (fun i => y i ω)) ∂P)
            + ∫ ω, 1 / 10 * expTilt g3 (fun i => y i ω) ∂P := integral_add hI12 hI3
      have hs2 : ∫ ω, (3 / 4 * expTilt g1 (fun i => y i ω)
            + 3 / 20 * expTilt g2 (fun i => y i ω)) ∂P
          = (∫ ω, 3 / 4 * expTilt g1 (fun i => y i ω) ∂P)
            + ∫ ω, 3 / 20 * expTilt g2 (fun i => y i ω) ∂P := integral_add hI1 hI2
      rw [hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul]
      linarith [h1.2, h2.2, h3.2]

#print axioms proposal

end

