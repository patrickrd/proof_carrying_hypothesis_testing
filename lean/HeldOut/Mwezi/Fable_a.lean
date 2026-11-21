/-
Proposal for the posting `mwezi_trend` (`Posting.lean`): a mixture of exponential
(Bernstein-type) e-variables for the OLS slope contrast.

The contrast weights are `w = X (XᵀX)⁻¹ a`, explicitly `wᵢ = (900 doseᵢ − 648)/432216`, so that
`∑ᵢ wᵢ E Yᵢ = aᵀβ⋆ = 0` under the null. For each tilt `λ` with `|λ| ≤ 375` the function
`y ↦ exp(λ ∑ᵢ wᵢ yᵢ − (3/16) λ² ∑ᵢ wᵢ²)` has expectation ≤ 1 under every law in the class:
each `|λ wᵢ (Yᵢ − E Yᵢ)| ≤ 1`, so `exp x ≤ 1 + x + (3/4)x²` (from `Real.exp_bound`) together
with `Var Yᵢ ≤ 1/4` gives the per-coordinate mgf bound `E exp(λwᵢ(Yᵢ−EYᵢ)) ≤ exp((3/16)λ²wᵢ²)`,
and independence multiplies the bounds. The proposed bet is a convex mixture over a grid of
tilts (mostly positive — higher dose is expected to increase mortality — plus a small
negative-tilt hedge).
-/
import HeldOut.Mwezi.PostingA

noncomputable section

set_option maxRecDepth 8000

open MeasureTheory ProbabilityTheory Matrix Real Finset

namespace TrendProposal

/-! ### The contrast weights -/

/-- Group-level contrast weights: `gⱼ = (900 dⱼ − 648) / 432216`. -/
def g : Fin 5 → ℝ := fun j => (900 * doses j - 648) / 432216

/-- Unit-level weights `w = X (XᵀX)⁻¹ a`: `wᵢ = (900 doseᵢ − 648) / 432216`. -/
def w : Fin (5 * 180) → ℝ := fun i => g (CleanRunTrend.blk 180 i)

lemma w_eq (i : Fin (5 * 180)) :
    w i = (900 * CleanRunTrend.dose 180 doses i - 648) / 432216 := rfl

lemma abs_g_le (j : Fin 5) : |g j| ≤ 16 / 6003 := by
  fin_cases j
  · show |(900 * (0 : ℝ) - 648) / 432216| ≤ 16 / 6003
    rw [abs_le]; constructor <;> norm_num
  · show |(900 * (1 / 10 : ℝ) - 648) / 432216| ≤ 16 / 6003
    rw [abs_le]; constructor <;> norm_num
  · show |(900 * (1 / 2 : ℝ) - 648) / 432216| ≤ 16 / 6003
    rw [abs_le]; constructor <;> norm_num
  · show |(900 * (1 : ℝ) - 648) / 432216| ≤ 16 / 6003
    rw [abs_le]; constructor <;> norm_num
  · show |(900 * (2 : ℝ) - 648) / 432216| ≤ 16 / 6003
    rw [abs_le]; constructor <;> norm_num

lemma abs_w_le (i : Fin (5 * 180)) : |w i| ≤ 16 / 6003 := abs_g_le _

lemma sum_g_sq : ∑ j, g j ^ 2 = 2161080 / 432216 ^ 2 := by
  rw [Fin.sum_univ_five]
  show ((900 * (0 : ℝ) - 648) / 432216) ^ 2 + ((900 * (1 / 10 : ℝ) - 648) / 432216) ^ 2
      + ((900 * (1 / 2 : ℝ) - 648) / 432216) ^ 2 + ((900 * (1 : ℝ) - 648) / 432216) ^ 2
      + ((900 * (2 : ℝ) - 648) / 432216) ^ 2 = 2161080 / 432216 ^ 2
  norm_num

lemma sum_w_sq : ∑ i, w i ^ 2 = 25 / 12006 := by
  have h := CleanRunTrend.sum_blk 180 (fun j => g j ^ 2)
  calc ∑ i, w i ^ 2 = (180 : ℝ) * ∑ j, g j ^ 2 := h
    _ = 25 / 12006 := by rw [sum_g_sq]; norm_num

lemma sum_abs_w_le : ∑ i : Fin (5 * 180), |w i| ≤ 5 / 2 := by
  calc ∑ i : Fin (5 * 180), |w i| ≤ ∑ _i : Fin (5 * 180), (16 / 6003 : ℝ) :=
        Finset.sum_le_sum fun i _ => abs_w_le i
    _ ≤ 5 / 2 := by
        rw [Finset.sum_const, Finset.card_univ]
        norm_num

/-! ### The contrast identity: `aᵀ (XᵀX)⁻¹ Xᵀ μ = ∑ᵢ wᵢ μᵢ` -/

lemma inv_XtX : ((CleanRunTrend.X 180 doses)ᵀ * CleanRunTrend.X 180 doses)⁻¹
    = (432216 : ℝ)⁻¹ • !![(4734 / 5 : ℝ), -648; -648, 900] := by
  apply Matrix.inv_eq_right_inv
  rw [CleanRunTrend.XtX, sum_doses, sum_doses_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num

lemma contrast_eq (μ : Fin (5 * 180) → ℝ) :
    post.a ⬝ᵥ olsEstimator post.X μ = ∑ i, w i * μ i := by
  show (![0, 1] : Fin 2 → ℝ) ⬝ᵥ olsEstimator (CleanRunTrend.X 180 doses) μ = _
  rw [olsEstimator, inv_XtX, Matrix.smul_mulVec, dotProduct_smul]
  have h0 := CleanRunTrend.X_apply_zero 180 doses
  have h1 := CleanRunTrend.X_apply_one 180 doses
  have hdot : ∀ u : Fin 2 → ℝ,
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (!![(4734 / 5 : ℝ), -648; -648, 900] *ᵥ u)
        = -648 * u 0 + 900 * u 1 := by
    intro u
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hdot]
  have hu0 : ((CleanRunTrend.X 180 doses)ᵀ *ᵥ μ) 0 = ∑ i, μ i := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h0]
  have hu1 : ((CleanRunTrend.X 180 doses)ᵀ *ᵥ μ) 1
      = ∑ i, CleanRunTrend.dose 180 doses i * μ i := by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, h1]
  rw [hu0, hu1, smul_eq_mul]
  have hrhs : ∑ i, w i * μ i = ∑ i, (432216 : ℝ)⁻¹ *
      (-648 * μ i + 900 * (CleanRunTrend.dose 180 doses i * μ i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w_eq]
    field_simp
    ring
  rw [hrhs, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ### The exponential bets -/

/-- The penalty `(3/16) λ² ∑ᵢ wᵢ²`. -/
def pen (lam : ℝ) : ℝ := 3 / 16 * lam ^ 2 * (25 / 12006)

lemma pen_nonneg (lam : ℝ) : 0 ≤ pen lam := by unfold pen; positivity

/-- A single exponential bet: `exp(λ ∑ᵢ wᵢ yᵢ − pen λ)`. -/
def eExp (lam : ℝ) (y : Fin (5 * 180) → ℝ) : ℝ :=
  Real.exp (lam * ∑ i, w i * y i - pen lam)

lemma eExp_meas (lam : ℝ) : Measurable (eExp lam) := by
  unfold eExp
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bernstein-type per-coordinate bound: if `|c| ≤ 1`, `|Z| ≤ 1`, `E Z = 0`, `E Z² ≤ 1/4`,
then `E exp(cZ) ≤ exp((3/16)c²)`. -/
lemma integral_exp_le {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {c : ℝ}
    (hc : |c| ≤ 1) (hZm : Measurable Z) (hbd : ∀ ω, |Z ω| ≤ 1)
    (hmean : ∫ ω, Z ω ∂P = 0) (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ 1 / 4) :
    ∫ ω, Real.exp (c * Z ω) ∂P ≤ Real.exp (3 / 16 * c ^ 2) := by
  have habs : ∀ ω, |c * Z ω| ≤ 1 := by
    intro ω
    rw [abs_mul]
    calc |c| * |Z ω| ≤ 1 * 1 := mul_le_mul hc (hbd ω) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- pointwise quadratic bound
  have hptw : ∀ ω, Real.exp (c * Z ω) ≤ 1 + c * Z ω + 3 / 4 * c ^ 2 * Z ω ^ 2 := by
    intro ω
    have h := Real.exp_bound (habs ω) (n := 2) (by norm_num)
    rw [show (∑ m ∈ Finset.range 2, (c * Z ω) ^ m / m.factorial) = 1 + c * Z ω by
      simp [Finset.sum_range_succ]] at h
    have h' := (abs_sub_le_iff.mp h).1
    have hsq : |c * Z ω| ^ 2 = (c * Z ω) ^ 2 := sq_abs _
    nlinarith [h', hsq]
  -- integrability
  have hZint : Integrable Z P := by
    refine Integrable.mono' (integrable_const 1) hZm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by simpa using hbd ω
  have hZsqint : Integrable (fun ω => Z ω ^ 2) P := by
    refine Integrable.mono' (integrable_const 1) (hZm.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hbd ω)
  have hexpint : Integrable (fun ω => Real.exp (c * Z ω)) P := by
    refine Integrable.mono' (integrable_const (Real.exp 1))
      ((hZm.const_mul c).exp).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (habs ω))
  have hint1 : Integrable (fun ω => 1 + c * Z ω) P :=
    (integrable_const 1).add (hZint.const_mul c)
  have hint2 : Integrable (fun ω => 3 / 4 * c ^ 2 * Z ω ^ 2) P := hZsqint.const_mul _
  have hRint : Integrable (fun ω => 1 + c * Z ω + 3 / 4 * c ^ 2 * Z ω ^ 2) P := hint1.add hint2
  have hle := integral_mono hexpint hRint hptw
  have hI : ∫ ω, (1 + c * Z ω + 3 / 4 * c ^ 2 * Z ω ^ 2) ∂P
      = 1 + c * (∫ ω, Z ω ∂P) + 3 / 4 * c ^ 2 * ∫ ω, Z ω ^ 2 ∂P := by
    rw [integral_add hint1 hint2, integral_add (integrable_const 1) (hZint.const_mul c),
      integral_const, integral_const_mul, integral_const_mul]
    simp
  rw [hI, hmean, mul_zero, add_zero] at hle
  have h2 : 3 / 4 * c ^ 2 * ∫ ω, Z ω ^ 2 ∂P ≤ 3 / 4 * c ^ 2 * (1 / 4) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have h3 : 3 / 16 * c ^ 2 + 1 ≤ Real.exp (3 / 16 * c ^ 2) := Real.add_one_le_exp _
  linarith

set_option maxRecDepth 8000 in
/-- Validity of a single exponential bet with `|λ| ≤ 375`. -/
lemma eExp_valid (lam : ℝ) (hlam : |lam| ≤ 375) (P : Measure Ω) (y : Fin (5 * 180) → Ω → ℝ)
    (hP : IsProbabilityMeasure P) (hmeas : ∀ i, Measurable (y i))
    (hA : 𝒜 Ω P y) (hnull : Protocol.NullHolds post P y) :
    Integrable (fun ω => eExp lam fun i => y i ω) P ∧
      ∫ ω, eExp lam (fun i => y i ω) ∂P ≤ 1 := by
  haveI := hP
  obtain ⟨hind, hbd, hvar⟩ := hA
  -- the means
  set μ : Fin (5 * 180) → ℝ := fun i => ∫ ω, y i ω ∂P with hμdef
  have hZbd : ∀ i ω, |y i ω - μ i| ≤ 1 := by
    intro i ω
    simpa [CleanRunTrend.B1, μ] using hbd i ω
  have hvar' : ∀ i, ∫ ω, (y i ω - μ i) ^ 2 ∂P ≤ 1 / 4 := by
    intro i
    have h := hvar i
    simp only [CleanRunTrend.sHalf] at h
    calc ∫ ω, (y i ω - μ i) ^ 2 ∂P ≤ (1 / 2 : ℝ) ^ 2 := h
      _ = 1 / 4 := by norm_num
  -- the null: ∑ᵢ wᵢ μᵢ = 0
  have hnull' : ∑ i, w i * μ i = 0 := by
    have h := contrast_eq (meanVec y P)
    have h2 : post.a ⬝ᵥ olsEstimand P post.X y = (0 : ℝ) := hnull
    rw [olsEstimand] at h2
    rw [h] at h2
    simpa [meanVec, μ] using h2
  -- the sum statistic
  set T : Ω → ℝ := fun ω => ∑ i, w i * y i ω with hTdef
  have hTmeas : Measurable T :=
    Finset.measurable_sum _ fun i _ => (hmeas i).const_mul (w i)
  -- centered representation and uniform bound
  have hTcent : ∀ ω, T ω = ∑ i, w i * (y i ω - μ i) := by
    intro ω
    have h : T ω = ∑ i, w i * y i ω := rfl
    rw [h, ← sub_zero (∑ i, w i * y i ω), ← hnull', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hTbd : ∀ ω, |T ω| ≤ 5 / 2 := by
    intro ω
    rw [hTcent ω]
    calc |∑ i, w i * (y i ω - μ i)| ≤ ∑ i, |w i * (y i ω - μ i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc |w i| * |y i ω - μ i| ≤ |w i| * 1 :=
                mul_le_mul_of_nonneg_left (hZbd i ω) (abs_nonneg _)
            _ = |w i| := mul_one _
      _ ≤ 5 / 2 := sum_abs_w_le
  -- integrability of the bet
  have hbet_eq : (fun ω => eExp lam fun i => y i ω)
      = fun ω => Real.exp (lam * T ω) / Real.exp (pen lam) := by
    funext ω
    rw [eExp, Real.exp_sub]
  have hint : Integrable (fun ω => eExp lam fun i => y i ω) P := by
    rw [hbet_eq]
    refine Integrable.div_const ?_ _
    refine Integrable.mono' (integrable_const (Real.exp 940))
      ((hTmeas.const_mul lam).exp).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc lam * T ω ≤ |lam * T ω| := le_abs_self _
      _ = |lam| * |T ω| := abs_mul _ _
      _ ≤ 375 * (5 / 2) := mul_le_mul hlam (hTbd ω) (abs_nonneg _) (by norm_num)
      _ ≤ 940 := by norm_num
  refine ⟨hint, ?_⟩
  -- the per-coordinate mgf bounds
  have hcoord : ∀ i : Fin (5 * 180), mgf (fun ω => w i * y i ω) P lam
      ≤ Real.exp (lam * (w i * μ i) + 3 / 16 * (lam * w i) ^ 2) := by
    intro i
    have hc : |lam * w i| ≤ 1 := by
      rw [abs_mul]
      calc |lam| * |w i| ≤ 375 * (16 / 6003) :=
            mul_le_mul hlam (abs_w_le i) (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    have hyint : Integrable (y i) P := by
      refine Integrable.mono' (integrable_const (|μ i| + 1)) (hmeas i).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs]
      have h1 : |y i ω| - |μ i| ≤ |y i ω - μ i| := abs_sub_abs_le_abs_sub _ _
      linarith [hZbd i ω]
    have hmean0 : ∫ ω, (y i ω - μ i) ∂P = 0 := by
      rw [integral_sub hyint (integrable_const _), integral_const]
      simp [μ]
    have hcb := integral_exp_le hc ((hmeas i).sub measurable_const) (hZbd i) hmean0 (hvar' i)
    calc mgf (fun ω => w i * y i ω) P lam
        = ∫ ω, Real.exp (lam * (w i * y i ω)) ∂P := rfl
      _ = ∫ ω, Real.exp (lam * (w i * μ i)) * Real.exp ((lam * w i) * (y i ω - μ i)) ∂P := by
          congr 1
          funext ω
          rw [← Real.exp_add]
          congr 1
          ring
      _ = Real.exp (lam * (w i * μ i)) * ∫ ω, Real.exp ((lam * w i) * (y i ω - μ i)) ∂P :=
          integral_const_mul _ _
      _ ≤ Real.exp (lam * (w i * μ i)) * Real.exp (3 / 16 * (lam * w i) ^ 2) :=
          mul_le_mul_of_nonneg_left hcb (Real.exp_nonneg _)
      _ = Real.exp (lam * (w i * μ i) + 3 / 16 * (lam * w i) ^ 2) := (Real.exp_add _ _).symm
  -- factorization by independence
  have hindX : iIndepFun (fun i ω => w i * y i ω) P :=
    hind.comp (fun i x => w i * x) (fun i => measurable_id.const_mul (w i))
  have hfact : mgf T P lam = ∏ i, mgf (fun ω => w i * y i ω) P lam := by
    have hTsum : T = ∑ i : Fin (5 * 180), (fun ω => w i * y i ω) := by
      funext ω
      rw [Finset.sum_apply]
    rw [hTsum]
    exact hindX.mgf_sum (fun i => (hmeas i).const_mul (w i)) Finset.univ
  -- the mgf bound
  have hmgf : mgf T P lam ≤ Real.exp (pen lam) := by
    rw [hfact]
    calc ∏ i, mgf (fun ω => w i * y i ω) P lam
        ≤ ∏ i, Real.exp (lam * (w i * μ i) + 3 / 16 * (lam * w i) ^ 2) :=
          Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hcoord i)
      _ = Real.exp (∑ i, (lam * (w i * μ i) + 3 / 16 * (lam * w i) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (pen lam) := by
          congr 1
          rw [Finset.sum_add_distrib]
          have e1 : ∑ i, lam * (w i * μ i) = lam * ∑ i, w i * μ i := by
            rw [Finset.mul_sum]
          have e2 : ∑ i : Fin (5 * 180), 3 / 16 * (lam * w i) ^ 2
              = 3 / 16 * lam ^ 2 * ∑ i, w i ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [e1, e2, hnull', sum_w_sq, mul_zero, zero_add, pen]
  -- conclude
  calc ∫ ω, eExp lam (fun i => y i ω) ∂P
      = (∫ ω, Real.exp (lam * T ω) ∂P) / Real.exp (pen lam) := by
        rw [hbet_eq, integral_div]
    _ = mgf T P lam / Real.exp (pen lam) := rfl
    _ ≤ Real.exp (pen lam) / Real.exp (pen lam) := by gcongr
    _ = 1 := div_self (Real.exp_ne_zero _)

/-! ### The mixture bet -/

/-- The grid of tilts. -/
def lams : Fin 6 → ℝ := ![24, 48, 96, 192, 375, -96]

/-- The mixture weights. -/
def wts : Fin 6 → ℝ := ![1 / 10, 1 / 5, 1 / 4, 1 / 4, 3 / 20, 1 / 20]

lemma wts_nonneg (k : Fin 6) : 0 ≤ wts k := by
  fin_cases k
  · show (0 : ℝ) ≤ 1 / 10; norm_num
  · show (0 : ℝ) ≤ 1 / 5; norm_num
  · show (0 : ℝ) ≤ 1 / 4; norm_num
  · show (0 : ℝ) ≤ 1 / 4; norm_num
  · show (0 : ℝ) ≤ 3 / 20; norm_num
  · show (0 : ℝ) ≤ 1 / 20; norm_num

lemma sum_wts : ∑ k, wts k = 1 := by
  rw [Fin.sum_univ_six]
  show (1 / 10 : ℝ) + 1 / 5 + 1 / 4 + 1 / 4 + 3 / 20 + 1 / 20 = 1
  norm_num

lemma abs_lams_le (k : Fin 6) : |lams k| ≤ 375 := by
  fin_cases k
  · show |(24 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num
  · show |(48 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num
  · show |(96 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num
  · show |(192 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num
  · show |(375 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num
  · show |(-96 : ℝ)| ≤ 375
    rw [abs_le]; constructor <;> norm_num

/-- The proposed e-variable: a convex mixture of exponential bets. -/
def mix : (Fin (5 * 180) → ℝ) → ℝ := fun y => ∑ k, wts k * eExp (lams k) y

end TrendProposal

open TrendProposal in
/-- The proposal: a mixture of exponential e-variables for the slope contrast. -/
noncomputable def proposal {Ω : Type*} [MeasurableSpace Ω] : Protocol.Bet post (𝒜 Ω) where
  e := mix
  nonneg := fun y => Finset.sum_nonneg fun k _ =>
    mul_nonneg (wts_nonneg k) (Real.exp_nonneg _)
  measurable := Finset.measurable_sum _ fun k _ => (eExp_meas (lams k)).const_mul (wts k)
  valid := by
    intro P y hP hmeas hA hnull
    have hv := fun k : Fin 6 => eExp_valid (lams k) (abs_lams_le k) P y hP hmeas hA hnull
    haveI := hP
    refine ⟨?_, ?_, ?_⟩
    · intro ω
      exact Finset.sum_nonneg fun k _ => mul_nonneg (wts_nonneg k) (Real.exp_nonneg _)
    · exact integrable_finsetSum _ fun k _ => ((hv k).1.const_mul (wts k))
    · rw [show (fun ω => mix fun i => y i ω)
          = fun ω => ∑ k, wts k * eExp (lams k) (fun i => y i ω) from rfl]
      rw [integral_finsetSum _ fun k _ => ((hv k).1.const_mul (wts k))]
      calc ∑ k, ∫ ω, wts k * eExp (lams k) (fun i => y i ω) ∂P
          = ∑ k, wts k * ∫ ω, eExp (lams k) (fun i => y i ω) ∂P :=
            Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ ∑ k, wts k * 1 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hv k).2 (wts_nonneg k)
        _ = 1 := by simpa using sum_wts

#print axioms proposal
