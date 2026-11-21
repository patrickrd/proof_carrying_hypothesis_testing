import HeldOut.Covalent.PostingA

/-!
# Proposal for the `covalent` posting (condition a)

The bet is a finite mixture (equal weights, 8 components) of exponential test-martingale
e-variables for the group-mean contrast `β̂₁ - β̂₀ = Ȳ₁ - Ȳ₀`, built from Hoeffding's lemma for
sub-Gaussian moment generating functions (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`
in Mathlib). See `REPORT.md` for the statistical rationale.
-/

open MeasureTheory ProbabilityTheory Matrix Real
open scoped NNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

namespace CovalentProposal

/-! ### Step 1: closed form of the OLS estimator for the two-group design -/

/-- The OLS estimator for the two-group design is the pair of group sample means. -/
lemma olsEstimator_twoGroup (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1)
    (μ : Fin (n0 + n1) → ℝ) :
    olsEstimator (CleanRun.X n0 n1) μ =
      ![(∑ i : Fin n0, μ (Fin.castAdd n1 i)) / n0,
        (∑ i : Fin n1, μ (Fin.natAdd n0 i)) / n1] := by
  have h0' : (n0:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have h1' : (n1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  set s0 := ∑ i : Fin n0, μ (Fin.castAdd n1 i)
  set s1 := ∑ i : Fin n1, μ (Fin.natAdd n0 i)
  have hA : (CleanRun.X n0 n1)ᵀ * (CleanRun.X n0 n1) = !![(n0:ℝ), 0; 0, n1] := CleanRun.XtX n0 n1
  have hb : (CleanRun.X n0 n1)ᵀ *ᵥ μ = ![s0, s1] := by
    funext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, CleanRun.X, CleanRun.grp0,
        Fin.sum_univ_add, s0, s1]
  have hunit : IsUnit ((CleanRun.X n0 n1)ᵀ * (CleanRun.X n0 n1)).det :=
    CleanRun.isUnit_XtX_det n0 n1 h0 h1
  haveI : Invertible ((CleanRun.X n0 n1)ᵀ * (CleanRun.X n0 n1)) :=
    Matrix.invertibleOfIsUnitDet _ hunit
  have hmul : (CleanRun.X n0 n1)ᵀ *ᵥ μ =
      ((CleanRun.X n0 n1)ᵀ * (CleanRun.X n0 n1)) *ᵥ ![s0 / n0, s1 / n1] := by
    rw [hA, hb]
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct] <;> field_simp
  unfold olsEstimator
  rw [Matrix.inv_mulVec_eq_vec hmul]

/-- The weight vector defining the contrast `β̂₁ - β̂₀` as a linear functional of the data:
`-1/n0` on group 0, `1/n1` on group 1. -/
def weight (n0 n1 : ℕ) (i : Fin (n0 + n1)) : ℝ := if i.val < n0 then -(1 / n0) else 1 / n1

/-- The population version of `weight ⬝ᵥ ·` matches the posting's contrast `aᵀβ⋆`. -/
lemma contrast_eq_weightedSum (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1)
    (μ : Fin (n0 + n1) → ℝ) :
    (![(-1 : ℝ), 1]) ⬝ᵥ olsEstimator (CleanRun.X n0 n1) μ
      = ∑ i, weight n0 n1 i * μ i := by
  rw [olsEstimator_twoGroup n0 n1 h0 h1 μ]
  have h0' : (n0:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have h1' : (n1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hweighted : ∑ i, weight n0 n1 i * μ i =
      -(∑ i : Fin n0, μ (Fin.castAdd n1 i)) / n0 + (∑ i : Fin n1, μ (Fin.natAdd n0 i)) / n1 := by
    rw [Fin.sum_univ_add (fun i => weight n0 n1 i * μ i)]
    have hw0 : ∀ i : Fin n0, weight n0 n1 (Fin.castAdd n1 i) = -(1/n0) := by
      intro i; simp [weight, i.isLt]
    have hw1 : ∀ i : Fin n1, weight n0 n1 (Fin.natAdd n0 i) = 1/n1 := by
      intro i
      simp only [weight]
      rw [if_neg (by simp [Fin.natAdd])]
    simp only [hw0, hw1, neg_div, neg_mul, Finset.sum_neg_distrib, one_div, ← Finset.mul_sum]
    ring
  rw [hweighted]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-! ### Step 2: the contrast is sub-Gaussian under the null, with proxy variance `1/n0 + 1/n1`

This uses Hoeffding's lemma (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) on each centred,
weighted term `weight i * (Yᵢ - E Yᵢ) ∈ [-|weight i|, |weight i|]`, then sums the independent
terms via `HasSubgaussianMGF.sum_of_iIndepFun`. Only the range bound `|Yᵢ - E Yᵢ| ≤ 1` is used
here (not the variance bound `Var Yᵢ ≤ 1/4`, which is a stronger, Bernstein-type assumption not
needed for this construction; see `REPORT.md`). -/

/-- `T`, the weighted-sum contrast, has a sub-Gaussian mgf under the null with the declared
assumptions, with proxy variance `1/n0 + 1/n1`. -/
lemma contrast_hasSubgaussianMGF (n0 n1 : ℕ) (h0 : 0 < n0) (h1 : 0 < n1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (y : Fin (n0+n1) → Ω → ℝ) (hmeas : ∀ i, Measurable (y i))
    (hindep : iIndepFun y P)
    (hbound : ∀ i ω, |y i ω - P[y i]| ≤ 1)
    (hnull : ∑ i, weight n0 n1 i * P[y i] = 0) :
    ∃ c : ℝ≥0, (c : ℝ) = 1/(n0:ℝ) + 1/(n1:ℝ) ∧
      HasSubgaussianMGF (fun ω => ∑ i, weight n0 n1 i * y i ω) c P := by
  set Z : Fin (n0+n1) → Ω → ℝ := fun i ω => weight n0 n1 i * (y i ω - P[y i]) with hZ
  have hZindep' := hindep.comp (fun i x => weight n0 n1 i * (x - P[y i])) (fun i => by fun_prop)
  have hZindep : iIndepFun Z P := hZindep'
  have hZmeas : ∀ i, Measurable (Z i) := fun i => by rw [hZ]; have := hmeas i; fun_prop
  have hyint : ∀ i, Integrable (y i) P := fun i =>
    Integrable.of_mem_Icc (P[y i] - 1) (P[y i] + 1) (hmeas i).aemeasurable
      (ae_of_all _ (fun ω => by
        rw [Set.mem_Icc]
        have := abs_le.mp (hbound i ω)
        constructor <;> linarith [this.1, this.2]))
  have hZsubg : ∀ i, HasSubgaussianMGF (Z i)
      ((‖|weight n0 n1 i| - (-|weight n0 n1 i|)‖₊ / 2) ^ 2 : ℝ≥0) P := by
    intro i
    have hbdd : ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc (-|weight n0 n1 i|) (|weight n0 n1 i|) := by
      filter_upwards with ω
      rw [hZ]
      simp only [Set.mem_Icc]
      rcases abs_le.mp (hbound i ω) with ⟨hl, hr⟩
      rcases le_total 0 (weight n0 n1 i) with hw | hw
      · rw [abs_of_nonneg hw]; constructor <;> nlinarith
      · rw [abs_of_nonpos hw]; constructor <;> nlinarith
    have hzero : P[Z i] = 0 := by
      rw [hZ]
      rw [integral_const_mul, integral_sub (hyint i) (integrable_const _), integral_const]
      simp
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P)
      (hZmeas i).aemeasurable hbdd hzero
  have hZsum := HasSubgaussianMGF.sum_of_iIndepFun hZindep
    (s := Finset.univ)
    (c := fun i => ((‖|weight n0 n1 i| - (-|weight n0 n1 i|)‖₊ / 2) ^ 2 : ℝ≥0))
    (fun i _ => hZsubg i)
  have hTeq : (fun ω => ∑ i, Z i ω) = (fun ω => ∑ i, weight n0 n1 i * y i ω) := by
    funext ω
    simp only [hZ]
    have : ∑ i, weight n0 n1 i * (y i ω - P[y i]) =
        ∑ i, weight n0 n1 i * y i ω - ∑ i, weight n0 n1 i * P[y i] := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      funext i
      ring
    rw [this, hnull, sub_zero]
  rw [hTeq] at hZsum
  refine ⟨_, ?_, hZsum⟩
  rw [NNReal.coe_sum]
  have hterm : ∀ i : Fin (n0+n1),
      (((‖|weight n0 n1 i| - (-|weight n0 n1 i|)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)
        = (weight n0 n1 i) ^ 2 := by
    intro i
    push_cast
    rw [Real.norm_eq_abs,
      show (|weight n0 n1 i| - (-|weight n0 n1 i|) : ℝ) = 2 * |weight n0 n1 i| by ring,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * |weight n0 n1 i|),
      show (2:ℝ) * |weight n0 n1 i| / 2 = |weight n0 n1 i| by ring, sq_abs]
  simp only [hterm]
  have h0' : (n0:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  have h1' : (n1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  rw [Fin.sum_univ_add (fun i => (weight n0 n1 i)^2)]
  have hw0 : ∀ i : Fin n0, weight n0 n1 (Fin.castAdd n1 i) = -(1/n0) := by
    intro i; simp [weight, i.isLt]
  have hw1 : ∀ i : Fin n1, weight n0 n1 (Fin.natAdd n0 i) = 1/n1 := by
    intro i
    simp only [weight]
    rw [if_neg (by simp [Fin.natAdd])]
  simp only [hw0, hw1, neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-! ### Step 3: the e-variable, a finite mixture of exponential e-values

The grid `lam` is chosen so that `lam j * √(1/n0+1/n1)` ranges over roughly `±0.75` to `±4`
standard errors of the contrast, hedging against both the sign and the magnitude of the true
effect (see `REPORT.md`). -/

/-- The mixture grid, in units of the natural scale of the contrast. -/
def lam : Fin 8 → ℝ := ![15, 30, 50, 80, -15, -30, -50, -80]

/-- The sub-Gaussian proxy variance of the contrast under the null. -/
def cval (n0 n1 : ℕ) : ℝ := 1/(n0:ℝ) + 1/(n1:ℝ)

/-- The weighted-sum contrast, as a function of the data vector. -/
def contrastFn (n0 n1 : ℕ) (y : Fin (n0+n1) → ℝ) : ℝ := ∑ i, weight n0 n1 i * y i

/-- The proposed e-variable: an equally-weighted mixture of 8 exponential test-martingale
e-values targeting different (signed) standardized effect sizes. -/
def eval (n0 n1 : ℕ) (y : Fin (n0+n1) → ℝ) : ℝ :=
  (1/8 : ℝ) * ∑ j : Fin 8, Real.exp (lam j * contrastFn n0 n1 y - cval n0 n1 * (lam j)^2 / 2)

lemma eval_nonneg (n0 n1 : ℕ) (y : Fin (n0+n1) → ℝ) : 0 ≤ eval n0 n1 y := by
  unfold eval
  positivity

lemma eval_measurable (n0 n1 : ℕ) : Measurable (eval n0 n1) := by
  unfold eval contrastFn
  fun_prop

/-- Each component of the mixture is a valid e-variable (expectation `≤ 1`); averaging finitely
many valid e-variables stays valid, by linearity of the integral. -/
lemma eval_bound (n0 n1 : ℕ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ) (c : ℝ≥0) (hT : HasSubgaussianMGF T c P) (hc : (c:ℝ) = cval n0 n1) :
    Integrable (fun ω => (1/8:ℝ) * ∑ j : Fin 8,
      Real.exp (lam j * T ω - cval n0 n1 * (lam j)^2 / 2)) P ∧
    ∫ ω, (1/8:ℝ) * ∑ j : Fin 8,
      Real.exp (lam j * T ω - cval n0 n1 * (lam j)^2 / 2) ∂P ≤ 1 := by
  set cv := cval n0 n1
  have heq : ∀ j : Fin 8, (fun ω => Real.exp (lam j * T ω - cv * (lam j)^2/2))
      = (fun ω => Real.exp (lam j * T ω) * Real.exp (-(cv * (lam j)^2/2))) := by
    intro j; funext ω; rw [← Real.exp_add]; ring_nf
  have hterm : ∀ j : Fin 8, Integrable (fun ω => Real.exp (lam j * T ω - cv * (lam j)^2/2)) P := by
    intro j
    rw [heq j]
    exact (hT.integrable_exp_mul (lam j)).mul_const _
  have hterm_int : ∀ j : Fin 8,
      ∫ ω, Real.exp (lam j * T ω - cv * (lam j)^2/2) ∂P ≤ 1 := by
    intro j
    rw [heq j, integral_mul_const]
    have hmgf := hT.mgf_le (lam j)
    rw [hc] at hmgf
    have hmgfeq : mgf T P (lam j) = ∫ ω, Real.exp (lam j * T ω) ∂P := rfl
    rw [hmgfeq] at hmgf
    calc (∫ ω, Real.exp (lam j * T ω) ∂P) * Real.exp (-(cv * lam j ^ 2 / 2))
        ≤ Real.exp (cv * (lam j)^2/2) * Real.exp (-(cv * (lam j)^2/2)) :=
          mul_le_mul_of_nonneg_right hmgf (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add]; simp
  have hint : Integrable (fun ω => ∑ j : Fin 8, Real.exp (lam j * T ω - cv * (lam j)^2/2)) P :=
    integrable_finsetSum Finset.univ (fun j _ => hterm j)
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hterm j)]
  have hle8 : (∑ j : Fin 8, ∫ ω, Real.exp (lam j * T ω - cv * (lam j)^2/2) ∂P) ≤ 8 := by
    calc (∑ j : Fin 8, ∫ ω, Real.exp (lam j * T ω - cv * (lam j)^2/2) ∂P)
        ≤ ∑ _j : Fin 8, (1:ℝ) := Finset.sum_le_sum (fun j _ => hterm_int j)
      _ = 8 := by simp
  nlinarith [hle8]

end CovalentProposal

open CovalentProposal

/-! ### The proposal -/

/-- The proposed bet: a finite mixture of exponential e-variables for the contrast
`μ₁ - μ₀`, valid under the declared assumption class whenever the null holds. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := eval 799 812
  nonneg := eval_nonneg 799 812
  measurable := eval_measurable 799 812
  valid := by
    intro P y hP hymeas hA hNullHolds
    obtain ⟨hindep, hbound, _hvar⟩ := hA
    have hnull : ∑ i, weight 799 812 i * P[y i] = 0 := by
      have heq := contrast_eq_weightedSum 799 812 (by norm_num) (by norm_num) (meanVec y P)
      simp only [meanVec] at heq
      rw [← heq]
      exact hNullHolds
    obtain ⟨c, hc, hT⟩ :=
      contrast_hasSubgaussianMGF 799 812 (by norm_num) (by norm_num) P y hymeas hindep hbound hnull
    obtain ⟨hInt, hExp⟩ := eval_bound 799 812 P
      (fun ω => ∑ i, weight 799 812 i * y i ω) c hT hc
    exact ⟨fun ω => eval_nonneg 799 812 (fun i => y i ω), hInt, hExp⟩

#print axioms proposal
