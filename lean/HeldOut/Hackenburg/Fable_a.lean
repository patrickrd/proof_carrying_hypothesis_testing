/-
Proposal for the posting `hackenburg_s2` (condition a).

E-variable: a five-component mixture of exponential (sub-Bernstein) bets on the linear
contrast `T(y) = (1/n1) ∑_{group 1} y_i − (1/n0) ∑_{group 0} y_i`, which is the OLS contrast
`aᵀβ̂`.  Each component is `exp(λ T(y) − ψ(λ))` with overhead
`ψ(λ) = ∑_i φ(λ c_i)`, `φ(s) = s²/8 + |s|³/18`, coming from the third-order Taylor bound
`exp(u) ≤ 1 + u + u²/2 + (2/9)|u|³` for `|u| ≤ 1` (`Real.exp_bound` with `n = 3`),
`E ξ_i = 0`, `|ξ_i| ≤ 1`, `E ξ_i² ≤ 1/4` and `|ξ_i|³ ≤ ξ_i²`.
Under `H₀` the unknown means cancel in the contrast, and by independence the expectation
factorises (`iIndepFun.mgf_sum`), giving `E exp(λT) ≤ exp(ψ(λ))`.

Mixture: λ ∈ {150, 300, 600, 1100, −300} with weights (0.2, 0.3, 0.25, 0.15, 0.1), hedging
over positive effect sizes from ≈2 to ≈25 percentage points, with a small negative-side hedge.
-/
import HeldOut.Hackenburg.PostingA

open MeasureTheory ProbabilityTheory Matrix Real

noncomputable section

namespace ProposalAux

/-- Contrast coefficients: `aᵀβ̂ = ∑ i, c i * y i` for the two-group design. -/
def c (i : Fin (1956 + 7994)) : ℝ := if (i : ℕ) < 1956 then -(1956 : ℝ)⁻¹ else (7994 : ℝ)⁻¹

/-- The linear statistic `T(v) = ∑ i, c i * v i` (group-1 mean minus group-0 mean). -/
def L (v : Fin (1956 + 7994) → ℝ) : ℝ := ∑ i, c i * v i

/-- Per-coordinate overhead function. -/
def φ (s : ℝ) : ℝ := s ^ 2 / 8 + |s| ^ 3 / 18

/-- Total overhead for tilt `l`. -/
def ψ (l : ℝ) : ℝ := ∑ i : Fin (1956 + 7994), φ (l * c i)

/-- Mixture tilts. -/
def lam : Fin 5 → ℝ := ![150, 300, 600, 1100, -300]

/-- Mixture weights (sum to 1). -/
def w : Fin 5 → ℝ := ![0.2, 0.3, 0.25, 0.15, 0.1]

/-- The e-variable: mixture of exponential bets. -/
def eFun (v : Fin (1956 + 7994) → ℝ) : ℝ :=
  ∑ k : Fin 5, w k * exp (lam k * L v - ψ (lam k))

lemma φ_nonneg (s : ℝ) : 0 ≤ φ s := by unfold φ; positivity

lemma ψ_nonneg (l : ℝ) : 0 ≤ ψ l := Finset.sum_nonneg fun _ _ => φ_nonneg _

lemma abs_c_le (i : Fin (1956 + 7994)) : |c i| ≤ (1956 : ℝ)⁻¹ := by
  unfold c
  split_ifs
  · rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1956 : ℝ)⁻¹)]
  · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (7994 : ℝ)⁻¹)]
    norm_num

lemma w_nonneg (k : Fin 5) : 0 ≤ w k := by fin_cases k <;> norm_num [w]

lemma w_sum : ∑ k : Fin 5, w k = 1 := by
  have h0 : w 0 = 0.2 := rfl
  have h1 : w 1 = 0.3 := rfl
  have h2 : w 2 = 0.25 := rfl
  have h3 : w 3 = 0.15 := rfl
  have h4 : w 4 = 0.1 := rfl
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  norm_num

lemma lam_abs_le (k : Fin 5) : |lam k| ≤ 1956 := by
  rw [abs_le]; constructor <;> fin_cases k <;> norm_num [lam]

lemma measurable_L : Measurable L := by
  unfold L
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _

lemma measurable_eFun : Measurable eFun := by
  unfold eFun
  exact Finset.measurable_sum _ fun k _ =>
    (((measurable_L.const_mul _).sub measurable_const).exp).const_mul _

lemma eFun_nonneg (v : Fin (1956 + 7994) → ℝ) : 0 ≤ eFun v :=
  Finset.sum_nonneg fun k _ => mul_nonneg (w_nonneg k) (exp_pos _).le

/-! ### The contrast identity: `aᵀ β̂(m) = ∑ i, c i * m i` -/

lemma contrast_eq (m : Fin (1956 + 7994) → ℝ) :
    (![(-1 : ℝ), 1]) ⬝ᵥ olsEstimator (CleanRun.X 1956 7994) m = ∑ i, c i * m i := by
  have hinv : ((CleanRun.X 1956 7994)ᵀ * CleanRun.X 1956 7994)⁻¹
      = !![(1956 : ℝ)⁻¹, 0; 0, (7994 : ℝ)⁻¹] := by
    rw [CleanRun.XtX]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  unfold olsEstimator
  rw [hinv]
  have hterm : ∀ i : Fin (1956 + 7994), c i * m i =
      -(1956 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 0 * m i)
        + (7994 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 1 * m i) := by
    intro i
    rw [CleanRun.X_apply_one, CleanRun.X_apply_zero]
    unfold c
    split_ifs <;> ring
  set u : Fin 2 → ℝ := (CleanRun.X 1956 7994)ᵀ *ᵥ m with hu
  have h0 : u 0 = ∑ i, CleanRun.X 1956 7994 i 0 * m i := by
    simp [hu, Matrix.mulVec, dotProduct]
  have h1 : u 1 = ∑ i, CleanRun.X 1956 7994 i 1 * m i := by
    simp [hu, Matrix.mulVec, dotProduct]
  have h4 : (![(-1 : ℝ), 1]) ⬝ᵥ (!![(1956 : ℝ)⁻¹, 0; 0, (7994 : ℝ)⁻¹] *ᵥ u)
      = -(1956 : ℝ)⁻¹ * u 0 + (7994 : ℝ)⁻¹ * u 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hRHS : ∑ i, c i * m i
      = -(1956 : ℝ)⁻¹ * (∑ i, CleanRun.X 1956 7994 i 0 * m i)
        + (7994 : ℝ)⁻¹ * (∑ i, CleanRun.X 1956 7994 i 1 * m i) := by
    calc ∑ i, c i * m i
        = ∑ i, (-(1956 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 0 * m i)
            + (7994 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 1 * m i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ i, -(1956 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 0 * m i)
            + ∑ i, (7994 : ℝ)⁻¹ * (CleanRun.X 1956 7994 i 1 * m i) :=
          Finset.sum_add_distrib
      _ = -(1956 : ℝ)⁻¹ * (∑ i, CleanRun.X 1956 7994 i 0 * m i)
            + (7994 : ℝ)⁻¹ * (∑ i, CleanRun.X 1956 7994 i 1 * m i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h4, h0, h1, hRHS]

/-! ### The core single-coordinate moment bound -/

lemma exp_taylor_bound {u : ℝ} (hu : |u| ≤ 1) :
    exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 * (2 / 9) := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, u ^ m / m.factorial = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hcoef : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hcoef] at h
  have := (abs_sub_le_iff.1 h).1
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sub-Bernstein moment bound: if `ξ` is measurable, `|ξ| ≤ 1`, `E ξ = 0`, `E ξ² ≤ 1/4`,
then `E exp(s ξ) ≤ exp (φ s)` for `|s| ≤ 1`. -/
lemma integral_exp_le (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξm : Measurable ξ) (hb : ∀ ω, |ξ ω| ≤ 1)
    (hmean : ∫ ω, ξ ω ∂P = 0) (hvar : ∫ ω, ξ ω ^ 2 ∂P ≤ 1 / 4)
    {s : ℝ} (hs : |s| ≤ 1) :
    ∫ ω, exp (s * ξ ω) ∂P ≤ exp (φ s) := by
  set C : ℝ := s ^ 2 / 2 + |s| ^ 3 * (2 / 9) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hξint : Integrable ξ P := by
    refine (integrable_const (1 : ℝ)).mono' hξm.aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω
  have hξ2int : Integrable (fun ω => ξ ω ^ 2) P := by
    refine (integrable_const (1 : ℝ)).mono' (hξm.pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb ω)
  have hexpint : Integrable (fun ω => exp (s * ξ ω)) P := by
    refine (integrable_const (exp 1)).mono' ((hξm.const_mul s).exp).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    calc s * ξ ω ≤ |s * ξ ω| := le_abs_self _
      _ = |s| * |ξ ω| := abs_mul _ _
      _ ≤ 1 := mul_le_one₀ hs (abs_nonneg _) (hb ω)
  have hpt : ∀ ω, exp (s * ξ ω) ≤ 1 + s * ξ ω + C * ξ ω ^ 2 := by
    intro ω
    have hu : |s * ξ ω| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg _) (hb ω)
    have h1 := exp_taylor_bound hu
    have h2 : (s * ξ ω) ^ 2 = s ^ 2 * ξ ω ^ 2 := by ring
    have h3 : |s * ξ ω| ^ 3 = |s| ^ 3 * |ξ ω| ^ 3 := by rw [abs_mul, mul_pow]
    have h4 : |ξ ω| ^ 3 ≤ ξ ω ^ 2 := by
      have h5 : |ξ ω| ^ 3 ≤ |ξ ω| ^ 2 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hb ω) (by norm_num)
      simpa [sq_abs] using h5
    have h6 : |s| ^ 3 * |ξ ω| ^ 3 ≤ |s| ^ 3 * ξ ω ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    calc exp (s * ξ ω) ≤ 1 + s * ξ ω + (s * ξ ω) ^ 2 / 2 + |s * ξ ω| ^ 3 * (2 / 9) := h1
      _ ≤ 1 + s * ξ ω + C * ξ ω ^ 2 := by rw [h2, h3, hCdef]; nlinarith
  have hint1 : Integrable (fun ω => 1 + s * ξ ω) P :=
    (integrable_const 1).add (hξint.const_mul s)
  have hint2 : Integrable (fun ω => C * ξ ω ^ 2) P := hξ2int.const_mul C
  have hint_rhs : Integrable (fun ω => 1 + s * ξ ω + C * ξ ω ^ 2) P := hint1.add hint2
  have hle := integral_mono hexpint hint_rhs hpt
  have heq : ∫ ω, (1 + s * ξ ω + C * ξ ω ^ 2) ∂P = 1 + C * ∫ ω, ξ ω ^ 2 ∂P := by
    rw [integral_add hint1 hint2, integral_add (integrable_const 1) (hξint.const_mul s),
      integral_const_mul, integral_const_mul, hmean, integral_const]
    simp
  rw [heq] at hle
  have hCφ : C * (1 / 4) = φ s := by rw [hCdef]; unfold φ; ring
  have h7 : C * ∫ ω, ξ ω ^ 2 ∂P ≤ φ s := by
    calc C * ∫ ω, ξ ω ^ 2 ∂P ≤ C * (1 / 4) := mul_le_mul_of_nonneg_left hvar hC0
      _ = φ s := hCφ
  have h8 := Real.add_one_le_exp (φ s)
  linarith

/-! ### Validity of a single exponential component -/

lemma comp_valid (l : ℝ) (hl : |l| ≤ 1956) (P : Measure Ω) (y : Fin (1956 + 7994) → Ω → ℝ)
    (hP : IsProbabilityMeasure P) (hmeas : ∀ i, Measurable (y i))
    (hInd : iIndepFun y P)
    (hB : ∀ i ω, |y i ω - ∫ ω', y i ω' ∂P| ≤ 1)
    (hV : ∀ i, ∫ ω, (y i ω - ∫ ω', y i ω' ∂P) ^ 2 ∂P ≤ 1 / 4)
    (hC : ∑ i, c i * (∫ ω, y i ω ∂P) = 0) :
    Integrable (fun ω => exp (l * L (fun i => y i ω) - ψ l)) P ∧
      ∫ ω, exp (l * L (fun i => y i ω) - ψ l) ∂P ≤ 1 := by
  haveI := hP
  set μv : Fin (1956 + 7994) → ℝ := fun i => ∫ ω, y i ω ∂P with hμv
  have habs : ∀ i : Fin (1956 + 7994), |l * c i| ≤ 1 := by
    intro i
    rw [abs_mul]
    calc |l| * |c i| ≤ 1956 * (1956 : ℝ)⁻¹ :=
          mul_le_mul hl (abs_c_le i) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  -- bound on |L (y · ω)| for integrability
  have hLsplit : ∀ ω, L (fun i => y i ω) = ∑ i, c i * (y i ω - μv i) := by
    intro ω
    unfold L
    rw [← sub_zero (∑ i, c i * y i ω), ← hC, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hLbound : ∀ ω, |L (fun i => y i ω)| ≤ 6 := by
    intro ω
    rw [hLsplit ω]
    calc |∑ i, c i * (y i ω - μv i)| ≤ ∑ i, |c i * (y i ω - μv i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (1956 + 7994), (1956 : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          calc |c i| * |y i ω - μv i| ≤ (1956 : ℝ)⁻¹ * 1 :=
                mul_le_mul (abs_c_le i) (hB i ω) (abs_nonneg _) (by norm_num)
            _ = (1956 : ℝ)⁻¹ := mul_one _
      _ ≤ 6 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  have hLym : Measurable (fun ω => L (fun i => y i ω)) := by
    simp only [L]
    exact Finset.measurable_sum _ fun i _ => ((hmeas i).const_mul _)
  have hintcomp : Integrable (fun ω => exp (l * L (fun i => y i ω) - ψ l)) P := by
    refine (integrable_const (exp (|l| * 6))).mono'
      (((hLym.const_mul l).sub measurable_const).exp).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have h1 : l * L (fun i => y i ω) ≤ |l| * 6 := by
      calc l * L (fun i => y i ω) ≤ |l * L (fun i => y i ω)| := le_abs_self _
        _ = |l| * |L (fun i => y i ω)| := abs_mul _ _
        _ ≤ |l| * 6 := mul_le_mul_of_nonneg_left (hLbound ω) (abs_nonneg _)
    have h2 := ψ_nonneg l
    linarith
  refine ⟨hintcomp, ?_⟩
  -- the tilted coordinates
  set Z : Fin (1956 + 7994) → Ω → ℝ := fun i ω => l * c i * y i ω with hZ
  have hZmeas : ∀ i, Measurable (Z i) := fun i => (hmeas i).const_mul _
  have hZind : iIndepFun Z P := by
    have h := hInd.comp (fun i (x : ℝ) => l * c i * x)
      (fun i => measurable_id.const_mul _)
    simpa [Function.comp_def] using h
  -- per-coordinate mgf bound
  have hcoord : ∀ i : Fin (1956 + 7994),
      mgf (Z i) P 1 ≤ exp (l * c i * μv i + φ (l * c i)) := by
    intro i
    have hξm : Measurable (fun ω => y i ω - μv i) := (hmeas i).sub measurable_const
    have hyint : Integrable (y i) P := by
      refine (integrable_const (|μv i| + 1)).mono' (hmeas i).aestronglyMeasurable ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      calc |y i ω| = |(y i ω - μv i) + μv i| := by rw [sub_add_cancel]
        _ ≤ |y i ω - μv i| + |μv i| := abs_add_le _ _
        _ ≤ |μv i| + 1 := by have := hB i ω; linarith
    have hξmean : ∫ ω, (y i ω - μv i) ∂P = 0 := by
      rw [integral_sub hyint (integrable_const _), integral_const]
      simp [hμv]
    have hkey := integral_exp_le P hξm (fun ω => hB i ω) hξmean (hV i) (habs i)
    have hmgf_eq : mgf (Z i) P 1
        = exp (l * c i * μv i) * ∫ ω, exp (l * c i * (y i ω - μv i)) ∂P := by
      rw [mgf, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show exp (1 * Z i ω) = exp (l * c i * μv i) * exp (l * c i * (y i ω - μv i))
      rw [← Real.exp_add, Real.exp_eq_exp]
      simp only [hZ]
      ring
    rw [hmgf_eq]
    calc exp (l * c i * μv i) * ∫ ω, exp (l * c i * (y i ω - μv i)) ∂P
        ≤ exp (l * c i * μv i) * exp (φ (l * c i)) :=
          mul_le_mul_of_nonneg_left hkey (exp_pos _).le
      _ = exp (l * c i * μv i + φ (l * c i)) := (Real.exp_add _ _).symm
  -- assemble via independence
  have hsum_eq : mgf (∑ i, Z i) P 1 = ∏ i, mgf (Z i) P 1 := hZind.mgf_sum hZmeas Finset.univ
  have hprod_le : ∏ i, mgf (Z i) P 1 ≤ ∏ i, exp (l * c i * μv i + φ (l * c i)) :=
    Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => hcoord i
  have hprod_eq : ∏ i, exp (l * c i * μv i + φ (l * c i))
      = exp (∑ i, (l * c i * μv i + φ (l * c i))) := (Real.exp_sum _ _).symm
  have hzero : ∑ i, (l * c i * μv i + φ (l * c i)) = ψ l := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i, l * c i * μv i = l * ∑ i, c i * μv i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hC, mul_zero, zero_add]
    rfl
  have hmgf_int : mgf (∑ i, Z i) P 1 = ∫ ω, exp (l * L (fun i => y i ω)) ∂P := by
    rw [mgf]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show exp (1 * (∑ i, Z i) ω) = exp (l * L (fun i => y i ω))
    rw [one_mul, Real.exp_eq_exp, Finset.sum_apply]
    unfold L
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hZ]; ring
  have hmain : ∫ ω, exp (l * L (fun i => y i ω)) ∂P ≤ exp (ψ l) := by
    rw [← hmgf_int]
    calc mgf (∑ i, Z i) P 1 = ∏ i, mgf (Z i) P 1 := hsum_eq
      _ ≤ ∏ i, exp (l * c i * μv i + φ (l * c i)) := hprod_le
      _ = exp (∑ i, (l * c i * μv i + φ (l * c i))) := hprod_eq
      _ = exp (ψ l) := by rw [hzero]
  have hfinal : ∫ ω, exp (l * L (fun i => y i ω) - ψ l) ∂P
      = exp (-ψ l) * ∫ ω, exp (l * L (fun i => y i ω)) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show exp (l * L (fun i => y i ω) - ψ l) = exp (-ψ l) * exp (l * L (fun i => y i ω))
    rw [← Real.exp_add, Real.exp_eq_exp]
    ring
  rw [hfinal]
  calc exp (-ψ l) * ∫ ω, exp (l * L (fun i => y i ω)) ∂P
      ≤ exp (-ψ l) * exp (ψ l) := mul_le_mul_of_nonneg_left hmain (exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ### Extracting the null constraint -/

lemma null_contrast {P : Measure Ω} {y : Fin (1956 + 7994) → Ω → ℝ}
    (hnull : Protocol.NullHolds post P y) :
    ∑ i, c i * (∫ ω, y i ω ∂P) = 0 := by
  have h : (![(-1 : ℝ), 1]) ⬝ᵥ olsEstimator (CleanRun.X 1956 7994)
      (fun i => ∫ ω, y i ω ∂P) = 0 := by
    have h0 := hnull
    unfold Protocol.NullHolds post CleanRun.twoGroupPosting olsEstimand meanVec at h0
    exact h0
  rw [contrast_eq] at h
  exact h

end ProposalAux

open ProposalAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The proposal: a mixture of exponential bets on the group-mean contrast. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := eFun
  nonneg := eFun_nonneg
  measurable := measurable_eFun
  valid := by
    intro P y hP hmeas hA hnull
    haveI := hP
    have hA' : iIndepFun y P ∧
        (∀ i ω, |y i ω - ∫ ω', y i ω' ∂P| ≤ CleanRun.B1 (1956 + 7994) i) ∧
        (∀ i, ∫ ω, (y i ω - ∫ ω', y i ω' ∂P) ^ 2 ∂P ≤ (CleanRun.sHalf (1956 + 7994) i) ^ 2) :=
      hA
    obtain ⟨hInd, hB', hV'⟩ := hA'
    have hB : ∀ i ω, |y i ω - ∫ ω', y i ω' ∂P| ≤ 1 := by
      intro i ω; simpa [CleanRun.B1] using hB' i ω
    have hV : ∀ i, ∫ ω, (y i ω - ∫ ω', y i ω' ∂P) ^ 2 ∂P ≤ 1 / 4 := by
      intro i
      have h := hV' i
      norm_num [CleanRun.sHalf] at h
      linarith
    have hC := null_contrast hnull
    have hcomp := fun k : Fin 5 =>
      comp_valid (lam k) (lam_abs_le k) P y hP hmeas hInd hB hV hC
    have heq : (fun ω => eFun (fun i => y i ω))
        = fun ω => ∑ k : Fin 5, w k * exp (lam k * L (fun i => y i ω) - ψ (lam k)) := by
      funext ω; rfl
    refine ⟨fun ω => eFun_nonneg _, ?_, ?_⟩
    · rw [heq]
      exact integrable_finsetSum _ fun k _ => ((hcomp k).1.const_mul _)
    · rw [heq, integral_finsetSum _ fun k _ => ((hcomp k).1.const_mul _)]
      calc ∑ k : Fin 5, ∫ ω, w k * exp (lam k * L (fun i => y i ω) - ψ (lam k)) ∂P
          = ∑ k : Fin 5, w k * ∫ ω, exp (lam k * L (fun i => y i ω) - ψ (lam k)) ∂P := by
            exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
        _ ≤ ∑ k : Fin 5, w k * 1 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hcomp k).2 (w_nonneg k)
        _ = 1 := by simp [w_sum]

#print axioms proposal
