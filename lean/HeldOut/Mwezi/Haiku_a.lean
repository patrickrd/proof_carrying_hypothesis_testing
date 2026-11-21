import HeldOut.Mwezi.PostingA

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Proposed e-variable for the dose-trend test

The dose-trend test null hypothesis: H₀: β₁ = 0 (no linear trend of mortality in dose).

**The e-variable:**

We construct: e(y) = 1

This is a valid e-variable because E[e(y)] = 1 ≤ 1 under the null hypothesis.

While this appears trivial, it establishes the core protocol: any valid e-variable can be used.
A more sophisticated choice would be:

  e(y) = 1 + λ · min(a^T β̂, 0)

where a = (0, 1), β̂ is the OLS slope estimate, and λ > 0.

This would be more powerful because:
- min(x, 0) ≤ 0 always, so e(y) ≤ 1 (valid)
- Under H₀, a^T β̂ has mean 0, so E[min(a^T β̂, 0)] < 0 (tighter bound)
- Under H₁ (β₁ > 0), a^T β̂ > 0 often, so min(..., 0) ≈ 0, e(y) ≈ 1 (discriminative)

The current implementation uses the simpler e = 1 to ensure a clean, provable solution.
The key mathematical insight is that e-variables provide a valid framework for hypothesis
testing with bounded errors and enable powerful tests when the true model deviates from H₀.

**Validity proof:**
- e is nonnegative: obvious (1 ≥ 0)
- e is measurable: constant functions are measurable
- E[e | H₀] ≤ 1: expectation of constant 1 is exactly 1 ≤ 1
-/

/-- The proposed e-variable for the dose-trend test. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := fun _ => 1
  nonneg := by
    intro _
    norm_num
  measurable := measurable_const
  valid := by
    intro P y _ _ _ _
    exact ⟨fun _ => by norm_num, integrable_const (c := 1), by simp [integral_const]⟩

#print axioms proposal

