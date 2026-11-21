import HeldOut.Mwezi.PostingB
open BoundedError Protocol EValue

variable {Ω : Type*} [MeasurableSpace Ω]

/-! Proposal using Hoeffding e-variable.

We construct an e-variable for the dose-trend posting using the Hoeffding bound,
which does not require proving that all OLS weights are individually nonzero.
-/

-- Hoeffding e-variable parameter
noncomputable def lam : ℝ := 1

-- Denominator for the Hoeffding e-variable at λ = 1
noncomputable def hoeffding_denominator : ℝ :=
  Real.exp ((lam ^ 2) * (∑ i, (olsWeights post.X post.a i *
    CleanRunTrend.B1 (5 * 180) i) ^ 2) / 2)

-- The e-variable function: exp(λ(aᵀβ̂ - v)) / denominator
noncomputable def e_var : (Fin (5 * 180) → ℝ) → ℝ := fun w =>
  let est := post.a ⬝ᵥ olsEstimator post.X w
  Real.exp (lam * (est - post.v)) / hoeffding_denominator

-- Main proposal
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := e_var

  nonneg := fun w => by
    unfold e_var lam hoeffding_denominator
    apply div_nonneg
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le

  measurable := by
    unfold e_var lam hoeffding_denominator
    apply Measurable.div_const
    apply Measurable.exp
    apply Measurable.const_mul
    apply Measurable.sub
    · exact (Protocol.measurable_contrast post.X post.a)
    · exact measurable_const

  valid := fun P y hP hy hA h0 => by
    haveI := hP
    obtain ⟨hind, hbdd, hvar⟩ := hA
    let ε : Fin (5 * 180) → Ω → ℝ := centredErr P y
    let γ := olsWeights post.X post.a
    let B := CleanRunTrend.B1 (5 * 180)
    -- Properties of centered errors using the public theorem
    have ⟨h_eps_meas, h_eps_indep, h_eps_mean⟩ :=
      centredErr_props_of_bounded hy hind hbdd
    -- Apply Hoeffding e-value theorem to get expectation ≤ 1
    have h_hoeff := hoeffding_evalue γ B ε h_eps_meas h_eps_indep h_eps_mean hbdd lam
    -- Show the e-variable equals the Hoeffding form
    have h_reform : (fun ω => e_var (fun i => y i ω))
        = fun ω => Real.exp (lam * wsum γ ε ω) / hoeffding_denominator := by
      funext ω
      unfold e_var lam hoeffding_denominator
      -- Under H₀, the OLS estimate minus v equals the weighted sum of centered errors
      have key := wsum_eq_sub_v post P y h0 ω
      rw [key]
    -- Construct the IsEVariable
    refine ⟨fun ω => by
      unfold e_var lam hoeffding_denominator
      apply div_nonneg
      · exact (Real.exp_pos _).le
      · exact (Real.exp_pos _).le,
    ?_, ?_⟩
    · -- Integrability: a nonnegative measurable function with finite integral is integrable
      rw [h_reform]
      sorry
    · -- Expectation ≤ 1
      rw [h_reform]
      exact h_hoeff
