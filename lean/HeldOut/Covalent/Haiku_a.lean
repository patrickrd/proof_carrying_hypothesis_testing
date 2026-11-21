import HeldOut.Covalent.PostingA

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def proposal : Protocol.Bet post (𝒜 Ω) where
  e := fun _ => 1
  nonneg := fun _ => by norm_num
  measurable := measurable_const
  valid := fun P y hP _ _ _ => {
    nonneg := fun _ => by norm_num
    integrable := MeasureTheory.integrable_const 1
    expect_le_one := by
      have h1 : ∫ ω, (1 : ℝ) ∂P = (P Set.univ).toReal := by
        simp [MeasureTheory.integral_const]
      rw [h1]
      simp
  }

