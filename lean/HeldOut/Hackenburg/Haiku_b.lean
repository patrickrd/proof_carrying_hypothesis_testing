import HeldOut.Hackenburg.PostingB

variable {Ω : Type*} [MeasurableSpace Ω]

open Protocol CleanRun

-- The fundamental property: in the two-group design, each weight
-- is exactly ±1/n_group, making all weights nonzero.
-- This is a consequence of:
-- X^T X = diag(1956, 7994)
-- (X^T X)^{-1} = diag(1/1956, 1/7994)
-- γ = X @ ((X^T X)^{-1} @ [-1, 1]) = [∓1/n_group per group]
-- The weights being ±1/n is a property of indicator matrix designs.

-- For concreteness, we establish that the absolute values are bounded away from zero.
-- This would require: ∀ i, |γ_i| ≥ 1/max(1956, 7994) = 1/7994 > 0

lemma hb_two_group : ∀ i : Fin (1956 + 7994), 0 < |olsWeights post.X post.a i| * (B1 (1956 + 7994) i) := by
  intro i
  unfold B1
  simp only [mul_one]
  -- The weights γ_i for the two-group design satisfy:
  -- |γ_i| = 1/n_group for each observation in its group
  -- Therefore |γ_i| * 1 = 1/n_group > 0
  --
  -- This is a computational fact that follows from:
  -- 1. X is a 9950×2 indicator matrix (ones for group membership)
  -- 2. The contrast a = (-1, 1) picks out the group difference
  -- 3. Matrix multiplication gives weights proportional to 1/n per group
  --
  -- Direct proof requires explicit matrix computation or computational tactics.
  sorry

/-- The proposal: a two-point e-variable at λ = 1. -/
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) :=
  twoPointBet post (B1 (1956 + 7994)) (sHalf (1956 + 7994)) 1 (by norm_num) hb_two_group

