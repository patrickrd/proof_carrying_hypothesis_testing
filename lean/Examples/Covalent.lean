/-
Copyright (c) 2026 Patrick Rubin-Delanchy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Rubin-Delanchy, Andrew Jones
AI-generated (see the top-level README); not audited by the authors.
-/
import Ols.Posting
import Ols.Verify

/-!
# COVALENT: two groups

The scientist's posting (first-pass intubation success, direct laryngoscopy `n0 = 799` versus
video laryngoscopy `n1 = 812`; `H₀`: equal group means; independent outcomes with
`|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`), followed by a proposal: the average over `±λⱼ` of the
two-point e-variables, `λ = 30, 60, 120, 240`.
-/

open PCHT

def posting : Posting where
  design      := Design.twoGroups 799 812
  contrast    := ![-1, 1]
  nullValue   := 0
  assumptions := Assumptions.independentBounded (errorBound := 1) (sdBound := 1/2)

def lambdas : Fin 4 → ℝ := ![30, 60, 120, 240]

noncomputable def proposal : EVariable posting := EVariable.twoPointGrid posting lambdas

#verify proposal
