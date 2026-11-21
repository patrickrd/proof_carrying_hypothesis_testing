/-
Copyright (c) 2026 Patrick Rubin-Delanchy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Rubin-Delanchy, Andrew Jones
AI-generated (see the top-level README); not audited by the authors.
-/
import Ols.Posting
import Ols.Verify

/-!
# Mwezi: dose response

The scientist's posting (7-day mortality of flies at doses `0, 0.1, 0.5, 1, 2`, `180` flies per
dose; `H₀`: slope zero; independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`), followed by
a proposal: the average over `±λⱼ` of the two-point e-variables, `λ = 40, 160, 640, 1280`.
-/

open PCHT

noncomputable def posting : Posting where
  design      := Design.doseResponse ![0, 1/10, 1/2, 1, 2] 180
  contrast    := ![0, 1]
  nullValue   := 0
  assumptions := Assumptions.independentBounded (errorBound := 1) (sdBound := 1/2)

noncomputable def proposal : EVariable posting :=
  EVariable.twoPointGrid posting ![40, 160, 640, 1280]

#verify proposal
