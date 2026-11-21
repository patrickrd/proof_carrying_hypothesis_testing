/-
Copyright (c) 2026 Patrick Rubin-Delanchy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Rubin-Delanchy, Andrew Jones
AI-generated (see the top-level README); not audited by the authors.
-/
import Lean
import Ols.Posting

/-!
# `#verify`

`#verify proposal` checks that `proposal : PCHT.EVariable post` for some posting `post`, and that
its proof rests on the standard axioms of Mathlib alone (`propext`, `Classical.choice`,
`Quot.sound`); it answers `ACCEPTED: standard axioms only.` or `REJECTED`, with the reason.
-/

open Lean Elab Command Meta

namespace PCHT

/-- The standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#verify " id:ident : command => do
  let names ← liftCoreM <| realizeGlobalConstWithInfos id
  let some c := names[0]? | throwError "REJECTED: `{id}` is not a constant."
  let env ← getEnv
  let some ci := env.find? c | throwError "REJECTED: `{id}` is not a constant."
  let ok ← liftTermElabM do
    let ty ← whnfR ci.type
    return ty.getAppFn.constName? == some ``PCHT.EVariable && ty.getAppNumArgs == 1
  if !ok then
    logError m!"REJECTED: `{c}` is not of type `EVariable post` for a posting `post`."
    return
  let axioms ← liftCoreM <| collectAxioms c
  if axioms.contains ``sorryAx then
    logError m!"REJECTED: the proof contains `sorry`."
  else
    let extra := axioms.filter fun a => !standardAxioms.contains a
    if extra.isEmpty then
      logInfo m!"ACCEPTED: standard axioms only."
    else
      logError m!"REJECTED: non-standard axioms {extra.toList}."

end PCHT
