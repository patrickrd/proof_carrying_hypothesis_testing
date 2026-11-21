/-
Posting file for the clean protocol runs, condition (a) (no library).
Place at the project root as `Posting.lean`, next to `Statement.lean`. Do not modify.
-/
import Mathlib
import HeldOut.Statement

/-! ## The posting: `covalent`

Dataset: COVALENT trial (JAMA Network Open, 3 Aug 2026): first-pass success (0/1).
Study: patients undergoing perioperative tracheal intubation were randomised to direct
laryngoscopy or hyperangulated video laryngoscopy; the outcome is whether the first attempt
succeeded.
Group 0 (direct): `n0 = 799` outcomes `Y₁, …, Y_{799}`;
group 1 (video): `n1 = 812` outcomes `Y_{800}, …, Y_{1611}`.
The scientist withholds the data.

Model: `E Yᵢ = μ₀` for `i` in group 0 and `E Yᵢ = μ₁` for `i` in group 1, i.e. `E Y = X β⋆` with
`β⋆ = (μ₀, μ₁)` and the two-indicator design `X = CleanRun.X 799 812`.

Null hypothesis `H₀ : μ₁ − μ₀ = 0` (the two group means are equal), i.e. `aᵀβ⋆ = v` with
`a = (−1, 1)`, `v = 0`.

Assumption class `𝒜 Ω`: the outcomes `Y₁, …, Y_{1611}` are independent, with
`|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4` for every `i` (`Protocol.boundedErrorClass` with
`Bᵢ = 1`, `sᵢ = 1/2`; satisfied by any outcome taking values in `[0, 1]`).

The AI's deliverable, in `Proposal.lean`, is a bet for this posting over an arbitrary
probability space `Ω`:
```
import Posting
variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def proposal : Protocol.Bet post (𝒜 Ω) := ...
```
-/

/-- The posting: `n0 = 799` (direct), `n1 = 812` (video), contrast `(−1, 1)`,
null value `0`. -/
def post : Protocol.Posting (799 + 812) 2 :=
  CleanRun.twoGroupPosting 799 812 (by norm_num) (by norm_num)

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def 𝒜 (Ω : Type*) [MeasurableSpace Ω] : Protocol.AssumptionClass Ω (799 + 812) :=
  CleanRun.boundedClass Ω (799 + 812)
