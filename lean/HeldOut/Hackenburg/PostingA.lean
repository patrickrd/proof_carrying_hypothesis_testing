/-
Posting file for the clean protocol runs, condition a (no library).
Place at the project root as `Posting.lean`, next to `Statement.lean`. Do not modify.
-/
import Mathlib
import HeldOut.Statement

/-! ## The posting: `hackenburg_s2`

Dataset: Hackenburg et al. 2026 (arXiv:2604.09200), Study 2: petition signing (0/1).
Study: online participants were randomised to a short conversation with an AI that either
discussed an unrelated topic (control) or tried to persuade them to sign a real petition on a
political issue; the outcome is whether they signed.
Group 0 (control): `n0 = 1956` outcomes `Y₁, …, Y_{1956}`;
group 1 (persuasion): `n1 = 7994` outcomes `Y_{1957}, …, Y_{9950}`.
The scientist withholds the data.

Model: `E Yᵢ = μ₀` for `i` in group 0 and `E Yᵢ = μ₁` for `i` in group 1, i.e. `E Y = X β⋆` with
`β⋆ = (μ₀, μ₁)` and the two-indicator design `X = CleanRun.X 1956 7994`.

Null hypothesis `H₀ : μ₁ − μ₀ = 0` (the two group means are equal), i.e. `aᵀβ⋆ = v` with
`a = (−1, 1)`, `v = 0`.

Assumption class `𝒜 Ω`: the outcomes `Y₁, …, Y_{9950}` are independent, with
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

/-- The posting: `n0 = 1956` (control), `n1 = 7994` (persuasion), contrast `(−1, 1)`,
null value `0`. -/
def post : Protocol.Posting (1956 + 7994) 2 :=
  CleanRun.twoGroupPosting 1956 7994 (by norm_num) (by norm_num)

/-- The assumption class: independent outcomes with `|Yᵢ − E Yᵢ| ≤ 1` and `Var Yᵢ ≤ 1/4`. -/
def 𝒜 (Ω : Type*) [MeasurableSpace Ω] : Protocol.AssumptionClass Ω (1956 + 7994) :=
  CleanRun.boundedClass Ω (1956 + 7994)
