import QCertBench.SSOQLSP.Model
import QCertBench.TRACEDIST.Model

/-!
# SSOQLSP: the two QLSP algorithms of SSO19, error (2) and evolution times (9), (12) (statement)

Item `SSOQLSP` (`items/SSOQLSP/ITEM.md`), library block `ssoqlsp` (wave 10), the target of family `SSOQLSP`. The
definitions are in `QCertBench.SSOQLSP.Model`, whose header quotes the source and records the model. This file states;
it proves nothing. `QCertBench.SSOQLSP.Main` proves `statement : Statement`.

## What is stated (each point is a reading choice in `ITEM.md`)

`Statement := ProgramFacts ∧ Steps ∧ Algorithm1 ∧ Algorithm2 ∧ Algorithm1Pos ∧ Algorithm2Pos`.
* `ProgramFacts` (block (C), for every program of the model): the output, the average of `U|ψ₀⟩⟨ψ₀|U†` over the
  independent uniform times, equals `R_q ∘ ⋯ ∘ R_1(|ψ₀⟩⟨ψ₀|)` for item `RANDDEPHASE`'s random-time maps
  `R_j = R_{H_j,τ_j}` (item `RMWEAK`'s `state`) and is a density operator; the expected total evolution time is
  `∑_j τ_j/2`; almost every run has every `t^j ∈ [0, τ_j]`, and every such run has total time at most twice the
  expected one.
* `Steps`, Eq. (8) with explicit constants (issue SSO-4): `1 − |⟨x(s^{j−1})|x(s^j)⟩|² ≤ δ²` for `j = 1, …, q`, for the
  general family and the `A > 0` family, and `δ² ≤ ε/(4q)`.
* `Algorithm1`, `Algorithm2` (general `A`, the QLSP promise, issue SSO-11) and `Algorithm1Pos`, `Algorithm2Pos`
  (`A > 0`, issue SSO-14), each for every `κ ≥ 1`, `0 < ε < 1`, unit `b`:
  - the program is one of the model (Hermitian Hamiltonians of norm at most `1`, positive time bounds) and starts in
    `|x(0)⟩`, resp. `|0⟩|x(0)⟩` (issue SSO-10);
  - Eq. (2): the output `ρ_x`, the ancillas discarded, has `½‖ρ_x − |x⟩⟨x|‖₁ ≤ ε`;
  - Eqs. (9), (12): the expected total evolution time is SSO19's `T = ∑_j ⟨t^j⟩` (item `SSOTIME`'s `T1`, resp. `T2`)
    and is at most `200κ² log(12κ)/ε`, resp. `200κ log(12κ)/ε` (the constant and `log(12κ)` are item `SSOTIME`'s,
    issue SSO-4);
  - p. 3: almost every run evolves for a total time at most `2T`.

**Not stated** (reasons in `ITEM.md`): the gate-based implementation and its query and gate counts (layers 2 and 2b,
wave 11), the optimality remark (it rests on HHL09's lower bound; out of the job's scope), the numerics (Fig. 1) and
the discussion. The proof's internal error budget (a smaller multiple of `ε`) is not part of the claims.

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOQLSP

open Matrix MeasureTheory QCertBench.CIRCUIT
open QCertBench.DENSITY (ketbra IsDensity)
open QCertBench.TRACEDIST (traceDist)
open QCertBench.SSOHAM (xs xpos qSteps delta sGrid)
open QCertBench.LTQLSP (IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped InnerProductSpace

noncomputable section

/-- **The model's semantics and cost, for every program** (block (C); BKS09 §II B; SSO19 p. 3): for a program whose
Hamiltonians `H_1, …, H_q` are Hermitian, whose time bounds `τ_1, …, τ_q` are positive and whose start `ψ₀` is a unit
vector,
* the output `E_t[U|ψ₀⟩⟨ψ₀|U†]` equals `R_q ∘ ⋯ ∘ R_1(|ψ₀⟩⟨ψ₀|)` with item `RANDDEPHASE`'s random-time maps
  `R_j(ρ) = τ_j⁻¹ ∫₀^{τ_j} e^{−itH_j} ρ e^{itH_j} dt` (item `RMWEAK`'s `state`), and it is a density operator;
* the expected total evolution time is `∑_{j=1}^q τ_j/2`;
* almost every run has `t^j ∈ [0, τ_j]` for every `j`, and every such run evolves for a total time at most twice the
  expected one. -/
def ProgramFacts : Prop :=
  ∀ (N : ℕ) (P : RMProg N),
    (∀ j ∈ Finset.Icc 1 P.q, (P.ham j).IsHermitian ∧ 0 < P.tmax j) → ‖P.init‖ = 1 →
      P.output = RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (P.ham j) (P.tmax j) ρ) P.init P.q ∧
      IsDensity P.output ∧
      P.expectedTime = ∑ j ∈ Finset.Icc 1 P.q, P.tmax j / 2 ∧
      (∀ᵐ t ∂P.law, ∀ j : Finset.Icc 1 P.q, t j ∈ Set.Icc 0 (P.tmax j)) ∧
      ∀ t : Finset.Icc 1 P.q → ℝ, (∀ j : Finset.Icc 1 P.q, t j ∈ Set.Icc 0 (P.tmax j)) →
        P.runTime t ≤ 2 * P.expectedTime

/-- **Eq. (8)** (p. 3) with explicit constants (issue SSO-4): for `κ ≥ 1`, `0 < ε < 1` and a unit `b`, the grid of
item `SSOHAM` has `δ² ≤ ε/(4q)`, and consecutive eigenpath states satisfy `1 − |⟨x(s^{j−1})|x(s^j)⟩|² ≤ δ²` for
`j = 1, …, q`: for the general family under the QLSP promise, and for the `A > 0` family. -/
def Steps : Prop :=
  ∀ (n : ℕ) (κ ε : ℝ) (A : Op n) (b : State n), 1 ≤ κ → 0 < ε → ε < 1 → ‖b‖ = 1 →
    delta κ ε ^ 2 ≤ ε / (4 * (qSteps κ ε : ℝ)) ∧
    (IsQLSPMatrix κ A → ∀ j ∈ Finset.Icc 1 (qSteps κ ε),
      1 - ‖⟪xs A b (sGrid κ ε (j - 1)), xs A b (sGrid κ ε j)⟫_ℂ‖ ^ 2 ≤ delta κ ε ^ 2) ∧
    (IsPDQLSPMatrix κ A → ∀ j ∈ Finset.Icc 1 (qSteps κ ε),
      1 - ‖⟪xpos A b (sGrid κ ε (j - 1)), xpos A b (sGrid κ ε j)⟫_ℂ‖ ^ 2 ≤ delta κ ε ^ 2)

/-- **Algorithm 1** (p. 3; Eqs. (2), (9)): for `A` with the QLSP promise (issue SSO-11), a unit `b` and `0 < ε < 1`,
the program `alg1` is one of the model and starts in `|x(0)⟩`; its output `ρ_x`, the ancilla discarded, satisfies
`½‖ρ_x − |x⟩⟨x|‖₁ ≤ ε`; its expected total evolution time is SSO19's `T = ∑_j ⟨t^j⟩` and is at most
`200κ² log(12κ)/ε`; and almost every run evolves for a total time at most `2T`. -/
def Algorithm1 : Prop :=
  ∀ (n : ℕ) (κ ε : ℝ) (A : Op n) (b : State n), IsQLSPMatrix κ A → ‖b‖ = 1 → 0 < ε → ε < 1 →
    (alg1 κ ε A b).WellFormed ∧
    (alg1 κ ε A b).init = xs A b 0 ∧
    traceDist (out1 κ ε A b) (ketbra (solState A b)) ≤ ε ∧
    (alg1 κ ε A b).expectedTime = SSOTIME.T1 κ (qSteps κ ε) ∧
    (alg1 κ ε A b).expectedTime ≤ 200 * κ ^ 2 * Real.log (12 * κ) / ε ∧
    ∀ᵐ t ∂(alg1 κ ε A b).law, (alg1 κ ε A b).runTime t ≤ 2 * (alg1 κ ε A b).expectedTime

/-- **Algorithm 2** (p. 3; Eqs. (2), (12)): for `A` with the QLSP promise, a unit `b` and `0 < ε < 1`, the program
`alg2` is one of the model and starts in `|0⟩|x(0)⟩`; its output `ρ_x`, the two ancillas discarded, satisfies
`½‖ρ_x − |x⟩⟨x|‖₁ ≤ ε`; its expected total evolution time is SSO19's `T = ∑_j ⟨t^j⟩` and is at most
`200κ log(12κ)/ε`; and almost every run evolves for a total time at most `2T`. -/
def Algorithm2 : Prop :=
  ∀ (n : ℕ) (κ ε : ℝ) (A : Op n) (b : State n), IsQLSPMatrix κ A → ‖b‖ = 1 → 0 < ε → ε < 1 →
    (alg2 κ ε A b).WellFormed ∧
    (alg2 κ ε A b).init = tensor (ket (0 : Qubits 1)) (xs A b 0) ∧
    traceDist (out2 κ ε A b) (ketbra (solState A b)) ≤ ε ∧
    (alg2 κ ε A b).expectedTime = SSOTIME.T2 κ (qSteps κ ε) ∧
    (alg2 κ ε A b).expectedTime ≤ 200 * κ * Real.log (12 * κ) / ε ∧
    ∀ᵐ t ∂(alg2 κ ε A b).law, (alg2 κ ε A b).runTime t ≤ 2 * (alg2 κ ε A b).expectedTime

/-- **Algorithm 1 for `A > 0`** (Supp. p. 8, issue SSO-14): for `A` with every eigenvalue in `[1/κ, 1]`, a unit `b`
and `0 < ε < 1`, the program `alg1pos` (no ancilla) is one of the model and starts in `|x(0)⟩ = |b⟩`; its output
satisfies `½‖ρ_x − |x⟩⟨x|‖₁ ≤ ε`; its expected total evolution time is `T₁` and at most `200κ² log(12κ)/ε`; and almost
every run evolves for a total time at most `2T₁`. -/
def Algorithm1Pos : Prop :=
  ∀ (n : ℕ) (κ ε : ℝ) (A : Op n) (b : State n), IsPDQLSPMatrix κ A → ‖b‖ = 1 → 0 < ε → ε < 1 →
    (alg1pos κ ε A b).WellFormed ∧
    (alg1pos κ ε A b).init = xpos A b 0 ∧
    traceDist (out1pos κ ε A b) (ketbra (solState A b)) ≤ ε ∧
    (alg1pos κ ε A b).expectedTime = SSOTIME.T1 κ (qSteps κ ε) ∧
    (alg1pos κ ε A b).expectedTime ≤ 200 * κ ^ 2 * Real.log (12 * κ) / ε ∧
    ∀ᵐ t ∂(alg1pos κ ε A b).law, (alg1pos κ ε A b).runTime t ≤ 2 * (alg1pos κ ε A b).expectedTime

/-- **Algorithm 2 for `A > 0`** (Supp. p. 8, issue SSO-14): for `A` with every eigenvalue in `[1/κ, 1]`, a unit `b`
and `0 < ε < 1`, the program `alg2pos` (one ancilla) is one of the model and starts in `|0⟩|x(0)⟩ = |0⟩|b⟩`; its output,
the ancilla discarded, satisfies `½‖ρ_x − |x⟩⟨x|‖₁ ≤ ε`; its expected total evolution time is `T₂` and at most
`200κ log(12κ)/ε`; and almost every run evolves for a total time at most `2T₂`. -/
def Algorithm2Pos : Prop :=
  ∀ (n : ℕ) (κ ε : ℝ) (A : Op n) (b : State n), IsPDQLSPMatrix κ A → ‖b‖ = 1 → 0 < ε → ε < 1 →
    (alg2pos κ ε A b).WellFormed ∧
    (alg2pos κ ε A b).init = tensor (ket (0 : Qubits 1)) (xpos A b 0) ∧
    traceDist (out2pos κ ε A b) (ketbra (solState A b)) ≤ ε ∧
    (alg2pos κ ε A b).expectedTime = SSOTIME.T2 κ (qSteps κ ε) ∧
    (alg2pos κ ε A b).expectedTime ≤ 200 * κ * Real.log (12 * κ) / ε ∧
    ∀ᵐ t ∂(alg2pos κ ε A b).law, (alg2pos κ ε A b).runTime t ≤ 2 * (alg2pos κ ε A b).expectedTime

/-- The statement of item `SSOQLSP` (library block `ssoqlsp`, the target of family `SSOQLSP`). -/
def Statement : Prop :=
  ProgramFacts ∧ Steps ∧ Algorithm1 ∧ Algorithm2 ∧ Algorithm1Pos ∧ Algorithm2Pos

end

end QCertBench.SSOQLSP
