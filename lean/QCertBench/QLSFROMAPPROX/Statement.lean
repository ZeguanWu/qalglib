import QCertBench.QLSFROMAPPROX.Defs
import QCertBench.LCUNONUNIT.Statement
import QCertBench.QLSP.Model
import QCertBench.APPROXINV.Statement

/-!
# QLSFROMAPPROX: from an approximation of `f` to a state close to `f(A)|b⟩` (statement)

Item `QLSFROMAPPROX` (`items/QLSFROMAPPROX/ITEM.md`), library block `qlsfromapprox` (family CKS). This file states;
it proves nothing. `QCertBench.QLSFROMAPPROX.Main` states `statement : Statement`.

## Source

CKS, arXiv:1511.02306v2, §2.2, pp. 9–10 (rendered pages checked on 2026-11-14), in our words:

* **Proposition 9** (p. 9). For a Hermitian `C` with `‖C⁻¹‖ ≤ 1` ("the smallest eigenvalue of `C` in absolute value
  is at least 1") and `D` with `‖C − D‖ ≤ ε < 1/2`, the states `|x⟩ = C|ψ⟩/‖C|ψ⟩‖` and `|x̃⟩ = D|ψ⟩/‖D|ψ⟩‖` satisfy
  `‖|x⟩ − |x̃⟩‖ ≤ 4ε`. The proof: (12)–(15), the triangle inequality and `‖D|ψ⟩‖ ≥ 1 − ε` for `‖ψ‖ = 1`.
* **Corollary 10** (pp. 9–10). For a Hermitian `A` with eigenvalues in `D ⊆ ℝ`, `f : D → ℝ` with `|f(x)| ≥ 1` on
  `D` and `ε`-close to `∑_i α_iT_i` on `D` for some `ε ∈ (0, 1/2)`, `α_i > 0` and `T_i : D → ℂ`, unitaries `U_i`
  with (16), `U_i|0^t⟩|φ⟩ = |0^t⟩T_i(A)|φ⟩ + |Φ_i^⊥⟩` and `(|0^t⟩⟨0^t| ⊗ 1)|Φ_i^⊥⟩ = 0`, and an algorithm `P_B`
  that creates `|b⟩`: some quantum algorithm prepares a state `4ε`-close to `f(A)|b⟩/‖f(A)|b⟩‖`, succeeding with
  constant probability, with an expected `O(α/‖f(A)|b⟩‖) = O(α)` uses of `P_B`, `U` and `V` of (17), and outputs a
  bit that says whether it succeeded; "this algorithm can be modified to make `O(α)` uses of `P_B`, `U`, and `V` in
  the worst case". The proof: Lemma 7 for `M = ∑_i α_iT_i(A)`, Proposition 9 with `C = f(A)`, `D = M`;
  `‖f(A)|b⟩‖ ≥ 1`; and "since `α` is known, by running the algorithm (say) ten times longer than its expected running
  time, we obtain a bounded-error algorithm that makes `O(α)` uses … in the worst case".
* **The case `f(x) = 1/x`** (p. 10, after Corollary 10). On `D_κ = [−1, −1/κ] ∪ [1/κ, 1]`, `|f(x)| ≥ 1`; then
  `‖f(A)|b⟩‖⁻¹ ≤ 1`, so the number of uses is `O(α)`.

## The claims (reading choices in `ITEM.md`)

* `Prop9`: for operators on any finite-dimensional space; `‖C⁻¹‖ ≤ 1` as "`C` is invertible and
  `‖C⁻¹ψ‖ ≤ ‖ψ‖` for all `ψ`", `‖C − D‖ ≤ ε` as `‖(C − D)ψ‖ ≤ ε‖ψ‖` for all `ψ` (R2); every `ψ ≠ 0`.
* `Cor10`: the algorithm is Lemma 7's (item LCUNONUNIT, frozen): QSearch (item AAUNK) on `𝒜 = W(I ⊗ P_B)` with the
  flags as the good part, for every `1 < c < 2` fixed first, and every run of it. For `M = ∑_i α_iT_i(A)`:
  - `M|b⟩ ≠ 0` (Lemma 7's hypothesis, here proved), `‖f(A)|b⟩‖ ≥ 1`, and `‖|x̃⟩ − f(A)|b⟩/‖f(A)|b⟩‖‖ ≤ 4ε` for
    `|x̃⟩ = M|b⟩/‖M|b⟩‖`;
  - QSearch's programs are `attemptProg`, call by call;
  - almost surely the run stops and leaves `±|0^{m+t}⟩ ⊗ |x̃⟩` (R5: up to Lemma 7's global sign);
  - the expected calls of `P_B` and of `U` are at most `2 qsearchConst c · α/‖f(A)|b⟩‖`, those of `V` at most twice
    that (R6); with `‖f(A)|b⟩‖ ≥ 1` this is `O(α)`;
  - the worst-case sentence (R7, owner look): with probability at least `9/10` the run makes at most
    `B = 80 qsearchConst c · α` calls of each box and leaves `±|0^{m+t}⟩ ⊗ |x̃⟩`. `B` depends on `c` and `α` only,
    so it is fixed before the run; stopping at `B` and reporting failure gives the bounded-error algorithm.
* `InvCase`: for `κ ≥ 1`, `|1/x| ≥ 1` on `D_κ` (item APPROXINV's `domainD`); for every `A` with the QLSP promise
  (item QLSP's `IsQLSPMatrix`): its spectrum lies in `D_κ`, `f(A) = A⁻¹` for `f(x) = 1/x`, so the target state is
  QLSP's `solState A b`, and `‖A⁻¹|b⟩‖ ≥ 1` for unit `|b⟩` (R8).
-/

namespace QCertBench.QLSFROMAPPROX

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT Matrix MeasureTheory
open scoped ENNReal

noncomputable section

/-- **CKS Proposition 9**: for a Hermitian invertible `C` with `‖C⁻¹‖ ≤ 1` and `D` with `‖C − D‖ ≤ ε < 1/2`, the
normalized states `C|ψ⟩/‖C|ψ⟩‖` and `D|ψ⟩/‖D|ψ⟩‖` are within `4ε`, for every `ψ ≠ 0`. Operators on
`EuclideanSpace ℂ ι` for any finite `ι`, acting by `Matrix.toEuclideanCLM`; both operator-norm bounds stated
vector by vector (R2). -/
def Prop9 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C D : Matrix ι ι ℂ) (ε : ℝ),
    C.IsHermitian → IsUnit C →
    (∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C⁻¹ ψ‖ ≤ ‖ψ‖) →
    (∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (C - D) ψ‖ ≤ ε * ‖ψ‖) → ε < 1 / 2 →
    ∀ ψ : EuclideanSpace ℂ ι, ψ ≠ 0 →
      ‖unitOf (Matrix.toEuclideanCLM (𝕜 := ℂ) C ψ) - unitOf (Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ)‖ ≤
        4 * ε

/-- **CKS Corollary 10** with Lemma 7's algorithm (item LCUNONUNIT): QSearch (item AAUNK) with `𝒜 = W(I ⊗ P_B)` and
the flags as the good part. Fix `1 < c < 2`, which fixes QSearch and the constant `qsearchConst c`. For all sizes,
a Hermitian `A` with spectrum in `Dom`, `f` with `|f| ≥ 1` on `Dom`, `ε ∈ (0, 1/2)`, `α_i > 0` and `T_i` with
`|f(x) − ∑_i α_iT_i(x)| ≤ ε` on `Dom`, unitaries `U_i` with block `T_i(A)` (16), and unitary boxes `P_B`, `U`, `V`
as in Lemma 7 with `P_B|0⟩ = |b⟩`: with `M = ∑_i α_iT_i(A)` and `|x̃⟩ = M|b⟩/‖M|b⟩‖`,
* `M|b⟩ ≠ 0`, `‖f(A)|b⟩‖ ≥ 1` and `‖|x̃⟩ − f(A)|b⟩/‖f(A)|b⟩‖‖ ≤ 4ε`;
* QSearch's programs are `attemptProg`;
* for every run: almost surely it stops and leaves `±|0^{m+t}⟩ ⊗ |x̃⟩`; the expected calls of `P_B` and `U` are at
  most `2 qsearchConst c · α/‖f(A)|b⟩‖`, those of `V` at most `4 qsearchConst c · α/‖f(A)|b⟩‖`; and with
  probability at least `9/10` the run makes at most `B = 80 qsearchConst c · α` calls of each box and leaves
  `±|0^{m+t}⟩ ⊗ |x̃⟩` (the worst-case sentence, R7). -/
def Cor10.{v} : Prop :=
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ (K m t s : ℕ) (α : Fin K → ℝ) (Tf : Fin K → ℝ → ℂ) (f : ℝ → ℝ) (Dom : Set ℝ) (ε : ℝ)
    (A : Op s) (hA : A.IsHermitian) (Us : Fin K → Op (t + s)),
    0 < m + (t + s) → K ≤ 2 ^ m → (∀ i, 0 < α i) →
    spectrum ℝ A ⊆ Dom → (∀ x ∈ Dom, 1 ≤ |f x|) → 0 < ε → ε < 1 / 2 →
    (∀ x ∈ Dom, ‖(f x : ℂ) - ∑ i, (α i : ℂ) * Tf i x‖ ≤ ε) →
    (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) → (∀ i, IsBlockOf (Us i) (funOf hA (Tf i))) →
  ∀ (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (b : State s),
    PB ∈ unitaryGroup (Qubits s) ℂ → U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ →
    V ∈ unitaryGroup (Qubits m) ℂ → act V (ket 0) = prepState m α → IsSelectOn U Us →
    act PB (ket 0) = b →
    let F : Op s := funOf hA fun x => (f x : ℂ)
    let M : Op s := lcu α fun i => funOf hA (Tf i)
    let Aq := (progA m t s).eval (oracles PB U V)
    let χ := flagsZero m t s
    let xt : State s := unitOf (act M b)
    let target : State (m + (t + s)) := tensor (ket 0) (tensor (ket 0) xt)
    let B : ℝ := 80 * AAUNK.qsearchConst c * normOne α
    act M b ≠ 0 ∧ 1 ≤ ‖act F b‖ ∧ ‖xt - unitOf (act F b)‖ ≤ 4 * ε ∧
    (∀ j, (attemptProg m t s j).run (oracles PB U V) (ket 0) = AAUNK.attemptState Aq χ j) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (rounds : ℕ → Ω → AAUNK.Round (m + (t + s))), AAUNK.IsRun c Aq χ P rounds →
      (∀ᵐ ω ∂P, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)) ∧
      ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤
        ENNReal.ofReal (2 * AAUNK.qsearchConst c * (normOne α / ‖act F b‖)) ∧
      ∫⁻ ω, totalUses rounds Box.U ω ∂P ≤
        ENNReal.ofReal (2 * AAUNK.qsearchConst c * (normOne α / ‖act F b‖)) ∧
      ∫⁻ ω, totalUses rounds Box.V ω ∂P ≤
        ENNReal.ofReal (4 * AAUNK.qsearchConst c * (normOne α / ‖act F b‖)) ∧
      ENNReal.ofReal (9 / 10) ≤
        P {ω | totalUses rounds Box.PB ω ≤ ENNReal.ofReal B ∧ totalUses rounds Box.U ω ≤ ENNReal.ofReal B ∧
          totalUses rounds Box.V ω ≤ ENNReal.ofReal B ∧
          ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)}

/-- **CKS p. 10, the case `f(x) = 1/x`**: for `κ ≥ 1`, `|1/x| ≥ 1` on `D_κ`; and for every `A` with the QLSP
promise, its spectrum lies in `D_κ`, `f(A) = A⁻¹` (so `f(A)|b⟩/‖f(A)|b⟩‖` is QLSP's `solState A b`), and
`‖A⁻¹|b⟩‖ ≥ 1` for every unit `|b⟩` (the printed `‖f(A)|b⟩‖⁻¹ ≤ 1`, R8). -/
def InvCase : Prop :=
  ∀ κ : ℝ, 1 ≤ κ →
    (∀ x ∈ APPROXINV.domainD κ, 1 ≤ |1 / x|) ∧
    ∀ (s : ℕ) (A : Op s) (hA : A.IsHermitian), QLSP.IsQLSPMatrix κ A →
      spectrum ℝ A ⊆ APPROXINV.domainD κ ∧
      funOf hA (fun x => ((1 / x : ℝ) : ℂ)) = A⁻¹ ∧
      (∀ b : State s, unitOf (act (funOf hA fun x => ((1 / x : ℝ) : ℂ)) b) = QLSP.solState A b) ∧
      ∀ b : State s, ‖b‖ = 1 → 1 ≤ ‖act A⁻¹ b‖

/-- **The item's claims**: Proposition 9, Corollary 10 and the case `f(x) = 1/x`. -/
def Statement.{v} : Prop :=
  Prop9 ∧ Cor10.{v} ∧ InvCase

end

end QCertBench.QLSFROMAPPROX
