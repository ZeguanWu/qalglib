import QCertBench.CKSFOURIER.Defs

/-!
# CKSFOURIER: statement (frozen)

CKS (arXiv:1511.02306v2), checked on renders of pp. 4, 8, 11, 12, 14 and 15.

**Theorem 3** (p. 4): "The QLSP can be solved with `O(κ√log(κ/ε))` uses of a Hamiltonian simulation algorithm that
approximates `exp(−iAt)` for `t = O(κ log(κ/ε))` with precision `O(ε/(κ√log(κ/ε)))`." Its proof (p. 12): "We
implement `h(A)` using Corollary 10", with `α = O(κ√log(κ/ε))` and evolution times `O(κ log(κ/ε))`, and "by
Corollary 10, the number of uses of `P_B` is `O(α)`".

**Lemma 8** (p. 8): `U = Σ_i |i⟩⟨i| ⊗ Y^i` is implemented by the circuit that performs `c-Y^{2^j}` on the second
register controlled by the `j`-th qubit of the first register; "If the first register is in state `|i⟩`, the
operation performed on the second register is exactly `Y^i`, due to the binary encoding of the integer `i`."

Reading choices (`items/CKSFOURIER/ITEM.md`):
* **The simulation box is exact** (owner look). Theorem 3's "Hamiltonian simulation algorithm" is the box of
  Corollary 10's interface (rule 3): unitaries `U_i` on `t + s` qubits with `T_i(A)` as their `|0^t⟩` block
  (`IsBlockOf`), here `T_i(A) = i·sgn(k)e^{−iAt_i}`, selected by `U` (`IsSelectOn`), with call and inverse access.
  The printed precision clause is not claimed: p. 12 asserts the error propagation in one sentence (CKSFOURIER-1).
* **"Solves the QLSP"** (owner look) is Corollary 10's guarantee for Lemma 7's QSearch run (item QLSFROMAPPROX,
  frozen), not item QLSP's `Solves`: almost surely the run stops and leaves `±|0⟩|0⟩|x̃⟩` with `‖|x̃⟩ − |x⟩‖ ≤ ε`; the
  expected calls of `U` and `P_B` are at most `2 qsearchConst c · Cκ√log(κ/ε)` (of `V` twice that); and with
  probability at least `9/10` the run stops within `80 qsearchConst c · Cκ√log(κ/ε)` calls of each box.
* **The approximation** is item FOURIER1X's Lemma 11 at `ε/4` (Proposition 9's factor 4), reindexed over `(j, k ≠ 0)`
  (`Defs.lean`); the term `k = 0` is zero.
* Big-O is the constant `C`, chosen first.
* **Lemma 8** is claimed for an `n`-qubit index register and all `i < 2^n`; its gate count is not claimed
  (CKSFOURIER-2), nor the two-index form used for (52) (CKSFOURIER-3).
-/

namespace QCertBench.CKSFOURIER

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT Matrix MeasureTheory
open scoped ENNReal

noncomputable section

/-- **CKS Theorem 3**, for an exact simulation box (owner look; CKSFOURIER-1). There is a constant `C` such that for
every `1 < c < 2` (QSearch's parameter), `κ ≥ 1` and `0 < ε < 1/2` there are `J, K ≥ 1` and `Δ_y, Δ_z > 0` whose
evolution times are at most `Cκ log(κ/ε)` and whose coefficient sum `α` is at most `Cκ√log(κ/ε)`, and for which,
for every QLSP matrix `A`, unit `|b⟩` and boxes `U_i` (with block `T_i(A) = i·sgn(k)e^{−iAt_i}`), `U` (selecting
them), `V` (`V|0⟩ = prepState m α`) and `P_B` (`P_B|0⟩ = |b⟩`), Lemma 7's QSearch run (Corollary 10's algorithm)
solves the QLSP to precision `ε` with `O(κ√log(κ/ε))` expected calls of `U` and `P_B`, and within the budget
`80 qsearchConst c · Cκ√log(κ/ε)` with probability at least `9/10`. -/
def Theorem3.{v} : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ c : ℝ, 1 < c → c < 2 →
  ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 / 2 →
  ∃ (J K : ℕ) (Δy Δz : ℝ), 0 < J ∧ 0 < K ∧ 0 < Δy ∧ 0 < Δz ∧
    (∀ i < nTerms J K, |simTime K Δy Δz i| ≤ C * (κ * Real.log (κ / ε))) ∧
    (∑ i : Fin (nTerms J K), lcuCoeff K Δy Δz i) ≤ C * (κ * Real.sqrt (Real.log (κ / ε))) ∧
    ∀ (m t s : ℕ) (A : Op s) (hA : A.IsHermitian) (Us : Fin (nTerms J K) → Op (t + s))
      (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (b : State s),
      QLSP.IsQLSPMatrix κ A → ‖b‖ = 1 → 0 < m + (t + s) → nTerms J K ≤ 2 ^ m →
      (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) →
      (∀ i, IsBlockOf (Us i) (QLSFROMAPPROX.funOf hA (lcuTerm K Δy Δz i))) →
      PB ∈ unitaryGroup (Qubits s) ℂ → U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ →
      V ∈ unitaryGroup (Qubits m) ℂ →
      act V (ket 0) = prepState m (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) →
      IsSelectOn U Us → act PB (ket 0) = b →
      let α : Fin (nTerms J K) → ℝ := fun i => lcuCoeff K Δy Δz i
      let M : Op s := lcu α fun i => QLSFROMAPPROX.funOf hA (lcuTerm K Δy Δz i)
      let Aq := (progA m t s).eval (oracles PB U V)
      let χ := flagsZero m t s
      let xt : State s := QLSFROMAPPROX.unitOf (act M b)
      let target : State (m + (t + s)) := tensor (ket 0) (tensor (ket 0) xt)
      let L : ℝ := C * (κ * Real.sqrt (Real.log (κ / ε)))
      let B : ℝ := 80 * AAUNK.qsearchConst c * L
      ‖xt - QLSP.solState A b‖ ≤ ε ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (rounds : ℕ → Ω → AAUNK.Round (m + (t + s))), AAUNK.IsRun c Aq χ P rounds →
        (∀ᵐ ω ∂P, ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)) ∧
        ∫⁻ ω, totalUses rounds Box.U ω ∂P ≤ ENNReal.ofReal (2 * AAUNK.qsearchConst c * L) ∧
        ∫⁻ ω, totalUses rounds Box.PB ω ∂P ≤ ENNReal.ofReal (2 * AAUNK.qsearchConst c * L) ∧
        ∫⁻ ω, totalUses rounds Box.V ω ∂P ≤ ENNReal.ofReal (4 * AAUNK.qsearchConst c * L) ∧
        ENNReal.ofReal (9 / 10) ≤
          P {ω | totalUses rounds Box.PB ω ≤ ENNReal.ofReal B ∧ totalUses rounds Box.U ω ≤ ENNReal.ofReal B ∧
            totalUses rounds Box.V ω ≤ ENNReal.ofReal B ∧
            ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ outputState rounds PB U V ω = some (σ • target)}

/-- **CKS Lemma 8**, the identity (its gate count is not claimed, CKSFOURIER-2): for every unitary `Y` on `s` qubits,
the circuit of `c-Y^{2^j}`, `j < n`, is `Σ_{i<2^n} |i⟩⟨i| ⊗ Y^i`: on `|i⟩|φ⟩` it gives `|i⟩Y^i|φ⟩`. -/
def Lemma8 : Prop :=
  ∀ (n s : ℕ) (Y : Op s), Y ∈ unitaryGroup (Qubits s) ℂ →
    IsSelectOn (binaryCircuit n s Y) (fun i : Fin (2 ^ n) => Y ^ (i : ℕ))

/-- **The item's claims**: CKS Theorem 3 (exact simulation box) and Lemma 8's identity. -/
def Statement.{v} : Prop :=
  Theorem3.{v} ∧ Lemma8

end

end QCertBench.CKSFOURIER
