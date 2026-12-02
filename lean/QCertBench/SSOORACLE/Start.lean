import QCertBench.SSOORACLE.Statement
import QCertBench.AA.Reflect0
import QCertBench.ONEBITTELE.Basic
import QCertBench.LTQLSP.Spectral
import QCertBench.DENSITY.Basic

/-!
# SSOORACLE: the start program (claim `StartProgram`)

`SP = [X on wire 1, H on wire 1, U_b on wires 2, …, n + 1]` on the system `a₁R₁R₂q₃q₄`: from `|0⟩` it
prepares `|0⟩|−⟩|b⟩|0̃⟩` (`H X|0⟩ = H|1⟩ = |−⟩`), with one call of `U_b` and two gates, each on one qubit.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n p : ℕ}

/-- Wire `1` of the system (the register `R₁` that carries `|−⟩`). -/
def wMinus (n : ℕ) : Fin 1 ↪ Fin (sys n) :=
  ((Fin.castAddEmb n).trans (Fin.natAddEmb 1)).trans (Fin.castAddEmb (SSOLCU.L n))

/-- Wires `2, …, n + 1` of the system (the register `R₂` that carries `|b⟩`). -/
def wB (n : ℕ) : Fin n ↪ Fin (sys n) :=
  ((Fin.natAddEmb 1).trans (Fin.natAddEmb 1)).trans (Fin.castAddEmb (SSOLCU.L n))

/-- **The start program**: `X` and `H` on wire `1`, then `U_b` on wires `2, …, n + 1`. -/
def startProg (n p : ℕ) : Program Box (size n p) access (sys n) :=
  [⟨Sum.inl Gate.X, wMinus n⟩, ⟨Sum.inl Gate.H, wMinus n⟩, ⟨Sum.inr ⟨Box.ub, BoxSym.fwd⟩, wB n⟩]

lemma embed_wMinus (G : Op 1) :
    embed (wMinus n) G = kron (kron (1 : Op 1) (kron G (1 : Op n))) (1 : Op (SSOLCU.L n)) := by
  rw [wMinus, embed_trans_castAdd, embed_trans_natAdd, DENSITY.embed_castAddEmb_eq_kron]
  rfl

lemma embed_wB (U : Op n) :
    embed (wB n) U = kron (kron (1 : Op 1) (kron (1 : Op 1) U)) (1 : Op (SSOLCU.L n)) := by
  rw [wB, embed_trans_castAdd, embed_trans_natAdd, DENSITY.embed_natAddEmb_eq_kron]
  rfl

/-- The identity acts as the identity. -/
lemma act_one_apply {k : ℕ} (v : State k) : act (1 : Op k) v = v := by
  rw [act_one]
  rfl

lemma ket0_tensor {a b : ℕ} : ket (0 : Qubits (a + b)) = tensor (ket (0 : Qubits a)) (ket (0 : Qubits b)) := by
  rw [tensor_ket]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

lemma eval_startProg (O : ∀ i, Op (size n p i)) :
    Program.eval O (startProg n p) =
      embed (wB n) (O .ub) * embed (wMinus n) Gate.H.mat * embed (wMinus n) Gate.X.mat := by
  show Circuit.eval _ _ = _
  rw [startProg, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons]
  show 1 * _ * _ * _ = _
  rw [one_mul]
  rfl

lemma act_start_kron (U : Op n) (b : State n) (hb : act U (ket 0) = b) :
    act (kron (kron (1 : Op 1) (kron (1 : Op 1) U)) (1 : Op (SSOLCU.L n)))
        (act (kron (kron (1 : Op 1) (kron Gate.H.mat (1 : Op n))) (1 : Op (SSOLCU.L n)))
          (act (kron (kron (1 : Op 1) (kron Gate.X.mat (1 : Op n))) (1 : Op (SSOLCU.L n))) (ket 0))) =
      tensor (tensor (ket 0 : State 1) (tensor ONEBITTELE.minus b)) (SSOLCU.zt n) := by
  have hXH : act Gate.H.mat (act Gate.X.mat (ket (0 : Qubits 1))) = ONEBITTELE.minus := by
    rw [AA.act_X_ket]
    exact ONEBITTELE.hadamard_ket1
  rw [ket0_tensor (a := 1 + (1 + n)) (b := SSOLCU.L n), ket0_tensor (a := 1) (b := 1 + n),
    ket0_tensor (a := 1) (b := n)]
  simp only [LTQLSP.act_kron, act_one_apply]
  rw [hXH, hb]
  rfl

theorem act_startProg (O : ∀ i, Op (size n p i)) (b : State n) (hb : act (O .ub) (ket 0) = b) :
    act (Program.eval O (startProg n p)) (ket 0) =
      tensor (tensor (ket 0 : State 1) (tensor ONEBITTELE.minus b)) (SSOLCU.zt n) := by
  have hB : embed (wB n) (O .ub) =
      kron (kron (1 : Op 1) (@kron 1 n (1 : Op 1) (O .ub))) (1 : Op (SSOLCU.L n)) :=
    embed_wB (O .ub)
  rw [eval_startProg, AA.act_mul_apply, AA.act_mul_apply, embed_wMinus, embed_wMinus, hB]
  exact act_start_kron (O .ub) b hb

lemma calls_startProg (i : Box) (c : Call) :
    Program.calls i c (startProg n p) = if i = Box.ub ∧ c = Call.fwd then 1 else 0 := by
  cases i <;> cases c <;> rfl

lemma gatesTwoQubit_startProg : GatesTwoQubit (startProg n p) := by
  intro i hi hg
  simp only [startProg, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · show 1 ≤ 2
    omega
  · show 1 ≤ 2
    omega
  · simp [isGate] at hg

/-- **Claim `StartProgram`.** -/
theorem startProgram : StartProgram := fun n p =>
  ⟨startProg n p, calls_startProg, rfl, gatesTwoQubit_startProg, fun O b hb => act_startProg O b hb⟩

end

end QCertBench.SSOORACLE
