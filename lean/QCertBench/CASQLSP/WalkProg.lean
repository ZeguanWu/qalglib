import QCertBench.CASQLSP.UH
import QCertBench.CASQLSP.WalkData
import QCertBench.OAA2D.Sanity

/-!
# CASQLSP: the programs of the preparation and of the walk

On the block-encoding layout `a₂, a₃, anc | a₄, a₁, sys` (`Ma s + Sy n` qubits):
* `prepC`: `X` on `a₁` and `U_b` on `sys`; from `|0⋯0⟩` it gives `|0^m⟩|0⟩|1⟩|b'⟩` with `|b'⟩ = U_b|0⟩`
  (CAS22 (121), `act_prepC`), with one oracle call;
* `stepC φ`: `U_H(φ)` (`uhC` on the wires `sig`) and then item `AA`'s `zeroRefl` on the ancillas, the
  reflection `2Π − I`; its operator is one step of the walk (`eval_stepC`), with `6` oracle calls;
* `evoC φ T`: `T` steps; its operator is DISCADIAB's `evolution` (`eval_evoC`), with `6T` oracle calls.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.BLOCKENC
  QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one)

noncomputable section

variable {s n : ℕ}

/-- `Π = |0^m⟩⟨0^m| ⊗ I` is the projection on the first `m` wires. -/
lemma zeroProj_eq_embed (m S : ℕ) : zeroProj m S = embed (Fin.castAddEmb S) (proj 0) := by
  refine (Matrix.toEuclideanCLM (n := Qubits (m + S)) (𝕜 := ℂ)).injective ?_
  exact ContinuousLinearMap.ext fun φ => OAA2D.zeroProj_eq_measProj φ

variable (s n)

/-- `2Π − I` on the ancillas of the block-encoding layout. -/
def reflC : Prog s n (Ma s + Sy n) :=
  Circuit.mapWires (Fin.castAddEmb (Sy n)) (Program.ofCircuit (AA.zeroRefl (Ma s)))

/-- One step of the walk. -/
def stepC (φ : ℝ) : Prog s n (Ma s + Sy n) :=
  Circuit.mapWires (sig s n) (uhC s n φ) ++ reflC s n

/-- `T` steps of the walk with the angles `φ 0, …, φ (T − 1)`. -/
def evoC (φ : ℕ → ℝ) : ℕ → Prog s n (Ma s + Sy n)
  | 0 => []
  | m + 1 => evoC φ m ++ stepC s n (φ m)

/-- The wire `a₁` of the block-encoding layout. -/
def wa1 : Fin 1 ↪ Fin (Ma s + Sy n) :=
  (Fin.castAddEmb n : Fin 1 ↪ Fin (1 + n)).trans
    ((Fin.natAddEmb 1 : Fin (1 + n) ↪ Fin (Sy n)).trans (Fin.natAddEmb (Ma s)))

/-- The system wires of the block-encoding layout. -/
def wsysB : Fin n ↪ Fin (Ma s + Sy n) :=
  (Fin.natAddEmb 1 : Fin n ↪ Fin (1 + n)).trans
    ((Fin.natAddEmb 1 : Fin (1 + n) ↪ Fin (Sy n)).trans (Fin.natAddEmb (Ma s)))

/-- The preparation: `X` on `a₁`, `U_b` on `sys`. -/
def prepC : Prog s n (Ma s + Sy n) := [gI Gate.X (wa1 s n), bFwd (wsysB s n)]

variable {s n}

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

lemma eval_reflC : (reflC s n).eval (bx B UA) = Rw s n := by
  rw [reflC, Program.eval, AE.eval_mapWires, ← Program.eval, AA.Program.eval_ofCircuit,
    AA.eval_zeroRefl, Rw, Rz, zeroProj_eq_embed, embed_subW, embed_smul, embed_one]

lemma eval_stepC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (φ : ℕ → ℝ) (j : ℕ) :
    (stepC s n (φ j)).eval (bx B UA) = walk (Rw s n) (Vw (UA ()) (act B (ket 0)) φ) j := by
  rw [stepC, AA.Program.eval_append, eval_reflC, Program.eval, AE.eval_mapWires, ← Program.eval,
    eval_uhC B UA hBu hUA]
  rfl

lemma eval_evoC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (φ : ℕ → ℝ) (T : ℕ) :
    (evoC s n φ T).eval (bx B UA) = evolution (walk (Rw s n) (Vw (UA ()) (act B (ket 0)) φ)) T := by
  induction T with
  | zero => rfl
  | succ m ih =>
    rw [evoC, AA.Program.eval_append, ih, eval_stepC B UA hBu hUA]
    rfl

lemma act_prepC : act ((prepC s n).eval (bx B UA)) (ket 0) = lift0 (kStart (act B (ket 0))) := by
  have e1 : (prepC s n).eval (bx B UA) =
      embed (Fin.natAddEmb (Ma s)) (anc 1 (anc 1 B)) * embed (Fin.natAddEmb (Ma s)) (anc 1 (anc Xm 1)) := by
    simp only [prepC, Program.eval, Circuit.eval_cons, Circuit.eval_nil, one_mul, ev_gI, ev_bFwd]
    rw [wa1, wsysB, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans, QUBITIZATION.embed_trans,
      QUBITIZATION.embed_trans, gate_X, embed_castAdd_op1, embed_natAdd1, embed_natAdd1, embed_natAdd1]
  rw [e1, AA.act_mul_apply, QUBITIZATION.ket_eq_tensor (a := Ma s) (s := Sy n) 0,
    QUBITIZATION.act_embed_natAdd_tensor, QUBITIZATION.act_embed_natAdd_tensor]
  have hk : (ket fun j : Fin (Sy n) => (0 : Qubits (Ma s + Sy n)) (Fin.natAdd (Ma s) j)) =
      tensor (ket ![0]) (tensor (ket ![0]) (ket (0 : Qubits n))) := by
    rw [tensor_ket, tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun i0 => ?_) (fun j => ?_) i
    · simp
    · refine Fin.addCases (fun i0 => ?_) (fun k => ?_) j <;> simp
  have h0 : (fun i : Fin (Ma s) => (0 : Qubits (Ma s + Sy n)) (Fin.castAdd (Sy n) i)) = 0 := rfl
  have hx : act (op1 Xm) (ket ![0]) = ket ![1] := by
    rw [show op1 Xm = (Gate.X.mat : Op 1) from rfl, AA.act_X_ket]; rfl
  rw [hk, h0, QSP.act_anc_tensor, QSP.act_anc_tensor, QSP.act_anc_tensor, QSP.act_anc_tensor]
  simp only [op1_one, act_one, one_apply_eq_self, hx]
  rfl

end Eval

/-! ## Queries -/

lemma queries_reflC : (reflC s n).queries = 0 := by
  rw [reflC, Program.queries, AE.count_mapWires, ← Program.queries, QUBITIZATION.queries_ofCircuit']

lemma queries_stepC (φ : ℝ) : (stepC s n φ).queries = 6 := by
  rw [stepC, QUBITIZATION.queries_append', queries_reflC, Program.queries, AE.count_mapWires,
    ← Program.queries, queries_uhC]

lemma queries_evoC (φ : ℕ → ℝ) (T : ℕ) : (evoC s n φ T).queries = 6 * T := by
  induction T with
  | zero => rfl
  | succ m ih => rw [evoC, QUBITIZATION.queries_append', ih, queries_stepC]; ring

lemma queries_prepC : (prepC s n).queries = 1 := by
  simp [prepC, Program.queries, Circuit.count, gI, bFwd, List.countP_cons, List.countP_nil]

end

end QCertBench.CASQLSP
