import QCertBench.AGGWTOMO.Impl3

/-!
# AGGWTOMO: controlled `Ŵ` and `Ŵ†` as programs calling `U`, and inlining

* `cProg`, `dProg`: `ctrlImpl` with Proposition 22's factors; they act on `|0⟩_e|u⟩` as controlled
  `Ŵ` and controlled `Ŵ†` (`act_cProg`, `act_dProg`).
* `inline P C D`, `act_inline`: Corollary 9's run program with its box calls replaced.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## The factors as unitaries -/

section Factors

variable {m s : ℕ}

lemma F6_mem {FV : Qubits s → Op (1 + m)} (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) :
    F6 FV ∈ unitaryGroup (Qubits ((1 + (1 + m)) + s)) ℂ :=
  mul_mem (embed_mem_unitaryGroup _ (conjTranspose_mem_unitaryGroup (ctrlLast_mem_unitaryGroup hV)))
    (embed_mem_unitaryGroup _ (gates_unitary 2 Gate.SWAP).1)

/-- `G₁ = P_R` on the index qubit. -/
def gOne (m s : ℕ) : {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ} :=
  ⟨embed (BELINCOMB.indexWires 1 (1 + (1 + m)) s) pairR, embed_mem_unitaryGroup _ pairR_mem⟩

/-- `G₂ = select(F₆, F₆†)`. -/
def gTwo {FV : Qubits s → Op (1 + m)} (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) :
    {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ} :=
  ⟨embed (assocW m s) (sel2 (F6 FV) (F6 FV)ᴴ),
    embed_mem_unitaryGroup _ (sel2_mem (F6_mem hV) (conjTranspose_mem_unitaryGroup (F6_mem hV)))⟩

/-- `G₃ = P_L†` on the index qubit. -/
def gThree (m s : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ} :=
  ⟨embed (BELINCOMB.indexWires 1 (1 + (1 + m)) s) (pairL ζ)ᴴ,
    embed_mem_unitaryGroup _ (conjTranspose_mem_unitaryGroup (pairL_mem hζ))⟩

/-- The adjoint of a unitary, as a unitary. -/
def uAdj {n : ℕ} (G : {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ}) :
    {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ} :=
  ⟨G.1ᴴ, conjTranspose_mem_unitaryGroup G.2⟩

lemma vTil_conjTranspose (V : Op m) : (vTil (s := s) V)ᴴ = vTil Vᴴ := by
  rw [vTil, vTil, ← embed_conjTranspose, sel2_conjTranspose, embed_conjTranspose]

lemma layer0 (V : Op m) :
    1 - piB m s 0 + vTil V * piB m s 0 = piOne m s + piZero m s * vTil V := by
  simp only [piB, ite_true]
  rw [← vTil_comm_piZero, ← piZero_add_piOne]
  abel

lemma layer1 (V : Op m) :
    1 - piB m s 1 + vTil V * piB m s 1 = piZero m s + piOne m s * vTil V := by
  simp only [piB, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
  rw [← vTil_comm_piOne, ← piZero_add_piOne]
  abel

/-- **Controlled `Ŵ`** from controlled `U` and `U†`. -/
def cProg (m s : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {FV : Qubits s → Op (1 + m)}
    (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) :
    Prog m (1 + (1 + (1 + (1 + (1 + m)) + s))) :=
  ctrlImpl m s 0 1 (gOne m s) (gTwo hV) (gThree m s hζ)

/-- **Controlled `Ŵ†`** from controlled `U` and `U†`. -/
def dProg (m s : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {FV : Qubits s → Op (1 + m)}
    (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) :
    Prog m (1 + (1 + (1 + (1 + (1 + m)) + s))) :=
  ctrlImpl m s 1 0 (uAdj (gThree m s hζ)) (uAdj (gTwo hV)) (uAdj (gOne m s))

theorem act_cProg {ζ : ℂ} (hζ : ‖ζ‖ = 1) {FV : Qubits s → Op (1 + m)}
    (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) (U : Op m)
    (u : State (1 + (1 + (1 + (1 + m)) + s))) :
    act (QAlg.eval (fun _ => U) (cProg m s hζ hV)) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled (What ζ U FV)) u) := by
  rw [cProg, act_ctrlImpl, layer0, layer1, what_factor]
  rfl

theorem act_dProg {ζ : ℂ} (hζ : ‖ζ‖ = 1) {FV : Qubits s → Op (1 + m)}
    (hV : ∀ x, FV x ∈ unitaryGroup (Qubits (1 + m)) ℂ) (U : Op m)
    (u : State (1 + (1 + (1 + (1 + m)) + s))) :
    act (QAlg.eval (fun _ => U) (dProg m s hζ hV)) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled (What ζ U FV)ᴴ) u) := by
  rw [dProg, act_ctrlImpl, layer0, layer1]
  have key : (uAdj (gOne m s)).1 * (piOne m s + piZero m s * vTil Uᴴ) * (uAdj (gTwo hV)).1 *
      (piZero m s + piOne m s * vTil U) * (uAdj (gThree m s hζ)).1 = (What ζ U FV)ᴴ := by
    rw [what_factor]
    simp only [uAdj, gOne, gTwo, gThree, conjTranspose_mul, conjTranspose_add, piZero_herm,
      piOne_herm, vTil_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [vTil_comm_piZero, vTil_comm_piOne]
  rw [key]

end Factors

/-! ## Inlining -/

section Inline

variable {m k N : ℕ}

/-- One instruction of a program calling the box `W` on `k` qubits, with its controlled calls of `W`
replaced by `C` and of `W†` by `D` (on an ancilla first and the call's wires). -/
def inlineInstr (C D : Prog m (1 + (1 + k)))
    (i : Instr (FSym Unit (fun _ => k) (fun _ => fullAccess)) N) : Prog m (1 + N) :=
  match i with
  | ⟨Sum.inl V, w⟩ => [⟨Sum.inl V, w.trans (Fin.natAddEmb 1)⟩]
  | ⟨Sum.inr ⟨_, BoxSym.ctrl _⟩, w⟩ =>
      C.mapWires (prodEmb (Function.Embedding.refl (Fin 1)) w)
  | ⟨Sum.inr ⟨_, BoxSym.ctrlInv _ _⟩, w⟩ =>
      D.mapWires (prodEmb (Function.Embedding.refl (Fin 1)) w)
  | ⟨Sum.inr ⟨_, BoxSym.fwd⟩, _⟩ => []
  | ⟨Sum.inr ⟨_, BoxSym.inv _⟩, _⟩ => []

/-- A program calling `W` with its calls replaced, on an ancilla (wire `0`) and `P`'s wires. -/
def inline (P : Prog k N) (C D : Prog m (1 + (1 + k))) : Prog m (1 + N) :=
  P.flatMap (inlineInstr C D)

theorem act_inline (U : Op m) (Wv : Op k) (C D : Prog m (1 + (1 + k)))
    (hC : ∀ u : State (1 + k), act (QAlg.eval (fun _ => U) C) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled Wv) u))
    (hD : ∀ u : State (1 + k), act (QAlg.eval (fun _ => U) D) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled Wvᴴ) u))
    (P : Prog k N) (hf : Prog.calls .fwd P = 0) (hi : Prog.calls .inv P = 0) (v : State N) :
    act (QAlg.eval (fun _ => U) (inline P C D)) (tensor (ket 0) v) =
      tensor (ket 0) (act (QAlg.eval (fun _ => Wv) P) v) := by
  induction P generalizing v with
  | nil =>
    simp [inline, QAlg.eval, Circuit.eval, act_one]
  | cons i P ih =>
    have hcount : ∀ c, Prog.calls c (i :: P) =
        (if Sum.elim (fun _ => false) (fun b => decide (b.2.call = c)) i.gate then 1 else 0) +
          Prog.calls c P := fun c => by
      simp only [Prog.calls, Circuit.count, List.countP_cons]
      split_ifs <;> simp [add_comm]
    have hf' : Prog.calls .fwd P = 0 := by rw [hcount] at hf; omega
    have hi' : Prog.calls .inv P = 0 := by rw [hcount] at hi; omega
    rw [inline, List.flatMap_cons, QAlg.eval, Circuit.eval_append, act_mul,
      ContinuousLinearMap.mul_apply]
    have hstep : act (Circuit.eval (QAlg.interp fun _ => U) (inlineInstr C D i)) (tensor (ket 0) v) =
        tensor (ket 0) (act (Instr.eval (QAlg.interp fun _ => Wv) i) v) := by
      obtain ⟨g, w⟩ := i
      rcases g with V | ⟨_, b⟩
      · simp only [inlineInstr, Circuit.eval, Instr.eval, QAlg.interp, Matrix.one_mul]
        rw [embed_trans_natAdd, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]
      · cases b with
        | fwd => simp [hcount, BoxSym.call] at hf
        | inv _ => simp [hcount, BoxSym.call] at hi
        | ctrl _ =>
          simp only [inlineInstr, JORDANGRAD.eval_mapWires, Instr.eval, QAlg.interp, BoxSym.mat]
          exact embed_ext_anc w hC v
        | ctrlInv _ _ =>
          simp only [inlineInstr, JORDANGRAD.eval_mapWires, Instr.eval, QAlg.interp, BoxSym.mat]
          exact embed_ext_anc w hD v
    have := ih hf' hi' (act (Instr.eval (QAlg.interp fun _ => Wv) i) v)
    rw [hstep]
    refine this.trans ?_
    rw [QAlg.eval, QAlg.eval, Circuit.eval_cons, act_mul, ContinuousLinearMap.mul_apply]

lemma calls_inline (c : Call) (C D : Prog m (1 + (1 + k))) (P : Prog k N)
    (hf : Prog.calls .fwd P = 0) (hi : Prog.calls .inv P = 0) :
    Prog.calls c (inline P C D) =
      Prog.calls .ctrl P * Prog.calls c C + Prog.calls .ctrlInv P * Prog.calls c D := by
  induction P with
  | nil => simp [inline, Prog.calls, Circuit.count]
  | cons i P ih =>
    have hcount : ∀ c, Prog.calls c (i :: P) =
        (if Sum.elim (fun _ => false) (fun b => decide (b.2.call = c)) i.gate then 1 else 0) +
          Prog.calls c P := fun c => by
      simp only [Prog.calls, Circuit.count, List.countP_cons]
      split_ifs <;> simp [add_comm]
    have hf' : Prog.calls .fwd P = 0 := by rw [hcount] at hf; omega
    have hi' : Prog.calls .inv P = 0 := by rw [hcount] at hi; omega
    have hmap : ∀ (Q : Prog m (1 + (1 + k))) (e : Fin (1 + (1 + k)) ↪ Fin (1 + N)),
        Prog.calls c (Q.mapWires e) = Prog.calls c Q := fun Q e => by
      simp [Prog.calls, Circuit.count, Circuit.mapWires, List.countP_map, Function.comp_def]
    have hsplit : Prog.calls c (inline (i :: P) C D) =
        Prog.calls c (inlineInstr C D i) + Prog.calls c (inline P C D) := by
      simp [inline, List.flatMap_cons, Prog.calls, Circuit.count, List.countP_append]
    rw [hsplit, ih hf' hi', hcount, hcount]
    obtain ⟨g, w⟩ := i
    rcases g with V | ⟨_, b⟩
    · simp [inlineInstr, Prog.calls, Circuit.count]
    · cases b with
      | fwd => simp [hcount, BoxSym.call] at hf
      | inv _ => simp [hcount, BoxSym.call] at hi
      | ctrl _ =>
        simp only [inlineInstr, hmap]
        simp [BoxSym.call]
        ring
      | ctrlInv _ _ =>
        simp only [inlineInstr, hmap]
        simp [BoxSym.call]
        ring

end Inline

end

end QCertBench.AGGWTOMO
