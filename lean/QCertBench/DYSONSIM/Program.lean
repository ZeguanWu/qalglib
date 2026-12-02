import QCertBench.DYSONSIM.Block

/-!
# DYSONSIM: the program

Fig. 3 of LW18, with the corrections of `ITEM.md`, in the Query model of item `AA`.

* `ctrlO`: the one kind of oracle call: controlled `HAM-T`, with the control on the qubit `g`;
* `stepZ_factor`: `CC-U_{j+1}` and `ADD_ca` around that call: only `HAM-T` is a box, and the rest is
  elementary (`realizable_preOp`, `realizable_postOp`);
* `dysProg`, `eval_dysProg`: `DYS_K`; `tdsProg`, `eval_tdsProg`: `TDS_β`; `prog2`, `eval_prog2`: `TDS₂`, with
  the rotation qubit that makes `β = 2` (DSIM-10);
* `dagger`: the inverse program, with controlled `HAM-T†`;
* the counts, computed from these lists.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace

noncomputable section

variable {a d s nc : ℕ}

/-- The wires of `TDS_β`: `g`; `b, c`; `a, e, f`; time; system. -/
abbrev N0 (a d s nc : ℕ) : ℕ :=
  1 + (((nc + 1) + nc) + ((a + (d + 1)) + (d + s)))

/-- Programs that call `HAM-T`. -/
abbrev Prog (a d s n : ℕ) : Type :=
  Program Box (size a d s) access n

/-- The wires of `HAM-T`, behind the control: `a`, time, system. -/
def wO (a d s nc : ℕ) : Fin (a + (d + s)) ↪ Fin (((nc + 1) + nc) + ((a + (d + 1)) + (d + s))) :=
  (BEPROD.wiresU a (d + 1) (d + s)).trans (Fin.natAddEmb ((nc + 1) + nc))

/-- **The oracle call**: controlled `HAM-T`, with the control on `g`. -/
def ctrlO (a d s nc : ℕ) : Instr (QSym Box (size a d s) access) (N0 a d s nc) :=
  ⟨Sum.inr ⟨.hamT, BoxSym.ctrl rfl⟩, QUBSIM.liftW (wO a d s nc)⟩

/-- The operator of the oracle call. -/
def ctrlOp (O : Op (a + (d + s))) : Op (N0 a d s nc) :=
  controlled (embed (Fin.natAddEmb ((nc + 1) + nc)) (embed (BEPROD.wiresU a (d + 1) (d + s)) O))

lemma eval_ctrlO (O : Op (a + (d + s))) :
    Program.eval (boxes O) ([ctrlO a d s nc] : Prog a d s (N0 a d s nc)) = ctrlOp O := by
  show (1 : Op (N0 a d s nc)) * embed (QUBSIM.liftW (wO a d s nc)) (controlled O) = _
  rw [Matrix.one_mul, ← QUBSIM.controlled_embed, wO, AE.embed_trans]
  rfl

/-! ## One step -/

/-- The elementary gates before the call in step `j`: the computed control, `U` and `LT`. -/
def preOp (Ud : Op d) (j : ℕ) : Op (N0 a d s nc) :=
  controlled (embed (Fin.natAddEmb ((nc + 1) + nc))
      (embed (BEPROD.wiresV a (d + 1) (d + s)) (Lj s Ud j) * Uh a s Ud)) *
    permOp (liftPerm (permT (pCtl nc)))

/-- The elementary gates after the call: `U†`, the control uncomputed, `ADD_ca`. -/
def postOp (Ud : Op d) : Op (N0 a d s nc) :=
  permOp (liftPerm (permA (decP (nc + 1)) (decP nc))) * permOp (liftPerm (permT (pCtl nc))) *
    controlled (embed (Fin.natAddEmb ((nc + 1) + nc)) (Uh a s Ud)ᴴ)

lemma stepZ_factor (O : Op (a + (d + s))) (Ud : Op d) (j : ℕ) :
    stepZ (pCtl nc) (decP (nc + 1)) (decP nc) (Vj O Ud j) =
      postOp Ud * ctrlOp O * preOp Ud j := by
  have e : embed (Fin.natAddEmb ((nc + 1) + nc)) (Vj O Ud j) =
      embed (Fin.natAddEmb ((nc + 1) + nc)) (Uh a s Ud)ᴴ *
        embed (Fin.natAddEmb ((nc + 1) + nc)) (embed (BEPROD.wiresU a (d + 1) (d + s)) O) *
        embed (Fin.natAddEmb ((nc + 1) + nc))
          (embed (BEPROD.wiresV a (d + 1) (d + s)) (Lj s Ud j) * Uh a s Ud) := by
    rw [← embed_mul, ← embed_mul, Vj, BEPROD.prodOp]
    simp only [Matrix.mul_assoc]
  rw [stepZ, e, ← controlled_mul, ← controlled_mul, postOp, ctrlOp, preOp]
  simp only [Matrix.mul_assoc]

lemma realizable_Uh {Ud : Op d} (hU : Realizable Ud) : Realizable (Uh a s Ud) :=
  (hU.embed _).embed _

lemma realizable_Lj {Ud : Op d} (hU : Realizable Ud) (j : ℕ) : Realizable (Lj s Ud j) := by
  rw [Lj]
  split_ifs
  · exact Realizable.one
  · exact realizable_ltOp hU

lemma realizable_preOp {Ud : Op d} (hU : Realizable Ud) (j : ℕ) :
    Realizable (preOp (a := a) (s := s) (nc := nc) Ud j) :=
  ((((realizable_Lj hU j).embed _).mul (realizable_Uh hU)).embed _).controlled.mul (realizable_perm _ _)

lemma realizable_postOp {Ud : Op d} (hU : Realizable Ud) :
    Realizable (postOp (a := a) (s := s) (nc := nc) Ud) :=
  ((realizable_perm _ _).mul (realizable_perm _ _)).mul
    ((realizable_Uh hU).conjTranspose.embed _).controlled

/-! ## `DYS_K` -/

section Dys

variable {Ud : Op d} (hU : Realizable Ud)

/-- The circuit of `preOp`. -/
def cPre (a s nc : ℕ) (hU : Realizable Ud) (j : ℕ) : Circuit Gate (N0 a d s nc) :=
  (realizable_preOp (a := a) (s := s) (nc := nc) hU j).circ

/-- The circuit of `postOp`. -/
def cPost (a s nc : ℕ) (hU : Realizable Ud) : Circuit Gate (N0 a d s nc) :=
  (realizable_postOp (a := a) (s := s) (nc := nc) hU).circ

/-- The circuit of the final `ADD_b^K`. -/
def cFin (a d s nc K : ℕ) : Circuit Gate (N0 a d s nc) :=
  (realizable_perm _
    (liftPerm (permB (nc := nc) (A := a + (d + 1)) (S := d + s) ((decP (nc + 1) ^ K)⁻¹)))).circ

/-- One step, as a program. -/
def stepProg (a s nc : ℕ) (hU : Realizable Ud) (j : ℕ) : Prog a d s (N0 a d s nc) :=
  Program.ofCircuit (cPre a s nc hU j) ++ [ctrlO a d s nc] ++ Program.ofCircuit (cPost a s nc hU)

lemma eval_stepProg (O : Op (a + (d + s))) (j : ℕ) :
    Program.eval (boxes O) (stepProg a s nc hU j) =
      stepZ (pCtl nc) (decP (nc + 1)) (decP nc) (Vj O Ud j) := by
  rw [stepProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AA.Program.eval_ofCircuit, eval_ctrlO, stepZ_factor, cPost, cPre, Realizable.gop_circ,
    Realizable.gop_circ, Matrix.mul_assoc]

/-- The steps of Fig. 2 and 3. -/
def stepsProg (a s nc : ℕ) (hU : Realizable Ud) : ℕ → Prog a d s (N0 a d s nc)
  | 0 => []
  | j + 1 => stepsProg a s nc hU j ++ stepProg a s nc hU j

lemma eval_stepsProg (O : Op (a + (d + s))) (K : ℕ) :
    Program.eval (boxes O) (stepsProg a s nc hU K) =
      Zprod (pCtl nc) (decP (nc + 1)) (Vj O Ud) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show Program.eval (boxes O) (stepsProg a s nc hU K ++ stepProg a s nc hU K) =
      stepZ _ _ _ _ * Zprod _ _ _ K
    rw [AA.Program.eval_append, ih, eval_stepProg]

/-- **`DYS_K`**, Fig. 3 (top). -/
def dysProg (a s nc K : ℕ) (hU : Realizable Ud) : Prog a d s (N0 a d s nc) :=
  stepsProg a s nc hU K ++ Program.ofCircuit (cFin a d s nc K)

theorem eval_dysProg (O : Op (a + (d + s))) (K : ℕ) :
    Program.eval (boxes O) (dysProg a s nc K hU) =
      dysOp (pCtl nc) (decP (nc + 1)) (Vj O Ud) K := by
  rw [dysProg, AA.Program.eval_append, AA.Program.eval_ofCircuit, eval_stepsProg, dysOp, cFin,
    Realizable.gop_circ]

/-! ### The counts -/

lemma calls_single (c : Call) :
    Program.calls Box.hamT c ([ctrlO a d s nc] : Prog a d s (N0 a d s nc)) =
      if c = .ctrl then 1 else 0 := by
  cases c <;> rfl

lemma queries_single : Program.queries ([ctrlO a d s nc] : Prog a d s (N0 a d s nc)) = 1 :=
  rfl

lemma calls_stepsProg (K : ℕ) (c : Call) :
    Program.calls Box.hamT c (stepsProg a s nc hU K) = if c = .ctrl then K else 0 := by
  induction K with
  | zero =>
    show Program.calls Box.hamT c ([] : Prog a d s (N0 a d s nc)) = _
    cases c <;> rfl
  | succ K ih =>
    show Program.calls Box.hamT c (stepsProg a s nc hU K ++ stepProg a s nc hU K) = _
    rw [UNCOMPUTE.calls_append, ih, stepProg, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append,
      UNCOMPUTE.calls_ofCircuit, UNCOMPUTE.calls_ofCircuit, calls_single]
    cases c <;> simp

lemma queries_stepsProg (K : ℕ) : Program.queries (stepsProg a s nc hU K) = K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    show Program.queries (stepsProg a s nc hU K ++ stepProg a s nc hU K) = _
    rw [UNCOMPUTE.queries_append, ih, stepProg, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append,
      UNCOMPUTE.queries_ofCircuit, UNCOMPUTE.queries_ofCircuit, queries_single]

end Dys

/-! ## `COEF`, `TDS_β`, `TDS₂` -/

lemma realizable_onB {X : Op (nc + 1)} (hX : Realizable X) :
    Realizable (onB nc (a + (d + 1)) (d + s) X) :=
  ((hX.embed _).embed _).embed _

/-- **`TDS_β`** of (B15) and Fig. 3 (bottom left). -/
def tdsProg (a s nc K : ℕ) {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)}
    (hX' : Realizable X') (hX : Realizable X) : Prog a d s (N0 a d s nc) :=
  Program.ofCircuit (realizable_onB (a := a) (d := d) (s := s) hX).circ ++
    dysProg a s nc K hU ++
    Program.ofCircuit (realizable_onB (a := a) (d := d) (s := s) hX').conjTranspose.circ

theorem eval_tdsProg {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (O : Op (a + (d + s))) (K : ℕ) :
    Program.eval (boxes O) (tdsProg a s nc K hU hX' hX) = tdsOp nc K X' X O Ud := by
  rw [tdsProg, AA.Program.eval_append, AA.Program.eval_append, AA.Program.eval_ofCircuit,
    AA.Program.eval_ofCircuit, eval_dysProg, Realizable.gop_circ, Realizable.gop_circ, tdsOp]
  simp only [Matrix.mul_assoc]

lemma calls_tdsProg {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (K : ℕ) (c : Call) :
    Program.calls Box.hamT c (tdsProg a s nc K hU hX' hX) = if c = .ctrl then K else 0 := by
  rw [tdsProg, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit,
    UNCOMPUTE.calls_ofCircuit, dysProg, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit,
    calls_stepsProg]
  simp

lemma queries_tdsProg {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (K : ℕ) : Program.queries (tdsProg a s nc K hU hX' hX) = K := by
  rw [tdsProg, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit,
    UNCOMPUTE.queries_ofCircuit, dysProg, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit,
    queries_stepsProg]
  simp

/-- `R_y(θ)` on the new first wire. -/
lemma realizable_ry (n : ℕ) (θ : ℝ) : Realizable (QSP.anc (ryMat θ) (1 : Op n)) :=
  realizable_anc_gate (Gate.Ry θ) _ rfl

/-- **`TDS₂`**: `TDS_β`, then the rotation on one more qubit (DSIM-10). -/
def prog2 (a s nc K : ℕ) {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)}
    (hX' : Realizable X') (hX : Realizable X) (θ : ℝ) : Prog a d s (1 + N0 a d s nc) :=
  Circuit.mapWires (Fin.natAddEmb 1) (tdsProg a s nc K hU hX' hX) ++
    Program.ofCircuit (realizable_ry (N0 a d s nc) θ).circ

theorem eval_prog2 {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (θ : ℝ) (O : Op (a + (d + s))) (K : ℕ) :
    Program.eval (boxes O) (prog2 a s nc K hU hX' hX θ) = QSP.anc (ryMat θ) (tdsOp nc K X' X O Ud) := by
  have h : Program.eval (boxes O)
      (Circuit.mapWires (Fin.natAddEmb 1) (tdsProg a s nc K hU hX' hX) : Prog a d s (1 + N0 a d s nc)) =
      embed (Fin.natAddEmb 1) (Program.eval (boxes O) (tdsProg a s nc K hU hX' hX)) :=
    AE.eval_mapWires _ _ _
  rw [prog2, AA.Program.eval_append, AA.Program.eval_ofCircuit, h, eval_tdsProg,
    Realizable.gop_circ, QUBSIM.embed_natAdd_eq_anc, QSP.anc_mul, Matrix.mul_one, Matrix.one_mul]

lemma calls_prog2 {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (θ : ℝ) (K : ℕ) (c : Call) :
    Program.calls Box.hamT c (prog2 a s nc K hU hX' hX θ) = if c = .ctrl then K else 0 := by
  have h : Program.calls Box.hamT c
      (Circuit.mapWires (Fin.natAddEmb 1) (tdsProg a s nc K hU hX' hX) : Prog a d s (1 + N0 a d s nc)) =
      Program.calls Box.hamT c (tdsProg a s nc K hU hX' hX) :=
    AE.count_mapWires _ _ _
  rw [prog2, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit, h, calls_tdsProg, add_zero]

lemma queries_prog2 {Ud : Op d} (hU : Realizable Ud) {X' X : Op (nc + 1)} (hX' : Realizable X')
    (hX : Realizable X) (θ : ℝ) (K : ℕ) : Program.queries (prog2 a s nc K hU hX' hX θ) = K := by
  have h : Program.queries
      (Circuit.mapWires (Fin.natAddEmb 1) (tdsProg a s nc K hU hX' hX) : Prog a d s (1 + N0 a d s nc)) =
      Program.queries (tdsProg a s nc K hU hX' hX) :=
    AE.count_mapWires _ _ _
  rw [prog2, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit, h, queries_tdsProg, add_zero]

/-! ## The inverse program -/

/-- The symbol of the inverse call. -/
def boxAdj {k : ℕ} {acc : Access} (hi : acc.inverse = true) : {j : ℕ} → BoxSym k acc j → BoxSym k acc j
  | _, .fwd => .inv hi
  | _, .inv _ => .fwd
  | _, .ctrl hc => .ctrlInv hi hc
  | _, .ctrlInv _ hc => .ctrl hc

/-- The symbol of the inverse, for gates and for calls. -/
def symAdj (a d s : ℕ) : ∀ k, QSym Box (size a d s) access k → QSym Box (size a d s) access k
  | _, .inl g => .inl g.adjoint
  | _, .inr ⟨i, b⟩ => .inr ⟨i, boxAdj (acc := access i) rfl b⟩

/-- `C†` for a call: the inverse of controlled `HAM-T` is controlled `HAM-T†`. -/
def flipCall : Call → Call
  | .fwd => .inv
  | .inv => .fwd
  | .ctrl => .ctrlInv
  | .ctrlInv => .ctrl

lemma interp_symAdj (O : Op (a + (d + s))) (k : ℕ) (g : QSym Box (size a d s) access k) :
    interp (boxes O) k (symAdj a d s k g) = (interp (boxes O) k g)ᴴ := by
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).2
  · cases b with
    | fwd => rfl
    | inv _ => exact (conjTranspose_conjTranspose _).symm
    | ctrl _ => exact (controlled_conjTranspose _).symm
    | ctrlInv _ _ =>
      show controlled _ = (controlled _)ᴴ
      rw [controlled_conjTranspose, conjTranspose_conjTranspose]

/-- **The inverse program**: the reversed list of the inverse symbols. -/
def dagger {n : ℕ} (P : Prog a d s n) : Prog a d s n :=
  Circuit.inverse (symAdj a d s) P

lemma eval_dagger {n : ℕ} (O : Op (a + (d + s))) (P : Prog a d s n) :
    Program.eval (boxes O) (dagger P) = (Program.eval (boxes O) P)ᴴ :=
  Circuit.eval_inverse _ _ (interp_symAdj O) P

lemma calls_dagger {n : ℕ} (P : Prog a d s n) (c : Call) :
    Program.calls Box.hamT c (dagger P) = Program.calls Box.hamT (flipCall c) P := by
  simp only [Program.calls, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩
  · rfl
  · cases i
    cases b <;> cases c <;> rfl

lemma queries_dagger {n : ℕ} (P : Prog a d s n) :
    Program.queries (dagger P) = Program.queries P := by
  simp only [Program.queries, Circuit.count, dagger, Circuit.inverse, List.countP_reverse, List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩ <;> rfl

/-- The operator of a program is unitary, when `HAM-T` is. -/
lemma eval_mem_unitaryGroup {n : ℕ} {O : Op (a + (d + s))}
    (hO : O ∈ unitaryGroup (Qubits (a + (d + s))) ℂ) (P : Prog a d s n) :
    Program.eval (boxes O) P ∈ unitaryGroup (Qubits n) ℂ := by
  refine Circuit.eval_mem_unitaryGroup _ (fun k g => ?_) P
  rcases g with g | ⟨i, b⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases b with
    | fwd => exact hO
    | inv _ =>
      rw [Matrix.mem_unitaryGroup_iff]
      show Oᴴ * star Oᴴ = 1
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 hO
    | ctrl _ => exact controlled_mem_unitaryGroup hO
    | ctrlInv _ _ =>
      refine controlled_mem_unitaryGroup ?_
      rw [Matrix.mem_unitaryGroup_iff]
      show Oᴴ * star Oᴴ = 1
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.1 hO

end

end QCertBench.DYSONSIM
