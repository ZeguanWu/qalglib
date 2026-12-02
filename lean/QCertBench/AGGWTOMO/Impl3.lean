import QCertBench.AGGWTOMO.Impl2

/-!
# AGGWTOMO: controlled `Ŵ` from controlled `U`, and inlining

* `ctrlImpl`: a five-instruction program on an ancilla `e`, a control `c` and `Ŵ`'s wires, with one
  call of controlled `U` and one of controlled `U†` (both controlled by `e`), which acts on
  `|0⟩_e|u⟩` as `|0⟩_e controlled(G₃ A₁ G₂ A₀ G₁)|u⟩` (`act_ctrlImpl`). With Proposition 22's
  factors it is controlled `Ŵ` (`act_cProg`) and controlled `Ŵ†` (`act_dProg`).
* `inline P C D`: Corollary 9's program with every controlled call of the box `W` replaced by `C`
  and every controlled call of `W†` by `D`, on an ancilla and `P`'s wires (`act_inline`), with the
  number of calls (`queries_inline`, `calls_inline`).
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Counting -/

section Count

variable {k N : ℕ}

lemma queries_eq_calls (P : Prog k N) :
    QAlg.queries P = Prog.calls .fwd P + Prog.calls .inv P + Prog.calls .ctrl P +
      Prog.calls .ctrlInv P := by
  unfold QAlg.queries Prog.calls Circuit.count
  induction P with
  | nil => rfl
  | cons i P ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨g, w⟩ := i
    rcases g with V | ⟨_, b⟩
    · simp
    · cases b <;> simp [BoxSym.call] <;> omega

end Count

/-! ## `sel2` facts -/

section Sel2b

variable {n : ℕ}

lemma sel2_one_left (X : Op n) : sel2 1 X = controlled X := by
  rw [sel2_eq, controlled_eq]

lemma sel2_conjTranspose (X Y : Op n) : (sel2 X Y)ᴴ = sel2 Xᴴ Yᴴ := by
  rw [sel2_eq, sel2_eq, conjTranspose_reindex, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, proj_conjTranspose, proj_conjTranspose]

lemma reindex_add' {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix α α ℂ) :
    reindex e e (A + B) = reindex e e A + reindex e e B := by
  ext i j
  simp [reindex_apply]

lemma sel2_sub (A B C D : Op n) : sel2 A B - sel2 C D = sel2 (A - C) (B - D) := by
  rw [sel2_eq, sel2_eq, sel2_eq]
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
  ring

lemma act_sel2_same_zero (X : Op n) (u : State n) :
    act (sel2 X X) (tensor (ket 0) u) = tensor (ket 0) (act X u) := by
  rw [sel2_same, act_embed_natAdd]

end Sel2b

/-! ## The conditional layers on the control and `Ŵ`'s wires -/

section Layers

variable {m s : ℕ}

/-- The state wires of `Ŵ`'s register. -/
def idxK (m s : ℕ) : Fin m ↪ Fin (1 + (1 + (1 + m)) + s) :=
  (idx6 m s).trans ((Fin.natAddEmb 1).trans (assocW m s))

lemma vTil_eq (V : Op m) : vTil (s := s) V = embed (idxK m s) V := by
  rw [vTil, sel2_same, embed_embed, embed_embed]
  rfl

lemma piZero_herm : (piZero m s)ᴴ = piZero m s := by
  rw [piZero, ← embed_conjTranspose, sel2_conjTranspose]
  simp

lemma piOne_herm : (piOne m s)ᴴ = piOne m s := by
  rw [piOne, ← embed_conjTranspose, sel2_conjTranspose]
  simp

/-- `Π_b` for `b = 0, 1`. -/
def piB (m s : ℕ) (b : Fin 2) : Op (1 + (1 + (1 + m)) + s) :=
  if b = 0 then piZero m s else piOne m s

lemma piB_mul_self (b : Fin 2) : piB m s b * piB m s b = piB m s b := by
  unfold piB
  split_ifs
  · exact piZero_mul_self
  · exact piOne_mul_self

lemma piB_herm (b : Fin 2) : (piB m s b)ᴴ = piB m s b := by
  unfold piB
  split_ifs
  · exact piZero_herm
  · exact piOne_herm

lemma piB_comm (b : Fin 2) (V : Op m) : piB m s b * vTil V = vTil V * piB m s b := by
  unfold piB
  split_ifs
  · exact vTil_comm_piZero V
  · exact vTil_comm_piOne V

/-- The wires of a controlled call of `U` in `ctrlImpl`: the ancilla `e`, then the state wires. -/
def boxWires (m s : ℕ) : Fin (1 + m) ↪ Fin (1 + (1 + (1 + (1 + (1 + m)) + s))) :=
  prodEmb (Function.Embedding.refl (Fin 1)) ((idxK m s).trans (Fin.natAddEmb 1))

lemma embed_boxWires (V : Op m) :
    embed (boxWires m s) (controlled V) = controlled (sel2 (vTil (s := s) V) (vTil V)) := by
  rw [controlled_eq, controlled_eq, boxWires, reindex_add', embed_add, embed_prodEmb_kron,
    embed_prodEmb_kron, embed_refl, embed_refl, embed_one, ← embed_embed, ← vTil_eq, ← sel2_same,
    reindex_add']

/-- `T` for the condition "control `c = 1` and index qubit `= b`". -/
def tB (m s : ℕ) (b : Fin 2) : Op (1 + (1 + (1 + (1 + (1 + m)) + s))) :=
  tOp (sel2 0 (piB m s b))

lemma tOp_mem {n : ℕ} {P : Op n} (hP : P * P = P) (hh : Pᴴ = P) :
    tOp P ∈ unitaryGroup (Qubits (1 + n)) ℂ := by
  have hX : (Gate.X.mat : Op 1) * Gate.X.mat = 1 := by
    have := (gates_unitary 1 Gate.X).1
    have hXh : (Gate.X.mat : Op 1)ᴴ = Gate.X.mat := by
      show (op1 pauliXMat)ᴴ = op1 pauliXMat
      rw [← op1_conjTranspose, pauliXMat_conjTranspose]
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hXh] at this
    exact this
  have hXh : (Gate.X.mat : Op 1)ᴴ = Gate.X.mat := by
    show (op1 pauliXMat)ᴴ = op1 pauliXMat
    rw [← op1_conjTranspose, pauliXMat_conjTranspose]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, tOp, conjTranspose_reindex, conjTranspose_add,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, hXh, hh,
    conjTranspose_sub, conjTranspose_one, hh, reindex_mul_reindex, add_mul, mul_add, mul_add,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, hX]
  have e1 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hP, sub_self, sub_zero]
  have e2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have e3 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  simp only [Matrix.one_mul, Matrix.mul_one, e1, e2, e3, hP, kronecker_zero, zero_kronecker,
    add_zero, zero_add]
  rw [← Matrix.kronecker_add, sub_add_cancel, one_kronecker_one, reindex_apply, submatrix_one_equiv]

lemma tB_mem (b : Fin 2) : tB m s b ∈ unitaryGroup (Qubits _) ℂ := by
  refine tOp_mem ?_ ?_
  · rw [sel2_mul, piB_mul_self]
    simp
  · rw [sel2_conjTranspose, piB_herm]
    simp

/-- `T K T` on `|0⟩|u⟩` for the condition "`c = 1` and index qubit `= b`". -/
lemma act_tkt (b : Fin 2) (V : Op m) (u : State (1 + (1 + (1 + (1 + m)) + s))) :
    act (tB m s b * embed (boxWires m s) (controlled V) * tB m s b) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled (1 - piB m s b + vTil V * piB m s b)) u) := by
  rw [embed_boxWires, tB, tkt]
  · have hid : (1 : Op (1 + (1 + (1 + (1 + m)) + s))) - sel2 0 (piB m s b) +
        sel2 (vTil V) (vTil V) * sel2 0 (piB m s b) =
        controlled (1 - piB m s b + vTil V * piB m s b) := by
      rw [← sel2_one, sel2_mul, sel2_sub, sel2_add, mul_zero, sub_zero, add_zero, sel2_one_left]
    rw [hid]
  · rw [sel2_mul, piB_mul_self]
    simp
  · rw [sel2_mul, sel2_mul, piB_comm]
    simp

end Layers

/-! ## The five-instruction program -/

section Five

variable {m s : ℕ}

/-- A fixed unitary as an instruction on all wires. -/
def fixI {k n : ℕ} (F : {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ}) :
    Instr (FSym Unit (fun _ => k) (fun _ => fullAccess)) n :=
  ⟨Sum.inl F, Function.Embedding.refl _⟩

/-- The program: `F₁`, controlled `U` on `w`, `F₂`, controlled `U†` on `w`, `F₃`. -/
def five {k n : ℕ} (F₁ F₂ F₃ : {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ})
    (w : Fin (1 + k) ↪ Fin n) : Prog k n :=
  [fixI F₁, ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, w⟩, fixI F₂, ⟨Sum.inr ⟨(), BoxSym.ctrlInv rfl rfl⟩, w⟩,
    fixI F₃]

lemma eval_five {k n : ℕ} (F₁ F₂ F₃ : {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ})
    (w : Fin (1 + k) ↪ Fin n) (U : Op k) :
    QAlg.eval (fun _ => U) (five F₁ F₂ F₃ w) =
      F₃.1 * embed w (controlled Uᴴ) * F₂.1 * embed w (controlled U) * F₁.1 := by
  simp only [five, fixI, QAlg.eval, Circuit.eval, Instr.eval, QAlg.interp, BoxSym.mat, embed_refl,
    Matrix.one_mul, Matrix.mul_assoc]

lemma counts_five {k n : ℕ} (F₁ F₂ F₃ : {M : Op n // M ∈ unitaryGroup (Qubits n) ℂ})
    (w : Fin (1 + k) ↪ Fin n) :
    Prog.calls .fwd (five F₁ F₂ F₃ w) = 0 ∧ Prog.calls .inv (five F₁ F₂ F₃ w) = 0 ∧
      Prog.calls .ctrl (five F₁ F₂ F₃ w) = 1 ∧ Prog.calls .ctrlInv (five F₁ F₂ F₃ w) = 1 := by
  simp [five, fixI, Prog.calls, Circuit.count, BoxSym.call]

/-- `controlled G` on the control and `Ŵ`'s wires, with the ancilla `e` untouched. -/
def cG {k : ℕ} (G : Op k) : Op (1 + (1 + k)) :=
  sel2 (controlled G) (controlled G)

lemma cG_mem {k : ℕ} {G : Op k} (hG : G ∈ unitaryGroup (Qubits k) ℂ) :
    cG G ∈ unitaryGroup (Qubits (1 + (1 + k))) ℂ :=
  sel2_mem (controlled_mem_unitaryGroup hG) (controlled_mem_unitaryGroup hG)

/-- **`ctrlImpl`**: conditions `b₁` (for `U`) and `b₂` (for `U†`), fixed parts `G₁, G₂, G₃`. -/
def ctrlImpl (m s : ℕ) (b₁ b₂ : Fin 2)
    (G₁ G₂ G₃ : {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ}) :
    Prog m (1 + (1 + (1 + (1 + (1 + m)) + s))) :=
  five ⟨tB m s b₁ * cG G₁.1, mul_mem (tB_mem b₁) (cG_mem G₁.2)⟩
    ⟨tB m s b₂ * cG G₂.1 * tB m s b₁, mul_mem (mul_mem (tB_mem b₂) (cG_mem G₂.2)) (tB_mem b₁)⟩
    ⟨cG G₃.1 * tB m s b₂, mul_mem (cG_mem G₃.2) (tB_mem b₂)⟩ (boxWires m s)

theorem act_ctrlImpl (b₁ b₂ : Fin 2)
    (G₁ G₂ G₃ : {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ}) (U : Op m)
    (u : State (1 + (1 + (1 + (1 + m)) + s))) :
    act (QAlg.eval (fun _ => U) (ctrlImpl m s b₁ b₂ G₁ G₂ G₃)) (tensor (ket 0) u) =
      tensor (ket 0) (act (controlled (G₃.1 * (1 - piB m s b₂ + vTil Uᴴ * piB m s b₂) * G₂.1 *
        (1 - piB m s b₁ + vTil U * piB m s b₁) * G₁.1)) u) := by
  rw [ctrlImpl, eval_five]
  simp only
  have e : cG G₃.1 * tB m s b₂ * embed (boxWires m s) (controlled Uᴴ) *
      (tB m s b₂ * cG G₂.1 * tB m s b₁) * embed (boxWires m s) (controlled U) *
      (tB m s b₁ * cG G₁.1) =
      cG G₃.1 * (tB m s b₂ * embed (boxWires m s) (controlled Uᴴ) * tB m s b₂) * cG G₂.1 *
        (tB m s b₁ * embed (boxWires m s) (controlled U) * tB m s b₁) * cG G₁.1 := by
    simp only [Matrix.mul_assoc]
  rw [e]
  set X₁ := tB m s b₁ * embed (boxWires m s) (controlled U) * tB m s b₁ with hX₁
  set X₂ := tB m s b₂ * embed (boxWires m s) (controlled Uᴴ) * tB m s b₂ with hX₂
  have h1 : ∀ (G : Op (1 + (1 + (1 + m)) + s)) (v : State _),
      act (cG G) (tensor (ket 0) v) = tensor (ket 0) (act (controlled G) v) :=
    fun G v => act_sel2_same_zero _ _
  have h2 : ∀ v, act X₁ (tensor (ket 0) v) =
      tensor (ket 0) (act (controlled (1 - piB m s b₁ + vTil U * piB m s b₁)) v) :=
    fun v => act_tkt b₁ U v
  have h3 : ∀ v, act X₂ (tensor (ket 0) v) =
      tensor (ket 0) (act (controlled (1 - piB m s b₂ + vTil Uᴴ * piB m s b₂)) v) :=
    fun v => act_tkt b₂ Uᴴ v
  rw [act_mul, act_mul, act_mul, act_mul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    h1, h2, h1, h3, h1]
  congr 1
  simp only [← controlled_mul, act_mul, ContinuousLinearMap.mul_apply]

end Five

end

end QCertBench.AGGWTOMO
