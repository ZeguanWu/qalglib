import QCertBench.LTQLSP.Refl

/-!
# LTQLSP: Appendix A as programs (`QbEnc`, `H1Enc`)

* `reflProg P Pi`: the reflection encoding `reflOp` (`Refl.lean`) as a program, from programs `P` for `V`
  and `Pi` for `V†`; with `V = O_B` it encodes `Q_b` (`qbProg`), with `V = σ_x ⊗ O_B` it encodes
  `D = I − |1⟩|b⟩⟨1|⟨b|` (`dProg`).
* `xaProg`: `X` on the system qubit and `U_A` on its ancillas and the other system wires, an
  `(α, m, 0)`-block-encoding of `σ_x ⊗ A` (`block_embed_wiresA`: `U_A` skips the system qubit).
* `h1Prog`: item `BEPROD`'s product `D · (σ_x ⊗ A) · D` (GSLW Lemma 53, LT20's [34, Lemma 30]), on `1 + m + 1`
  ancillas, relabelled as `m + 2` (`block_embed_cast`).
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.DENSITY (kron ketbra kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {m n : ℕ}

/-! ### Instructions -/

/-- The programs of this item. -/
abbrev Prog (m n N : ℕ) : Type :=
  Program Box (size m n) access N

/-- A gate on the wires `w`. -/
def gI {N k : ℕ} (g : Gate k) (w : Fin k ↪ Fin N) : Instr (QSym Box (size m n) access) N :=
  ⟨Sum.inl g, w⟩

/-- `O_B` on the wires `w`. -/
def obI {N : ℕ} (w : Fin n ↪ Fin N) : Instr (QSym Box (size m n) access) N :=
  ⟨Sum.inr ⟨Box.OB, BoxSym.fwd⟩, w⟩

/-- `O_B†` on the wires `w`. -/
def obInvI {N : ℕ} (w : Fin n ↪ Fin N) : Instr (QSym Box (size m n) access) N :=
  ⟨Sum.inr ⟨Box.OB, BoxSym.inv rfl⟩, w⟩

/-- `U_A` on the wires `w`. -/
def uaI {N : ℕ} (w : Fin (m + n) ↪ Fin N) : Instr (QSym Box (size m n) access) N :=
  ⟨Sum.inr ⟨Box.UA, BoxSym.fwd⟩, w⟩

variable {UA : Op (m + n)} {OB : Op n}

theorem eval_one {N : ℕ} (i : Instr (QSym Box (size m n) access) N) (U : ∀ j, Op (size m n j)) :
    Program.eval U [i] = Instr.eval (interp U) i := by
  rw [AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul]

theorem eval_gI {N k : ℕ} (g : Gate k) (w : Fin k ↪ Fin N) (U : ∀ j, Op (size m n j)) :
    Program.eval U [gI (m := m) (n := n) g w] = embed w g.mat := by
  rw [eval_one]
  rfl

theorem eval_obI {N : ℕ} (w : Fin n ↪ Fin N) :
    Program.eval (boxes UA OB) [obI (m := m) w] = embed w OB := by
  rw [eval_one]
  rfl

theorem eval_obInvI {N : ℕ} (w : Fin n ↪ Fin N) :
    Program.eval (boxes UA OB) [obInvI (m := m) w] = embed w OBᴴ := by
  rw [eval_one]
  rfl

theorem eval_uaI {N : ℕ} (w : Fin (m + n) ↪ Fin N) :
    Program.eval (boxes UA OB) [uaI w] = embed w UA := by
  rw [eval_one]
  rfl

theorem eval_mapWires' {N N' : ℕ} (f : Fin N ↪ Fin N') (P : Prog m n N) (U : ∀ j, Op (size m n j)) :
    Program.eval U (Circuit.mapWires f P) = embed f (Program.eval U P) :=
  AE.eval_mapWires _ f P

/-! ### The reflection encoding as a program -/

/-- `reflOp V` in time order: `H`, `V†`, controlled `2|0⟩⟨0| − I`, `Z`, `V`, `H`, the ancilla first. -/
def reflProg {N : ℕ} (P Pi : Prog m n N) : Prog m n (1 + N) :=
  [gI Gate.H (Fin.castAddEmb N)] ++ Circuit.mapWires (Fin.natAddEmb 1) Pi ++
    Program.ofCircuit (AE.ctrlZeroRefl N) ++ [gI (Gate.phase Real.pi) (Fin.castAddEmb N)] ++
    Circuit.mapWires (Fin.natAddEmb 1) P ++ [gI Gate.H (Fin.castAddEmb N)]

theorem eval_reflProg {N : ℕ} (P Pi : Prog m n N) (U : ∀ j, Op (size m n j))
    (hPi : Program.eval U Pi = (Program.eval U P)ᴴ) :
    Program.eval U (reflProg P Pi) = reflOp (Program.eval U P) := by
  simp only [reflProg, AA.Program.eval_append, eval_gI, eval_mapWires', AA.Program.eval_ofCircuit,
    AE.eval_ctrlZeroRefl, hPi, DENSITY.embed_castAddEmb_eq_kron, DENSITY.embed_natAddEmb_eq_kron, reflOp]
  simp only [Matrix.mul_assoc]
  rfl

/-! ### `Q_b` -/

/-- The encoding of `Q_b` on `1 + n` qubits: `reflProg` with `V = O_B`. -/
def qbProg (m n : ℕ) : Prog m n (1 + n) :=
  reflProg [obI (Function.Embedding.refl _)] [obInvI (Function.Embedding.refl _)]

theorem ketbra_smul {N : ℕ} (c : ℂ) (v : State N) : ketbra (c • v) = (c * star c) • ketbra v := by
  ext x y
  simp only [DENSITY.ketbra_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul']
  ring

theorem norm_act_mem {N : ℕ} {V : Op N} (hV : V ∈ unitaryGroup (Qubits N) ℂ) (x : State N) :
    ‖act V x‖ = ‖x‖ := by
  have h := AA.inner_act_unitary hV x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖act V x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- `O_B|0⟩ = γ|b⟩` with `|γ| = 1`. -/
theorem prep_eq {b : State n} {OB : Op n} (hb : ‖b‖ = 1) (hOB : IsStatePrep (g := 0) b OB) :
    ∃ c : ℂ, c * star c = 1 ∧ act OB (ket 0) = c • b := by
  obtain ⟨hU, γ, hγ⟩ := hOB
  rw [QLSP.tensor_zero_reg] at hγ
  refine ⟨γ 0, ?_, hγ⟩
  have hn : ‖act OB (ket 0)‖ = 1 := by
    rw [norm_act_mem hU, norm_ket]
  rw [hγ, norm_smul, hb, mul_one] at hn
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

theorem unitary_mul_conj {N : ℕ} {V : Op N} (hV : V ∈ unitaryGroup (Qubits N) ℂ) : V * Vᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff).1 hV

theorem calls_ofCircuit {N : ℕ} (C : Circuit Gate N) (i : Box) (c : Call) :
    Program.calls i c (Program.ofCircuit C : Prog m n N) = 0 := by
  unfold Program.calls Program.ofCircuit Circuit.count
  rw [List.countP_eq_zero]
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  simp

theorem calls_append {N : ℕ} (P Q : Prog m n N) (i : Box) (c : Call) :
    Program.calls i c (P ++ Q) = Program.calls i c P + Program.calls i c Q := by
  unfold Program.calls Circuit.count
  rw [List.countP_append]

theorem calls_mapWires {N N' : ℕ} (f : Fin N ↪ Fin N') (P : Prog m n N) (i : Box) (c : Call) :
    Program.calls i c (Circuit.mapWires f P) = Program.calls i c P := by
  unfold Program.calls
  exact AE.count_mapWires _ f P

/-- **`QbEnc`**. -/
theorem qbEnc : QbEnc := by
  intro m n
  refine ⟨qbProg m n, fun i c => ?_, fun UA b OB hb hOB => ?_⟩
  · unfold qbProg reflProg
    simp only [calls_append, calls_mapWires, calls_ofCircuit]
    cases i <;> cases c <;> rfl
  · have hU := hOB.1
    obtain ⟨c, hc, hc0⟩ := prep_eq hb hOB
    have hP : Program.eval (boxes UA OB) [obInvI (m := m) (Function.Embedding.refl (Fin n))] =
        (Program.eval (boxes UA OB) [obI (m := m) (Function.Embedding.refl (Fin n))])ᴴ := by
      rw [eval_obI, eval_obInvI, embed_refl, embed_refl]
    rw [qbProg, IsBlockEncoding, eval_reflProg _ _ _ hP, eval_obI, embed_refl]
    refine ⟨reflOp_mem hU, one_pos, le_rfl, ?_⟩
    rw [block_reflOp (unitary_mul_conj hU), hc0, ketbra_smul, hc, one_smul, Complex.ofReal_one, one_smul,
      Qb, sub_self, norm_zero]

/-! ### `D = I − |1⟩|b⟩⟨1|⟨b|` -/

/-- The encoding of `D` on `1 + (1 + n)` qubits: `reflProg` with `V = σ_x ⊗ O_B`. -/
def dProg (m n : ℕ) : Prog m n (1 + (1 + n)) :=
  reflProg [gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)]
    [obInvI (Fin.natAddEmb 1), gI Gate.X (Fin.castAddEmb n)]

theorem eval_dPrep :
    Program.eval (boxes UA OB) ([gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)] : Prog m n (1 + n)) =
      kron (op1 pauliXMat) OB := by
  rw [AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul]
  show embed (Fin.natAddEmb 1) OB * embed (Fin.castAddEmb n) (op1 pauliXMat) = _
  rw [DENSITY.embed_castAddEmb_eq_kron, DENSITY.embed_natAddEmb_eq_kron, kron_mul_kron, Matrix.mul_one,
    Matrix.one_mul]

theorem eval_dPrepInv :
    Program.eval (boxes UA OB) ([obInvI (Fin.natAddEmb 1), gI Gate.X (Fin.castAddEmb n)] : Prog m n (1 + n)) =
      kron (op1 pauliXMat) OBᴴ := by
  rw [AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul]
  show embed (Fin.castAddEmb n) (op1 pauliXMat) * embed (Fin.natAddEmb 1) OBᴴ = _
  rw [DENSITY.embed_castAddEmb_eq_kron, DENSITY.embed_natAddEmb_eq_kron, kron_mul_kron, Matrix.mul_one,
    Matrix.one_mul]

theorem pauliX_herm : (op1 pauliXMat)ᴴ = op1 pauliXMat := by
  rw [← op1_conjTranspose, pauliXMat_conjTranspose]

theorem ket_zero_split : (ket 0 : State (1 + n)) = tensor (ket (0 : Qubits 1)) (ket 0) := by
  rw [tensor_ket, BEPROD.zero_eq_append']

theorem act_X_ket0 : act (op1 pauliXMat) (ket (0 : Qubits 1)) = ket 1 := by
  rw [pauliX_eq, act_add, _root_.add_apply, act_sigmaPlus_ket0, act_sigmaMinus_ket0, zero_add]

theorem eval_dProg_block {b : State n} (hb : ‖b‖ = 1) (hOB : IsStatePrep (g := 0) b OB) :
    Program.eval (boxes UA OB) (dProg m n) ∈ unitaryGroup (Qubits (1 + (1 + n))) ℂ ∧
      block (Program.eval (boxes UA OB) (dProg m n)) = Dop b := by
  have hU := hOB.1
  obtain ⟨c, hc, hc0⟩ := prep_eq hb hOB
  have hP : Program.eval (boxes UA OB)
      ([obInvI (Fin.natAddEmb 1), gI Gate.X (Fin.castAddEmb n)] : Prog m n (1 + n)) =
      (Program.eval (boxes UA OB) ([gI Gate.X (Fin.castAddEmb n), obI (Fin.natAddEmb 1)] : Prog m n (1 + n)))ᴴ := by
    rw [eval_dPrep, eval_dPrepInv, kron_conjTranspose, pauliX_herm]
  have hV : kron (op1 pauliXMat) OB ∈ unitaryGroup (Qubits (1 + n)) ℂ := by
    have e : kron (op1 pauliXMat) OB = kron (op1 pauliXMat) (1 : Op n) * kron (1 : Op 1) OB := by
      rw [kron_mul_kron, Matrix.mul_one, Matrix.one_mul]
    rw [e, ← DENSITY.embed_castAddEmb_eq_kron, ← DENSITY.embed_natAddEmb_eq_kron]
    exact mul_mem (embed_mem_unitaryGroup _ (gate_mat_mem_unitaryGroup_and_adjoint Gate.X).1)
      (embed_mem_unitaryGroup _ hU)
  rw [dProg, eval_reflProg _ _ _ hP, eval_dPrep]
  refine ⟨reflOp_mem hV, ?_⟩
  rw [block_reflOp (unitary_mul_conj hV), ket_zero_split, act_kron, act_X_ket0, hc0, tensor_smul_right,
    ketbra_smul, hc, one_smul, Dop]


theorem dProg_isBlockEncoding {b : State n} (hb : ‖b‖ = 1) (hOB : IsStatePrep (g := 0) b OB) :
    IsBlockEncoding 1 1 0 (Dop b) (Program.eval (boxes UA OB) (dProg m n)) := by
  obtain ⟨hU, hB⟩ := eval_dProg_block (UA := UA) (m := m) hb hOB
  refine ⟨hU, one_pos, le_rfl, ?_⟩
  rw [hB, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-! ### `σ_x ⊗ A`: `U_A` on its ancillas and the last `n` wires -/

/-- The wires of `U_A` in `m + (1 + n)` qubits: its `m` ancillas first, then the last `n` wires; the
system qubit, wire `m`, is skipped. -/
def wiresA (m n : ℕ) : Fin (m + n) ↪ Fin (m + (1 + n)) where
  toFun i := if i.val < m then ⟨i.val, by have := i.isLt; omega⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩
  inj' := by
    intro i j h
    by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
      simp only [hi, hj, ↓reduceIte, Fin.mk.injEq] at h <;> apply Fin.ext <;> omega

theorem wiresA_val (i : Fin (m + n)) :
    ((wiresA m n i : Fin (m + (1 + n))) : ℕ) = if i.val < m then i.val else i.val + 1 := by
  change ((if i.val < m then _ else _ : Fin (m + (1 + n))) : ℕ) = _
  split_ifs <;> rfl

theorem wiresA_castAdd (i : Fin m) : wiresA m n (Fin.castAdd n i) = Fin.castAdd (1 + n) i := by
  apply Fin.ext
  rw [wiresA_val, Fin.val_castAdd, ite_eq_left i.isLt, Fin.val_castAdd]

theorem wiresA_natAdd (j : Fin n) : wiresA m n (Fin.natAdd m j) = Fin.natAdd m (Fin.natAdd 1 j) := by
  apply Fin.ext
  rw [wiresA_val, Fin.val_natAdd, ite_eq_right (by omega), Fin.val_natAdd, Fin.val_natAdd]
  omega

theorem append_comp_wiresA (t : Qubits m) (c : Qubits 1) (y : Qubits n) :
    Fin.append t (Fin.append c y) ∘ wiresA m n = Fin.append t y := by
  refine (eq_append_iff _ t y).2 ⟨funext fun i => ?_, funext fun j => ?_⟩
  · simp only [Function.comp_apply, wiresA_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, wiresA_natAdd, Fin.append_right]

theorem agree_wiresA_iff (t t' : Qubits m) (c c' : Qubits 1) (y y' : Qubits n) :
    Agree (wiresA m n) (Fin.append t (Fin.append c y)) (Fin.append t' (Fin.append c' y')) ↔ c = c' := by
  constructor
  · intro h
    funext i
    have hne : ∀ k, wiresA m n k ≠ Fin.natAdd m (Fin.castAdd n i) := by
      intro k hk
      have hv := congrArg Fin.val hk
      have hi := i.isLt
      have hk' := k.isLt
      rw [wiresA_val, Fin.val_natAdd, Fin.val_castAdd] at hv
      split_ifs at hv <;> omega
    have := h _ hne
    simpa only [Fin.append_left, Fin.append_right] using this
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left j => exact absurd (wiresA_castAdd j) (hj _)
    | right j =>
      induction j using Fin.addCases with
      | left i => simp only [Fin.append_left, Fin.append_right]
      | right i => exact absurd (wiresA_natAdd i) (hj _)

theorem embed_wiresA_apply (U : Op (m + n)) (t t' : Qubits m) (c c' : Qubits 1) (y y' : Qubits n) :
    embed (wiresA m n) U (Fin.append t (Fin.append c y)) (Fin.append t' (Fin.append c' y')) =
      (1 : Op 1) c c' * U (Fin.append t y) (Fin.append t' y') := by
  rw [embed_apply, append_comp_wiresA, append_comp_wiresA]
  by_cases h : c = c'
  · rw [ite_eq_left ((agree_wiresA_iff ..).2 h), h, Matrix.one_apply_eq, one_mul]
  · rw [ite_eq_right fun h' => h ((agree_wiresA_iff ..).1 h'), Matrix.one_apply_ne h, zero_mul]

theorem block_embed_wiresA (U : Op (m + n)) :
    block (embed (wiresA m n) U) = kron (1 : Op 1) (block U) := by
  ext y y'
  obtain ⟨c, x, rfl⟩ : ∃ c x, y = Fin.append c x := ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  obtain ⟨c', x', rfl⟩ : ∃ c x, y' = Fin.append c x :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := y')).symm⟩
  rw [block_apply, embed_wiresA_apply, kron_apply, block_apply]

theorem zeroIn_conj_mul_kron {a s : ℕ} (G : Op s) :
    (zeroIn a s)ᴴ * kron (1 : Op a) G = G * (zeroIn a s)ᴴ := by
  ext y z
  obtain ⟨t, w, rfl⟩ : ∃ t w, z = Fin.append t w := ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  rw [zeroIn_conjTranspose_mul_apply, kron_apply, Matrix.mul_apply]
  simp only [zeroIn_conjTranspose_apply]
  by_cases ht : t = 0
  · subst ht
    simp [DENSITY.append_inj]
  · simp [DENSITY.append_inj, ht, Matrix.one_apply_ne (Ne.symm ht)]

theorem block_kron_one_mul {a s : ℕ} (G : Op s) (W : Op (a + s)) :
    block (kron (1 : Op a) G * W) = G * block W := by
  rw [block, block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, zeroIn_conj_mul_kron]
  simp only [Matrix.mul_assoc]

/-- The system qubit, wire `m` of `m + (1 + n)`. -/
def qWire (m n : ℕ) : Fin 1 ↪ Fin (m + (1 + n)) :=
  (Fin.castAddEmb n).trans (Fin.natAddEmb m)

/-- `σ_x ⊗ A`: `U_A` on `wiresA`, then `X` on the system qubit. -/
def xaProg (m n : ℕ) : Prog m n (m + (1 + n)) :=
  [uaI (wiresA m n), gI Gate.X (qWire m n)]

theorem eval_xaProg :
    Program.eval (boxes UA OB) (xaProg m n) = embed (qWire m n) (op1 pauliXMat) * embed (wiresA m n) UA := by
  rw [xaProg, AA.Program.eval_cons, AA.Program.eval_cons, AA.Program.eval_nil, Matrix.one_mul]
  rfl

theorem embed_qWire (M : Op 1) : embed (qWire m n) M = kron (1 : Op m) (kron M (1 : Op n)) := by
  rw [qWire, embed_trans_natAdd, DENSITY.embed_castAddEmb_eq_kron]
  rfl

theorem xaProg_isBlockEncoding {α : ℝ} {A : Op n} (hUA : IsBlockEncoding α m 0 A UA) :
    IsBlockEncoding α m 0 (kron (op1 pauliXMat) A) (Program.eval (boxes UA OB) (xaProg m n)) := by
  obtain ⟨hU, hα, -, hA⟩ := hUA
  have hA' : A = (α : ℂ) • block UA := sub_eq_zero.1 (norm_le_zero_iff.1 hA)
  refine ⟨?_, hα, le_rfl, ?_⟩
  · rw [eval_xaProg]
    exact mul_mem (embed_mem_unitaryGroup _ (gate_mat_mem_unitaryGroup_and_adjoint Gate.X).1)
      (embed_mem_unitaryGroup _ hU)
  · rw [eval_xaProg, embed_qWire, block_kron_one_mul, block_embed_wiresA, kron_mul_kron, Matrix.mul_one,
      Matrix.one_mul, ← kron_smul_right, ← hA', sub_self, norm_zero]

/-! ### Products and relabelled ancillas -/

/-- `BEPROD.prodOp` as a program: `V` first, on its ancillas and the system, then `U`. -/
def prodProg {a b s : ℕ} (PU : Prog m n (a + s)) (PV : Prog m n (b + s)) : Prog m n (a + b + s) :=
  Circuit.mapWires (BEPROD.wiresV a b s) PV ++ Circuit.mapWires (BEPROD.wiresU a b s) PU

theorem eval_prodProg {a b s : ℕ} (PU : Prog m n (a + s)) (PV : Prog m n (b + s)) (U : ∀ j, Op (size m n j)) :
    Program.eval U (prodProg PU PV) = BEPROD.prodOp (Program.eval U PU) (Program.eval U PV) := by
  rw [prodProg, AA.Program.eval_append, eval_mapWires', eval_mapWires']
  rfl

/-- The relabelling of `a` ancillas as `a'`, for `a = a'`. -/
def castEmb (a a' s : ℕ) (h : a = a') : Fin (a + s) ↪ Fin (a' + s) :=
  (finCongr (by omega)).toEmbedding

theorem castEmb_val {a a' s : ℕ} (h : a = a') (i : Fin (a + s)) : ((castEmb a a' s h i : Fin (a' + s)) : ℕ) = i :=
  rfl

theorem append_comp_castEmb {a a' s : ℕ} (h : a = a') (y : Qubits s) :
    Fin.append (0 : Qubits a') y ∘ castEmb a a' s h = Fin.append (0 : Qubits a) y := by
  refine (eq_append_iff _ _ y).2 ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have e : castEmb a a' s h (Fin.castAdd s i) = Fin.castAdd s (Fin.cast h i) := Fin.ext rfl
    simp only [Function.comp_apply, e, Fin.append_left]
    rfl
  · have e : castEmb a a' s h (Fin.natAdd a j) = Fin.natAdd a' j := Fin.ext (by simp [castEmb_val, h])
    simp only [Function.comp_apply, e, Fin.append_right]

theorem block_embed_cast {a a' s : ℕ} (h : a = a') (X : Op (a + s)) :
    block (embed (castEmb a a' s h) X) = block X := by
  ext y y'
  rw [block_apply, block_apply, embed_apply, ite_eq_left, append_comp_castEmb, append_comp_castEmb]
  intro j hj
  exact absurd (show castEmb a a' s h ⟨j.val, by have := j.isLt; omega⟩ = j from Fin.ext rfl) (hj _)

/-! ### `H₁` -/

/-- `D (σ_x ⊗ A) D` on `1 + m + 1` ancillas (item `BEPROD`). -/
def h1Raw (m n : ℕ) : Prog m n (1 + m + 1 + (1 + n)) :=
  prodProg (prodProg (dProg m n) (xaProg m n)) (dProg m n)

/-- **The encoding of `H₁`** on `m + 2` ancillas. -/
def h1Prog (m n : ℕ) : Prog m n ((m + 2) + (1 + n)) :=
  Circuit.mapWires (castEmb (1 + m + 1) (m + 2) (1 + n) (by omega)) (h1Raw m n)

theorem h1Prog_isBlockEncoding {α : ℝ} {A : Op n} {b : State n} (hUA : IsBlockEncoding α m 0 A UA)
    (hb : ‖b‖ = 1) (hOB : IsStatePrep (g := 0) b OB) :
    IsBlockEncoding α (m + 2) 0 (H1 A b) (Program.eval (boxes UA OB) (h1Prog m n)) := by
  have hD := dProg_isBlockEncoding (UA := UA) (m := m) hb hOB
  have hXA := xaProg_isBlockEncoding (OB := OB) hUA
  have h1 := BEPROD.lemma53 (1 + n) 1 m 1 α 0 0 _ _ _ _ hD hXA
  have h2 := BEPROD.lemma53 (1 + n) (1 + m) 1 (1 * α) 1 _ 0 _ _ _ _ h1 hD
  simp only [one_mul, mul_one, mul_zero, add_zero] at h2
  rw [← H1_eq_D] at h2
  obtain ⟨hU, hα, -, hn⟩ := h2
  refine ⟨?_, hα, le_rfl, ?_⟩
  · rw [h1Prog, eval_mapWires']
    exact embed_mem_unitaryGroup _ (by rw [h1Raw, eval_prodProg, eval_prodProg]; exact hU)
  · rw [h1Prog, eval_mapWires', block_embed_cast, h1Raw, eval_prodProg, eval_prodProg]
    exact hn

theorem calls_dProg (i : Box) (c : Call) : Program.calls i c (dProg m n) = qbCalls i c := by
  unfold dProg reflProg
  simp only [calls_append, calls_mapWires, calls_ofCircuit]
  cases i <;> cases c <;> rfl

theorem calls_xaProg (i : Box) (c : Call) :
    Program.calls i c (xaProg m n) = if i = Box.UA ∧ c = Call.fwd then 1 else 0 := by
  cases i <;> cases c <;> rfl

/-- **`H1Enc`**. -/
theorem h1Enc : H1Enc := by
  intro m n
  refine ⟨h1Prog m n, fun i c => ?_, fun α A UA b OB hUA hb hOB => h1Prog_isBlockEncoding hUA hb hOB⟩
  rw [h1Prog, calls_mapWires, h1Raw, prodProg, calls_append, calls_mapWires, calls_mapWires, prodProg,
    calls_append, calls_mapWires, calls_mapWires, calls_dProg, calls_xaProg]
  cases i <;> cases c <;> rfl

end

end QCertBench.LTQLSP
