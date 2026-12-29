import QAlgLib.LIUSELECT.Kt9

/-!
# LIUSELECT, part 2: programs exact given the catalyst (proof tools)

Tools for `StatementPart2.ExactOp` (`φ ⊗ |0^w⟩ ⊗ |Ψ⟩ ↦ Uφ ⊗ |0^w⟩ ⊗ |Ψ⟩`):
* `exactOp_of_ket`, `exactOp_append`: it suffices to check basis states; programs compose.
* `exactOp_perm`: a program that permutes the basis labels of the query, with the work qubits
  clean and the catalyst unchanged, implements the permutation operator.
* `exactOp_query`: a program on the query wires.
* `lift`, `act_embed_lift`: a program placed on some wires of a larger register, the others holding
  a fixed basis label.
* `adjProg`: Liu26 p. 19, "Reversing the circuit and replacing each gate by its adjoint implements
  `U†`": the reversed program with `H† = H`, `S† = S³`, `T† = S³T`, `CNOT† = CNOT` (`ctSdg`,
  `ctTdg` of item `CTMODEL`), the same T-count.
* `exactOp_uncontrol`: a program for `controlled U` with its control moved into a work qubit that
  `X` gates set to `|1⟩` and back implements `U`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-! ## Injective maps from `Fin.append` -/

lemma append_inj9 {m k N : ℕ} {a : Fin m → Fin N} {b : Fin k → Fin N}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    Function.Injective (Fin.append a b) := by
  intro x y
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro h
  · rw [ha h]
  · exact absurd h (hab i j)
  · exact absurd h.symm (hab j i)
  · rw [hb h]

/-! ## Exact programs -/

section Exact

variable {n w B : ℕ}

/-- The input `φ ⊗ |0^w⟩ ⊗ |Ψ⟩`. -/
def inSt (w B : ℕ) (φ : State n) : State ((n + w) + (B + 1)) :=
  tensor (tensor φ (ket (0 : Qubits w))) (catalyst B)

lemma inSt_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) (v : ι → State n) :
    inSt w B (∑ i, c i • v i) = ∑ i, c i • inSt w B (v i) := by
  simp only [inSt, tensor_sum_left', tensor_smul_left]

lemma exactOp_of_ket {C : Program ((n + w) + (B + 1))} {U : Op n}
    (h : ∀ z : Qubits n, act (progOp C) (inSt w B (ket z)) = inSt w B (act U (ket z))) :
    ExactOp C U := by
  intro φ
  show act (progOp C) (inSt w B φ) = inSt w B (act U φ)
  rw [eq_sum_ket φ]
  simp only [map_sum, map_smul, inSt_sum, h]

lemma exactOp_append {C₁ C₂ : Program ((n + w) + (B + 1))} {U₁ U₂ : Op n}
    (h₁ : ExactOp C₁ U₁) (h₂ : ExactOp C₂ U₂) : ExactOp (C₁ ++ C₂) (U₂ * U₁) := by
  intro φ
  rw [progOp_append, act_mul_apply'', h₁, h₂, act_mul_apply'']

/-- The operator of a map of basis labels. -/
def permOp9 {n : ℕ} (π : Qubits n → Qubits n) : Op n :=
  Matrix.of fun z' z => if z' = π z then 1 else 0

lemma act_permOp9_ket {n : ℕ} (π : Qubits n → Qubits n) (z : Qubits n) :
    act (permOp9 π) (ket z) = ket (π z) := by
  rw [act_ket]
  ext z'
  simp [permOp9, ket_apply]

lemma inSt_ket (z : Qubits n) :
    inSt w B (ket z) = ∑ k, catalyst B k • ket (Fin.append (Fin.append z (0 : Qubits w)) k) := by
  unfold inSt
  conv_lhs => rw [eq_sum_ket (catalyst B)]
  rw [tensor_sum_right']
  simp only [tensor_smul_right, tensor_ket]

/-- **A permutation of the query's basis labels** with clean work qubits and the catalyst
untouched. -/
lemma exactOp_perm {C : Program ((n + w) + (B + 1))} {π : Qubits n → Qubits n}
    (h : ∀ (z : Qubits n) (k : Qubits (B + 1)),
      Maps C (Fin.append (Fin.append z 0) k) (Fin.append (Fin.append (π z) 0) k)) :
    ExactOp C (permOp9 π) := by
  refine exactOp_of_ket fun z => ?_
  rw [act_permOp9_ket, inSt_ket, inSt_ket, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, h z k]

/-- The query's wires in the big register. -/
def qEmb (n w B : ℕ) : Fin n ↪ Fin ((n + w) + (B + 1)) :=
  (Fin.castAddEmb w).trans (Fin.castAddEmb (B + 1))

/-- **A program on the query's wires.** -/
lemma exactOp_query (P : Program n) :
    ExactOp (w := w) (B := B) (Circuit.mapWires (qEmb n w B) P) (progOp P) := by
  intro φ
  rw [progOp_mapWires, qEmb, act_embed_trans_castAdd',
    ← Function.Embedding.refl_trans (Fin.castAddEmb w), act_embed_trans_castAdd', embed_refl]

end Exact

/-! ## Placing a program on some wires -/

/-- The state `s` of `a` qubits placed on the wires `e`, the other wires holding the label `b`. -/
def lift {a N : ℕ} (e : Fin a ↪ Fin N) (b : Qubits N) (s : State a) : State N :=
  WithLp.toLp 2 fun x => if Agree e b x then s (x ∘ e) else 0

lemma lift_apply {a N : ℕ} (e : Fin a ↪ Fin N) (b : Qubits N) (s : State a) (x : Qubits N) :
    lift e b s x = if Agree e b x then s (x ∘ e) else 0 :=
  rfl

/-- **An operator on the wires `e` acts on the placed state.** -/
theorem act_embed_lift {a N : ℕ} (e : Fin a ↪ Fin N) (b : Qubits N) (M : Op a) (s : State a) :
    act (embed e M) (lift e b s) = lift e b (act M s) := by
  ext x
  show act (embed e M) (lift e b s) x = lift e b (act M s) x
  rw [act_apply, lift_apply]
  by_cases hx : Agree e b x
  · rw [ite_eq_left hx, act_apply,
      sum_agree e x (fun y => embed e M x y * lift e b s y)
        (fun y hy => by rw [embed_apply, ite_eq_right hy, zero_mul])]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [embed_apply, ite_eq_left (agree_fill e v x), fill_comp, lift_apply,
      ite_eq_left (hx.trans (agree_fill e v x)), fill_comp]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [embed_apply, lift_apply]
    by_cases h1 : Agree e x y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hx (h2.trans h1.symm), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-! ## The adjoint program -/

/-- The adjoint of a letter as letters: `H† = H`, `S† = S³`, `T† = S³T` (`T` first), `CNOT† = CNOT`
(item `CTMODEL`'s `ctSdg`, `ctTdg`). -/
def adjList : {k : ℕ} → CTGate k → List (CTGate k)
  | _, .H => [.H]
  | _, .S => [.S, .S, .S]
  | _, .T => [.T, .S, .S, .S]
  | _, .CNOT => [.CNOT]

/-- The adjoint of one instruction, on the same wires. -/
def adjInstr {N : ℕ} (i : Instr CTGate N) : Program N :=
  (adjList i.gate).map fun g => ⟨g, i.wires⟩

/-- **The adjoint program**: the instructions in reverse order, each replaced by its adjoint. -/
def adjProg {N : ℕ} (C : Program N) : Program N :=
  (C.reverse.map adjInstr).flatten

lemma progOp_onWires {N k : ℕ} (w : Fin k ↪ Fin N) (L : List (CTGate k)) :
    progOp (L.map fun g => (⟨g, w⟩ : Instr CTGate N)) =
      embed w ((L.map (ctMat k)).reverse.prod) := by
  induction L with
  | nil => simp [progOp, embed_one]
  | cons g L ih =>
    show Circuit.eval ctMat (⟨g, w⟩ :: L.map fun g => (⟨g, w⟩ : Instr CTGate N)) = _
    rw [Circuit.eval_cons]
    show progOp (L.map fun g => (⟨g, w⟩ : Instr CTGate N)) * embed w (ctMat k g) = _
    rw [ih, ← embed_mul, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]

lemma adjList_prod {k : ℕ} (g : CTGate k) :
    ((adjList g).map (ctMat k)).reverse.prod = (ctMat k g)ᴴ := by
  cases g with
  | H =>
    simp only [adjList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    show op1 hadamardMat = (op1 hadamardMat)ᴴ
    rw [← op1_conjTranspose, hadamardMat_conjTranspose]
  | S =>
    simp only [adjList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append, List.prod_cons, List.prod_nil,
      mul_one]
    show op1 (phaseMat (Real.pi / 2)) * (op1 (phaseMat (Real.pi / 2)) *
      op1 (phaseMat (Real.pi / 2))) = (op1 (phaseMat (Real.pi / 2)))ᴴ
    rw [← op1_mul, ← op1_mul, ← op1_conjTranspose, phaseMat_conjTranspose, phaseMat_mul,
      phaseMat_mul]
    congr 1
    exact phaseMat_periodic (by ring)
  | T =>
    simp only [adjList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append, List.prod_cons, List.prod_nil,
      mul_one]
    show op1 (phaseMat (Real.pi / 2)) * (op1 (phaseMat (Real.pi / 2)) *
      (op1 (phaseMat (Real.pi / 2)) * op1 (phaseMat (Real.pi / 4)))) =
        (op1 (phaseMat (Real.pi / 4)))ᴴ
    rw [← op1_mul, ← op1_mul, ← op1_mul, ← op1_conjTranspose, phaseMat_conjTranspose,
      phaseMat_mul, phaseMat_mul, phaseMat_mul]
    congr 1
    exact phaseMat_periodic (by ring)
  | CNOT =>
    simp only [adjList, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_cons, List.prod_nil, mul_one]
    show controlled (op1 pauliXMat) = (controlled (op1 pauliXMat))ᴴ
    rw [controlled_conjTranspose, ← op1_conjTranspose, pauliXMat_conjTranspose]

lemma progOp_adjInstr {N : ℕ} (i : Instr CTGate N) :
    progOp (adjInstr i) = (i.eval ctMat)ᴴ := by
  rw [adjInstr, progOp_onWires, adjList_prod, Instr.eval, embed_conjTranspose]

/-- **The adjoint program implements the adjoint.** -/
theorem progOp_adjProg {N : ℕ} (C : Program N) : progOp (adjProg C) = (progOp C)ᴴ := by
  induction C with
  | nil => simp [adjProg, progOp]
  | cons i C ih =>
    have h : adjProg (i :: C) = adjProg C ++ adjInstr i := by
      simp [adjProg]
    rw [h, progOp_append, ih, progOp_adjInstr]
    show _ = (Circuit.eval ctMat (i :: C))ᴴ
    rw [Circuit.eval_cons, conjTranspose_mul]
    rfl

lemma tCount_adjInstr {N : ℕ} (i : Instr CTGate N) : tCount (adjInstr i) = tCount [i] := by
  obtain ⟨g, w⟩ := i
  cases g <;> simp [adjInstr, adjList, tCount, Circuit.count, isT]

lemma tCount_adjProg {N : ℕ} (C : Program N) : tCount (adjProg C) = tCount C := by
  induction C with
  | nil => simp [adjProg]
  | cons i C ih =>
    have h : adjProg (i :: C) = adjProg C ++ adjInstr i := by
      simp [adjProg]
    have h2 : i :: C = [i] ++ C := rfl
    rw [h, tCount_append, ih, tCount_adjInstr, h2, tCount_append, add_comm]

/-- **The adjoint program is exact for `U†`.** -/
theorem exactOp_adjProg {n w B : ℕ} {C : Program ((n + w) + (B + 1))} {U : Op n}
    (hC : ExactOp C U) (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ExactOp (adjProg C) Uᴴ := by
  intro φ
  rw [progOp_adjProg]
  have hP := progOp_mem_unitaryGroup C
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  have hPP : (progOp C)ᴴ * progOp C = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hP
  have h1 := hC (act Uᴴ φ)
  rw [← act_mul_apply'', hUU, act_one, one_apply_eq_self] at h1
  rw [← h1, ← act_mul_apply'', hPP, act_one, one_apply_eq_self]

/-! ## A controlled program with its control fixed to `|1⟩` -/

section Uncontrol

variable {n w B : ℕ}

/-- The control wire, now the first work wire. -/
def ucC (n w B : ℕ) : Fin ((n + (1 + w)) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.natAdd n (Fin.castAdd w 0))

/-- The wires of the controlled program in the new register. -/
def ucW (n w B : ℕ) : Fin (((1 + n) + w) + (B + 1)) → Fin ((n + (1 + w)) + (B + 1)) :=
  Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => ucC n w B)
    (fun i : Fin n => Fin.castAdd (B + 1) (Fin.castAdd (1 + w) i)))
    (fun j : Fin w => Fin.castAdd (B + 1) (Fin.natAdd n (Fin.natAdd 1 j))))
    (fun l : Fin (B + 1) => Fin.natAdd (n + (1 + w)) l)

lemma ucW_inj : Function.Injective (ucW n w B) := by
  refine append_inj9 (append_inj9 (append_inj9 ?_ ?_ ?_) ?_ ?_) ?_ ?_
  · intro i j _
    exact Subsingleton.elim i j
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro i j h
    simp [ucC, Fin.ext_iff] at h
    omega
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ucC, Fin.ext_iff] <;> omega
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ucC, Fin.ext_iff] <;> omega
    · simp [Fin.ext_iff]
      omega

/-- The wire map as an embedding. -/
def ucE (n w B : ℕ) : Fin (((1 + n) + w) + (B + 1)) ↪ Fin ((n + (1 + w)) + (B + 1)) :=
  ⟨ucW n w B, ucW_inj⟩

@[simp] lemma ucE_ctl (i : Fin 1) :
    ucE n w B (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.castAdd n i))) = ucC n w B := by
  simp [ucE, ucW]

@[simp] lemma ucE_q (j : Fin n) :
    ucE n w B (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.natAdd 1 j))) =
      Fin.castAdd (B + 1) (Fin.castAdd (1 + w) j) := by
  simp [ucE, ucW]

@[simp] lemma ucE_w (j : Fin w) :
    ucE n w B (Fin.castAdd (B + 1) (Fin.natAdd (1 + n) j)) =
      Fin.castAdd (B + 1) (Fin.natAdd n (Fin.natAdd 1 j)) := by
  simp [ucE, ucW]

@[simp] lemma ucE_c (l : Fin (B + 1)) :
    ucE n w B (Fin.natAdd ((1 + n) + w) l) = Fin.natAdd (n + (1 + w)) l := by
  simp [ucE, ucW]

lemma agree_ucE (b x : Qubits ((n + (1 + w)) + (B + 1))) : Agree (ucE n w B) b x := by
  intro j hj
  exfalso
  revert hj
  refine Fin.addCases (fun j => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
    · intro h
      exact h (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.natAdd 1 i))) (ucE_q i)
    · refine Fin.addCases (fun c => ?_) (fun j => ?_) j
      · intro h
        refine h (Fin.castAdd (B + 1) (Fin.castAdd w (Fin.castAdd n 0))) ?_
        rw [ucE_ctl, ucC, Fin.fin_one_eq_zero c]
      · intro h
        exact h (Fin.castAdd (B + 1) (Fin.natAdd (1 + n) j)) (ucE_w j)
  · intro h
    exact h (Fin.natAdd ((1 + n) + w) l) (ucE_c l)

/-- The work label with the control qubit set. -/
def zeta1 (w : ℕ) : Qubits (1 + w) := Fin.append ![1] (0 : Qubits w)

lemma lift_ucE (ψ : State n) :
    lift (ucE n w B) 0 (tensor (tensor (tensor (ket ![1]) ψ) (ket (0 : Qubits w))) (catalyst B)) =
      tensor (tensor ψ (ket (zeta1 w))) (catalyst B) := by
  ext x
  show lift (ucE n w B) 0 _ x = _
  rw [lift_apply, ite_eq_left (agree_ucE 0 x)]
  simp only [tensor_apply, ket_apply, Function.comp_apply, ucE_ctl, ucE_q, ucE_w, ucE_c]
  have hz : ((fun j : Fin (1 + w) => x (Fin.castAdd (B + 1) (Fin.natAdd n j))) = zeta1 w) ↔
      ((fun _ : Fin 1 => x (ucC n w B)) = ![1] ∧
        (fun j : Fin w => x (Fin.castAdd (B + 1) (Fin.natAdd n (Fin.natAdd 1 j)))) = 0) := by
    rw [zeta1, eq_append_iff]
    have e : (fun i : Fin 1 => x (Fin.castAdd (B + 1) (Fin.natAdd n (Fin.castAdd w i)))) =
        fun _ : Fin 1 => x (ucC n w B) := by
      funext i
      rw [ucC, Fin.fin_one_eq_zero i]
    rw [e]
  by_cases h1 : (fun _ : Fin 1 => x (ucC n w B)) = ![1] <;>
    by_cases h2 : (fun j : Fin w => x (Fin.castAdd (B + 1) (Fin.natAdd n (Fin.natAdd 1 j)))) = 0 <;>
    simp [h1, h2, hz]

lemma act_proj_ket {m : ℕ} (a y : Qubits m) :
    act (proj a) (ket y) = if y = a then ket a else 0 := by
  rw [act_ket]
  ext x
  show proj a x y = (if y = a then ket a else 0) x
  rw [proj, Matrix.single_apply]
  by_cases h : y = a
  · subst h
    rw [ite_eq_left rfl, ket_apply]
    by_cases hx : x = y
    · subst hx
      simp
    · simp [hx, Ne.symm hx]
  · rw [ite_eq_right h]
    simp [Ne.symm h]

lemma reindex_add9 {α β' : Type*} (e : α ≃ β') (A A' : Matrix α α ℂ) :
    reindex e e (A + A') = reindex e e A + reindex e e A' := by
  ext i j
  simp [reindex_apply]

lemma act_controlled_one {k : ℕ} (U : Op k) (ψ : State k) :
    act (controlled U) (tensor (ket ![1]) ψ) = tensor (ket ![1]) (act U ψ) := by
  rw [controlled_eq, reindex_add9, act_add, ContinuousLinearMap.add_apply, act_reindex_kronecker,
    act_reindex_kronecker, act_proj_ket, act_proj_ket, ite_eq_right vec1_zero_ne_one.symm,
    ite_eq_left rfl, tensor_zero_left, zero_add]

/-- Changing one work qubit of a basis label. -/
lemma append_add_single {m k : ℕ} (z : Qubits n) (ζ : Qubits m) (y : Qubits k) (j : Fin m)
    (b : Fin 2) :
    Fin.append (Fin.append z ζ) y + Pi.single (Fin.castAdd k (Fin.natAdd n j)) b =
      Fin.append (Fin.append z (ζ + Pi.single j b)) y := by
  funext x
  refine Fin.addCases (fun x => ?_) (fun l => ?_) x
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · simp [Pi.single_apply, castAdd_ne_natAdd]
    · simp only [Pi.add_apply, Fin.append_left, Fin.append_right, Pi.single_apply,
        Fin.castAdd_inj, Fin.natAdd_inj]
  · simp [Pi.single_apply, (castAdd_ne_natAdd _ _).symm]

/-- **`X` on one work qubit.** -/
lemma act_ctX_work {m : ℕ} (ψ : State n) (ζ : Qubits m) (j : Fin m) :
    act (progOp (ctX (Fin.castAdd (B + 1) (Fin.natAdd n j))))
        (tensor (tensor ψ (ket ζ)) (catalyst B)) =
      tensor (tensor ψ (ket (ζ + Pi.single j 1))) (catalyst B) := by
  rw [eq_sum_ket ψ, eq_sum_ket (catalyst B)]
  simp only [tensor_sum_left', tensor_sum_right', tensor_smul_left, tensor_smul_right, map_sum,
    map_smul, tensor_ket]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [maps_X, append_add_single]

lemma zero_add_single1 : (0 : Qubits (1 + w)) + Pi.single (Fin.castAdd w 0) 1 = zeta1 w := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · rw [Fin.fin_one_eq_zero i]
    simp [zeta1]
  · simp [zeta1, Pi.single_apply, (castAdd_ne_natAdd _ _).symm]

lemma zeta1_add_single1 : zeta1 w + Pi.single (Fin.castAdd w 0) 1 = 0 := by
  rw [← zero_add_single1, add_assoc, qubits_add_self, add_zero]

/-- **The control set to `|1⟩`**: `X`, the controlled program on the wires `ucE`, `X`. -/
theorem exactOp_uncontrol {C : Program (((1 + n) + w) + (B + 1))} {U : Op n}
    (hC : ExactOp C (controlled U)) :
    ExactOp (ctX (ucC n w B) ++ Circuit.mapWires (ucE n w B) C ++ ctX (ucC n w B)) U := by
  intro φ
  rw [progOp_append, progOp_append, act_mul_apply'', act_mul_apply'', ucC, act_ctX_work,
    zero_add_single1, ← lift_ucE, progOp_mapWires, act_embed_lift]
  have h := hC (tensor (ket ![1]) φ)
  rw [act_controlled_one] at h
  rw [h, lift_ucE, act_ctX_work, zeta1_add_single1]

lemma tCount_uncontrol (C : Program (((1 + n) + w) + (B + 1))) :
    tCount (ctX (ucC n w B) ++ Circuit.mapWires (ucE n w B) C ++ ctX (ucC n w B)) = tCount C := by
  rw [tCount_append, tCount_append, tCount_ctX, tCount_mapWires]
  omega

end Uncontrol

end

end QAlgLib.LIUSELECT
