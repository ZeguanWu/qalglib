import QCertBench.DYSONSIM.Statement
import QCertBench.QUBSIM.Program
import QCertBench.UNCOMPUTE.Basic

/-!
# DYSONSIM: operators built from elementary gates

`Realizable U` says that `U` is the operator of a circuit of CIRCUIT's elementary gates. The non-query
parts of the program of Theorem 3 (`U`, `COMP`, `SWAP`, `LT`, `ADD`, `COEF`, `REF`) are all of this form, so
none of them is a free primitive (rule 3).

* closure: products, adjoints, wires, control (`Realizable.controlled`), branching on the first wire;
* `realizable_perm`: every permutation of the basis labels;
* `realizable_diag`: every diagonal of phases, on at least one qubit;
* `exists_prep`: every state with non-negative real amplitudes is `X|0⟩` for a realizable `X`.

The gate counts of these circuits are not part of the target (issue DSIM-1).
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

/-- The operator of a circuit of elementary gates. -/
abbrev gop {n : ℕ} (C : Circuit Gate n) : Op n :=
  Circuit.eval (fun _ g => g.mat) C

/-- `U` is the operator of a circuit of elementary gates. -/
def Realizable {n : ℕ} (U : Op n) : Prop :=
  ∃ C : Circuit Gate n, gop C = U

namespace Realizable

variable {n : ℕ}

/-- The circuit of a realizable operator. -/
def circ {U : Op n} (h : Realizable U) : Circuit Gate n := Classical.choose h

lemma gop_circ {U : Op n} (h : Realizable U) : Circuit.eval (fun _ g => g.mat) h.circ = U :=
  Classical.choose_spec h

lemma one : Realizable (1 : Op n) := ⟨[], rfl⟩

lemma mul {U V : Op n} (hU : Realizable U) (hV : Realizable V) : Realizable (U * V) := by
  obtain ⟨C, rfl⟩ := hU
  obtain ⟨D, rfl⟩ := hV
  exact ⟨D ++ C, Circuit.eval_append _ _ _⟩

lemma embed {k : ℕ} (w : Fin k ↪ Fin n) {U : Op k} (hU : Realizable U) :
    Realizable (CIRCUIT.embed w U) := by
  obtain ⟨C, rfl⟩ := hU
  exact ⟨Circuit.mapWires w C, AE.eval_mapWires _ w C⟩

lemma gate {k : ℕ} (g : Gate k) (w : Fin k ↪ Fin n) : Realizable (CIRCUIT.embed w g.mat) :=
  ⟨[⟨g, w⟩], by
    show (1 : Op n) * CIRCUIT.embed w g.mat = _
    rw [Matrix.one_mul]⟩

lemma conjTranspose {U : Op n} (hU : Realizable U) : Realizable Uᴴ := by
  obtain ⟨C, rfl⟩ := hU
  exact ⟨Circuit.inverse (fun _ g => g.adjoint) C,
    Circuit.eval_inverse _ _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).2) C⟩

lemma mem_unitaryGroup {U : Op n} (hU : Realizable U) : U ∈ unitaryGroup (Qubits n) ℂ := by
  obtain ⟨C, rfl⟩ := hU
  exact Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) C

/-- A control on every gate of a circuit. -/
lemma controlled {U : Op n} (hU : Realizable U) : Realizable (CIRCUIT.controlled U) := by
  obtain ⟨C, rfl⟩ := hU
  induction C with
  | nil =>
    show Realizable (CIRCUIT.controlled (1 : Op n))
    rw [controlled_one]
    exact one
  | cons i C ih =>
    have h : gop (i :: C) = gop C * CIRCUIT.embed i.wires i.gate.mat := rfl
    rw [h, ← controlled_mul, QUBSIM.controlled_embed]
    refine ih.mul ?_
    exact gate (Gate.ctrl i.gate) (QUBSIM.liftW i.wires)

end Realizable

/-! ## Branching on the first wire -/

section Branch

variable {m : ℕ}

/-- `|0⟩⟨0|`, `|1⟩⟨1|`. -/
abbrev p0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
abbrev p1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- `|0⟩⟨0| ⊗ X + |1⟩⟨1| ⊗ Y`. -/
def branch (X Y : Op m) : Op (1 + m) :=
  QSP.anc p0 X + QSP.anc p1 Y

lemma anc_zero_left {k : ℕ} (B : Op k) : QSP.anc (0 : Matrix (Fin 2) (Fin 2) ℂ) B = 0 := by
  ext x y
  simp [QSP.anc_apply, op1]

lemma realizable_anc_gate (g : Gate 1) (A : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.mat = op1 A) :
    Realizable (QSP.anc A (1 : Op m)) := by
  rw [← QSP.embed_op1_eq, ← hg]
  exact Realizable.gate g _

/-- **Branching**, from controlled circuits and `X` on the first wire. -/
lemma Realizable.branch {X Y : Op m} (hX : Realizable X) (hY : Realizable Y) :
    Realizable (branch X Y) := by
  have hF : Realizable (QSP.anc pauliXMat (1 : Op m)) := realizable_anc_gate Gate.X _ rfl
  have h : DYSONSIM.branch X Y = CIRCUIT.controlled Y *
      (QSP.anc pauliXMat 1 * (CIRCUIT.controlled X * QSP.anc pauliXMat 1)) := by
    have e1 : pauliXMat * p0 * pauliXMat = p1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]
    have e2 : pauliXMat * p1 * pauliXMat = p0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]
    have e3 : (p0 * p1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e4 : (p1 * p0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e5 : (p0 * p0 : Matrix (Fin 2) (Fin 2) ℂ) = p0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e6 : (p1 * p1 : Matrix (Fin 2) (Fin 2) ℂ) = p1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hA : QSP.anc pauliXMat (1 : Op m) * ((QSP.anc p0 1 + QSP.anc p1 X) * QSP.anc pauliXMat 1) =
        QSP.anc p1 1 + QSP.anc p0 X := by
      rw [Matrix.add_mul, Matrix.mul_add, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul]
      simp only [Matrix.mul_one, Matrix.one_mul]
      rw [← Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2]
    rw [QSP.controlled_eq_anc Y, QSP.controlled_eq_anc X, hA, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [e3, e4, e5, e6, anc_zero_left, anc_zero_left, DYSONSIM.branch]
    simp
  rw [h]
  exact hY.controlled.mul (hF.mul (hX.controlled.mul hF))

lemma act_branch_zero (X Y : Op m) (φ : State m) :
    act (branch X Y) (tensor (ket ![0]) φ) = tensor (ket ![0]) (act X φ) := by
  have h : act (branch X Y) = act (QSP.anc p0 X) + act (QSP.anc p1 Y) := act_add _ _
  rw [h, ContinuousLinearMap.add_apply, QSP.anc, QSP.anc, act_reindex_kronecker, act_reindex_kronecker,
    act_op1_ket, act_op1_ket]
  ext z
  simp [tensor_apply, p0, p1]

lemma act_branch_one (X Y : Op m) (φ : State m) :
    act (branch X Y) (tensor (ket ![1]) φ) = tensor (ket ![1]) (act Y φ) := by
  have h : act (branch X Y) = act (QSP.anc p0 X) + act (QSP.anc p1 Y) := act_add _ _
  rw [h, ContinuousLinearMap.add_apply, QSP.anc, QSP.anc, act_reindex_kronecker, act_reindex_kronecker,
    act_op1_ket, act_op1_ket]
  ext z
  simp [tensor_apply, p0, p1]

end Branch

/-! ## Labels of `1 + m` wires -/

section Labels

variable {m : ℕ}

/-- The first bit. -/
def hd (z : Qubits (1 + m)) : Fin 2 := z (Fin.castAdd m 0)

/-- The other bits. -/
def tl (z : Qubits (1 + m)) : Qubits m := fun j => z (Fin.natAdd 1 j)

/-- A label from its first bit and the others. -/
def mk (b : Fin 2) (x : Qubits m) : Qubits (1 + m) := Fin.append ![b] x

@[simp] lemma hd_mk (b : Fin 2) (x : Qubits m) : hd (mk b x) = b := by
  simp [hd, mk, Fin.append_left]

@[simp] lemma tl_mk (b : Fin 2) (x : Qubits m) : tl (mk b x) = x := by
  funext j
  simp [tl, mk, Fin.append_right]

@[simp] lemma mk_hd_tl (z : Qubits (1 + m)) : mk (hd z) (tl z) = z := by
  funext i
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [mk, Fin.append_left, Subsingleton.elim c 0]
    rfl
  · rw [mk, Fin.append_right]
    rfl

lemma mk_tl_of_hd {z : Qubits (1 + m)} {b : Fin 2} (h : hd z = b) : mk b (tl z) = z := by
  rw [← h]
  exact mk_hd_tl z

lemma label_ext {y z : Qubits (1 + m)} (h : hd y = hd z) (h' : tl y = tl z) : y = z := by
  rw [← mk_hd_tl y, ← mk_hd_tl z, h, h']

/-- `op1 A` on the first bits, as entries of `A`. -/
lemma op1_castAdd (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Qubits (1 + m)) :
    op1 A (fun i => x (Fin.castAdd m i)) (fun i => y (Fin.castAdd m i)) = A (hd x) (hd y) :=
  rfl

lemma anc_apply' (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op m) (x y : Qubits (1 + m)) :
    QSP.anc A B x y = A (hd x) (hd y) * B (tl x) (tl y) :=
  QSP.anc_apply A B x y

end Labels

/-! ## Permutations of the labels -/

section Perm

variable {n : ℕ}

/-- The permutation matrix of `π`. -/
def permOp (π : Equiv.Perm (Qubits n)) : Op n :=
  Matrix.of fun x y => if x = π y then 1 else 0

lemma act_permOp_ket (π : Equiv.Perm (Qubits n)) (y : Qubits n) :
    act (permOp π) (ket y) = ket (π y) := by
  ext x
  rw [act_ket, ket_apply]
  rfl

lemma permOp_mul (π ρ : Equiv.Perm (Qubits n)) : permOp (π * ρ) = permOp π * permOp ρ := by
  refine AA.op_ext fun y => ?_
  rw [AA.act_mul_apply, act_permOp_ket, act_permOp_ket, act_permOp_ket]
  rfl

lemma permOp_one : permOp (1 : Equiv.Perm (Qubits n)) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [permOp, Matrix.one_apply, h]

lemma permOp_mem_unitaryGroup (π : Equiv.Perm (Qubits n)) :
    permOp π ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h : (permOp π)ᴴ = permOp π⁻¹ := by
    ext x y
    simp only [permOp, conjTranspose_apply, of_apply, Equiv.Perm.inv_def]
    have hiff : y = π x ↔ x = π.symm y :=
      ⟨fun h => by rw [h]; simp, fun h => by rw [h]; simp⟩
    by_cases hxy : y = π x
    · rw [if_pos hxy, if_pos (hiff.1 hxy)]; simp
    · rw [if_neg hxy, if_neg (mt hiff.2 hxy)]; simp
  rw [h, ← permOp_mul, mul_inv_cancel, permOp_one]

/-- Permutations of the labels of `1 + m` wires that keep the first bit. -/
def branchPerm {m : ℕ} (π₀ π₁ : Equiv.Perm (Qubits m)) : Equiv.Perm (Qubits (1 + m)) where
  toFun z := mk (hd z) ((if hd z = 0 then π₀ else π₁) (tl z))
  invFun z := mk (hd z) ((if hd z = 0 then π₀.symm else π₁.symm) (tl z))
  left_inv z := by
    by_cases h : hd z = 0
    · simp [h, mk_tl_of_hd h]
    · simp [h]
  right_inv z := by
    by_cases h : hd z = 0
    · simp [h, mk_tl_of_hd h]
    · simp [h]

lemma permOp_branch {m : ℕ} (π₀ π₁ : Equiv.Perm (Qubits m)) :
    permOp (branchPerm π₀ π₁) = branch (permOp π₀) (permOp π₁) := by
  refine AA.op_ext fun y => ?_
  have hy : ket y = tensor (ket ![hd y]) (ket (tl y)) := by
    rw [tensor_ket]
    congr 1
    exact (mk_hd_tl y).symm
  rw [act_permOp_ket, hy]
  have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
    intro b; fin_cases b <;> simp
  rcases hb (hd y) with h | h
  · rw [h, act_branch_zero, act_permOp_ket, tensor_ket]
    congr 1
    show mk _ _ = mk _ _
    simp [branchPerm, h]
  · rw [h, act_branch_one, act_permOp_ket, tensor_ket]
    congr 1
    show mk _ _ = mk _ _
    simp [branchPerm, h]

/-- Moving wires by a bijection conjugates a permutation. -/
lemma embed_permOp_swap (w : Equiv.Perm (Fin n)) (x y : Qubits n) :
    CIRCUIT.embed w.toEmbedding (permOp (Equiv.swap (x ∘ w) (y ∘ w))) = permOp (Equiv.swap x y) := by
  have hag : ∀ a b : Qubits n, Agree w.toEmbedding a b := fun a b j hj =>
    absurd (w.apply_symm_apply j) (hj (w.symm j))
  have hinj : ∀ a b : Qubits n, a ∘ w = b ∘ w ↔ a = b := by
    intro a b
    refine ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩
    simpa using congrFun h (w.symm j)
  ext a b
  rw [embed_apply, ite_eq_left (hag a b)]
  show (if a ∘ w = Equiv.swap (x ∘ w) (y ∘ w) (b ∘ w) then (1 : ℂ) else 0) =
    if a = Equiv.swap x y b then 1 else 0
  have : Equiv.swap (x ∘ w) (y ∘ w) (b ∘ w) = (Equiv.swap x y b) ∘ w := by
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    by_cases h1 : b = x
    · simp [h1]
    · by_cases h2 : b = y
      · simp [h2]
        by_cases h3 : y = x
        · simp [h3]
        · have h3' : y ∘ w ≠ x ∘ w := fun h => h3 ((hinj _ _).1 h)
          simp [h3, h3']
      · have h1' : b ∘ w ≠ x ∘ w := fun h => h1 ((hinj _ _).1 h)
        have h2' : b ∘ w ≠ y ∘ w := fun h => h2 ((hinj _ _).1 h)
        simp [h1, h2, h1', h2']
  rw [this]
  simp only [hinj]

/-- **Every permutation of the labels** is a circuit of elementary gates: products of transpositions; a
transposition of two labels that agree on a wire is a branch on that wire, by induction; and two labels
that differ on every wire are joined through a third. -/
theorem realizable_perm : ∀ (n : ℕ) (π : Equiv.Perm (Qubits n)), Realizable (permOp π) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- a transposition of labels with the same first bit
    have hfirst : ∀ (m : ℕ) (e : n = 1 + m) (x y : Qubits n),
        x (e ▸ Fin.castAdd m 0) = y (e ▸ Fin.castAdd m 0) →
        Realizable (permOp (Equiv.swap x y)) := by
      intro m e x y
      subst e
      intro h
      have hm : m < 1 + m := by omega
      have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
        intro b; fin_cases b <;> simp
      have key : Equiv.swap x y = branchPerm
          (if hd x = 0 then Equiv.swap (tl x) (tl y) else 1)
          (if hd x = 0 then 1 else Equiv.swap (tl x) (tl y)) := by
        have hh : hd x = hd y := h
        have hx : x = mk (hd x) (tl x) := (mk_hd_tl x).symm
        have hy : y = mk (hd x) (tl y) := by rw [hh]; exact (mk_hd_tl y).symm
        ext1 z
        by_cases hz : hd z = hd x
        · have hz' : z = mk (hd x) (tl z) := by rw [← hz]; exact (mk_hd_tl z).symm
          have e1 : branchPerm (if hd x = 0 then Equiv.swap (tl x) (tl y) else 1)
              (if hd x = 0 then 1 else Equiv.swap (tl x) (tl y)) z =
              mk (hd x) (Equiv.swap (tl x) (tl y) (tl z)) := by
            show mk _ _ = _
            rcases hb (hd x) with h0 | h0 <;> simp [hz, h0]
          rw [e1]
          have inj : ∀ a b : Qubits m, mk (hd x) a = mk (hd x) b ↔ a = b :=
            fun a b => ⟨fun h => by simpa using congrArg tl h, fun h => h ▸ rfl⟩
          rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
          by_cases c1 : tl z = tl x
          · have : z = x := label_ext hz c1
            simp [this]
            exact hy
          · by_cases c2 : tl z = tl y
            · have : z = y := label_ext (hz.trans hh) c2
              simp only [this, if_true]
              by_cases c3 : y = x
              · simp [c3]
              · have c4 : tl y ≠ tl x := fun h' => c3 (label_ext hh.symm h')
                simp [c3, c4]
            · have c3 : z ≠ x := fun h' => c1 (h' ▸ rfl)
              have c4 : z ≠ y := fun h' => c2 (h' ▸ rfl)
              simp [c1, c2, c3, c4]
              exact hz'
        · have c3 : z ≠ x := fun h' => hz (h' ▸ rfl)
          have c4 : z ≠ y := fun h' => hz (by rw [h', hh])
          rw [Equiv.swap_apply_of_ne_of_ne c3 c4]
          show z = mk _ _
          have hne : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
            intro a b; fin_cases a <;> fin_cases b <;> simp
          rcases hne _ _ hz with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mk_tl_of_hd h0]
      rw [key, permOp_branch]
      refine Realizable.branch ?_ ?_
      · exact ih m hm _
      · exact ih m hm _
    -- a transposition of labels that agree on some wire
    have hwire : ∀ (m : ℕ) (e : n = 1 + m) (q : Fin n) (x y : Qubits n), x q = y q →
        Realizable (permOp (Equiv.swap x y)) := by
      intro m e q x y h
      set q0 : Fin n := e ▸ Fin.castAdd m 0 with hq0
      set w : Equiv.Perm (Fin n) := Equiv.swap q0 q with hw
      rw [← embed_permOp_swap w x y]
      refine Realizable.embed _ (hfirst m e _ _ ?_)
      show x (w _) = y (w _)
      rw [hw, ← hq0, Equiv.swap_apply_left]
      exact h
    -- all transpositions
    have hswap : ∀ x y : Qubits n, Realizable (permOp (Equiv.swap x y)) := by
      intro x y
      by_cases hxy : x = y
      · rw [hxy, Equiv.swap_self]
        have : permOp (Equiv.refl (Qubits n)) = 1 := permOp_one
        rw [this]
        exact Realizable.one
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        exact absurd (Subsingleton.elim x y) hxy
      obtain ⟨m, e⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
      by_cases hag : ∃ q, x q = y q
      · obtain ⟨q, hq⟩ := hag
        exact hwire m e q x y hq
      push_neg at hag
      -- `x` and `y` differ on every wire
      by_cases hm : m = 0
      · subst hm
        subst e
        have hne : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
          intro a b; fin_cases a <;> fin_cases b <;> simp
        have hXop : permOp (Equiv.swap x y) = CIRCUIT.embed (Function.Embedding.refl _)
            (Gate.X.mat : Op 1) := by
          rw [embed_refl]
          refine AA.op_ext fun z => ?_
          rw [act_permOp_ket, AA.act_X_ket]
          congr 1
          have hu : ∀ u v : Qubits 1, u 0 = v 0 → u = v := fun u v h => by
            funext i; rw [Subsingleton.elim i 0]; exact h
          refine hu _ _ ?_
          have hx0 : x 0 ≠ y 0 := hag 0
          have hflip : ∀ b c : Fin 2, b ≠ c → c = 1 - b := by decide
          have hbin : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
          rcases hbin _ _ (z 0) hx0 with h3 | h3
          · have hzx : z = x := hu z x h3
            rw [hzx, Equiv.swap_apply_left]
            exact hflip _ _ hx0
          · have hzy : z = y := hu z y h3
            rw [hzy, Equiv.swap_apply_right]
            exact hflip _ _ hx0.symm
        rw [hXop]
        exact Realizable.gate Gate.X _
      -- join through `z`, which is `x` with the first bit flipped
      have hn2 : 1 < n := by omega
      set q0 : Fin n := ⟨0, by omega⟩ with hq0
      set q1 : Fin n := ⟨1, hn2⟩ with hq1
      have hq : q1 ≠ q0 := by simp [hq0, hq1, Fin.ext_iff]
      set z : Qubits n := Function.update x q0 (y q0) with hz
      have hzx : z q1 = x q1 := by rw [hz, Function.update_of_ne hq]
      have hzy : z q0 = y q0 := by rw [hz, Function.update_self]
      have hxz : x ≠ z := fun h => hag q0 (by rw [h]; exact hzy)
      have hyz : y ≠ z := fun h => hag q1 (by rw [← hzx, ← h])
      have hfac : Equiv.swap x y = Equiv.swap z y * Equiv.swap x z * Equiv.swap z y := by
        have h := Equiv.swap_apply_apply (Equiv.swap z y) x z
        have hx' : Equiv.swap z y x = x := Equiv.swap_apply_of_ne_of_ne hxz.symm.symm hxy
        rw [hx', Equiv.swap_apply_left] at h
        rw [h, Equiv.swap_inv]
      rw [hfac, permOp_mul, permOp_mul]
      have h1 : Realizable (permOp (Equiv.swap z y)) := hwire m e q0 z y hzy
      have h2 : Realizable (permOp (Equiv.swap x z)) := hwire m e q1 x z hzx.symm
      exact (h1.mul h2).mul h1
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => rw [permOp_one]; exact Realizable.one
    | swap_mul f x y _ hf =>
      rw [permOp_mul]
      exact (hswap x y).mul hf

end Perm

/-! ## Diagonals of phases -/

section Diag

/-- A diagonal of phases on one wire and nothing else. -/
lemma realizable_diag_one (d : Qubits (1 + 0) → ℂ) (hdn : ∀ z, ‖d z‖ = 1) :
    Realizable (Matrix.diagonal d) := by
  have harg : ∀ z, Complex.exp ((Complex.arg (d z) : ℂ) * Complex.I) = d z := by
    intro z
    have h := Complex.norm_mul_exp_arg_mul_I (d z)
    rwa [hdn z, Complex.ofReal_one, one_mul] at h
  have hP : ∀ φ : ℝ, Realizable (QSP.anc (phaseMat φ) (1 : Op 0)) :=
    fun φ => realizable_anc_gate (Gate.phase φ) _ rfl
  have hX : Realizable (QSP.anc pauliXMat (1 : Op 0)) := realizable_anc_gate Gate.X _ rfl
  set a := Complex.arg (d (mk 0 0)) with ha
  set b := Complex.arg (d (mk 1 0)) with hb
  have e : Matrix.diagonal d = QSP.anc (phaseMat b) 1 *
      (QSP.anc pauliXMat 1 * (QSP.anc (phaseMat a) 1 * QSP.anc pauliXMat 1)) := by
    rw [QSP.anc_mul, QSP.anc_mul, QSP.anc_mul]
    simp only [Matrix.mul_one]
    ext x y
    rw [anc_apply', Subsingleton.elim (tl x) (tl y), Matrix.one_apply_eq, mul_one]
    have hx : x = mk (hd x) 0 := by rw [← mk_hd_tl x, Subsingleton.elim (tl x) 0]; simp
    have hy : y = mk (hd y) 0 := by rw [← mk_hd_tl y, Subsingleton.elim (tl y) 0]; simp
    have ha' := harg (mk 0 0)
    have hb' := harg (mk 1 0)
    rw [← ha] at ha'
    rw [← hb] at hb'
    generalize hhx : hd x = u at hx
    generalize hhy : hd y = v at hy
    subst hx hy
    fin_cases u <;> fin_cases v <;>
      simp [Matrix.diagonal_apply, phaseMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    all_goals
      intro h
      have := congrArg hd h
      simp at this
  rw [e]
  exact (hP b).mul (hX.mul ((hP a).mul hX))

/-- **Every diagonal of phases**, on at least one qubit: it is a branch of two smaller diagonals. -/
theorem realizable_diag : ∀ (m : ℕ) (d : Qubits (1 + m) → ℂ), (∀ z, ‖d z‖ = 1) →
    Realizable (Matrix.diagonal d) := by
  intro m
  induction m with
  | zero => exact realizable_diag_one
  | succ m ih =>
    intro d hdn
    have e : (1 + (m + 1)) = 1 + (1 + m) := by omega
    have key : ∀ (k : ℕ), (∀ (d : Qubits k → ℂ), (∀ z, ‖d z‖ = 1) → Realizable (Matrix.diagonal d)) →
        ∀ (d : Qubits (1 + k) → ℂ), (∀ z, ‖d z‖ = 1) → Realizable (Matrix.diagonal d) := by
      intro k hk d hdn
      have h : Matrix.diagonal d = branch (Matrix.diagonal fun x => d (mk 0 x))
          (Matrix.diagonal fun x => d (mk 1 x)) := by
        refine AA.op_ext fun y => ?_
        have hy : ket y = tensor (ket ![hd y]) (ket (tl y)) := by
          rw [tensor_ket]
          congr 1
          exact (mk_hd_tl y).symm
        have hdiag : ∀ {j : ℕ} (f : Qubits j → ℂ) (u : Qubits j),
            act (Matrix.diagonal f) (ket u) = f u • ket u := by
          intro j f u
          ext x
          rw [act_ket]
          simp [Matrix.diagonal_apply, ket_apply]
          by_cases hx : x = u <;> simp [hx]
        have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
          intro b; fin_cases b <;> simp
        rw [hdiag]
        rcases hb (hd y) with hc | hc
        · conv_rhs => rw [hy, hc, act_branch_zero, hdiag, tensor_smul_right, tensor_ket]
          congr 1
          · rw [← mk_hd_tl y, hc]
            simp
          · congr 1
            rw [← hc]
            exact (mk_hd_tl y).symm
        · conv_rhs => rw [hy, hc, act_branch_one, hdiag, tensor_smul_right, tensor_ket]
          congr 1
          · rw [← mk_hd_tl y, hc]
            simp
          · congr 1
            rw [← hc]
            exact (mk_hd_tl y).symm
      rw [h]
      exact (hk _ fun x => hdn _).branch (hk _ fun x => hdn _)
    have hm1 : ∀ d : Qubits (1 + (1 + m)) → ℂ, (∀ z, ‖d z‖ = 1) → Realizable (Matrix.diagonal d) :=
      key (1 + m) ih
    have : ∀ (j : ℕ), j = 1 + (1 + m) → ∀ d : Qubits j → ℂ, (∀ z, ‖d z‖ = 1) →
        Realizable (Matrix.diagonal d) := by
      intro j hj
      subst hj
      exact hm1
    exact this _ e d hdn

end Diag

/-! ## State preparation -/

section Prep

/-- **State preparation.** A unit state with non-negative real amplitudes is `X|0⟩` for a realizable `X`:
a rotation on the first wire, and a branch to the two normalized halves. -/
theorem exists_prep : ∀ (n : ℕ) (v : State n), (∀ z, ∃ r : ℝ, 0 ≤ r ∧ v z = r) → ‖v‖ = 1 →
    ∃ X : Op n, Realizable X ∧ act X (ket 0) = v := by
  intro n
  induction n with
  | zero =>
    intro v hv hn
    refine ⟨1, Realizable.one, ?_⟩
    rw [act_one]
    ext z
    show ket 0 z = v z
    have hz : z = 0 := Subsingleton.elim _ _
    obtain ⟨r, hr, hvz⟩ := hv z
    have hnorm : ‖v‖ ^ 2 = ‖v z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : (Finset.univ : Finset (Qubits 0)) = {z} := by
        ext a
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim a z
      rw [this, Finset.sum_singleton]
    rw [hn, hvz, Complex.norm_real, Real.norm_of_nonneg hr] at hnorm
    have hr1 : r = 1 := by nlinarith
    rw [hvz, hr1, hz, ket_apply]
    simp
  | succ m ih =>
    have key : ∀ (v : State (1 + m)), (∀ z, ∃ r : ℝ, 0 ≤ r ∧ v z = r) → ‖v‖ = 1 →
        ∃ X : Op (1 + m), Realizable X ∧ act X (ket 0) = v := by
      intro v hv hn
      set v0 : State m := WithLp.toLp 2 fun x => v (mk 0 x) with hv0
      set v1 : State m := WithLp.toLp 2 fun x => v (mk 1 x) with hv1
      have hdec : v = tensor (ket ![0]) v0 + tensor (ket ![1]) v1 := by
        ext z
        have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by
          intro b; fin_cases b <;> simp
        rw [PiLp.add_apply, tensor_apply, tensor_apply]
        have h1 : (fun i : Fin 1 => z (Fin.castAdd m i)) = ![hd z] := by
          funext i; rw [Subsingleton.elim i 0]; rfl
        rw [h1]
        rcases hb (hd z) with h | h
        · have e : v0 (fun j => z (Fin.natAdd 1 j)) = v z := by
            show v (mk 0 (tl z)) = v z
            rw [mk_tl_of_hd h]
          rw [h, e]
          simp [ket_apply]
        · have e : v1 (fun j => z (Fin.natAdd 1 j)) = v z := by
            show v (mk 1 (tl z)) = v z
            rw [mk_tl_of_hd h]
          rw [h, e]
          simp [ket_apply]
      have horth : ⟪tensor (ket ![0]) v0, tensor (ket ![1]) v1⟫_ℂ = 0 := by
        rw [QUBITIZATION.inner_tensor, UNCOMPUTE.inner_ket_ket, if_neg vec1_zero_ne_one, zero_mul]
      have hsq : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ horth
        rw [← hdec, hn, norm_tensor, norm_tensor, norm_ket, norm_ket] at this
        nlinarith
      set p0' := ‖v0‖ with hp0
      set p1' := ‖v1‖ with hp1
      have hp0n : 0 ≤ p0' := norm_nonneg _
      have hp1n : 0 ≤ p1' := norm_nonneg _
      -- the normalized halves
      have half : ∀ w : State m, (∀ z, ∃ r : ℝ, 0 ≤ r ∧ w z = r) →
          ∃ X : Op m, Realizable X ∧ ((‖w‖ : ℝ) : ℂ) • act X (ket 0) = w := by
        intro w hw
        by_cases h0 : ‖w‖ = 0
        · have hw0 : w = 0 := norm_eq_zero.1 h0
          refine ⟨1, Realizable.one, ?_⟩
          rw [h0, hw0]
          simp
        · have hu : ‖((‖w‖ : ℝ) : ℂ)⁻¹ • w‖ = 1 := by
            rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h0]
          obtain ⟨X, hX, hXv⟩ := ih (((‖w‖ : ℝ) : ℂ)⁻¹ • w) (fun z => by
            obtain ⟨r, hr, hz⟩ := hw z
            refine ⟨‖w‖⁻¹ * r, mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hr, ?_⟩
            simp [hz]) hu
          refine ⟨X, hX, ?_⟩
          rw [hXv, smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
      obtain ⟨X0, hX0, hX0v⟩ := half v0 (fun x => hv _)
      obtain ⟨X1, hX1, hX1v⟩ := half v1 (fun x => hv _)
      set θ : ℝ := 2 * Real.arccos p0' with hθ
      have hc : Real.cos (θ / 2) = p0' := by
        rw [hθ, mul_div_cancel_left₀ _ (two_ne_zero)]
        exact Real.cos_arccos (by linarith) (by nlinarith)
      have hs : Real.sin (θ / 2) = p1' := by
        rw [hθ, mul_div_cancel_left₀ _ (two_ne_zero), Real.sin_arccos]
        have : 1 - p0' ^ 2 = p1' ^ 2 := by linarith
        rw [this, Real.sqrt_sq hp1n]
      have hR : Realizable (QSP.anc (ryMat θ) (1 : Op m)) := realizable_anc_gate (Gate.Ry θ) _ rfl
      refine ⟨branch X0 X1 * QSP.anc (ryMat θ) 1, (hX0.branch hX1).mul hR, ?_⟩
      have hket : (ket (0 : Qubits (1 + m))) = tensor (ket ![0]) (ket (0 : Qubits m)) := by
        rw [tensor_ket]
        congr 1
        funext i
        refine Fin.addCases (fun c => ?_) (fun c => ?_) i
        · rw [Fin.append_left, Subsingleton.elim c 0]; rfl
        · rw [Fin.append_right]; rfl
      have hact : act (QSP.anc (ryMat θ) 1) (tensor (ket ![0]) (ket (0 : Qubits m))) =
          ((p0' : ℝ) : ℂ) • tensor (ket ![0]) (ket 0) + ((p1' : ℝ) : ℂ) • tensor (ket ![1]) (ket 0) := by
        rw [QSP.anc, act_reindex_kronecker, act_op1_ket, act_one, ContinuousLinearMap.one_apply]
        have h1 : ryMat θ 0 0 = ((p0' : ℝ) : ℂ) := by simp [ryMat, hc]
        have h2 : ryMat θ 1 0 = ((p1' : ℝ) : ℂ) := by simp [ryMat, hs]
        rw [h1, h2, ← tensor_smul_left, ← tensor_smul_left]
        ext z
        simp [tensor_apply, add_mul]
      rw [AA.act_mul_apply, hket, hact, map_add, map_smul, map_smul, act_branch_zero, act_branch_one,
        ← tensor_smul_right, ← tensor_smul_right, hX0v, hX1v]
      exact hdec.symm
    have : ∀ (j : ℕ), j = 1 + m → ∀ v : State j, (∀ z, ∃ r : ℝ, 0 ≤ r ∧ v z = r) → ‖v‖ = 1 →
        ∃ X : Op j, Realizable X ∧ act X (ket 0) = v := by
      intro j hj
      subst hj
      exact key
    exact this _ (by omega)

end Prep

end

end QCertBench.DYSONSIM
