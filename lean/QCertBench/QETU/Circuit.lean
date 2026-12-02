import QCertBench.QETU.Algebra
import QCertBench.AA.Basic
import QCertBench.LCU2.Basic

/-!
# QETU: the circuits on one eigenvector

For a state `v` of the system, `Acts U v P M` says that the program `P` maps `|u⟩|v⟩` to
`(M|u⟩)|v⟩` for every ancilla state `u`. The rotations act this way with `e^{iφX}` (`acts_rotX`);
an operator `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B` (`twoBlock`: controlled `W` and `V` are of this form) acts
with `diag(a, b)` when `v` is an eigenvector of `A` and `B` (`act_twoBlock_tensor`); and the shape
of Figs. 1(c) and 7 composes them into `prodGen D Φ` (`acts_shape`).
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.QSPSYM QCertBench.CIRCUIT QCertBench.Query Polynomial Set
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Two-block operators -/

/-- `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B`, ancilla first. -/
def twoBlock (A B : Op n) : Op (1 + n) :=
  reindex (Fin.appendEquiv 1 n) (Fin.appendEquiv 1 n) (proj ![0] ⊗ₖ A + proj ![1] ⊗ₖ B)

lemma controlled_eq_twoBlock (W : Op n) : controlled W = twoBlock 1 W :=
  rfl

lemma vOracle_eq_twoBlock (H : Op n) :
    vOracle H = twoBlock (NormedSpace.exp (I • H)) (NormedSpace.exp (-(I • H))) :=
  rfl

/-- `a|0⟩⟨0| + b|1⟩⟨1| = diag(a, b)` on one qubit. -/
lemma proj_comb (a b : ℂ) : a • proj (![0] : Qubits 1) + b • proj ![1] = op1 !![a, 0; 0, b] := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = p
  generalize y 0 = q
  fin_cases p <;> fin_cases q <;> simp [proj, op1_apply, Matrix.single_apply, vec1_inj]

lemma act_twoBlock_tensor (A B : Op n) {a b : ℂ} {v : State n} (hA : act A v = a • v)
    (hB : act B v = b • v) (u : State 1) :
    act (twoBlock A B) (tensor u v) = tensor (act (op1 !![a, 0; 0, b]) u) v := by
  rw [twoBlock, act_reindex_add, _root_.add_apply, act_reindex_kronecker, act_reindex_kronecker, hA,
    hB, tensor_smul_right, tensor_smul_right, ← tensor_smul_left, ← tensor_smul_left,
    ← tensor_add_left]
  congr 1
  rw [← proj_comb, act_add, act_smul, act_smul]
  rfl

lemma twoBlock_mul (A B C D : Op n) : twoBlock A B * twoBlock C D = twoBlock (A * C) (B * D) := by
  rw [twoBlock, twoBlock, twoBlock, reindex_mul_reindex]
  congr 1
  rw [add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, proj_mul_self, proj_mul_self, proj_mul_proj_of_ne vec1_zero_ne_one,
    proj_mul_proj_of_ne vec1_zero_ne_one.symm, zero_kronecker, zero_kronecker, add_zero, zero_add]

lemma twoBlock_conjTranspose (A B : Op n) : (twoBlock A B)ᴴ = twoBlock Aᴴ Bᴴ := by
  rw [twoBlock, twoBlock, conjTranspose_reindex, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, proj_conjTranspose, proj_conjTranspose]

lemma twoBlock_one : twoBlock (1 : Op n) 1 = 1 :=
  controlled_one

lemma twoBlock_mem_unitaryGroup {A B : Op n} (hA : A ∈ unitaryGroup (Qubits n) ℂ)
    (hB : B ∈ unitaryGroup (Qubits n) ℂ) : twoBlock A B ∈ unitaryGroup (Qubits (1 + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, twoBlock_conjTranspose, twoBlock_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hA,
    mem_unitaryGroup_iff.1 hB, twoBlock_one]

/-! ## The rotations -/

lemma act_embed_anc_tensor (A : Op 1) (u : State 1) (v : State n) :
    act (embed (anc n) A) (tensor u v) = tensor (act A u) v := by
  rw [anc, embed_castAddEmb, act_reindex_kronecker, act_one, ContinuousLinearMap.one_apply]

/-- `H · X R_φ X · R_{−φ} · H = e^{iφX}`. -/
lemma rotX_prod (φ : ℝ) :
    hadamardMat * pauliXMat * phaseMat φ * pauliXMat * phaseMat (-φ) * hadamardMat = xRot φ := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set c : ℂ := (Real.cos φ : ℂ) with hc
  set s : ℂ := (Real.sin φ : ℂ) with hs
  have e1 : Complex.exp ((φ : ℂ) * Complex.I) = c + Complex.I * s := by
    rw [hc, hs, Complex.ofReal_cos, Complex.ofReal_sin, Complex.exp_mul_I]
    ring
  have e2 : Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = c - Complex.I * s := by
    rw [hc, hs, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hx : xRot φ = !![c, Complex.I * s; Complex.I * s, c] := rfl
  rw [hx, phaseMat, phaseMat, e1, e2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination (2 * c) * h2
      | linear_combination (2 * Complex.I * s) * h2

lemma eval_rotX {ι : Type} {size : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (size i)) (φ : ℝ) :
    Program.eval U (rotX (ι := ι) (size := size) (acc := acc) n φ) = embed (anc n) (op1 (xRot φ)) := by
  rw [rotX, AA.Program.eval_ofCircuit, ← rotX_prod]
  simp only [Circuit.eval, Instr.eval, Gate.mat, one_mul, op1_mul, embed_mul]

/-! ## Programs on one eigenvector -/

section Acts

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} (U : ∀ i, Op (size i)) (v : State n)

/-- `P` maps `|u⟩|v⟩` to `(M|u⟩)|v⟩` for every `u`. -/
def Acts (P : Program ι size acc (1 + n)) (M : M2) : Prop :=
  ∀ u : State 1, act (Program.eval U P) (tensor u v) = tensor (act (op1 M) u) v

variable {U v}

lemma acts_nil : Acts U v ([] : Program ι size acc (1 + n)) 1 := fun u => by
  rw [AA.Program.eval_nil, act_one, op1_one, act_one]
  rfl

lemma acts_append {P Q : Program ι size acc (1 + n)} {A B : M2} (hP : Acts U v P A)
    (hQ : Acts U v Q B) : Acts U v (P ++ Q) (B * A) := fun u => by
  rw [AA.Program.eval_append, act_mul, ContinuousLinearMap.mul_apply, hP, hQ, op1_mul, act_mul,
    ContinuousLinearMap.mul_apply]

lemma acts_single {i : Instr (QSym ι size acc) (1 + n)} {A : M2}
    (h : ∀ u, act (Instr.eval (interp U) i) (tensor u v) = tensor (act (op1 A) u) v) :
    Acts U v [i] A := fun u => by
  rw [AA.Program.eval_cons, AA.Program.eval_nil, one_mul]
  exact h u

lemma acts_rotX (φ : ℝ) : Acts U v (rotX (acc := acc) n φ) (xRot φ) := fun u => by
  rw [eval_rotX, act_embed_anc_tensor]

lemma acts_flatMap {α : Type} (l : List α) (f : α → Program ι size acc (1 + n)) (g : α → M2)
    (h : ∀ a, Acts U v (f a) (g a)) : Acts U v (l.reverse.flatMap f) (l.map g).prod := by
  induction l with
  | nil => simpa using acts_nil
  | cons a l ih =>
    rw [List.reverse_cons, List.flatMap_append, List.map_cons, List.prod_cons]
    have ha : [a].flatMap f = f a := by simp
    rw [ha]
    exact acts_append ih (h a)

lemma regroup {d : ℕ} (R : Fin (d + 1) → M2) (D : Fin d → M2) :
    (List.ofFn fun j => R j.castSucc * D j).prod * R (Fin.last d) =
      R 0 * (List.ofFn fun j => D j * R j.succ).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    simp only [← Fin.succ_castSucc, Fin.castSucc_zero]
    rw [show R (Fin.last (d + 1)) = (fun j => R j.succ) (Fin.last d) by simp [Fin.succ_last],
      mul_assoc (R 0 * D 0), ih (fun j => R j.succ) (fun j => D j.succ)]
    simp only [mul_assoc]

/-- **The shape of Figs. 1(c) and 7 on one eigenvector**: if the `j`-th call acts as `D j`, the
program acts as `prodGen D Φ`. -/
theorem acts_shape (call : ℕ → Instr (QSym ι size acc) (1 + n)) (D : ℕ → M2)
    (hcall : ∀ j u, act (Instr.eval (interp U) (call j)) (tensor u v) = tensor (act (op1 (D j)) u) v)
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) : Acts U v (shape call Φ) (prodGen D Φ) := by
  have hf : ∀ j : Fin d, Acts U v (call (j.val + 1) :: rotX n (Φ j.castSucc))
      (xRot (Φ j.castSucc) * D (j.val + 1)) := fun j => by
    have h := acts_append (acts_single (hcall (j.val + 1))) (acts_rotX (acc := acc) (U := U) (v := v) (Φ j.castSucc))
    simpa using h
  have h := acts_append (acts_rotX (acc := acc) (U := U) (v := v) (Φ (Fin.last d)))
    (acts_flatMap (List.finRange d) _ _ hf)
  unfold shape
  convert h using 1
  rw [← List.ofFn_eq_map, regroup (fun j => xRot (Φ j)) (fun j => D (j.val + 1))]
  rfl

end Acts

/-! ## The calls -/

lemma eval_callU_odd (U : Unit → Op n) {j : ℕ} (hj : Odd j) :
    Instr.eval (interp (fun i => U i)) (callU n j) = controlled (U ())ᴴ := by
  rw [callU, if_pos hj]
  exact embed_refl _

lemma eval_callU_even (U : Unit → Op n) {j : ℕ} (hj : ¬ Odd j) :
    Instr.eval (interp (fun i => U i)) (callU n j) = controlled (U ()) := by
  rw [callU, if_neg hj]
  exact embed_refl _

lemma eval_callV_odd (U : Unit → Op (1 + n)) {j : ℕ} (hj : Odd j) :
    Instr.eval (interp (fun i => U i)) (callV n j) = (U ())ᴴ := by
  rw [callV, if_pos hj]
  exact embed_refl _

lemma eval_callV_even (U : Unit → Op (1 + n)) {j : ℕ} (hj : ¬ Odd j) :
    Instr.eval (interp (fun i => U i)) (callV n j) = U () := by
  rw [callV, if_neg hj]
  exact embed_refl _

/-! ## The first column on `|0⟩` -/

lemma act_op1_ket0 (M : M2) :
    act (op1 M) (ket (0 : Qubits 1)) = M 0 0 • ket (0 : Qubits 1) + M 1 0 • ket (1 : Qubits 1) := by
  rw [LCU2.qubit1_zero, LCU2.qubit1_one, act_op1_ket]

lemma tensor_col0 (M : M2) (v : State n) :
    tensor (act (op1 M) (ket (0 : Qubits 1))) v =
      tensor (ket (0 : Qubits 1)) (M 0 0 • v) + tensor (ket (1 : Qubits 1)) (M 1 0 • v) := by
  rw [act_op1_ket0, tensor_add_left, tensor_smul_left, tensor_smul_left, tensor_smul_right,
    tensor_smul_right]

end

end QCertBench.QETU
