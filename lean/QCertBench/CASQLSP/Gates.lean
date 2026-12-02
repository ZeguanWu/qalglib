import QCertBench.CASQLSP.Nest

/-!
# CASQLSP: placing gates on the working register

Helpers that turn the operator of an instruction of the circuit of `U_H` into the slot-by-slot form
`nest A₃ A₄ A₂ A₁ M` of `QCertBench.CASQLSP.Nest`:
* `embed_castAdd_op1`, `embed_natAdd1`, `embed_liftW_anc`: one-qubit gates in front, registers
  behind, and an extra wire in front (item `QUBSIM`'s `liftW`);
* `controlled_eq'`, `controlled_one_sub`: `controlled U = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`;
* `mcz_op`, `proj_ones_succ`: item `AA`'s multi-controlled `R_π` is `I − 2|1⋯1⟩⟨1⋯1|`;
* `xLayer_sq`, `xLayer_proj_ones`: item `AA`'s `X` layer squares to `I` and maps `|1⋯1⟩` to `|0⋯0⟩`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT
open QCertBench.QSP (anc anc_mul anc_one anc_apply anc_add_right)
open QCertBench.QUBSIM (liftW liftW_left liftW_right controlled_embed)

noncomputable section

/-! ## One-qubit gates, registers and controls -/

lemma embed_castAdd_op1 {k : ℕ} (A : M2) : embed (Fin.castAddEmb k) (op1 A : Op 1) = anc A (1 : Op k) := by
  rw [embed_castAddEmb]; rfl

lemma embed_natAdd1 {k : ℕ} (B : Op k) : embed (Fin.natAddEmb 1) B = anc 1 B :=
  QUBSIM.embed_natAdd_eq_anc B

lemma natAdd_trans_liftW {j N : ℕ} (w : Fin j ↪ Fin N) :
    (Fin.natAddEmb 1).trans (liftW w) = w.trans (Fin.natAddEmb 1) := by
  ext i
  simp only [Function.Embedding.trans_apply]
  show ((liftW w) (Fin.natAdd 1 i) : ℕ) = _
  rw [liftW_right]; rfl

lemma castAdd_trans_liftW {j N : ℕ} (w : Fin j ↪ Fin N) :
    (Fin.castAddEmb j).trans (liftW w) = Fin.castAddEmb N := by
  ext i
  simp only [Function.Embedding.trans_apply]
  show ((liftW w) (Fin.castAdd j i) : ℕ) = _
  rw [liftW_left]
  have : i = 0 := Subsingleton.elim _ _
  subst this; rfl

/-- An extra wire in front: `embed (liftW w) (A ⊗ B) = A ⊗ embed w B`. -/
lemma embed_liftW_anc {j N : ℕ} (w : Fin j ↪ Fin N) (A : M2) (B : Op j) :
    embed (liftW w) (anc A B) = anc A (embed w B) := by
  have e : anc A B = anc A (1 : Op j) * anc 1 B := by rw [anc_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, embed_mul, ← embed_castAdd_op1, ← embed_natAdd1, ← QUBITIZATION.embed_trans,
    ← QUBITIZATION.embed_trans, castAdd_trans_liftW, natAdd_trans_liftW, QUBITIZATION.embed_trans,
    embed_castAdd_op1, embed_natAdd1, anc_mul, Matrix.mul_one, Matrix.one_mul]

lemma controlled_eq' {k : ℕ} (U : Op k) : controlled U = anc P0 1 + anc P1 U :=
  QSP.controlled_eq_anc U

lemma anc_P0_add_P1 {k : ℕ} (B : Op k) : anc P0 B + anc P1 B = anc 1 B := by
  rw [← QSP.anc_add_left, P0_add_P1]

lemma controlled_one_sub {k : ℕ} (Y : Op k) :
    controlled (1 - (2 : ℂ) • Y) = 1 - (2 : ℂ) • anc P1 Y := by
  rw [controlled_eq', anc_sub_right, QSP.anc_smul_right, ← anc_one, ← anc_P0_add_P1]
  abel

/-! ## The multi-controlled `R_π` and the `X` layer -/

lemma act_one_sub_two_proj {k : ℕ} (z y : Qubits k) :
    act (1 - (2 : ℂ) • proj z) (ket y) = (if y = z then (-1 : ℂ) else 1) • ket y := by
  rw [AA.act_sub, ContinuousLinearMap.sub_apply, act_one, act_smul, ContinuousLinearMap.smul_apply,
    AA.act_proj, ContinuousLinearMap.one_apply, ket_apply]
  by_cases h : y = z
  · subst h; simp only [if_true]; rw [one_smul]; module
  · rw [if_neg (Ne.symm h), if_neg h, zero_smul, smul_zero, sub_zero, one_smul]

/-- **Item `AA`'s `R_π` with `k` controls is `I − 2|1⋯1⟩⟨1⋯1|`** (on `1 + k` wires). -/
lemma mcz_op (k : ℕ) :
    embed (finCongr (AE.mcz_arity' k)).toEmbedding (AA.mcz k).2.mat =
      1 - (2 : ℂ) • proj (fun _ : Fin (1 + k) => (1 : Fin 2)) := by
  refine AA.op_ext fun y => ?_
  rw [AA.act_embed_ket_of_diag _ _ (AA.act_mcz k), act_one_sub_two_proj]
  congr 1
  unfold AA.allOnesSign
  have : (∀ i, (y ∘ (finCongr (AE.mcz_arity' k)).toEmbedding) i = 1) ↔ y = fun _ => 1 := by
    constructor
    · intro h; funext j
      have := h ((finCongr (AE.mcz_arity' k)).symm j)
      simpa using this
    · intro h i; rw [h]; rfl
  simp only [this]

lemma ones_eq_append {k : ℕ} (a : Fin 2) (x : Qubits k) :
    ((fun _ => (1 : Fin 2)) = Fin.append ![a] x) ↔ a = 1 ∧ (fun _ => (1 : Fin 2)) = x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h (Fin.castAdd k 0)
      simp only [Fin.append_left] at this
      exact this.symm
    · funext j
      have := congrFun h (Fin.natAdd 1 j)
      simp only [Fin.append_right] at this
      exact this
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.addCases (fun i0 => ?_) (fun j => ?_) i
    · have : i0 = 0 := Subsingleton.elim _ _
      subst this; simp
    · simp

lemma exists_append {k : ℕ} (x : Qubits (1 + k)) : ∃ (a : Fin 2) (x' : Qubits k), x = Fin.append ![a] x' := by
  refine ⟨x (Fin.castAdd k 0), fun j => x (Fin.natAdd 1 j), ?_⟩
  funext i
  refine Fin.addCases (fun i0 => ?_) (fun j => ?_) i
  · have : i0 = 0 := Subsingleton.elim _ _
    subst this; simp
  · simp

lemma proj_ones_succ (k : ℕ) :
    (proj (fun _ : Fin (1 + k) => (1 : Fin 2)) : Op (1 + k)) =
      anc P1 (proj (fun _ : Fin k => (1 : Fin 2))) := by
  ext x y
  obtain ⟨a, x', rfl⟩ := exists_append x
  obtain ⟨b, y', rfl⟩ := exists_append y
  rw [anc_apply]
  simp only [Fin.append_left, Fin.append_right, proj, Matrix.single_apply, ones_eq_append, op1,
    Matrix.of_apply, P1]
  fin_cases a <;> fin_cases b <;> simp

/-- The `X` layer of item `AA` on `k` qubits. -/
abbrev XL (k : ℕ) : Op k := Circuit.eval (fun _ g => g.mat) (AA.xLayer k)

lemma fin2_one_sub_one_sub (b : Fin 2) : 1 - (1 - b) = b := by fin_cases b <;> rfl

lemma fin2_one_sub_eq_one (b : Fin 2) : 1 - b = 1 ↔ b = 0 := by fin_cases b <;> decide

lemma xLayer_sq (k : ℕ) : XL k * XL k = 1 := by
  refine AA.op_ext fun y => ?_
  rw [AA.act_mul_apply, AA.act_xLayer, AA.act_xLayer, act_one, ContinuousLinearMap.one_apply]
  congr 1; funext j
  exact fin2_one_sub_one_sub (y j)

lemma xLayer_proj_ones (k : ℕ) :
    XL k * proj (fun _ : Fin k => (1 : Fin 2)) * XL k = proj 0 := by
  refine AA.op_ext fun y => ?_
  rw [AA.act_mul_apply, AA.act_mul_apply, AA.act_xLayer, AA.act_proj, AA.act_proj, map_smul,
    AA.act_xLayer, ket_apply, ket_apply]
  have e : ((fun _ => (1 : Fin 2)) = fun j => 1 - y j) ↔ y = 0 := by
    constructor
    · intro h; funext j
      have := congrFun h j
      exact (fin2_one_sub_eq_one (y j)).1 this.symm
    · rintro rfl; funext j; rfl
  have e2 : (fun j => (1 : Fin 2) - (fun _ : Fin k => (1 : Fin 2)) j) = 0 := by funext j; rfl
  by_cases hy : y = 0
  · subst hy
    rw [if_pos (e.2 rfl), if_pos rfl, one_smul, one_smul, e2]
  · rw [if_neg (fun h => hy (e.1 h)), if_neg (Ne.symm hy), zero_smul, zero_smul]

end

end QCertBench.CASQLSP
