import QCertBench.AGGWTOMO.Statement
import QCertBench.GR.Run
import QCertBench.BELINCOMB.Main
import QCertBench.KICKBACK.Basic

/-!
# AGGWTOMO: the operator `ctrlLast`, labels of the Lemma 6 register, Lemma 6

* `ctrlLast F = ∑_x F_x ⊗ |x⟩⟨x|` acts as `|v⟩|x⟩ ↦ (F_x|v⟩)|x⟩`, is multiplicative and commutes
  with `ᴴ` (the mirror of KICKBACK's `condOp`, with the control register last).
* Labels of `(1 + (1 + a)) + s` qubits as `lab3 c₁ c₂ t x`, and the actions of the three factors of
  Lemma 6's operator on them.
* `lemma6`: AGGW22 Lemma 6.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.BLOCKENC Matrix
open scoped Kronecker

noncomputable section

variable {k s a : ℕ}

/-! ## `ctrlLast` -/

lemma ctrlLast_eq (F : Qubits s → Op k) :
    ctrlLast F = reindex (Fin.appendEquiv k s) (Fin.appendEquiv k s) (∑ x, F x ⊗ₖ proj x) :=
  rfl

/-- `|v⟩|x⟩ ↦ (F_x|v⟩)|x⟩`. -/
lemma act_ctrlLast_tensor (F : Qubits s → Op k) (v : State k) (x : Qubits s) :
    act (ctrlLast F) (tensor v (ket x)) = tensor (act (F x) v) (ket x) := by
  rw [ctrlLast_eq, KICKBACK.reindex_sum, act_sum, _root_.sum_apply]
  rw [Finset.sum_eq_single x]
  · rw [act_reindex_kronecker, act_proj_ket, ite_eq_left rfl]
  · intro y _ hy
    rw [act_reindex_kronecker, act_proj_ket, ite_eq_right (Ne.symm hy)]
    ext z
    simp [tensor_apply]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma ctrlLast_conjTranspose (F : Qubits s → Op k) :
    (ctrlLast F)ᴴ = ctrlLast fun x => (F x)ᴴ := by
  rw [ctrlLast_eq, ctrlLast_eq, conjTranspose_reindex, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_kronecker, proj_conjTranspose]

lemma ctrlLast_mul (A B : Qubits s → Op k) :
    ctrlLast A * ctrlLast B = ctrlLast fun x => A x * B x := by
  rw [ctrlLast_eq, ctrlLast_eq, ctrlLast_eq, reindex_mul_reindex, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [← mul_kronecker_mul, proj_mul_self]
  · intro y _ hy
    rw [← mul_kronecker_mul, proj_mul_proj_of_ne (Ne.symm hy), kronecker_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma one_kronecker_sum {ι : Type*} [Fintype ι] (A : ι → Op s) :
    (1 : Op k) ⊗ₖ (∑ i, A i) = ∑ i, (1 : Op k) ⊗ₖ A i := by
  ext i j
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma ctrlLast_one : ctrlLast (fun _ : Qubits s => (1 : Op k)) = 1 := by
  rw [ctrlLast_eq, ← one_kronecker_sum, sum_proj, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

lemma ctrlLast_mem_unitaryGroup {F : Qubits s → Op k}
    (hF : ∀ x, F x ∈ unitaryGroup (Qubits k) ℂ) :
    ctrlLast F ∈ unitaryGroup (Qubits (k + s)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ctrlLast_conjTranspose, ctrlLast_mul]
  have h : (fun x => F x * (F x)ᴴ) = fun _ => (1 : Op k) := by
    funext x
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (hF x)
  rw [h, ctrlLast_one]

lemma ctrlLast_smul (c : ℂ) (F : Qubits s → Op k) :
    ctrlLast (fun x => c • F x) = c • ctrlLast F := by
  rw [ctrlLast_eq, ctrlLast_eq]
  ext i j
  simp [reindex_apply, Matrix.sum_apply, Finset.mul_sum, kroneckerMap_apply, mul_assoc]

/-! ## Unitaries -/

lemma conjTranspose_mem_unitaryGroup {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem hU

/-! ## Labels of `(1 + (1 + a)) + s` qubits -/

/-- The label with wire `0` holding `c₁`, wire `1` holding `c₂`, then `t` and `x`. -/
def lab3 (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) : Qubits ((1 + (1 + a)) + s) :=
  Fin.append (Fin.append ![c₁] (Fin.append ![c₂] t)) x

lemma append_val {m n : ℕ} {α : Type*} (u : Fin m → α) (v : Fin n → α) (j : Fin (m + n)) :
    Fin.append u v j = if h : (j : ℕ) < m then u ⟨j, h⟩ else v ⟨j - m, by omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, dif_pos (by simp)]
    rfl
  · rw [Fin.append_right, dif_neg (by simp)]
    congr 1
    ext
    simp

/-- The labels of `(1 + a) + s` qubits as `(c, t, x)`. -/
lemma sum_lab2 {M : Type*} [AddCommMonoid M] (f : Qubits ((1 + a) + s) → M) :
    ∑ v, f v = ∑ c : Fin 2, ∑ t : Qubits a, ∑ x : Qubits s,
      f (Fin.append (Fin.append ![c] t) x) := by
  rw [← (Fin.appendEquiv (1 + a) s).sum_comp, Fintype.sum_prod_type,
    ← (Fin.appendEquiv 1 a).sum_comp, Fintype.sum_prod_type, ← qubit1Equiv.sum_comp]
  simp only [qubit1Equiv_apply]
  rfl

lemma tailWires_val (i : Fin ((1 + a) + s)) : ((tailWires a s i : Fin ((1 + (1 + a)) + s)) : ℕ) = i + 1 :=
  rfl

/-- Wire `0` of `(1 + (1 + a)) + s` qubits. -/
def wire0 (a s : ℕ) : Fin ((1 + (1 + a)) + s) :=
  ⟨0, by omega⟩

lemma tail_ne_wire0 (i : Fin ((1 + a) + s)) : tailWires a s i ≠ wire0 a s := by
  intro h
  have := congrArg Fin.val h
  rw [tailWires_val] at this
  simp [wire0] at this

/-- `lab3 c₁ c₂ t x` with wire `0` split off: `c₁`, then the label `(c₂, t, x)` of the tail. -/
lemma lab3_eq (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    lab3 c₁ c₂ t x = Fin.append ![c₁] (Fin.append (Fin.append ![c₂] t) x) ∘
      Fin.cast (Nat.add_assoc 1 (1 + a) s) := by
  rw [lab3, Fin.append_assoc]

lemma cast_tailWires (i : Fin ((1 + a) + s)) :
    Fin.cast (Nat.add_assoc 1 (1 + a) s) (tailWires a s i) = Fin.natAdd 1 i :=
  Fin.ext (by rw [Fin.val_cast, tailWires_val, Fin.val_natAdd]; omega)

lemma cast_wire0 : Fin.cast (Nat.add_assoc 1 (1 + a) s) (wire0 a s) = Fin.castAdd ((1 + a) + s) 0 :=
  Fin.ext (by simp [wire0])

lemma comp_tail (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    lab3 c₁ c₂ t x ∘ tailWires a s = Fin.append (Fin.append ![c₂] t) x := by
  funext i
  rw [lab3_eq, Function.comp_apply, Function.comp_apply, cast_tailWires, Fin.append_right]

lemma lab3_wire0 (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    lab3 c₁ c₂ t x (wire0 a s) = c₁ := by
  rw [lab3_eq, Function.comp_apply, cast_wire0, Fin.append_left]
  rfl

lemma agree_tail {z z' : Qubits ((1 + (1 + a)) + s)} (h : z (wire0 a s) = z' (wire0 a s)) :
    Agree (tailWires a s) z z' := by
  intro j hj
  have hj0 : (j : ℕ) = 0 := by
    by_contra hne
    exact hj ⟨(j : ℕ) - 1, by omega⟩ (Fin.ext (by rw [tailWires_val]; simp only; omega))
  have : j = wire0 a s := Fin.ext hj0
  rw [this]
  exact h

lemma wire0_of_agree {z z' : Qubits ((1 + (1 + a)) + s)} (h : Agree (tailWires a s) z z') :
    z (wire0 a s) = z' (wire0 a s) :=
  h _ fun i => tail_ne_wire0 i

lemma fill_tail (c₁ c₂ c₂' : Fin 2) (t t' : Qubits a) (x x' : Qubits s) :
    fill (tailWires a s) (Fin.append (Fin.append ![c₂] t) x) (lab3 c₁ c₂' t' x') =
      lab3 c₁ c₂ t x := by
  refine (eq_of_agree_of_comp_eq (w := tailWires a s) (agree_tail ?_) ?_).symm
  · rw [lab3_wire0, ← wire0_of_agree (agree_fill _ _ _), lab3_wire0]
  · rw [fill_comp, comp_tail]

/-! ## The three factors of Lemma 6's operator on labels -/

lemma act_embed_tail (M : Op ((1 + a) + s)) (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    act (embed (tailWires a s) M) (ket (lab3 c₁ c₂ t x)) =
      ∑ c : Fin 2, ∑ t' : Qubits a, ∑ x' : Qubits s,
        M (Fin.append (Fin.append ![c] t') x') (Fin.append (Fin.append ![c₂] t) x) •
          ket (lab3 c₁ c t' x') := by
  rw [QPE.act_embed_ket, comp_tail, sum_lab2]
  simp only [fill_tail]

lemma ctrlLast_apply_append (F : Qubits s → Op k) (v w : Qubits k) (x' x : Qubits s) :
    ctrlLast F (Fin.append v x') (Fin.append w x) = if x' = x then F x v w else 0 := by
  have h := act_ctrlLast_tensor F (ket w) x
  rw [tensor_ket] at h
  have h' := congrArg (fun φ : State (k + s) => φ (Fin.append v x')) h
  simp only [act_ket, tensor_apply, Fin.append_left, Fin.append_right, ket_apply] at h'
  rw [h']
  split_ifs <;> simp

lemma lab3_val_ge2 (c₁ c₂ c₁' c₂' : Fin 2) (t : Qubits a) (x : Qubits s)
    (j : Fin ((1 + (1 + a)) + s)) (hj : 2 ≤ (j : ℕ)) :
    lab3 c₁ c₂ t x j = lab3 c₁' c₂' t x j := by
  simp only [lab3, append_val]
  split_ifs <;> first | rfl | omega

lemma lab3_wire1 (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    lab3 c₁ c₂ t x ⟨1, by omega⟩ = c₂ := by
  simp only [lab3, append_val]
  split_ifs <;> first | rfl | omega

lemma swapWires_zero : swapWires a s 0 = wire0 a s := rfl

lemma swapWires_one : swapWires a s 1 = ⟨1, by omega⟩ := rfl

lemma comp_swap (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    lab3 c₁ c₂ t x ∘ swapWires a s = ![c₁, c₂] := by
  funext i
  fin_cases i
  · exact lab3_wire0 c₁ c₂ t x
  · exact lab3_wire1 c₁ c₂ t x

lemma act_swapMat_ket (y : Qubits 2) : act swapMat (ket y) = ket (swapLabel y) := by
  ext z
  rw [act_ket]
  show swapMat z y = ket (swapLabel y) z
  rw [swapMat_apply, ket_apply]

lemma act_swap_lab3 (c₁ c₂ : Fin 2) (t : Qubits a) (x : Qubits s) :
    act (embed (swapWires a s) swapMat) (ket (lab3 c₁ c₂ t x)) = ket (lab3 c₂ c₁ t x) := by
  have h : act swapMat (ket (lab3 c₁ c₂ t x ∘ swapWires a s)) = ket ![c₂, c₁] := by
    rw [comp_swap, act_swapMat_ket]
    rfl
  rw [GR.act_embed_one _ h]
  congr 1
  refine (eq_of_agree_of_comp_eq (w := swapWires a s) ?_ ?_).symm
  · intro j hj
    have h2 : 2 ≤ (j : ℕ) := by
      by_contra hlt
      interval_cases hv : (j : ℕ)
      · exact hj 0 (Fin.ext (by rw [swapWires_zero]; simp [wire0, hv]))
      · exact hj 1 (Fin.ext (by rw [swapWires_one]; simp [hv]))
    rw [lab3_val_ge2 c₂ c₁ c₁ c₂ t x j h2, ← (agree_fill _ _ _) j hj]
  · rw [fill_comp, comp_swap]

/-! ## Lemma 6 -/

lemma zero_append_eq_lab3 (x : Qubits s) :
    Fin.append (0 : Qubits (1 + (1 + a))) x = lab3 0 0 0 x := by
  rw [lab3]
  congr 1
  funext i
  simp only [append_val]
  split_ifs <;> simp

lemma append_zero_zero : Fin.append ![(0 : Fin 2)] (0 : Qubits a) = 0 := by
  funext i
  simp only [append_val]
  split_ifs <;> simp

lemma lemma6_left_entry (FV : Qubits s → Op (1 + a)) (c : Fin 2) (t : Qubits a) (x y : Qubits s) :
    embed (tailWires a s) (ctrlLast FV)ᴴ (lab3 0 0 0 x) (lab3 c 0 t y) =
      if c = 0 ∧ y = x then star (FV x (Fin.append ![0] t) 0) else 0 := by
  rw [embed_apply]
  by_cases hc : c = 0
  · subst hc
    rw [if_pos (agree_tail (by rw [lab3_wire0, lab3_wire0])), comp_tail, comp_tail,
      conjTranspose_apply, ctrlLast_apply_append, append_zero_zero]
    by_cases hyx : y = x
    · simp [hyx]
    · simp [hyx]
  · rw [if_neg (fun h => hc (by have h0 := wire0_of_agree h; rw [lab3_wire0, lab3_wire0] at h0; exact h0.symm))]
    simp [hc]

lemma block_lemma6Op (FU FV : Qubits s → Op (1 + a)) (x y : Qubits s) :
    block (lemma6Op FU FV) x y =
      if x = y then
        ∑ t : Qubits a, star (FV x (Fin.append ![0] t) 0) * FU x (Fin.append ![0] t) 0
      else 0 := by
  rw [block_apply, zero_append_eq_lab3, zero_append_eq_lab3, lemma6Op]
  have hcol : ∀ (M : Op ((1 + (1 + a)) + s)) (z z' : Qubits ((1 + (1 + a)) + s)),
      M z z' = act M (ket z') z := fun M z z' => by rw [act_ket]
  rw [hcol (embed (tailWires a s) (ctrlLast FV)ᴴ * embed (swapWires a s) swapMat *
    embed (tailWires a s) (ctrlLast FU)), act_mul, act_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    act_embed_tail]
  simp only [ctrlLast_apply_append, append_zero_zero, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, map_sum, map_smul, act_swap_lab3]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← hcol, lemma6_left_entry]
  rw [Fin.sum_univ_two]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true, true_and, and_true, Fin.isValue, one_ne_zero, false_and, if_false,
      mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · simp [hxy, Ne.symm hxy]

end

end QCertBench.AGGWTOMO
