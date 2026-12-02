import QCertBench.GRAPHSTATE.Statement
import QCertBench.PAULI.Strings

/-!
# GRAPHSTATE: entries and local facts about VREG's definitions

VREG's proofs are not on this branch (`ITEM.md`, R15), so the facts about its definitions that this
item needs are proved here, in the namespace `QCertBench.GRAPHSTATE.VLocal`, by entries: the action `vact`, tensor products `siteProd` (and so
`vPauli`, `onSet`, `onSite`), product states, and the relabelling to CIRCUIT's register. Also the
entries of `|+⟩` and of the Pauli matrices that the conjugation computations use.
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG

noncomputable section

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! Facts about VREG's definitions (and the entries this item uses), kept in their own namespace
so that later items that open both `QCertBench.VREG` and `QCertBench.GRAPHSTATE` see no clash
with the lemmas VREG will prove. -/

namespace VLocal

/-! ## The action -/

lemma vact_apply (U : VOp V) (ψ : VState V) (x : VQubits V) :
    vact U ψ x = ∑ y, U x y * ψ y := by
  simp [vact, Matrix.mulVec, dotProduct]

lemma vact_mul (U W : VOp V) : vact (U * W) = vact U * vact W :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) U W

lemma vact_one : vact (1 : VOp V) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V))

lemma vact_mul_apply (U W : VOp V) (ψ : VState V) : vact (U * W) ψ = vact U (vact W ψ) := by
  rw [vact_mul]
  rfl

lemma vact_one_apply (ψ : VState V) : vact (1 : VOp V) ψ = ψ := by
  rw [vact_one]
  rfl

lemma vact_diagonal_apply (d : VQubits V → ℂ) (ψ : VState V) (x : VQubits V) :
    vact (Matrix.diagonal d) ψ x = d x * ψ x := by
  rw [vact_apply, Finset.sum_eq_single x]
  · rw [Matrix.diagonal_apply_eq]
  · intro y _ hy
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-! ## Tensor products of one-qubit matrices -/

lemma siteProd_apply (B : V → Matrix (Fin 2) (Fin 2) ℂ) (x y : VQubits V) :
    siteProd B x y = ∏ a, B a (x a) (y a) :=
  rfl

lemma vPauli_eq (s : V → Fin 4) : vPauli s = siteProd fun a => pauliMat (s a) :=
  rfl

lemma vPauli_apply (s : V → Fin 4) (x y : VQubits V) :
    vPauli s x y = ∏ a, pauliMat (s a) (x a) (y a) :=
  rfl

lemma onSet_eq_siteProd (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSet U A = siteProd fun a => if a ∈ U then A else 1 :=
  rfl

lemma siteProd_mul (B B' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd B * siteProd B' = siteProd fun a => B a * B' a := by
  ext x z
  simp only [Matrix.mul_apply, siteProd_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma siteProd_one : siteProd (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  rw [siteProd_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma siteProd_conjTranspose (B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteProd B)ᴴ = siteProd fun a => (B a)ᴴ := by
  ext x y
  simp [siteProd_apply, conjTranspose_apply, star_prod]

/-- Entries of `A^b`: `A` on the bit of `b`, and the identity on the other bits. -/
lemma onSite_apply (b : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : VQubits V) :
    onSite b A x y = if ∀ c, c ≠ b → x c = y c then A (x b) (y b) else 0 := by
  unfold onSite place
  rw [Matrix.of_apply]
  by_cases hP : ∀ c, c ≠ b → x c = y c
  · rw [ite_eq_left (fun c hc => hP c (Ne.symm (hc 0))), ite_eq_left hP]
    rfl
  · rw [ite_eq_right (fun h => hP fun c hc => h c fun _ => Ne.symm hc), ite_eq_right hP]

/-- `A^b` is the tensor product with `A` at `b` and `1` elsewhere. -/
lemma onSite_eq_siteProd (b : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite b A = siteProd (Function.update (fun _ => 1) b A) := by
  ext x y
  rw [onSite_apply, siteProd_apply, Fintype.prod_eq_mul_prod_compl b, Function.update_self]
  by_cases hP : ∀ c, c ≠ b → x c = y c
  · rw [ite_eq_left hP, Finset.prod_eq_one, mul_one]
    intro c hc
    have hcb : c ≠ b := by simpa using hc
    rw [Function.update_of_ne hcb, hP c hcb, Matrix.one_apply_eq]
  · rw [ite_eq_right hP]
    obtain ⟨c, hc⟩ := not_forall.1 hP
    obtain ⟨hcb, hxy⟩ := Classical.not_imp.1 hc
    rw [Finset.prod_eq_zero (i := c) (by simpa using hcb), mul_zero]
    rw [Function.update_of_ne hcb, Matrix.one_apply_ne hxy]

/-- A diagonal one-qubit matrix on a vertex is diagonal. -/
lemma onSite_diag (b : V) {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ i j, i ≠ j → D i j = 0) :
    onSite b D = Matrix.diagonal fun x => D (x b) (x b) := by
  ext x y
  rw [onSite_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    by_cases hP : ∀ c, c ≠ b → x c = y c
    · rw [ite_eq_left hP]
      refine hD _ _ fun hb => hxy (funext fun c => ?_)
      by_cases hc : c = b
      · rw [hc, hb]
      · exact hP c hc
    · rw [ite_eq_right hP]

/-! ## Pauli matrices -/

lemma pauliMat_offdiag {p : Fin 4} (hp : p = 0 ∨ p = 3) {i j : Fin 2} (h : i ≠ j) :
    pauliMat p i j = 0 := by
  rcases hp with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp_all [pauliMat_zero, pauliMat_three, pauliZMat]

lemma pauliMat_one_diag (i : Fin 2) : pauliMat 1 i i = 0 := by
  fin_cases i <;> simp [pauliMat_one, pauliXMat]

lemma pauliZMat_diag (i : Fin 2) : pauliZMat i i = if i = 1 then -1 else 1 := by
  fin_cases i <;> simp [pauliZMat]

lemma pauliZMat_offdiag (i j : Fin 2) (h : i ≠ j) : pauliZMat i j = 0 :=
  pauliMat_offdiag (p := 3) (Or.inr rfl) h

/-- `σ_z^b` is the diagonal `(-1)^{x_b}`. -/
lemma onSite_Z (b : V) :
    onSite b pauliZMat = Matrix.diagonal fun x => if x b = 1 then -1 else 1 := by
  rw [onSite_diag b pauliZMat_offdiag]
  simp only [pauliZMat_diag]

/-- An entry of a Pauli string vanishes off the diagonal of a wire with `1` or `σ_z`. -/
lemma eq_of_vPauli_ne_zero {s : V → Fin 4} {x y : VQubits V} (h : vPauli s x y ≠ 0) {c : V}
    (hc : s c = 0 ∨ s c = 3) : x c = y c := by
  by_contra hne
  exact h (Finset.prod_eq_zero (Finset.mem_univ c) (pauliMat_offdiag hc hne))

/-- An entry of a Pauli string vanishes on the diagonal of a wire with `σ_x`. -/
lemma ne_of_vPauli_ne_zero {s : V → Fin 4} {x y : VQubits V} (h : vPauli s x y ≠ 0) {c : V}
    (hc : s c = 1) : x c ≠ y c := by
  intro heq
  refine h (Finset.prod_eq_zero (Finset.mem_univ c) ?_)
  show pauliMat (s c) (x c) (y c) = 0
  rw [hc, heq, pauliMat_one_diag]

/-- Exchanging `1` and `σ_z` at one vertex `b` multiplies the entries by `(-1)^{x_b}`. -/
lemma vPauli_toggle_apply {s s' : V → Fin 4} {b : V} (hs : ∀ c, c ≠ b → s' c = s c)
    (hb : (s b = 0 ∧ s' b = 3) ∨ (s b = 3 ∧ s' b = 0)) (x y : VQubits V) :
    vPauli s' x y = (if x b = 1 then -1 else 1) * vPauli s x y := by
  rw [vPauli_apply, vPauli_apply, Fintype.prod_eq_mul_prod_compl b,
    Fintype.prod_eq_mul_prod_compl b]
  have hrest : ∏ c ∈ ({b}ᶜ : Finset V), pauliMat (s' c) (x c) (y c) =
      ∏ c ∈ ({b}ᶜ : Finset V), pauliMat (s c) (x c) (y c) :=
    Finset.prod_congr rfl fun c hc => by rw [hs c (by simpa using hc)]
  rw [hrest, ← mul_assoc]
  congr 1
  generalize x b = i
  generalize y b = j
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_three, pauliZMat]

/-- Exchanging `1` and `σ_z` at `b` is multiplying by `σ_z^b`. -/
lemma vPauli_toggle {s s' : V → Fin 4} {b : V} (hs : ∀ c, c ≠ b → s' c = s c)
    (hb : (s b = 0 ∧ s' b = 3) ∨ (s b = 3 ∧ s' b = 0)) :
    vPauli s' = onSite b pauliZMat * vPauli s := by
  ext x y
  rw [onSite_Z, Matrix.diagonal_mul, vPauli_toggle_apply hs hb]

/-! ## `|+⟩` and `|+⟩^V` -/

lemma plus_entry (x : Qubits 1) : plus x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ :=
  rfl

lemma prodState_plus_apply (x : VQubits V) :
    (prodState fun _ : V => plus) x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card V := by
  show ∏ a : V, plus ![x a] = _
  simp only [plus_entry, Finset.prod_const, Finset.card_univ]

/-- A vector whose entries all have modulus `2^{-|V|/2}` is a unit vector. -/
lemma norm_eq_one_of_entries {ψ : VState V}
    (h : ∀ x, ‖ψ x‖ = (Real.sqrt 2)⁻¹ ^ Fintype.card V) : ‖ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (VQubits V) = 2 ^ Fintype.card V := by
    simp [VQubits]
  have h2 : ((Real.sqrt 2)⁻¹ ^ 2 : ℝ) = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hcard, ← pow_mul, mul_comm (Fintype.card V) 2, pow_mul, h2]
  push_cast
  rw [← mul_pow]
  norm_num

lemma norm_entry_plus (x : VQubits V) :
    ‖(prodState fun _ : V => plus) x‖ = (Real.sqrt 2)⁻¹ ^ Fintype.card V := by
  rw [prodState_plus_apply, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2)]

lemma norm_prodState_plus : ‖(prodState fun _ : V => plus)‖ = 1 :=
  norm_eq_one_of_entries norm_entry_plus

/-- A Pauli string with only `1` and `σ_x` fixes `|+⟩^V`. -/
lemma vPauli_prodState_plus {s : V → Fin 4} (hs : ∀ a, s a = 0 ∨ s a = 1) :
    vact (vPauli s) (prodState fun _ => plus) = prodState fun _ => plus := by
  ext x
  rw [vact_apply]
  show ∑ y, vPauli s x y * ∏ a : V, plus ![y a] = ∏ a : V, plus ![x a]
  set f : V → Fin 2 → ℂ := fun a c => pauliMat (s a) (x a) c * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hf
  have h1 : ∀ y : VQubits V, vPauli s x y * ∏ a : V, plus ![y a] = ∏ a, f a (y a) := by
    intro y
    rw [vPauli_apply, ← Finset.prod_mul_distrib]
    rfl
  simp only [h1]
  have h2 := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset (Fin 2))) f
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [hf, plus_entry]
  simp only
  rw [← Finset.sum_mul, Fin.sum_univ_two]
  rcases hs a with h | h <;> rw [h] <;> generalize x a = i <;> fin_cases i <;>
    simp [pauliMat_zero, pauliMat_one, pauliXMat]

/-! ## Relabelling to CIRCUIT's register -/

section Relabel

variable {n : ℕ}

lemma relabel_apply (e : V ≃ Fin n) (ψ : VState V) (z : Qubits n) :
    relabel e ψ z = ψ fun a => z (e a) :=
  rfl

lemma relabelOp_apply (e : V ≃ Fin n) (U : VOp V) (z z' : Qubits n) :
    relabelOp e U z z' = U (fun a => z (e a)) fun a => z' (e a) :=
  rfl

/-- A vertex Pauli string along `e` is PAULI's `pauliString`. -/
lemma relabelOp_vPauli (e : V ≃ Fin n) (s : V → Fin 4) :
    relabelOp e (vPauli s) = pauliString fun j => s (e.symm j) := by
  ext z z'
  rw [relabelOp_apply, vPauli_apply]
  show _ = ∏ j, pauliMat (s (e.symm j)) (z j) (z' j)
  rw [← e.prod_comp]
  simp only [Equiv.symm_apply_apply]

/-- Relabelling intertwines the actions. -/
lemma relabel_vact (e : V ≃ Fin n) (U : VOp V) (ψ : VState V) :
    relabel e (vact U ψ) = act (relabelOp e U) (relabel e ψ) := by
  ext z
  rw [act_apply, relabel_apply, vact_apply]
  refine Fintype.sum_equiv (labelEquiv e) _ _ fun y => ?_
  have hy : ∀ a, labelEquiv e y (e a) = y a := fun a => by simp [labelEquiv]
  simp only [relabelOp_apply, relabel_apply, hy]

lemma relabelOp_mul (e : V ≃ Fin n) (U W : VOp V) :
    relabelOp e (U * W) = relabelOp e U * relabelOp e W := by
  unfold relabelOp
  exact (reindex_mul_reindex (labelEquiv e) U W).symm

lemma relabelOp_injective (e : V ≃ Fin n) : Function.Injective (relabelOp e) :=
  (Matrix.reindex (labelEquiv e) (labelEquiv e)).injective

end Relabel

end VLocal

end

end QCertBench.GRAPHSTATE
