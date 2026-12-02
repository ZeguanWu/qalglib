import QCertBench.GRAPHCERT.Statement

/-!
# GRAPHCERT: tensor products over the copies and the partial trace

* `piTensor`: products, `I`, adjoints, traces, scalars, a zero factor, and the expansion of a
  product of sums `⊗ᵢ (Xᵢ + Yᵢ) = ∑_b ⊗ᵢ (b i ? Yᵢ : Xᵢ)`.
* `keepTrace`: `Tr_{r^c}(⊗ᵢ Aᵢ) = (∏_{i≠r} Tr Aᵢ) A_r` and `Tr(X · Tr_{r^c}(Y)) = Tr((X at r) · Y)`.
* `sum_dite_piTensor`: averaging one factor per copy `i ≠ r` over a finite set factorizes.
-/

namespace QCertBench.GRAPHCERT

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {n M : ℕ}

lemma piTensor_apply (A : Fin M → Op n) (x y : Reg n M) :
    piTensor A x y = ∏ i, A i (x i) (y i) := rfl

lemma piTensor_mul (A B : Fin M → Op n) :
    piTensor A * piTensor B = piTensor fun i => A i * B i := by
  ext x y
  simp only [mul_apply, piTensor_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm

lemma piTensor_one : piTensor (fun _ => (1 : Op n)) = (1 : ROp n M) := by
  ext x y
  rw [piTensor_apply, one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [one_apply, ite_eq_right hi])

lemma trace_piTensor (A : Fin M → Op n) : trace (piTensor A) = ∏ i, trace (A i) := by
  simp only [trace, diag_apply, piTensor_apply]
  rw [Fintype.prod_sum]

lemma piTensor_conjTranspose (A : Fin M → Op n) :
    (piTensor A)ᴴ = piTensor fun i => (A i)ᴴ := by
  ext x y
  simp only [conjTranspose_apply, piTensor_apply]
  rw [star_prod]

lemma piTensor_smul (c : Fin M → ℂ) (A : Fin M → Op n) :
    piTensor (fun i => c i • A i) = (∏ i, c i) • piTensor A := by
  ext x y
  simp only [piTensor_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma piTensor_eq_zero {A : Fin M → Op n} {j : Fin M} (h : A j = 0) : piTensor A = 0 := by
  ext x y
  rw [piTensor_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, Matrix.zero_apply])

/-- `⊗ᵢ (Xᵢ + Yᵢ) = ∑_b ⊗ᵢ (b i ? Yᵢ : Xᵢ)`. -/
lemma piTensor_add (X Y : Fin M → Op n) :
    piTensor (fun i => X i + Y i) = ∑ b : Fin M → Bool, piTensor fun i => if b i then Y i else X i := by
  ext x y
  simp only [piTensor_apply, Matrix.add_apply, Matrix.sum_apply]
  have h : ∀ i, X i (x i) (y i) + Y i (x i) (y i) =
      ∑ c : Bool, (if c then Y i else X i) (x i) (y i) := fun i => by
    rw [Fintype.sum_bool]
    simp [add_comm]
  simp only [h]
  rw [Fintype.prod_sum]

/-- `⊗ᵢ (αᵢ P + βᵢ Q) = ∑_b (∏ᵢ (b i ? βᵢ : αᵢ)) ⊗ᵢ (b i ? Q : P)`. -/
lemma piTensor_expand (α β : Fin M → ℂ) (P Q : Op n) :
    piTensor (fun i => α i • P + β i • Q) =
      ∑ b : Fin M → Bool, (∏ i, if b i then β i else α i) • piTensor fun i => if b i then Q else P := by
  rw [piTensor_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← piTensor_smul]
  congr 1
  funext i
  split_ifs <;> rfl

/-! ## The partial trace -/

/-- The labels of all copies split as copy `r` and the others. -/
def regEquiv (r : Fin M) : Qubits n × ({i // i ≠ r} → Qubits n) ≃ Reg n M where
  toFun p := insertAt r p.1 p.2
  invFun x := (x r, fun i => x i.1)
  left_inv p := by
    obtain ⟨a, z⟩ := p
    simp only [insertAt, dite_true, Prod.mk.injEq, true_and]
    funext i
    rw [dite_eq_right i.2]
  right_inv x := by
    funext i
    by_cases h : i = r
    · subst h
      simp [insertAt]
    · simp [insertAt, h]

lemma sum_reg (r : Fin M) (f : Reg n M → ℂ) :
    ∑ x, f x = ∑ a : Qubits n, ∑ z : {i // i ≠ r} → Qubits n, f (insertAt r a z) := by
  rw [← (regEquiv r).sum_comp, Fintype.sum_prod_type]
  rfl

lemma prod_insertAt (r : Fin M) (F : Fin M → Op n) (a b : Qubits n)
    (z w : {i // i ≠ r} → Qubits n) :
    ∏ i, F i (insertAt r a z i) (insertAt r b w i) = F r a b * ∏ i : {i // i ≠ r}, F i (z i) (w i) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ r]
  simp only [insertAt, dite_true]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dite_eq_right i.2, dite_eq_right i.2]

/-- `Tr_{r^c}(⊗ᵢ Aᵢ) = (∏_{i≠r} Tr Aᵢ) A_r`. -/
lemma keepTrace_piTensor (r : Fin M) (A : Fin M → Op n) :
    keepTrace r (piTensor A) = (∏ i : {i // i ≠ r}, trace (A i)) • A r := by
  ext a b
  simp only [keepTrace, of_apply, piTensor_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [prod_insertAt]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  simp only [trace, diag_apply]
  rw [Fintype.prod_sum]

lemma keepTrace_sub (r : Fin M) (X Y : ROp n M) :
    keepTrace r (X - Y) = keepTrace r X - keepTrace r Y := by
  ext a b
  simp [keepTrace, Finset.sum_sub_distrib]

lemma keepTrace_zero (r : Fin M) : keepTrace r (0 : ROp n M) = 0 := by
  ext a b
  simp [keepTrace]

/-- `Tr(X · Tr_{r^c}(Y)) = Tr((X at r ⊗ I elsewhere) · Y)`. -/
lemma trace_mul_keepTrace (r : Fin M) (X : Op n) (Y : ROp n M) :
    trace (X * keepTrace r Y) = trace (piTensor (fun i => if i = r then X else 1) * Y) := by
  simp only [trace, diag_apply, mul_apply, keepTrace, of_apply]
  rw [sum_reg r]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ z : {i // i ≠ r} → Qubits n,
      ∑ y : Reg n M, piTensor (fun i => if i = r then X else 1) (insertAt r a z) y *
          Y y (insertAt r a z) =
        ∑ b, X a b * Y (insertAt r b z) (insertAt r a z) := by
    intro z
    rw [sum_reg r]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z]
    · rw [piTensor_apply, prod_insertAt, ite_eq_left rfl]
      have h1 : ∏ i : {i // i ≠ r}, (if (i : Fin M) = r then X else 1) (z i) (z i) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [ite_eq_right i.2, one_apply_eq]
      rw [h1, mul_one]
    · intro w _ hw
      rw [piTensor_apply, prod_insertAt]
      have h0 : ∏ i : {i // i ≠ r}, (if (i : Fin M) = r then X else 1) (z i) (w i) = 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 (Ne.symm hw)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right i.2, one_apply_ne hi])
      rw [h0, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ z) h
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

lemma prod_dite_split {T : Type*} (r : Fin M) (X : Op n) (f : T → Op n) (t : {i // i ≠ r} → T)
    (x y : Reg n M) :
    ∏ i, (if h : i = r then X else f (t ⟨i, h⟩)) (x i) (y i) =
      X (x r) (y r) * ∏ i : {i // i ≠ r}, f (t i) (x i) (y i) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ r, dite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [dite_eq_right i.2]

lemma prod_ite_split (r : Fin M) (X Y : Op n) (x y : Reg n M) :
    ∏ i, (if i = r then X else Y) (x i) (y i) =
      X (x r) (y r) * ∏ i : {i // i ≠ r}, Y (x i) (y i) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ r, ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [ite_eq_right i.2]

/-- Averaging one factor per copy `i ≠ r` over a finite set factorizes:
`∑_t ⊗ᵢ (i = r ? X : f(tᵢ)) = ⊗ᵢ (i = r ? X : ∑_s f s)`. -/
lemma sum_dite_piTensor {T : Type*} [Fintype T] (r : Fin M) (X : Op n) (f : T → Op n) :
    ∑ t : {i // i ≠ r} → T, piTensor (fun i => if h : i = r then X else f (t ⟨i, h⟩)) =
      piTensor fun i => if i = r then X else ∑ s, f s := by
  ext x y
  simp only [Matrix.sum_apply, piTensor_apply, prod_dite_split, prod_ite_split]
  rw [← Finset.mul_sum, Fintype.prod_sum]

end

end QCertBench.GRAPHCERT
