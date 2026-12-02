import QCertBench.BBQRAM.Statement

/-!
# BBQRAM: permutation matrices, runs and active switches

General lemmas on the model of `QCertBench.BBQRAM.Model`:
* the matrix of a label map acts on basis states by the map (`cact_permOp_cket`), and through
  its inverse on any state when the map is a bijection (`cact_permOp_equiv`);
* the operator of a program is the matrix of its run (`progOp_eq`);
* the matrix of an involution is unitary (`permOp_mem_unitary`);
* runs and active sets of concatenated programs (`run_append`, `active_append`), and every
  intermediate state's non-waiting switches are active (`nonWait_run_take_subset`).
-/

namespace QCertBench.BBQRAM

open QCertBench.CIRCUIT (Qubits toNat State act)

variable {n w : ℕ}

/-! ## States and permutation matrices -/

lemma cket_apply (c x : Config n w) : cket c x = if x = c then 1 else 0 := by
  simp [cket]

lemma cact_apply (U : COp n w) (φ : Space n w) (x : Config n w) :
    cact U φ x = ∑ y, U x y * φ y := by
  rw [cact, Matrix.toEuclideanCLM_toLp]
  rfl

lemma permOp_mul (g h : Config n w → Config n w) : permOp g * permOp h = permOp (g ∘ h) := by
  ext x y
  simp [permOp, Matrix.mul_apply, mul_ite, Finset.sum_ite_eq']

lemma permOp_id : permOp (id : Config n w → Config n w) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [permOp, Matrix.one_apply, h]

lemma cact_permOp_cket (g : Config n w → Config n w) (c : Config n w) :
    cact (permOp g) (cket c) = cket (g c) := by
  ext x
  rw [cact_apply, cket_apply]
  simp [permOp, cket_apply, mul_ite, Finset.sum_ite_eq']

/-- For a bijection `e`, `(permOp e φ)(c) = φ(e⁻¹ c)`. -/
lemma cact_permOp_equiv (e : Config n w ≃ Config n w) (φ : Space n w) (c : Config n w) :
    cact (permOp e) φ c = φ (e.symm c) := by
  rw [cact_apply]
  have h : ∀ y, (c = e y) ↔ (y = e.symm c) := fun y => by
    rw [Equiv.eq_symm_apply, eq_comm]
  simp only [permOp, Matrix.of_apply, ite_mul, one_mul, zero_mul, h]
  simp

lemma permOp_mem_unitary {g : Config n w → Config n w} (hg : Function.Involutive g) :
    permOp g ∈ Matrix.unitaryGroup (Config n w) ℂ := by
  have hstar : star (permOp g) = permOp g := by
    ext x y
    have hiff : (y = g x) ↔ (x = g y) :=
      ⟨fun h => by rw [h, hg], fun h => by rw [h, hg]⟩
    have hg' : ∀ z, g (g z) = z := hg
    rw [Matrix.star_apply]
    by_cases h : x = g y <;> simp [permOp, h, hiff, hg']
  rw [Matrix.mem_unitaryGroup_iff, hstar, permOp_mul]
  have hgg : g ∘ g = id := funext hg
  rw [hgg, permOp_id]

/-! ## Programs -/

lemma run_nil (f : Fin 2) (D : ℕ → Qubits w) (c : Config n w) : run f D [] c = c := rfl

lemma run_cons (f : Fin 2) (D : ℕ → Qubits w) (s : Step) (P : List Step) (c : Config n w) :
    run f D (s :: P) c = run f D P (s.fn f D c) := rfl

lemma run_append (f : Fin 2) (D : ℕ → Qubits w) (P Q : List Step) (c : Config n w) :
    run f D (P ++ Q) c = run f D Q (run f D P c) := by
  induction P generalizing c with
  | nil => rfl
  | cons s P ih => exact ih _

lemma progOp_eq (f : Fin 2) (D : ℕ → Qubits w) (P : List Step) :
    progOp (n := n) f D P = permOp (run f D P) := by
  induction P with
  | nil => exact permOp_id.symm
  | cons s P ih =>
    rw [progOp, ih, permOp_mul]
    rfl

lemma cact_progOp_cket (f : Fin 2) (D : ℕ → Qubits w) (P : List Step) (c : Config n w) :
    cact (progOp f D P) (cket c) = cket (run f D P c) := by
  rw [progOp_eq, cact_permOp_cket]

/-- A program acts on a superposition of basis states branch by branch. -/
lemma cact_progOp_sum {ι : Type*} (s : Finset ι) (f : Fin 2) (D : ℕ → Qubits w) (P : List Step)
    (ψ : ι → ℂ) (c : ι → Config n w) :
    cact (progOp f D P) (∑ i ∈ s, ψ i • cket (c i)) = ∑ i ∈ s, ψ i • cket (run f D P (c i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, cact_progOp_cket]

/-! ## Active switches -/

lemma nonWait_subset_active (f : Fin 2) (D : ℕ → Qubits w) (P : List Step) (c : Config n w) :
    nonWait c.tree ⊆ active f D P c := by
  cases P with
  | nil => exact subset_rfl
  | cons s P => exact Finset.subset_union_left

lemma active_nil (f : Fin 2) (D : ℕ → Qubits w) (c : Config n w) :
    active f D [] c = nonWait c.tree := rfl

lemma active_cons (f : Fin 2) (D : ℕ → Qubits w) (s : Step) (P : List Step) (c : Config n w) :
    active f D (s :: P) c = nonWait c.tree ∪ active f D P (s.fn f D c) := rfl

lemma active_append (f : Fin 2) (D : ℕ → Qubits w) (P Q : List Step) (c : Config n w) :
    active f D (P ++ Q) c = active f D P c ∪ active f D Q (run f D P c) := by
  induction P generalizing c with
  | nil =>
    rw [List.nil_append, active_nil, run_nil]
    exact (Finset.union_eq_right.2 (nonWait_subset_active f D Q c)).symm
  | cons s P ih =>
    rw [List.cons_append, active_cons, ih, active_cons, run_cons, Finset.union_assoc]

/-- The switches of any intermediate state are active. -/
lemma nonWait_run_take_subset (f : Fin 2) (D : ℕ → Qubits w) (P : List Step) (c : Config n w)
    (m : ℕ) : nonWait (run f D (P.take m) c).tree ⊆ active f D P c := by
  induction P generalizing c m with
  | nil => simp [run_nil, active_nil]
  | cons s P ih =>
    cases m with
    | zero => exact nonWait_subset_active f D _ c
    | succ m =>
      rw [List.take_succ_cons, run_cons, active_cons]
      exact (ih _ m).trans Finset.subset_union_right

/-! ## Bijectivity -/

lemma run_bijective (f : Fin 2) (D : ℕ → Qubits w) (P : List Step)
    (h : ∀ s ∈ P, Function.Involutive (s.fn (n := n) f D)) :
    Function.Bijective (run (n := n) f D P) := by
  induction P with
  | nil => exact Function.bijective_id
  | cons s P ih =>
    have e : run (n := n) f D (s :: P) = run f D P ∘ s.fn f D := rfl
    rw [e]
    exact (ih fun t ht => h t (List.mem_cons_of_mem s ht)).comp
      (h s List.mem_cons_self).bijective

end QCertBench.BBQRAM
