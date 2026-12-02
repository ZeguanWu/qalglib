import QCertBench.MEANBOUNDED.Statement
import QCertBench.CIRCUIT.Main
import QCertBench.QFT.Basic
import QCertBench.QPE.Run
import QCertBench.AE.Program

/-!
# MEANBOUNDED: labels, wires and generic helpers

* `lab ℓ z v u r`: the basis label of `𝒜′`'s registers (outcome, garbage, value, ancillas, rotation qubit);
  `st ℓ γ v u τ` the product state with the garbage state `γ` and the rotation qubit `τ`.
* Where the wires `yW`, `rotW`, `valW`, `rotWire` sit in a label, and what `fill` does there.
* `sum_lab`: a sum over the labels as an iterated sum over the parts.
* `act_embed_of_col`: an operator on some wires, from its column.
* `tensor_sum_left`, `tensor_sum_right`, `st_linear`: linearity of the product state.
* `eval_ofCircuit`: a gate circuit as a program.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

variable {a g b c : ℕ}

/-! ## Generic helpers -/

lemma appendEmb_left {k l n : ℕ} (f : Fin k ↪ Fin n) (h : Fin l ↪ Fin n) (hd : ∀ i j, f i ≠ h j)
    (i : Fin k) : appendEmb f h hd (Fin.castAdd l i) = f i :=
  Fin.append_left _ _ _

lemma appendEmb_right {k l n : ℕ} (f : Fin k ↪ Fin n) (h : Fin l ↪ Fin n) (hd : ∀ i j, f i ≠ h j)
    (j : Fin l) : appendEmb f h hd (Fin.natAdd k j) = h j :=
  Fin.append_right _ _ _

lemma append_zero' (m n : ℕ) : Fin.append (0 : Qubits m) (0 : Qubits n) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma vec_zero : (![0] : Qubits 1) = 0 := by
  funext i
  fin_cases i
  rfl

/-- An operator on the wires `e`, from its column at `x ∘ e`. -/
lemma act_embed_of_col {k n : ℕ} {ι : Type*} (e : Fin k ↪ Fin n) (M : Op k) (x : Qubits n)
    (s : Finset ι) (d : ι → ℂ) (y : ι → Qubits k)
    (h : act M (ket (x ∘ e)) = ∑ i ∈ s, d i • ket (y i)) :
    act (embed e M) (ket x) = ∑ i ∈ s, d i • ket (fill e (y i) x) := by
  rw [QPE.act_embed_ket]
  have hcol : ∀ v, M v (x ∘ e) = ∑ i ∈ s, d i * (if v = y i then 1 else 0) := by
    intro v
    have := congrArg (fun φ : State k => φ v) h
    simpa [act_ket, ket_apply] using this
  simp_rw [hcol, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (y i)]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

lemma tensor_add_right' {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_zero_right'' {m n : ℕ} (u : State m) : tensor u (0 : State n) = 0 := by
  ext z
  simp [tensor_apply]

lemma tensor_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → State m) (v : State n) :
    tensor (∑ i ∈ s, f i) v = ∑ i ∈ s, tensor (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensor_add_left, ih]

lemma tensor_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι) (u : State m) (f : ι → State n) :
    tensor u (∑ i ∈ s, f i) = ∑ i ∈ s, tensor u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero_right'']
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensor_add_right', ih]

lemma act_embed_castAdd' {m k : ℕ} (A : Op m) (u : State m) (v : State k) :
    act (embed (Fin.castAddEmb k) A) (tensor u v) = tensor (act A u) v := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one]
  rfl

/-- A circuit of elementary gates, as a program, has the gates' operator. -/
lemma eval_ofCircuit {ι : Type} {size : ι → ℕ} {acc : ι → Access} {n : ℕ} (U : ∀ i, Op (size i))
    (C : Circuit Gate n) :
    Program.eval U (Program.ofCircuit C : Program ι size acc n) =
      Circuit.eval (fun _ s => s.mat) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show Program.eval U (Program.ofCircuit C : Program ι size acc n) * embed i.wires (i.gate.mat) =
      Circuit.eval (fun _ s => s.mat) C * embed i.wires (i.gate.mat)
    rw [ih]

/-! ## Labels -/

/-- The basis label of `𝒜′`'s registers: outcome `ℓ`, garbage `z`, value `v`, ancillas `u`, rotation
qubit `r`. -/
def lab (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    Qubits (width a g b c) :=
  Fin.append (Fin.append ℓ z) (Fin.append (Fin.append v u) ![r])

/-- The product state `|ℓ⟩ γ |v⟩|u⟩ τ`. -/
def st (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c) (τ : State 1) :
    State (width a g b c) :=
  tensor (tensor (ket ℓ) γ) (tensor (ket (Fin.append v u)) τ)

lemma st_ket (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    st ℓ (ket z) v u (ket ![r]) = ket (lab ℓ z v u r) := by
  simp only [st, lab, tensor_ket]

lemma lab_zero : lab (0 : Qubits a) (0 : Qubits g) (0 : Qubits b) (0 : Qubits c) 0 = 0 := by
  simp only [lab, append_zero', vec_zero]

lemma lab_out (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) (i : Fin a) :
    lab ℓ z v u r (Fin.castAdd ((b + c) + 1) (Fin.castAdd g i)) = ℓ i := by
  simp [lab]

lemma lab_garb (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) (i : Fin g) :
    lab ℓ z v u r (Fin.castAdd ((b + c) + 1) (Fin.natAdd a i)) = z i := by
  simp [lab]

lemma lab_val (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) (i : Fin b) :
    lab ℓ z v u r (Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.castAdd c i))) = v i := by
  simp [lab]

lemma lab_anc (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) (i : Fin c) :
    lab ℓ z v u r (Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.natAdd b i))) = u i := by
  simp [lab]

lemma lab_rot (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    lab ℓ z v u r (rotWire a g b c) = r := by
  simp [lab, rotWire]

/-- Every label is a `lab`. -/
lemma exists_lab (x : Qubits (width a g b c)) :
    ∃ (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2), x = lab ℓ z v u r := by
  refine ⟨fun i => x (Fin.castAdd _ (Fin.castAdd g i)), fun i => x (Fin.castAdd _ (Fin.natAdd a i)),
    fun i => x (Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.castAdd c i))),
    fun i => x (Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.natAdd b i))), x (rotWire a g b c), ?_⟩
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · rw [lab_out]
    · rw [lab_garb]
  · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
    · refine Fin.addCases (fun m₁ => ?_) (fun m₂ => ?_) k₁
      · rw [lab_val]
      · rw [lab_anc]
    · rw [Fin.fin_one_eq_zero k₂]
      exact (lab_rot _ _ _ _ _).symm

/-- `lab` is injective. -/
lemma lab_inj {ℓ ℓ' : Qubits a} {z z' : Qubits g} {v v' : Qubits b} {u u' : Qubits c} {r r' : Fin 2}
    (h : lab ℓ z v u r = lab ℓ' z' v' u' r') : ℓ = ℓ' ∧ z = z' ∧ v = v' ∧ u = u' ∧ r = r' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, ?_⟩
  · rw [← lab_out ℓ z v u r i, h, lab_out]
  · rw [← lab_garb ℓ z v u r i, h, lab_garb]
  · rw [← lab_val ℓ z v u r i, h, lab_val]
  · rw [← lab_anc ℓ z v u r i, h, lab_anc]
  · rw [← lab_rot ℓ z v u r, h, lab_rot]

/-- A sum over the labels of `𝒜′`'s registers as an iterated sum over their parts. -/
lemma sum_lab {M : Type*} [AddCommMonoid M] (F : Qubits (width a g b c) → M) :
    ∑ x, F x = ∑ ℓ : Qubits a, ∑ z : Qubits g, ∑ v : Qubits b, ∑ u : Qubits c, ∑ r : Fin 2,
      F (lab ℓ z v u r) := by
  classical
  simp only [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => lab p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun _ _ => Finset.mem_univ _) (fun p _ q _ h => ?_) (fun x _ => ?_) (fun _ _ => rfl)).symm
  · obtain ⟨h1, h2, h3, h4, h5⟩ := lab_inj h
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))
  · obtain ⟨ℓ, z, v, u, r, rfl⟩ := exists_lab x
    exact ⟨(ℓ, z, v, u, r), Finset.mem_univ _, rfl⟩

/-! ## The wires inside labels -/

lemma yW_out (i : Fin a) :
    yW a g b c (Fin.castAdd (b + c) i) = Fin.castAdd ((b + c) + 1) (Fin.castAdd g i) := by
  rw [yW, appendEmb_left]
  rfl

lemma yW_valAnc (m : Fin (b + c)) :
    yW a g b c (Fin.natAdd a m) = Fin.natAdd (a + g) (Fin.castAdd 1 m) := by
  rw [yW, appendEmb_right]
  rfl

lemma lab_comp_yW (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    lab ℓ z v u r ∘ yW a g b c = Fin.append ℓ (Fin.append v u) := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun m => ?_) i
  · rw [Function.comp_apply, yW_out, lab_out, Fin.append_left]
  · rw [Function.comp_apply, yW_valAnc, Fin.append_right]
    simp [lab]

lemma agree_yW (ℓ ℓ' : Qubits a) (z : Qubits g) (v v' : Qubits b) (u u' : Qubits c) (r : Fin 2) :
    Agree (yW a g b c) (lab ℓ z v u r) (lab ℓ' z v' u' r) := by
  intro j hj
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i₁ => exact absurd (yW_out i₁) (hj _)
    | right i₂ => rw [lab_garb, lab_garb]
  | right k =>
    induction k using Fin.addCases with
    | left k₁ => exact absurd (yW_valAnc k₁) (hj _)
    | right k₂ =>
      rw [Fin.fin_one_eq_zero k₂]
      exact (lab_rot ℓ z v u r).trans (lab_rot ℓ' z v' u' r).symm

lemma fill_yW (ℓ ℓ' : Qubits a) (z : Qubits g) (v v' : Qubits b) (u u' : Qubits c) (r : Fin 2) :
    fill (yW a g b c) (Fin.append ℓ' (Fin.append v' u')) (lab ℓ z v u r) = lab ℓ' z v' u' r := by
  rw [← lab_comp_yW ℓ' z v' u' r]
  exact fill_of_agree (agree_yW ℓ ℓ' z v v' u u' r)

lemma rotW_val (i : Fin b) :
    rotW a g b c (Fin.castAdd 1 i) = Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.castAdd c i)) := by
  rw [rotW, appendEmb_left]
  rfl

lemma rotW_rot (k : Fin 1) : rotW a g b c (Fin.natAdd b k) = rotWire a g b c := by
  rw [rotW, appendEmb_right]
  rfl

lemma lab_comp_rotW (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    lab ℓ z v u r ∘ rotW a g b c = Fin.append v ![r] := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun k => ?_) i
  · rw [Function.comp_apply, rotW_val, lab_val, Fin.append_left]
  · rw [Function.comp_apply, rotW_rot, lab_rot, Fin.append_right, Fin.fin_one_eq_zero k]
    rfl

lemma agree_rotW (ℓ : Qubits a) (z : Qubits g) (v v' : Qubits b) (u : Qubits c) (r r' : Fin 2) :
    Agree (rotW a g b c) (lab ℓ z v u r) (lab ℓ z v' u r') := by
  intro j hj
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i₁ => rw [lab_out, lab_out]
    | right i₂ => rw [lab_garb, lab_garb]
  | right k =>
    induction k using Fin.addCases with
    | left k₁ =>
      induction k₁ using Fin.addCases with
      | left m₁ => exact absurd (rotW_val m₁) (hj _)
      | right m₂ => rw [lab_anc, lab_anc]
    | right k₂ =>
      rw [Fin.fin_one_eq_zero k₂] at hj ⊢
      exact absurd (rotW_rot 0) (hj _)

lemma fill_rotW (ℓ : Qubits a) (z : Qubits g) (v v' : Qubits b) (u : Qubits c) (r r' : Fin 2) :
    fill (rotW a g b c) (Fin.append v' ![r']) (lab ℓ z v u r) = lab ℓ z v' u r' := by
  rw [← lab_comp_rotW ℓ z v' u r']
  exact fill_of_agree (agree_rotW ℓ z v v' u r r')

lemma lab_comp_valW (ℓ : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2) :
    lab ℓ z v u r ∘ valW a g b c = v := by
  funext i
  show lab ℓ z v u r (Fin.natAdd (a + g) (Fin.castAdd 1 (Fin.castAdd c i))) = v i
  rw [lab_val]

/-! ## Linearity of the product state -/

lemma st_smul_garb (ℓ : Qubits a) (k : ℂ) (γ : State g) (v : Qubits b) (u : Qubits c) (τ : State 1) :
    st ℓ (k • γ) v u τ = k • st ℓ γ v u τ := by
  simp only [st, tensor_smul_right, tensor_smul_left]

lemma st_smul_rot (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c) (k : ℂ) (τ : State 1) :
    st ℓ γ v u (k • τ) = k • st ℓ γ v u τ := by
  simp only [st, tensor_smul_right]

lemma st_sum_garb {ι : Type*} (s : Finset ι) (ℓ : Qubits a) (f : ι → State g) (v : Qubits b)
    (u : Qubits c) (τ : State 1) : st ℓ (∑ i ∈ s, f i) v u τ = ∑ i ∈ s, st ℓ (f i) v u τ := by
  simp only [st, tensor_sum_right, tensor_sum_left]

lemma st_sum_rot {ι : Type*} (s : Finset ι) (ℓ : Qubits a) (γ : State g) (v : Qubits b)
    (u : Qubits c) (f : ι → State 1) : st ℓ γ v u (∑ i ∈ s, f i) = ∑ i ∈ s, st ℓ γ v u (f i) := by
  simp only [st, tensor_sum_right]

/-- The product state, expanded in basis states. -/
lemma st_eq_sum (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c) (τ : State 1) :
    st ℓ γ v u τ = ∑ z, ∑ r : Fin 2, (γ z * τ ![r]) • ket (lab ℓ z v u r) := by
  conv_lhs => rw [QFT.eq_sum_ket γ, QFT.eq_sum_ket τ]
  rw [st_sum_garb]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [st_smul_garb, st_sum_rot, Finset.smul_sum]
  refine (Fintype.sum_equiv qubit1Equiv _ _ fun r => ?_).symm
  rw [qubit1Equiv_apply, st_smul_rot, st_ket, smul_smul, mul_comm]

end

end QCertBench.MEANBOUNDED
