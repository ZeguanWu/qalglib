import QCertBench.SHADOWS.Basic
import QCertBench.SHADOWS.Qubit

/-!
# SHADOWS: the channel of the random Pauli basis (HKP Proposition 2's proof)

* Tensor products: `∑_x ⊗_j G_j(x_j) = ⊗_j ∑_a G_j(a)`, the computational projector is a tensor
  product, and conjugating a tensor product by `U_s` acts factor by factor.
* (S45)–(S47): the channel factorizes, `M(⊗_j A_j) = ⊗_j D(A_j)` with `D = D_{1/3}`; on Pauli strings
  `M(P_p) = 3^{-|p|} P_p`.
* Hence `M` is a bijection with `M⁻¹(P_p) = 3^{|p|} P_p`, the random Pauli basis is a measurement
  primitive (`PauliPrimitive`), and the shadows are `⊗_j (3V_j†|b_j⟩⟨b_j|V_j − I)` (S44).
-/

namespace QCertBench.SHADOWS

open Matrix MeasureTheory QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-! ## Tensor products -/

/-- A sum of tensor products over all index strings is the tensor product of the sums. -/
lemma sum_prodOp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Fin n → κ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x : Fin n → κ, prodOp (fun j => G j (x j)) = prodOp fun j => ∑ a, G j a := by
  ext y z
  simp only [Matrix.sum_apply, prodOp_apply]
  exact (Fintype.prod_sum fun j a => G j a (y j) (z j)).symm

lemma proj_eq_prodOp (b : Qubits n) :
    proj b = prodOp fun j => (Matrix.single (b j) (b j) 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext x y
  rw [proj, prodOp_apply, Matrix.single_apply]
  by_cases h : b = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [ite_eq_right h]
    have : ∃ j, ¬ (b j = x j ∧ b j = y j) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun j => (hc j).1, funext fun j => (hc j).2⟩
    obtain ⟨j, hj⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Matrix.single_apply, ite_eq_right hj])).symm

lemma pauliU_mul_conj (s : Fin n → Fin 3) : pauliU s * (pauliU s)ᴴ = 1 := by
  rw [pauliU, prodOp_conjTranspose, prodOp_mul]
  simp only [basisRot_mul_conj]
  exact prodOp_one

lemma pauliU_mem_unitaryGroup (s : Fin n → Fin 3) : pauliU s ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact pauliU_mul_conj s

lemma pauliU_conj_prodOp (s : Fin n → Fin 3) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliU s * prodOp A * (pauliU s)ᴴ =
      prodOp fun j => basisRot (s j) * A j * (basisRot (s j))ᴴ := by
  rw [pauliU, prodOp_conjTranspose, prodOp_mul, prodOp_mul]

lemma snap_pauli (s : Fin n → Fin 3) (b : Qubits n) :
    snap pauliU s b = prodOp fun j =>
      (basisRot (s j))ᴴ * (Matrix.single (b j) (b j) 1 : Matrix (Fin 2) (Fin 2) ℂ) *
        basisRot (s j) := by
  rw [snap, proj_eq_prodOp, pauliU, prodOp_conjTranspose, prodOp_mul, prodOp_mul]

lemma pauliW_cast (s : Fin n → Fin 3) : ((pauliW s : ℝ) : ℂ) = ∏ _j : Fin n, (1 / 3 : ℂ) := by
  rw [pauliW, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-! ## The channel factorizes -/

/-- **(S45)–(S46).** `M(⊗_j A_j) = ⊗_j D(A_j)`. -/
lemma chan_prodOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    chan pauliU pauliW (prodOp A) = prodOp fun j => qchan (A j) := by
  set F : Fin n → Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j t c =>
    ((1 / 3 : ℂ) * (basisRot t * A j * (basisRot t)ᴴ) c c) •
      ((basisRot t)ᴴ * (Matrix.single c c 1 : Matrix (Fin 2) (Fin 2) ℂ) * basisRot t) with hF
  have hterm : ∀ (s : Fin n → Fin 3) (b : Qubits n),
      ((pauliW s : ℂ) * (pauliU s * prodOp A * (pauliU s)ᴴ) b b) • snap pauliU s b =
        prodOp fun j => F j (s j) (b j) := by
    intro s b
    rw [pauliU_conj_prodOp, prodOp_apply, snap_pauli, pauliW_cast, ← Finset.prod_mul_distrib,
      ← prodOp_smul_factor]
  unfold chan
  simp only [hterm]
  rw [Finset.sum_congr rfl fun s _ => sum_prodOp (fun j c => F j (s j) c)]
  rw [sum_prodOp (fun j t => ∑ c, F j t c)]
  rfl

lemma qchan_pauliMat (p : Fin 4) :
    qchan (pauliMat p) = (if p = 0 then (1 : ℂ) else 1 / 3) • pauliMat p := by
  rw [qchan_eq, pauliMat_trace]
  by_cases hp : p = 0
  · subst hp
    rw [ite_eq_left rfl, ite_eq_left rfl, pauliMat_zero, smul_add, smul_smul, one_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [ite_eq_right hp, ite_eq_right hp, zero_smul, add_zero]

/-- **(S47).** `M(P_p) = 3^{-|p|} P_p`. -/
lemma chan_pauliString (p : PauliIndex n) :
    chan pauliU pauliW (pauliString p) = ((1 / 3 : ℂ) ^ pauliWeight p) • pauliString p := by
  rw [pauliString_eq, chan_prodOp]
  simp only [qchan_pauliMat]
  rw [prodOp_smul_factor, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    pauliWeight]

/-- The candidate inverse: `P_p ↦ 3^{|p|} P_p`, through the Pauli expansion. -/
lemma chan_three_pow (p : PauliIndex n) :
    chan pauliU pauliW (((3 : ℂ) ^ pauliWeight p) • pauliString p) = pauliString p := by
  rw [chan_smul, chan_pauliString, smul_smul, ← mul_pow]
  norm_num

/-- **The Pauli channel is a bijection.** -/
lemma pauli_bijective : Function.Bijective (chan (pauliU (n := n)) pauliW) := by
  have hs : Function.Surjective (chanL (pauliU (n := n)) pauliW) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_pauliString, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, chan_three_pow p⟩
  exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

/-- `M⁻¹(P_p) = 3^{|p|} P_p`. -/
lemma chanInv_pauliString (p : PauliIndex n) :
    chanInv pauliU pauliW (pauliString p) = ((3 : ℂ) ^ pauliWeight p) • pauliString p :=
  (chanInv_eq_iff pauli_bijective).2 (chan_three_pow p)

lemma sum_pauliW : ∑ s : Fin n → Fin 3, pauliW s = 1 := by
  simp only [pauliW, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

lemma pauli_isEnsemble : IsEnsemble (pauliU (n := n)) pauliW :=
  ⟨pauliU_mem_unitaryGroup, fun _ => by rw [pauliW]; positivity, sum_pauliW⟩

/-- **The random Pauli basis is a measurement primitive.** -/
theorem pauliPrimitive : PauliPrimitive := fun _ =>
  ⟨pauli_isEnsemble, tomoComplete_of_injective _ _ pauli_bijective.1⟩

/-! ## (S44): the classical shadows -/

lemma trace_conj_single (t : Fin 3) (c : Fin 2) :
    ((basisRot t)ᴴ * (Matrix.single c c 1 : Matrix (Fin 2) (Fin 2) ℂ) * basisRot t).trace = 1 := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, basisRot_mul_conj, Matrix.one_mul,
    Matrix.trace_single_eq_same]

lemma qchan_shadow (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.trace = 1) :
    qchan ((3 : ℂ) • A - 1) = A := by
  rw [qchan_eq, Matrix.trace_sub, Matrix.trace_smul, hA, Matrix.trace_one, Fintype.card_fin]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- **HKP Proposition 2 (S44).** -/
theorem prop2Shadow : Prop2Shadow := by
  intro n s b
  rw [shadow, chanInv_eq_iff pauli_bijective, chan_prodOp, snap_pauli]
  congr 1
  funext j
  exact qchan_shadow _ (trace_conj_single _ _)

end

end QCertBench.SHADOWS
