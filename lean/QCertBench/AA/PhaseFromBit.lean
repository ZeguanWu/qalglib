import QCertBench.AA.Reflect0

/-!
# AA: the phase oracle from one query to the bit oracle (block `query`)

`phaseFromBit_proof : PhaseFromBit` (de Wolf §2.4): the bit oracle is the permutation matrix of an
involution, hence unitary; the phase oracle is diagonal with entries `±1`, hence unitary; and with
the target in `|−⟩`, `O_f(|φ⟩|−⟩) = (O_{f,±}|φ⟩)|−⟩`, because `|−⟩` has amplitudes `±1/√2` and
flipping the target bit `f(i)` times multiplies `|−⟩` by `(−1)^{f(i)}`.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

variable {n : ℕ}

/-! ## Labels of `n + 1` qubits -/

lemma addr_append (i : Qubits n) (b : Fin 2) : addr (Fin.append i ![b]) = i := by
  funext j
  exact Fin.append_left i ![b] j

lemma target_append (i : Qubits n) (b : Fin 2) : target (Fin.append i ![b]) = b :=
  Fin.append_right i ![b] 0

lemma target_eq (y : Qubits (n + 1)) : (fun j : Fin 1 => y (Fin.natAdd n j)) = ![target y] := by
  funext j
  fin_cases j
  rfl

lemma append_addr_target (y : Qubits (n + 1)) : Fin.append (addr y) ![target y] = y := by
  symm
  rw [eq_append_iff]
  exact ⟨rfl, target_eq y⟩

lemma bitFlip_append (f : Qubits n → Fin 2) (i : Qubits n) (b : Fin 2) :
    bitFlip f (Fin.append i ![b]) = Fin.append i ![b + f i] := by
  rw [bitFlip, addr_append, target_append]

lemma bitFlip_bitFlip (f : Qubits n → Fin 2) (y : Qubits (n + 1)) :
    bitFlip f (bitFlip f y) = y := by
  rw [← append_addr_target y, bitFlip_append, bitFlip_append, add_assoc]
  have h : ∀ c : Fin 2, c + c = 0 := by decide
  rw [h, add_zero]

/-! ## The bit oracle -/

lemma bitOracle_apply (f : Qubits n → Fin 2) (x y : Qubits (n + 1)) :
    bitOracle f x y = if x = bitFlip f y then 1 else 0 :=
  rfl

lemma act_bitOracle_ket (f : Qubits n → Fin 2) (y : Qubits (n + 1)) :
    act (bitOracle f) (ket y) = ket (bitFlip f y) := by
  ext x
  rw [act_ket, ket_apply]
  rfl

lemma act_bitOracle_apply (f : Qubits n → Fin 2) (v : State (n + 1)) (x : Qubits (n + 1)) :
    act (bitOracle f) v x = v (bitFlip f x) := by
  rw [act_apply, Finset.sum_eq_single (bitFlip f x)]
  · rw [bitOracle_apply, bitFlip_bitFlip, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [bitOracle_apply, ite_eq_right, zero_mul]
    intro h
    apply hy
    rw [h, bitFlip_bitFlip]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma bitOracle_conjTranspose (f : Qubits n → Fin 2) : (bitOracle f)ᴴ = bitOracle f := by
  ext x y
  rw [conjTranspose_apply, bitOracle_apply, bitOracle_apply]
  have h : y = bitFlip f x ↔ x = bitFlip f y := by
    constructor
    · rintro rfl
      rw [bitFlip_bitFlip]
    · rintro rfl
      rw [bitFlip_bitFlip]
  by_cases hxy : x = bitFlip f y
  · rw [ite_eq_left (h.2 hxy), ite_eq_left hxy, star_one]
  · rw [ite_eq_right fun h' => hxy (h.1 h'), ite_eq_right hxy, star_zero]

lemma bitOracle_mem_unitaryGroup (f : Qubits n → Fin 2) :
    bitOracle f ∈ unitaryGroup (Qubits (n + 1)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, bitOracle_conjTranspose]
  refine op_ext fun y => ?_
  rw [act_mul_apply, act_bitOracle_ket, act_bitOracle_ket, bitFlip_bitFlip, act_one,
    one_apply_eq_self]

/-! ## The phase oracle -/

lemma act_phaseOracle_apply (f : Qubits n → Fin 2) (φ : State n) (i : Qubits n) :
    act (phaseOracle f) φ i = (-1 : ℂ) ^ (f i : ℕ) * φ i := by
  rw [act_apply]
  simp [phaseOracle, diagonal_apply]

lemma phaseOracle_mem_unitaryGroup (f : Qubits n → Fin 2) :
    phaseOracle f ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, phaseOracle, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply, star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ## The target in `|−⟩` -/

lemma ketMinus_apply (b : Fin 2) :
    ketMinus ![b] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (b : ℕ) := by
  rw [ketMinus, show Gate.H.mat = op1 hadamardMat from rfl, act_op1_ket, PiLp.add_apply,
    PiLp.smul_apply, PiLp.smul_apply, ket_apply, ket_apply]
  fin_cases b <;> simp [hadamardMat, vec1_zero_ne_one.symm]

/-- Flipping the target `c` times multiplies `|−⟩` by `(−1)^c`. -/
lemma ketMinus_add (t c : Fin 2) :
    ketMinus ![t + c] = (-1 : ℂ) ^ (c : ℕ) * ketMinus ![t] := by
  rw [ketMinus_apply, ketMinus_apply]
  fin_cases t <;> fin_cases c <;> simp

/-- **Phase kickback with the bit oracle** (de Wolf §2.4): `O_f(|φ⟩|−⟩) = (O_{f,±}|φ⟩)|−⟩`. -/
theorem act_bitOracle_tensor_ketMinus (f : Qubits n → Fin 2) (φ : State n) :
    act (bitOracle f) (tensor φ ketMinus) = tensor (act (phaseOracle f) φ) ketMinus := by
  ext x
  rw [act_bitOracle_apply, tensor_apply, tensor_apply, target_eq, target_eq]
  show φ (addr (bitFlip f x)) * ketMinus ![target (bitFlip f x)] =
    act (phaseOracle f) φ (addr x) * ketMinus ![target x]
  rw [bitFlip, addr_append, target_append, ketMinus_add, act_phaseOracle_apply]
  ring

/-- **`PhaseFromBit`** (block `query`). -/
theorem phaseFromBit_proof : PhaseFromBit := by
  intro n f
  refine ⟨bitOracle_mem_unitaryGroup f, phaseOracle_mem_unitaryGroup f, fun i b => ?_,
    act_phaseOracle_ket f, ?_⟩
  · rw [act_bitOracle_ket, bitFlip_append]
  · intro P
    refine ⟨rfl, fun φ => ?_⟩
    show act (1 * embed (Function.Embedding.refl _) (bitOracle f)) (tensor φ ketMinus) = _
    rw [one_mul, embed_refl, act_bitOracle_tensor_ketMinus]

end

end QCertBench.AA
