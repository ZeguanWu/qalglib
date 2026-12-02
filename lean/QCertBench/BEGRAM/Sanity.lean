import QCertBench.BEGRAM.Main

/-!
# BEGRAM: sanity checks

The hypotheses of `Lemma47` can hold together for every `s` and `a`, including `s = 0` and `a = 0`.
The cases `a = 0` and `s = 0` are checked, the second with an explicit `A` computed by hand, on a
state whose amplitude is not real, so that it tells `A` from its conjugate.
-/

namespace QCertBench.BEGRAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC

/-- Every operator prepares the vectors it sends `|0⟩|i⟩` to. -/
theorem prepares_self {a s : ℕ} (U : Op (a + s)) :
    Prepares U (fun i => act U (tensor (ket (0 : Qubits a)) (ket i))) :=
  fun _ => rfl

/-- **Non-vacuity.** The hypotheses hold together for every `s` and `a`. -/
theorem hyps_lemma47 (s a : ℕ) :
    ∃ (UL UR : Op (a + s)) (ψ φ : Qubits s → State (a + s)),
      UL ∈ unitaryGroup (Qubits (a + s)) ℂ ∧ UR ∈ unitaryGroup (Qubits (a + s)) ℂ ∧
        Prepares UL ψ ∧ Prepares UR φ :=
  ⟨1, 1, _, _, one_mem _, one_mem _, prepares_self 1, prepares_self 1⟩

/-- `U_L = U_R = I`: the vectors are the basis states and the Gram matrix is the identity, for every
`s` and `a`. -/
theorem gram_one (s a : ℕ) :
    gram (a := a) (s := s) (fun i => act (1 : Op (a + s)) (tensor (ket 0) (ket i)))
      (fun j => act (1 : Op (a + s)) (tensor (ket 0) (ket j))) = 1 := by
  rw [← block_eq_gram (prepares_self 1) (prepares_self 1), conjTranspose_one, Matrix.one_mul,
    block_one]

/-- **The case `a = 0`.** With no ancilla, the encoded matrix is all of `U_L†U_R`: its entry `(i, j)`
is that of the operator at the labels `Fin.append 0 i`, `Fin.append 0 j`, which are `i` and `j` on the
`0 + s` wires. -/
theorem case_a_zero (s : ℕ) {UL UR : Op (0 + s)} {ψ φ : Qubits s → State (0 + s)}
    (hL : Prepares UL ψ) (hR : Prepares UR φ) (i j : Qubits s) :
    gram ψ φ i j = (ULᴴ * UR) (Fin.append 0 i) (Fin.append 0 j) := by
  rw [← block_eq_gram hL hR, block_apply]

/-- The one-qubit diagonal unitary `diag(i, 1)`, for the case `a = 1`, `s = 0`. -/
noncomputable def phaseI : Op (1 + 0) :=
  Matrix.diagonal fun z => if z 0 = 0 then Complex.I else 1

lemma phaseI_mem : phaseI ∈ unitaryGroup (Qubits (1 + 0)) ℂ := by
  rw [mem_unitaryGroup_iff, phaseI, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext z
  by_cases h : z 0 = 0 <;> simp [h]

/-- **The case `s = 0`, computed by hand.** With `a = 1`, `U_L = I` prepares `ψ = |0⟩` and
`U_R = diag(i, 1)` prepares `φ = i|0⟩`, so `A` is the `1 × 1` matrix `⟨0|φ⟩ = i`. Its conjugate would
be `-i`, so the entry convention is the printed one. -/
theorem case_s_zero (x : Qubits 0) :
    gram (a := 1) (s := 0) (fun i => act (1 : Op (1 + 0)) (tensor (ket 0) (ket i)))
      (fun j => act phaseI (tensor (ket 0) (ket j))) x x = Complex.I := by
  rw [← block_eq_gram (prepares_self 1) (prepares_self phaseI), conjTranspose_one, Matrix.one_mul,
    block_apply, phaseI, diagonal_apply_eq]
  have h : Fin.append (0 : Qubits 1) x (0 : Fin (1 + 0)) = 0 :=
    Fin.append_left (0 : Qubits 1) x (0 : Fin 1)
  simp [h]

/-- `lemma47` applies to this example: `U_L†U_R` is a `(1, 1, 0)`-block-encoding of the `A` above. -/
theorem case_s_zero_enc :
    IsBlockEncoding 1 1 0
      (gram (a := 1) (s := 0) (fun i => act (1 : Op (1 + 0)) (tensor (ket 0) (ket i)))
        (fun j => act phaseI (tensor (ket 0) (ket j))))
      ((1 : Op (1 + 0))ᴴ * phaseI) :=
  lemma47 0 1 1 phaseI _ _ (one_mem _) phaseI_mem (prepares_self 1) (prepares_self phaseI)

/-- Exchanging the two families gives the conjugate transpose: `⟨φ_j|ψ_i⟩ = conj ⟨ψ_i|φ_j⟩`. So the
printed order of `U_L` and `U_R` matters. -/
theorem gram_swap {a s : ℕ} (ψ φ : Qubits s → State (a + s)) : gram φ ψ = (gram ψ φ)ᴴ := by
  ext i j
  simp [gram, conjTranspose_apply]

end QCertBench.BEGRAM
