import QCertBench.DENSITY.Main

/-!
# DENSITY: sanity checks

1. **The hypotheses can hold together.** A basis state `|x⟩⟨x|` and the maximally mixed state
   `I/2^n` are density operators; `|a⟩⟨a|` is an orthogonal projection (the hypothesis of `Born`);
   a `kron` of density operators is a density operator (the hypothesis of LL Example 1.7).
   For `Purification`, TQI Example 2.8: the maximally entangled state
   `2^{-n/2} ∑_x |x⟩|x⟩` on `n + n` qubits is a unit vector purifying `I/2^n`, a state of full rank
   `2^n`. Theorem 2.10's rank condition is not vacuous: `I` on one qubit (rank `2`) has no
   purification on `0` extra qubits.
2. **The definitions match the sources' descriptions.**
   * LL (1.41): `Tr_B[|a₁⟩⟨a₂| ⊗ |b₁⟩⟨b₂|] = |a₁⟩⟨a₂| ⟨b₂|b₁⟩`.
   * TQI (2.13): `|αψ⟩⟨αψ| = |α|² |ψ⟩⟨ψ|`, so a phase does not change the pure state.
   * `kron A B` is CIRCUIT's `(A ⊗ I)(I ⊗ B)` built from `embed` on the two registers.
   * The pure state of a product vector is a `kron`, and its reductions are the factors:
     `Tr_B |u⟩⟨u| ⊗ |v⟩⟨v| = ‖v‖² |u⟩⟨u|`.
   * TQI (2.35)–(2.37): the vector of `2^{-n/2} I` is `2^{-n/2} ∑_x |x⟩|x⟩`.
-/

namespace QCertBench.DENSITY

open Matrix QCertBench.CIRCUIT
open scoped Kronecker ComplexOrder InnerProductSpace

noncomputable section

variable {m n : ℕ}

/-! ## 1. The hypotheses can hold together -/

lemma ketbra_ket (x : Qubits n) : ketbra (ket x) = proj x := by
  ext a b
  rw [ketbra_apply, ket_apply, ket_apply, proj, single_apply]
  by_cases ha : a = x <;> by_cases hb : b = x
  · subst ha hb
    simp
  · subst ha
    have hab : a ≠ b := fun h => hb h.symm
    simp [hb, hab]
  · subst hb
    have hba : b ≠ a := fun h => ha h.symm
    simp [ha, hba]
  · simp [ha, Ne.symm ha]

/-- A basis state is a density operator. -/
theorem isDensity_proj (x : Qubits n) : IsDensity (proj x) := by
  rw [← ketbra_ket]
  exact isDensity_ketbra (norm_ket x)

/-- The maximally mixed state `I/2^n` (TQI (2.16)). -/
def maxMixed (n : ℕ) : Op n :=
  ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) • (1 : Op n)

/-- The maximally mixed state is a density operator. -/
theorem isDensity_maxMixed (n : ℕ) : IsDensity (maxMixed n) := by
  refine ⟨PosSemidef.one.smul (Complex.zero_le_real.2 (by positivity)), ?_⟩
  rw [maxMixed, trace_smul, trace_one, card_qubits, smul_eq_mul]
  push_cast
  field_simp

/-- `|a⟩⟨a|` is an orthogonal projection, as `Born` assumes. -/
theorem isStarProjection_proj (a : Qubits n) : IsStarProjection (proj a) :=
  ⟨proj_mul_self a, by rw [IsSelfAdjoint, star_eq_conjTranspose, proj_conjTranspose]⟩

lemma trace_kron (A : Op m) (B : Op n) : trace (kron A B) = trace A * trace B := by
  simp only [trace, diag_apply]
  rw [sum_qubits_add, Finset.sum_mul_sum]
  simp only [kron_apply]

/-- A `kron` of density operators is a density operator, as LL Example 1.7 assumes. -/
theorem isDensity_kron {ρ₁ : Op m} {ρ₂ : Op n} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂) :
    IsDensity (kron ρ₁ ρ₂) := by
  refine ⟨?_, by rw [trace_kron, h₁.2, h₂.2, one_mul]⟩
  rw [kron, reindex_apply]
  exact (h₁.1.kronecker h₂.1).submatrix _

/-- The scalar `2^{-n/2}`. -/
def amp (n : ℕ) : ℂ :=
  ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ)

/-- **TQI Example 2.8**: the maximally entangled state on `n + n` qubits, `vec (2^{-n/2} I)`. -/
def maxEnt (n : ℕ) : State (n + n) :=
  vec (amp n • (1 : Op n))

lemma amp_mul_star_amp (n : ℕ) : amp n * star (amp n) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by
  rw [amp, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]

/-- **TQI (2.37)**: the maximally entangled state purifies the maximally mixed state. -/
theorem maxEnt_isPurification (n : ℕ) : IsPurification (maxMixed n) (maxEnt n) := by
  rw [IsPurification, maxEnt, trB_ketbra_vec, conjTranspose_smul, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, amp_mul_star_amp, maxMixed]

/-- The maximally entangled state is a unit vector, by `Purification`'s last part. -/
theorem norm_maxEnt (n : ℕ) : ‖maxEnt n‖ = 1 :=
  norm_eq_one_of_isPurification (isDensity_maxMixed n) (maxEnt_isPurification n)

/-- The maximally mixed state has full rank `2^n`, so it meets Theorem 2.10's condition with
equality on `n` extra qubits. -/
theorem rank_maxMixed (n : ℕ) : (maxMixed n).rank = 2 ^ n := by
  have h : maxMixed n = diagonal fun _ => ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
    ext i j
    simp [maxMixed, diagonal_apply, one_apply]
  rw [h, rank_diagonal]
  simp

/-- Theorem 2.10's condition is not vacuous: `I` on one qubit has rank `2`, so it has no
purification on `0` extra qubits. -/
theorem not_exists_isPurification_one :
    ¬ ∃ ψ : State (1 + 0), IsPurification (1 : Op 1) ψ := by
  rw [exists_isPurification_iff PosSemidef.one, rank_one, card_qubits]
  norm_num

/-! ## 2. The definitions match the sources' descriptions -/

/-- **LL (1.41)**: `Tr_B[|a₁⟩⟨a₂| ⊗ |b₁⟩⟨b₂|] = |a₁⟩⟨a₂| ⟨b₂|b₁⟩`. -/
theorem trB_kron_outer (a₁ a₂ : State m) (b₁ b₂ : State n) :
    trB (kron (vecMulVec a₁.ofLp (star a₂.ofLp)) (vecMulVec b₁.ofLp (star b₂.ofLp))) =
      ⟪b₂, b₁⟫_ℂ • vecMulVec a₁.ofLp (star a₂.ofLp) := by
  -- `Tr |b₁⟩⟨b₂| = ∑_y b₁(y) conj(b₂(y)) = ⟨b₂|b₁⟩` holds by definition, so `congr` closes it.
  rw [trB_kron]
  congr 1

/-- **TQI (2.13)**: `|αψ⟩⟨αψ| = |α|² |ψ⟩⟨ψ|`. -/
theorem ketbra_smul {ι : Type*} (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    ketbra (c • ψ) = ((‖c‖ ^ 2 : ℝ) : ℂ) • ketbra ψ := by
  ext x y
  simp only [ketbra_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  rw [RCLike.star_def]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- `kron A B` is CIRCUIT's `(A ⊗ I)(I ⊗ B)`, built from `embed` on the two registers. -/
theorem kron_eq_embed (A : Op m) (B : Op n) :
    kron A B = embed (Fin.castAddEmb n) A * embed (Fin.natAddEmb m) B := by
  rw [embed_castAddEmb_eq_kron, embed_natAddEmb_eq_kron, kron_mul_kron, Matrix.mul_one,
    Matrix.one_mul]

/-- The pure state of a product vector `|u⟩|v⟩` is `|u⟩⟨u| ⊗ |v⟩⟨v|`. -/
theorem ketbra_tensor (u : State m) (v : State n) :
    ketbra (tensor u v) = kron (ketbra u) (ketbra v) := by
  refine op_ext_append fun x x' y y' => ?_
  simp only [ketbra_apply, kron_apply, tensor_apply, Fin.append_left, Fin.append_right,
    star_mul']
  ring

/-- The reductions of a product pure state: `Tr_B |u⟩⟨u| ⊗ |v⟩⟨v| = ‖v‖² |u⟩⟨u|`. -/
theorem trB_ketbra_tensor (u : State m) (v : State n) :
    trB (ketbra (tensor u v)) = ((‖v‖ ^ 2 : ℝ) : ℂ) • ketbra u := by
  rw [ketbra_tensor, trB_kron, trace_ketbra]

/-- **TQI (2.35)**: the vector of `2^{-n/2} I` is `2^{-n/2} ∑_x |x⟩|x⟩`. -/
theorem maxEnt_eq_sum (n : ℕ) :
    maxEnt n = amp n • ∑ x : Qubits n, tensor (ket x) (ket x) := by
  ext z
  rw [← append_split z, maxEnt, vec_append]
  simp only [tensor_ket, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    Matrix.smul_apply, one_apply]
  congr 1
  rw [Finset.sum_eq_single (fun i => z (Fin.castAdd n i))]
  · rw [ket_apply]
    by_cases h : (fun i => z (Fin.castAdd n i)) = (fun j => z (Fin.natAdd n j))
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (append_inj.1 h').2.symm]
  · intro x _ hx
    rw [ket_apply, ite_eq_right fun h' => hx (append_inj.1 h').1.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

end

end QCertBench.DENSITY
