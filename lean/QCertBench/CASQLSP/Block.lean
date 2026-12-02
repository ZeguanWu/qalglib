import QCertBench.CASQLSP.Layout

/-!
# CASQLSP: the block of `U_H(s)` is `H(s)/√(2((1−f)² + f²))` (CAS22 (124), (129), App. E)

`block_Unest`: in the block-encoding layout (`m = 1 + (1 + s)` ancillas `a₂, a₃, anc`, system
`a₄, a₁, sys`), the block of `U_H` is
`Htil = |1⟩⟨0|_{a₄} ⊗ Q Ã + |0⟩⟨1|_{a₄} ⊗ Ã Q`
with `Ã = (cos φ σ_z + sin φ 𝐀)/√2`, `𝐀 = |0⟩⟨1| ⊗ A† + |1⟩⟨0| ⊗ A` (CASQLSP-1),
`Q = I − |1⟩⟨1| ⊗ |b⟩⟨b|` (E5): CAS22 (E8) with the prefactor (129), for `cos φ`, `sin φ`
proportional to `1 − f`, `f`.

The computation follows the `a₄` sectors: in the middle, `CR¹ · SEL · CR⁰` has six terms; the
reflections `CU⁰`, `CU¹` act in one sector each; the `a₃` Hadamards give the weights `1` and `1/2`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_mul anc_one anc_apply anc_add_left anc_add_right anc_smul_left
  anc_smul_right anc_zero_right)

noncomputable section

variable {s n : ℕ}

/-- `1/√2`. -/
abbrev cs : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `Ã = (cos φ σ_z ⊗ I + sin φ 𝐀)/√2` with `𝐀 = |0⟩⟨1| ⊗ A† + |1⟩⟨0| ⊗ A` on `a₁, sys`. -/
def Atil (φ : ℝ) (A : Op n) : Op (1 + n) :=
  cs • ((Real.cos φ : ℂ) • anc Zm 1 + (Real.sin φ : ℂ) • (anc E01 Aᴴ + anc E10 A))

/-- `Q = I − |1⟩⟨1| ⊗ P` on `a₁, sys` (CAS22 (E5) with `P = |b⟩⟨b|`). -/
def Qb (P : Op n) : Op (1 + n) :=
  1 - anc P1 P

/-- The block of `U_H`: `|1⟩⟨0|_{a₄} ⊗ QÃ + |0⟩⟨1|_{a₄} ⊗ ÃQ` on `a₄, a₁, sys`. -/
def Htil (φ : ℝ) (A P : Op n) : Op (1 + (1 + n)) :=
  anc E10 (Qb P * Atil φ A) + anc E01 (Atil φ A * Qb P)

/-! ## Blocks of products with system operators -/

lemma block_ct {a k : ℕ} (W : Op (a + k)) : block Wᴴ = (block W)ᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma zeroIn_ct_embed_natAdd {a k : ℕ} (O : Op k) :
    (zeroIn a k)ᴴ * embed (Fin.natAddEmb a) O = O * (zeroIn a k)ᴴ := by
  ext y z
  obtain ⟨u, v, rfl⟩ : ∃ (u : Qubits a) (v : Qubits k), z = Fin.append u v :=
    ⟨fun i => z (Fin.castAdd k i), fun j => z (Fin.natAdd a j), (Fin.append_castAdd_natAdd).symm⟩
  rw [zeroIn_conjTranspose_mul_apply, mul_apply, embed_apply]
  have hc1 : (Fin.append (0 : Qubits a) y ∘ Fin.natAddEmb a) = y :=
    funext fun j => Fin.append_right _ _ _
  have hc2 : (Fin.append u v ∘ Fin.natAddEmb a) = v := funext fun j => Fin.append_right _ _ _
  have hag : Agree (Fin.natAddEmb a) (Fin.append (0 : Qubits a) y) (Fin.append u v) ↔ u = 0 := by
    constructor
    · intro h
      funext i
      have hne : ∀ i', (Fin.natAddEmb a) i' ≠ Fin.castAdd k i := fun i' h' => by
        have := congrArg Fin.val h'; simp at this; omega
      have := h (Fin.castAdd k i) hne
      rw [Fin.append_left, Fin.append_left] at this
      exact this.symm
    · rintro rfl j hj
      refine Fin.addCases (motive := fun j => (∀ i, (Fin.natAddEmb a) i ≠ j) →
        Fin.append (0 : Qubits a) y j = Fin.append 0 v j) (fun i _ => ?_) (fun i h => ?_) j hj
      · rw [Fin.append_left, Fin.append_left]
      · exact absurd rfl (h i)
  have hz : ∀ w : Qubits k, (Fin.append u v = Fin.append (0 : Qubits a) w ↔ u = 0 ∧ v = w) :=
    fun w => ⟨fun h => ⟨funext fun i => by simpa using congrFun h (Fin.castAdd k i),
      funext fun j => by simpa using congrFun h (Fin.natAdd a j)⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  simp only [zeroIn_conjTranspose_apply, hz]
  by_cases hu : u = 0
  · rw [if_pos (hag.2 hu), hc1, hc2]
    simp only [hu, true_and, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  · rw [if_neg (fun h => hu (hag.1 h))]
    simp only [hu, false_and, ite_false, mul_zero, Finset.sum_const_zero]

lemma embed_natAdd_zeroIn {a k : ℕ} (O : Op k) :
    embed (Fin.natAddEmb a) O * zeroIn a k = zeroIn a k * O := by
  have h := congrArg conjTranspose (zeroIn_ct_embed_natAdd (a := a) Oᴴ)
  simpa [conjTranspose_mul, ← embed_conjTranspose] using h

/-- A system operator on the left comes out of the block. -/
lemma block_embed_mul {a k : ℕ} (O : Op k) (W : Op (a + k)) :
    block (embed (Fin.natAddEmb a) O * W) = O * block W := by
  simp only [block, ← Matrix.mul_assoc]
  rw [zeroIn_ct_embed_natAdd, Matrix.mul_assoc O, Matrix.mul_assoc O]

/-- A system operator on the right comes out of the block. -/
lemma block_mul_embed {a k : ℕ} (O : Op k) (W : Op (a + k)) :
    block (W * embed (Fin.natAddEmb a) O) = block W * O := by
  simp only [block, Matrix.mul_assoc]
  rw [embed_natAdd_zeroIn]

/-! ## The middle `CR¹ · SEL · CR⁰`: six terms -/

lemma mid_eq (UA : Op (s + n)) (φ : ℝ) :
    CRa φ * SEL UA * CRb φ =
      nest 1 P0 (Hm * P0 * Rm φ) Zm 1 + nest 1 P0 (Hm * P1 * Rm φ) E01 UAᴴ +
        nest 1 P0 (Hm * P1 * Rm φ) E10 UA +
      (nest 1 P1 (Rm φ * P0 * Hm) Zm 1 + nest 1 P1 (Rm φ * P1 * Hm) E01 UAᴴ +
        nest 1 P1 (Rm φ * P1 * Hm) E10 UA) := by
  simp only [CRa, SEL, CRb, add_mul, mul_add, nest_mul, one_mul, mul_one, P0_mul_P0, P1_mul_P1,
    P0_mul_P1, P1_mul_P0, nest_zero4, add_zero, zero_add]

end

end QCertBench.CASQLSP
