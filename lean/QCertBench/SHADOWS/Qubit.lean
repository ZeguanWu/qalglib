import QCertBench.SHADOWS.Statement

/-!
# SHADOWS: one-qubit facts for the random Pauli basis

* The basis changes `V_t` are unitary.
* The one-qubit measurement channel of the random Pauli basis (HKP (S35) with `n = 1`, the step of
  Proposition 2's proof): `D(Y) = (1/3) ∑_t ∑_c ⟨c|V_t Y V_t†|c⟩ V_t†|c⟩⟨c|V_t = (Y + tr(Y) I)/3`,
  that is `D_{1/3}`.
* Hence `D(I) = I`, `D(σ_p) = σ_p/3` for the Pauli matrices `p ≠ I`, and `D(3A − I) = A` when
  `tr A = 1`.
-/

namespace QCertBench.SHADOWS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-- `1/√2`. -/
def hh : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma hh_mul_hh : hh * hh = 1 / 2 := by
  rw [hh, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma hh_sq : hh ^ 2 = 1 / 2 := by rw [pow_two, hh_mul_hh]

lemma hh4 : hh ^ 4 = 1 / 4 := by
  calc hh ^ 4 = (hh * hh) * (hh * hh) := by ring
    _ = 1 / 4 := by rw [hh_mul_hh]; norm_num

lemma star_hh : star hh = hh := by
  simp [hh]

lemma hadamardMat_eq : hadamardMat = !![hh, hh; hh, -hh] := rfl

lemma basisRot_zero : basisRot 0 = 1 := rfl

lemma basisRot_one : basisRot 1 = !![hh, hh; hh, -hh] := rfl

lemma basisRot_two : basisRot 2 = !![hh, -(hh * Complex.I); hh, hh * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisRot, hadamardMat_eq]

/-- The entries of the basis changes. -/
lemma basisRot_apply (t : Fin 3) (c a : Fin 2) :
    basisRot t c a =
      if t = 0 then (if c = a then 1 else 0)
      else if t = 1 then (if c = 1 ∧ a = 1 then -hh else hh)
      else if a = 0 then hh else if c = 0 then -(hh * Complex.I) else hh * Complex.I := by
  fin_cases t <;> fin_cases c <;> fin_cases a <;>
    simp [basisRot_zero, basisRot_one, basisRot_two]

lemma conj_diag (V Y : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 2) :
    (V * Y * Vᴴ) c c = ∑ a, ∑ b, V c a * Y a b * star (V c b) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma conj_single_apply (V : Matrix (Fin 2) (Fin 2) ℂ) (c i j : Fin 2) :
    (Vᴴ * (Matrix.single c c 1 : Matrix (Fin 2) (Fin 2) ℂ) * V) i j = star (V c i) * V c j := by
  simp [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
  fin_cases c <;> simp

/-- The basis changes are unitary. -/
lemma basisRot_mul_conj (t : Fin 3) : basisRot t * (basisRot t)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, basisRot_apply]
  fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [star_hh] <;> ring_nf <;> simp [hh_sq, Complex.I_sq] <;> norm_num

lemma basisRot_mem_unitaryGroup (t : Fin 3) : basisRot t ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact basisRot_mul_conj t

lemma basisRot_conj_mul (t : Fin 3) : (basisRot t)ᴴ * basisRot t = 1 := by
  rw [← star_eq_conjTranspose]
  exact (mem_unitaryGroup_iff').1 (basisRot_mem_unitaryGroup t)

/-- The one-qubit channel of the random Pauli basis. -/
def qchan (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ t : Fin 3, ∑ c : Fin 2, ((1 / 3 : ℂ) * (basisRot t * Y * (basisRot t)ᴴ) c c) •
    ((basisRot t)ᴴ * Matrix.single c c 1 * basisRot t)

/-- **HKP (S35), `n = 1`**: `D(Y) = (Y + tr(Y) I)/3`. -/
lemma qchan_eq (Y : Matrix (Fin 2) (Fin 2) ℂ) : qchan Y = (1 / 3 : ℂ) • (Y + Y.trace • 1) := by
  ext i j
  simp only [qchan, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conj_diag,
    conj_single_apply, Matrix.add_apply, Matrix.trace_fin_two]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, basisRot_apply]
  fin_cases i <;> fin_cases j <;>
    simp [star_hh] <;> ring_nf <;> simp [hh4, Complex.I_sq] <;> ring_nf

end

end QCertBench.SHADOWS
