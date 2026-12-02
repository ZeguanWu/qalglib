import QCertBench.CLUSTERGATES.Chain

/-!
# CLUSTERGATES: the rotation gadget, `2 × 2` algebra (route of `ITEM.md` R12)

On a branch of Procedure 2, measuring qubit `j` of the chain in `𝓑(φ_j)` with outcome `s_j` maps the
state of qubit `j` to that of qubit `j + 1` by `T(z, y) = (−1)^{yz} \bar b(y)`, `b = (1, (−1)^s e^{iφ})`
the first state of `𝓑(φ)` (unnormalized), because the cluster's `U_{j,j+1}` is `(−1)^{yz}` on the basis
(`rotT`, used in `QCertBench.CLUSTERGATES.Rotation`). Here:

* `rotT φ s = k · H σ_z^s U_z[−φ]` with `k ≠ 0` (`rotT_eq`);
* the propagation rules `H σ_z = σ_x H`, `H σ_x = σ_z H`, `U_z[α] σ_x = σ_x U_z[−α]`, `U_z[α] σ_z = σ_z U_z[α]`
  and `H U_z[α] H = U_x[α]` (RBB03 Eqs. (26), (122)–(127) use the same rules);
* **the chain identity** (`chain_identity`): with the angles of Eq. (28),
  `T_4 T_3 T_2 T_1 = κ · σ_x^{s_2+s_4} σ_z^{s_1+s_3} U_x[ζ] U_z[η] U_x[ξ]` with `κ ≠ 0`, Eqs. (29)–(30).

Outcomes are `a, b, c, d` for qubits `1, 2, 3, 4`.
-/

namespace QCertBench.CLUSTERGATES

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.GADGETTHM

noncomputable section

/-! ## `U_z`, `U_x` and `H` -/

lemma uzMat_cs (α : ℝ) : uzMat α =
    !![((Real.cos (α / 2) : ℝ) : ℂ) - ((Real.sin (α / 2) : ℝ) : ℂ) * Complex.I, 0;
      0, ((Real.cos (α / 2) : ℝ) : ℂ) + ((Real.sin (α / 2) : ℝ) : ℂ) * Complex.I] := by
  have h1 : Complex.exp (-((α : ℂ) / 2) * Complex.I) =
      ((Real.cos (α / 2) : ℝ) : ℂ) - ((Real.sin (α / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have h2 : Complex.exp (((α : ℂ) / 2) * Complex.I) =
      ((Real.cos (α / 2) : ℝ) : ℂ) + ((Real.sin (α / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  rw [uzMat, h1, h2]

lemma uzMat_zero : uzMat 0 = 1 := by
  rw [uzMat_cs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma uzMat_mul_X (α : ℝ) : uzMat α * pauliXMat = pauliXMat * uzMat (-α) := by
  rw [uzMat_cs, uzMat_cs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, neg_div, sub_eq_add_neg]

lemma uzMat_mul_Z (α : ℝ) : uzMat α * pauliZMat = pauliZMat * uzMat α := by
  rw [uzMat_cs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma hadamard_uz_hadamard (α : ℝ) : hadamardMat * uzMat α * hadamardMat = uxMat α := by
  have h := inv_sqrt_two_mul_self
  rw [uzMat_cs, uxMat]
  generalize ((Real.cos (α / 2) : ℝ) : ℂ) = c
  generalize ((Real.sin (α / 2) : ℝ) : ℂ) = t
  generalize hk : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = κ at h
  have hH : hadamardMat = !![κ, κ; κ, -κ] := by rw [hadamardMat, hk]
  rw [hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | linear_combination 2 * c * h
    | linear_combination (-2 * t * Complex.I) * h

lemma uzMat_mul_conjTranspose (α : ℝ) : uzMat α * (uzMat α)ᴴ = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (α / 2)
  rw [uzMat_cs]
  generalize Real.cos (α / 2) = c at hcs ⊢
  generalize Real.sin (α / 2) = t at hcs ⊢
  have hcs' : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    linear_combination hcs' - (t : ℂ) ^ 2 * Complex.I_sq

lemma uxMat_mul_conjTranspose (α : ℝ) : uxMat α * (uxMat α)ᴴ = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (α / 2)
  rw [uxMat]
  generalize Real.cos (α / 2) = c at hcs ⊢
  generalize Real.sin (α / 2) = t at hcs ⊢
  have hcs' : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    first
    | linear_combination hcs' - (t : ℂ) ^ 2 * Complex.I_sq
    | ring1

/-! ## Propagation rules, with a tail `R` -/

lemma had_zpow (e : Fin 2) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMat * (pauliZMat ^ (e : ℕ) * R) = pauliXMat ^ (e : ℕ) * (hadamardMat * R) := by
  have h := hadamard_zx e 0
  simp only [Fin.val_zero, pow_zero, Matrix.mul_one] at h
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma had_xpow (e : Fin 2) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMat * (pauliXMat ^ (e : ℕ) * R) = pauliZMat ^ (e : ℕ) * (hadamardMat * R) := by
  have h := hadamard_zx 0 e
  simp only [Fin.val_zero, pow_zero, Matrix.one_mul] at h
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma uz_xpow (α : ℝ) (e : Fin 2) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    uzMat α * (pauliXMat ^ (e : ℕ) * R) =
      pauliXMat ^ (e : ℕ) * (uzMat ((-1) ^ (e : ℕ) * α) * R) := by
  fin_cases e
  · simp
  · show uzMat α * (pauliXMat ^ 1 * R) = pauliXMat ^ 1 * (uzMat ((-1) ^ 1 * α) * R)
    rw [pow_one, pow_one, neg_one_mul, ← Matrix.mul_assoc, uzMat_mul_X, Matrix.mul_assoc]

lemma uz_zpow (α : ℝ) (e : Fin 2) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    uzMat α * (pauliZMat ^ (e : ℕ) * R) = pauliZMat ^ (e : ℕ) * (uzMat α * R) := by
  fin_cases e
  · simp
  · show uzMat α * (pauliZMat ^ 1 * R) = pauliZMat ^ 1 * (uzMat α * R)
    rw [pow_one, ← Matrix.mul_assoc, uzMat_mul_Z, Matrix.mul_assoc]

lemma had_uz_had (α : ℝ) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamardMat * (uzMat α * (hadamardMat * R)) = uxMat α * R := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamard_uz_hadamard]

/-! ## Products of Pauli powers -/

lemma zx_comm (c b : Fin 2) : pauliZMat ^ (c : ℕ) * pauliXMat ^ (b : ℕ) =
    (-1 : ℂ) ^ ((b * c : Fin 2) : ℕ) • (pauliXMat ^ (b : ℕ) * pauliZMat ^ (c : ℕ)) := by
  fin_cases c <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma xx_add (d b : Fin 2) :
    pauliXMat ^ (d : ℕ) * pauliXMat ^ (b : ℕ) = pauliXMat ^ ((b + d : Fin 2) : ℕ) := by
  fin_cases d <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma zz_add (c a : Fin 2) :
    pauliZMat ^ (c : ℕ) * pauliZMat ^ (a : ℕ) = pauliZMat ^ ((a + c : Fin 2) : ℕ) := by
  fin_cases c <;> fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli4_tail (a b c d : Fin 2) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliXMat ^ (d : ℕ) * (pauliZMat ^ (c : ℕ) * (pauliXMat ^ (b : ℕ) * (pauliZMat ^ (a : ℕ) * W))) =
      (-1 : ℂ) ^ ((b * c : Fin 2) : ℕ) •
        (pauliXMat ^ ((b + d : Fin 2) : ℕ) * (pauliZMat ^ ((a + c : Fin 2) : ℕ) * W)) := by
  rw [← Matrix.mul_assoc (pauliZMat ^ (c : ℕ)) (pauliXMat ^ (b : ℕ)), zx_comm, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc (pauliXMat ^ (b : ℕ)) (pauliZMat ^ (c : ℕ)),
    ← Matrix.mul_assoc (pauliXMat ^ (d : ℕ)) (pauliXMat ^ (b : ℕ)), xx_add,
    ← Matrix.mul_assoc (pauliZMat ^ (c : ℕ)) (pauliZMat ^ (a : ℕ)), zz_add]

/-! ## One measured qubit -/

/-- `(−1)^{yz}`, the matrix `√2 H`. -/
def hadSign : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun z y => if y = 1 ∧ z = 1 then -1 else 1

/-- The conjugate of the first state of `𝓑(φ)` for the outcome `s`, unnormalized: `1` and
`(−1)^s e^{−iφ}`. -/
def rotCB (φ : ℝ) (s : Fin 2) (y : Fin 2) : ℂ :=
  if y = 0 then 1 else (-1 : ℂ) ^ (s : ℕ) * Complex.exp (-(φ : ℂ) * Complex.I)

/-- The first state of `𝓑(φ)` for the outcome `s`, unnormalized: `1` and `(−1)^s e^{iφ}`. -/
def rotB (φ : ℝ) (s : Fin 2) (x : Fin 2) : ℂ :=
  if x = 0 then 1 else (-1 : ℂ) ^ (s : ℕ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- **One measured qubit of the chain** as a map on the next: `T(z, y) = (−1)^{yz} \bar b(y)`. -/
def rotT (φ : ℝ) (s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  hadSign * Matrix.diagonal (rotCB φ s)

lemma rotT_apply (φ : ℝ) (s z y : Fin 2) :
    rotT φ s z y = (if y = 1 ∧ z = 1 then -1 else 1) * rotCB φ s y := by
  rw [rotT, Matrix.mul_diagonal]
  rfl

lemma hadSign_eq : hadSign = ((Real.sqrt 2 : ℝ) : ℂ) • hadamardMat := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num)))
  have hH : hadamardMat = !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := rfl
  rw [hH]
  generalize ((Real.sqrt 2 : ℝ) : ℂ) = R at h2 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadSign, h2]

lemma diag_rotCB (φ : ℝ) (s : Fin 2) :
    Matrix.diagonal (rotCB φ s) =
      Complex.exp (-((φ : ℂ) / 2) * Complex.I) • (pauliZMat ^ (s : ℕ) * uzMat (-φ)) := by
  have hF : Complex.exp (-((φ : ℂ) / 2) * Complex.I) *
      Complex.exp (-(((-φ : ℝ) : ℂ) / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hG : Complex.exp (-((φ : ℂ) / 2) * Complex.I) *
      Complex.exp ((((-φ : ℝ) : ℂ) / 2) * Complex.I) = Complex.exp (-(φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [uzMat]
  unfold rotCB
  generalize Complex.exp (-((φ : ℂ) / 2) * Complex.I) = E at hF hG ⊢
  generalize Complex.exp (-(((-φ : ℝ) : ℂ) / 2) * Complex.I) = F at hF ⊢
  generalize Complex.exp ((((-φ : ℝ) : ℂ) / 2) * Complex.I) = G at hG ⊢
  generalize Complex.exp (-(φ : ℂ) * Complex.I) = M at hG ⊢
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZMat] <;> grind

/-- `T = k · H σ_z^s U_z[−φ]` with `k = √2 e^{−iφ/2} ≠ 0`. -/
lemma rotT_eq (φ : ℝ) (s : Fin 2) : ∃ k : ℂ, k ≠ 0 ∧
    rotT φ s = k • (hadamardMat * (pauliZMat ^ (s : ℕ) * uzMat (-φ))) := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-((φ : ℂ) / 2) * Complex.I),
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num)))
      (Complex.exp_ne_zero _), ?_⟩
  rw [rotT, diag_rotCB, hadSign_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ## The chain identity (RBB03 Eqs. (28)–(30)) -/

/-- **The chain identity**: with the bases of Eq. (28) on the branch `(a, b, c, d)`,
`T_4 T_3 T_2 T_1 = κ · σ_x^{b+d} σ_z^{a+c} U_Rot[ξ, η, ζ]` for some `κ ≠ 0`. -/
lemma chain_identity (ξ η ζ : ℝ) (a b c d : Fin 2) : ∃ κ : ℂ, κ ≠ 0 ∧
    rotT (-ζ * (-1) ^ ((a + c : Fin 2) : ℕ)) d * rotT (-η * (-1) ^ (b : ℕ)) c *
        rotT (-ξ * (-1) ^ (a : ℕ)) b * rotT 0 a =
      κ • (pauliXMat ^ ((b + d : Fin 2) : ℕ) * pauliZMat ^ ((a + c : Fin 2) : ℕ) * uRot ξ η ζ) := by
  obtain ⟨k4, hk4, h4⟩ := rotT_eq (-ζ * (-1) ^ ((a + c : Fin 2) : ℕ)) d
  obtain ⟨k3, hk3, h3⟩ := rotT_eq (-η * (-1) ^ (b : ℕ)) c
  obtain ⟨k2, hk2, h2⟩ := rotT_eq (-ξ * (-1) ^ (a : ℕ)) b
  obtain ⟨k1, hk1, h1⟩ := rotT_eq 0 a
  have e2 : (-1 : ℝ) ^ (a : ℕ) * -(-ξ * (-1) ^ (a : ℕ)) = ξ := by
    fin_cases a <;> norm_num
  have e3 : (-1 : ℝ) ^ (b : ℕ) * -(-η * (-1) ^ (b : ℕ)) = η := by
    fin_cases b <;> norm_num
  have e4 : (-1 : ℝ) ^ (a : ℕ) * ((-1) ^ (c : ℕ) * -(-ζ * (-1) ^ ((a + c : Fin 2) : ℕ))) = ζ := by
    fin_cases a <;> fin_cases c <;> norm_num
  refine ⟨k4 * k3 * k2 * k1 * (-1 : ℂ) ^ ((b * c : Fin 2) : ℕ),
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk4 hk3) hk2) hk1)
      (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [h4, h3, h2, h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  simp only [had_zpow, had_xpow, uz_xpow, uz_zpow, had_uz_had]
  rw [e2, e3, e4, neg_zero, uzMat_zero, Matrix.mul_one, pauli4_tail, smul_smul, uRot]
  simp only [Matrix.mul_assoc]
  congr 1
  ring

end

end QCertBench.CLUSTERGATES
