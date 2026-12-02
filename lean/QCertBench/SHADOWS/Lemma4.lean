import QCertBench.SHADOWS.PauliChan

/-!
# SHADOWS: Lemma 4 and Lemma 3 (HKP Supplementary pp. 26–28)

* The bilinear snapshot map `chan2 A B = 𝔼_s ∑_b ⟨b|U_sAU_s†|b⟩⟨b|U_sBU_s†|b⟩ U_s†|b⟩⟨b|U_s` of the
  random Pauli basis. Lemma 4's left side is `tr(σ chan2(M⁻¹(P_p), M⁻¹(P_q)))`.
* One qubit: `qT x y = (tr x tr y I + tr(x) y + tr(y) x + xy + yx + tr(xy) I)/12` (the six Pauli
  eigenstates average like a 3-design; this is the content of HKP's single-qubit relations (S35),
  (S36) used in (S58)–(S61)). Hence `qT(D⁻¹(σ_a), D⁻¹(σ_b)) = f(a, b) σ_aσ_b` with the one-qubit
  `f`: `1` if `a = I` or `b = I`, `3` if `a = b ≠ I`, `0` otherwise (HKP's case analysis).
* `chan2` factorizes over tensor products, so `chan2(M⁻¹P_p, M⁻¹P_q) = f(p, q) P_pP_q`, which gives
  Lemma 4 (S52).
* For Hermitian `O`, the shadow-norm functional is `Re tr(σ chan2(M⁻¹O, M⁻¹O))`, bilinear in `O`;
  with `O = P_p` this is `3^{|p|} tr σ`, Lemma 3.
-/

namespace QCertBench.SHADOWS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

/-! ## One qubit -/

lemma hh6 : hh ^ 6 = 1 / 8 := by
  calc hh ^ 6 = (hh * hh) * (hh * hh) * (hh * hh) := by ring
    _ = 1 / 8 := by rw [hh_mul_hh]; norm_num

/-- The one-qubit bilinear snapshot map of the random Pauli basis. -/
def qT (x y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ t : Fin 3, ∑ c : Fin 2,
    ((1 / 3 : ℂ) * (basisRot t * x * (basisRot t)ᴴ) c c * (basisRot t * y * (basisRot t)ᴴ) c c) •
      ((basisRot t)ᴴ * (Matrix.single c c 1 : Matrix (Fin 2) (Fin 2) ℂ) * basisRot t)

/-- The closed form of `qT`. -/
lemma qT_eq (x y : Matrix (Fin 2) (Fin 2) ℂ) :
    qT x y = (1 / 12 : ℂ) • ((x.trace * y.trace) • 1 + x.trace • y + y.trace • x + x * y + y * x +
      (x * y).trace • 1) := by
  ext i j
  simp only [qT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, conj_diag, conj_single_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, basisRot_apply]
  fin_cases i <;> fin_cases j <;>
    simp [star_hh] <;> ring_nf <;> simp [hh6, Complex.I_sq] <;>
    ring_nf

/-- The entries of the Pauli matrices. -/
lemma pauliMat_entry (a : Fin 4) (i j : Fin 2) :
    pauliMat a i j =
      if a = 0 then (if i = j then 1 else 0)
      else if a = 1 then (if i = j then 0 else 1)
      else if a = 2 then (if i = j then 0 else if i = 0 then -Complex.I else Complex.I)
      else (if i = j then (if i = 0 then 1 else -1) else 0) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat_zero, pauliMat_one, pauliMat_two, pauliMat_three, pauliXMat, pauliYMat,
      pauliZMat]

/-- `D⁻¹_{1/3}(σ_a)`: `I` for `a = I`, `3σ_a` otherwise. -/
def dinv (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if a = 0 then (1 : ℂ) else 3) • pauliMat a

/-- HKP's one-qubit `f(a, b)`. -/
def f1 (a b : Fin 4) : ℝ :=
  if a ≠ b ∧ a ≠ 0 ∧ b ≠ 0 then 0 else if a = b ∧ a ≠ 0 then 3 else 1

/-- **(S58)–(S61)**: `qT(D⁻¹σ_a, D⁻¹σ_b) = f(a, b) σ_aσ_b`. -/
lemma qT_dinv (a b : Fin 4) : qT (dinv a) (dinv b) = (f1 a b : ℂ) • (pauliMat a * pauliMat b) := by
  rw [qT_eq]
  ext i j
  simp only [dinv, f1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_apply,
    pauliMat_entry]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring_nf

/-! ## The bilinear snapshot map -/

/-- `chan2 A B = 𝔼_s ∑_b ⟨b|U_sAU_s†|b⟩⟨b|U_sBU_s†|b⟩ U_s†|b⟩⟨b|U_s`. -/
def chan2 (A B : Op n) : Op n :=
  ∑ s : Fin n → Fin 3, ∑ b : Qubits n,
    ((pauliW s : ℂ) * (pauliU s * A * (pauliU s)ᴴ) b b * (pauliU s * B * (pauliU s)ᴴ) b b) •
      snap pauliU s b

lemma trace_mul_chan2 (σ A B : Op n) :
    (σ * chan2 A B).trace = ∑ s : Fin n → Fin 3, ∑ b : Qubits n,
      (pauliW s : ℂ) * (pauliU s * A * (pauliU s)ᴴ) b b * (pauliU s * B * (pauliU s)ᴴ) b b *
        (pauliU s * σ * (pauliU s)ᴴ) b b := by
  simp only [chan2, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    trace_mul_snap, smul_eq_mul]

lemma chan2_add_left (A A' B : Op n) : chan2 (A + A') B = chan2 A B + chan2 A' B := by
  simp only [chan2, Matrix.add_apply, mul_add, add_mul, add_smul,
    Finset.sum_add_distrib]

lemma chan2_smul_left (c : ℂ) (A B : Op n) : chan2 (c • A) B = c • chan2 A B := by
  simp only [chan2, Finset.smul_sum, smul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

lemma chan2_comm (A B : Op n) : chan2 A B = chan2 B A := by
  unfold chan2
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

/-- `chan2` is linear in its first argument. -/
def chan2L (B : Op n) : Op n →ₗ[ℂ] Op n where
  toFun A := chan2 A B
  map_add' A A' := chan2_add_left A A' B
  map_smul' c A := chan2_smul_left c A B

lemma chan2_sum_left {κ : Type*} (s : Finset κ) (A : κ → Op n) (B : Op n) :
    chan2 (∑ k ∈ s, A k) B = ∑ k ∈ s, chan2 (A k) B :=
  map_sum (chan2L B) A s

lemma chan2_sum_right {κ : Type*} (s : Finset κ) (A : Op n) (B : κ → Op n) :
    chan2 A (∑ k ∈ s, B k) = ∑ k ∈ s, chan2 A (B k) := by
  rw [chan2_comm, chan2_sum_left]
  exact Finset.sum_congr rfl fun k _ => chan2_comm _ _

lemma chan2_smul_right (c : ℂ) (A B : Op n) : chan2 A (c • B) = c • chan2 A B := by
  rw [chan2_comm, chan2_smul_left, chan2_comm]

/-- `chan2` factorizes over tensor products. -/
lemma chan2_prodOp (a b : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    chan2 (prodOp a) (prodOp b) = prodOp fun j => qT (a j) (b j) := by
  set F : Fin n → Fin 3 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j t c =>
    ((1 / 3 : ℂ) * (basisRot t * a j * (basisRot t)ᴴ) c c * (basisRot t * b j * (basisRot t)ᴴ) c c) •
      ((basisRot t)ᴴ * (Matrix.single c c 1 : Matrix (Fin 2) (Fin 2) ℂ) * basisRot t) with hF
  have hterm : ∀ (s : Fin n → Fin 3) (x : Qubits n),
      ((pauliW s : ℂ) * (pauliU s * prodOp a * (pauliU s)ᴴ) x x *
          (pauliU s * prodOp b * (pauliU s)ᴴ) x x) • snap pauliU s x =
        prodOp fun j => F j (s j) (x j) := by
    intro s x
    rw [pauliU_conj_prodOp, pauliU_conj_prodOp, prodOp_apply, prodOp_apply, snap_pauli, pauliW_cast,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← prodOp_smul_factor]
  unfold chan2
  simp only [hterm]
  rw [Finset.sum_congr rfl fun s _ => sum_prodOp (fun j c => F j (s j) c)]
  rw [sum_prodOp (fun j t => ∑ c, F j t c)]
  rfl

/-! ## Lemma 4 -/

lemma chanInv_pauliString_eq_prodOp (p : PauliIndex n) :
    chanInv pauliU pauliW (pauliString p) = prodOp fun j => dinv (p j) := by
  rw [chanInv_pauliString, pauliString_eq]
  unfold dinv
  rw [prodOp_smul_factor, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
    pauliWeight]

lemma prod_f1 (p q : PauliIndex n) : ∏ j, f1 (p j) (q j) = lemma4Coeff p q := by
  unfold lemma4Coeff
  by_cases h : ∃ j, p j ≠ q j ∧ p j ≠ 0 ∧ q j ≠ 0
  · rw [ite_eq_left h]
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [f1, ite_eq_left hj])
  · rw [ite_eq_right h]
    have hf : ∀ j, f1 (p j) (q j) = if p j = q j ∧ p j ≠ 0 then 3 else 1 := fun j => by
      rw [f1, ite_eq_right fun hj => h ⟨j, hj⟩]
    simp only [hf]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- **The operator form of Lemma 4**: `chan2(M⁻¹P_p, M⁻¹P_q) = f(p, q) P_pP_q`. -/
lemma chan2_pauli (p q : PauliIndex n) :
    chan2 (chanInv pauliU pauliW (pauliString p)) (chanInv pauliU pauliW (pauliString q)) =
      (lemma4Coeff p q : ℂ) • (pauliString p * pauliString q) := by
  rw [chanInv_pauliString_eq_prodOp, chanInv_pauliString_eq_prodOp, chan2_prodOp]
  simp only [qT_dinv]
  rw [prodOp_smul_factor, pauliString_eq, pauliString_eq, prodOp_mul, ← prod_f1]
  push_cast
  rfl

/-- **HKP Lemma 4 (S52).** -/
theorem lemma4 : Lemma4 := by
  intro n p q σ _
  have h := trace_mul_chan2 σ (chanInv pauliU pauliW (pauliString p))
    (chanInv pauliU pauliW (pauliString q))
  rw [chan2_pauli, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at h
  rw [h, Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ## The shadow-norm functional of the Pauli ensemble -/

lemma pauliString_isHermitian (p : PauliIndex n) : (pauliString p).IsHermitian :=
  pauliString_conjTranspose p

lemma diag_conj_real {X : Op n} (hX : X.IsHermitian) (s : Fin n → Fin 3) (b : Qubits n) :
    (((pauliU s * X * (pauliU s)ᴴ) b b).re : ℂ) = (pauliU s * X * (pauliU s)ᴴ) b b :=
  (isHermitian_mul_mul_conjTranspose (pauliU s) hX).coe_re_apply_self b

/-- For Hermitian `O`: `snFun(O, σ) = Re tr(σ chan2(M⁻¹O, M⁻¹O))`. -/
lemma snFun_eq_trace_chan2 {O σ : Op n} (hO : O.IsHermitian) (hσ : IsDensity σ) :
    snFun pauliU pauliW O σ =
      (σ * chan2 (chanInv pauliU pauliW O) (chanInv pauliU pauliW O)).trace.re := by
  have hX := chanInv_isHermitian pauli_bijective hO
  rw [trace_mul_chan2, snFun, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← diag_conj_real hX s b, ← bornProb_cast pauliU_mem_unitaryGroup hσ s b]
  norm_cast
  ring

/-- The functional of `∑_a c_a P_{π a}` (Hermitian), through Lemma 4. -/
lemma snFun_expand {A : Type*} [Fintype A] (c : A → ℂ) (π : A → PauliIndex n) {σ : Op n}
    (hO : (∑ a, c a • pauliString (π a)).IsHermitian) (hσ : IsDensity σ) :
    snFun pauliU pauliW (∑ a, c a • pauliString (π a)) σ =
      (σ * ∑ a, ∑ a', (c a * c a' * (lemma4Coeff (π a) (π a') : ℂ)) •
        (pauliString (π a) * pauliString (π a'))).trace.re := by
  rw [snFun_eq_trace_chan2 hO hσ, chanInv_sum pauli_bijective]
  simp only [chanInv_smul pauli_bijective]
  rw [chan2_sum_left]
  simp only [chan2_sum_right, chan2_smul_left, chan2_smul_right, chan2_pauli, smul_smul]
  have h : ∀ a a', c a' * (c a * (lemma4Coeff (π a) (π a') : ℂ)) =
      c a * (c a' * (lemma4Coeff (π a) (π a') : ℂ)) := fun a a' => mul_left_comm _ _ _
  simp only [mul_assoc, h]

/-- **HKP Lemma 3.** -/
theorem lemma3 : Lemma3 := by
  intro n p
  have hconst : ∀ σ : Op n, IsDensity σ → snFun pauliU pauliW (pauliString p) σ = 3 ^ pauliWeight p := by
    intro σ hσ
    rw [snFun_eq_trace_chan2 (pauliString_isHermitian p) hσ, chan2_pauli, pauliString_mul_self,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hσ.2, smul_eq_mul, mul_one,
      Complex.ofReal_re, lemma4Coeff, ite_eq_right (by simp)]
    congr 2
    ext j
    simp
  have himg : (snFun pauliU pauliW (pauliString p)) '' {σ | IsDensity σ} =
      {(3 : ℝ) ^ pauliWeight p} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact hconst σ hσ
    · rintro rfl
      exact ⟨_, isDensity_ket0, hconst _ isDensity_ket0⟩
  rw [shadowSq_eq, himg, csSup_singleton]

end

end QCertBench.SHADOWS
