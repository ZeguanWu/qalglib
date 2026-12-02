import QCertBench.PAULI.Statement
import QCertBench.CIRCUIT.Gates

/-!
# PAULI: the algebra of Pauli strings

Tensor products of one-qubit matrices by entries (`prodOp`), the Pauli table, and the claims
`PauliMatrices`, `PauliStrings`, `PauliOrthogonal`, `PauliBasis` and `CharacteristicFunction`.
-/

namespace QCertBench.PAULI

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped Kronecker

noncomputable section

variable {n : ℕ}

/-! ## Tensor products of one-qubit matrices -/

/-- `A 0 ⊗ ⋯ ⊗ A (n-1)`, by entries. -/
def prodOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Op n :=
  Matrix.of fun x y => ∏ j, A j (x j) (y j)

lemma prodOp_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (x y : Qubits n) :
    prodOp A x y = ∏ j, A j (x j) (y j) := rfl

lemma pauliString_eq (s : PauliIndex n) : pauliString s = prodOp fun j => pauliMat (s j) := rfl

lemma prodOp_mul (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp A * prodOp B = prodOp fun j => A j * B j := by
  ext x z
  rw [Matrix.mul_apply, prodOp_apply]
  simp only [Matrix.mul_apply, prodOp_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma prodOp_one : prodOp (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 : Op n) := by
  ext x y
  rw [prodOp_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

lemma prodOp_conjTranspose (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A)ᴴ = prodOp fun j => (A j)ᴴ := by
  ext x y
  simp [prodOp_apply, conjTranspose_apply, star_prod]

lemma prodOp_trace (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, prodOp_apply]
  rw [Finset.prod_univ_sum]
  simp

/-! ## The Pauli table -/

lemma pauliMat_zero : pauliMat 0 = 1 := rfl
lemma pauliMat_one : pauliMat 1 = pauliXMat := rfl
lemma pauliMat_two : pauliMat 2 = pauliYMat := rfl
lemma pauliMat_three : pauliMat 3 = pauliZMat := rfl

theorem pauliMatrices : PauliMatrices := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliYMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliMat_conjTranspose (p : Fin 4) : (pauliMat p)ᴴ = pauliMat p := by
  fin_cases p
  · simp [pauliMat]
  · exact pauliXMat_conjTranspose
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMat, pauliYMat, conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliMat, pauliZMat, conjTranspose_apply]

lemma pauliMat_mul_self (p : Fin 4) : pauliMat p * pauliMat p = 1 := by
  obtain ⟨hX, hY, hZ, -⟩ := pauliMatrices
  fin_cases p
  · simp [pauliMat]
  · exact hX
  · exact hY
  · exact hZ

/-- The phase exponent of `σ_p σ_q = i^k σ_r`, with `r` given by `pauliXor`. -/
def pauliPhase : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]]

/-- The label of the product of two Pauli matrices: bitwise XOR with this labelling. -/
def pauliXor : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

lemma pauliMat_mul (p q : Fin 4) :
    pauliMat p * pauliMat q = (Complex.I ^ (pauliPhase p q : ℕ)) • pauliMat (pauliXor p q) := by
  obtain ⟨hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ⟩ := pauliMatrices
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases p <;> fin_cases q <;>
    simp [pauliMat, pauliPhase, pauliXor, hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ, hI3]

lemma pauliMat_comm (p q : Fin 4) :
    pauliMat p * pauliMat q =
      ((if Anticommuting p q then -1 else 1 : ℂ)) • (pauliMat q * pauliMat p) := by
  obtain ⟨hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ⟩ := pauliMatrices
  fin_cases p <;> fin_cases q <;>
    simp [pauliMat, Anticommuting, hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ, smul_smul]

lemma pauliMat_trace (p : Fin 4) : (pauliMat p).trace = if p = 0 then 2 else 0 := by
  fin_cases p <;>
    simp [pauliMat, pauliXMat, pauliYMat, pauliZMat, Matrix.trace, Fin.sum_univ_two]

lemma pauliMat_mul_trace (p q : Fin 4) :
    (pauliMat p * pauliMat q).trace = if p = q then 2 else 0 := by
  rw [pauliMat_mul, Matrix.trace_smul, pauliMat_trace]
  fin_cases p <;> fin_cases q <;> simp [pauliPhase, pauliXor]

/-! ## Pauli strings -/

lemma pauliString_zero' : pauliString (fun _ => 0) = (1 : Op n) := by
  rw [pauliString_eq]
  exact prodOp_one

lemma pauliString_conjTranspose (s : PauliIndex n) : (pauliString s)ᴴ = pauliString s := by
  rw [pauliString_eq, prodOp_conjTranspose]
  simp only [pauliMat_conjTranspose]

lemma pauliString_mul_prod (s t : PauliIndex n) :
    pauliString s * pauliString t = prodOp fun j => pauliMat (s j) * pauliMat (t j) := by
  rw [pauliString_eq, pauliString_eq, prodOp_mul]

lemma pauliString_mul_self (s : PauliIndex n) : pauliString s * pauliString s = 1 := by
  rw [pauliString_mul_prod]
  simp only [pauliMat_mul_self]
  exact prodOp_one

lemma pauliString_mem_unitaryGroup (s : PauliIndex n) :
    pauliString s ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliString_conjTranspose,
    pauliString_mul_self]

lemma prodOp_smul_factor (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp (fun j => c j • A j) = (∏ j, c j) • prodOp A := by
  ext x y
  simp [prodOp_apply, Finset.prod_mul_distrib]

/-- The product of two strings: `W_s W_t = i^{∑ k_j} W_{s ⊕ t}`. -/
lemma pauliString_mul (s t : PauliIndex n) :
    pauliString s * pauliString t =
      (Complex.I ^ (∑ j, (pauliPhase (s j) (t j) : ℕ))) •
        pauliString fun j => pauliXor (s j) (t j) := by
  rw [pauliString_mul_prod]
  simp only [pauliMat_mul]
  rw [prodOp_smul_factor, Finset.prod_pow_eq_pow_sum]
  rfl

lemma prod_sign_eq (s t : PauliIndex n) :
    (∏ j, (if Anticommuting (s j) (t j) then -1 else 1 : ℂ)) = (-1) ^ anticommCount s t := by
  rw [anticommCount, Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- AG04 §II: the commutation rule. -/
lemma pauliString_comm (s t : PauliIndex n) :
    pauliString s * pauliString t =
      ((-1 : ℂ) ^ anticommCount s t) • (pauliString t * pauliString s) := by
  rw [pauliString_mul_prod, pauliString_mul_prod]
  conv_lhs => simp only [pauliMat_comm (s _) (t _)]
  rw [prodOp_smul_factor, prod_sign_eq]

lemma pauliString_ne_zero (s : PauliIndex n) : pauliString s ≠ 0 := by
  intro h
  have h1 := pauliString_mul_self s
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

lemma pauliString_mul_ne_zero (s t : PauliIndex n) : pauliString s * pauliString t ≠ 0 := by
  intro h
  have h1 : pauliString s * (pauliString s * pauliString t) * pauliString t = 1 := by
    rw [← mul_assoc, pauliString_mul_self, one_mul, pauliString_mul_self]
  rw [h, mul_zero, zero_mul] at h1
  exact zero_ne_one h1

lemma pauliString_commute_iff (s t : PauliIndex n) :
    Commute (pauliString s) (pauliString t) ↔ Even (anticommCount s t) := by
  have hc := pauliString_comm s t
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow, neg_smul, one_smul] at hc
    have h2 : pauliString t * pauliString s = -(pauliString t * pauliString s) := by
      rw [← hc]; exact h.eq.symm
    have h3 : (2 : ℂ) • (pauliString t * pauliString s) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      simp
    rw [smul_eq_zero] at h3
    exact pauliString_mul_ne_zero t s (h3.resolve_left two_ne_zero)
  · intro h
    rw [Commute, SemiconjBy, hc, h.neg_one_pow, one_smul]

/-! ## Orthogonality and the basis -/

lemma pauliString_trace_mul (s t : PauliIndex n) :
    (pauliString s * pauliString t).trace = if s = t then (2 : ℂ) ^ n else 0 := by
  rw [pauliString_mul_prod, prodOp_trace]
  simp only [pauliMat_mul_trace]
  by_cases h : s = t
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem pauliOrthogonal : PauliOrthogonal := fun n =>
  ⟨by simp [PauliIndex], pauliString_trace_mul⟩

/-- `tr((∑_k c_k W_k) W_t) = 2ⁿ c_t`. -/
lemma trace_sum_mul (c : PauliIndex n → ℂ) (t : PauliIndex n) :
    ((∑ k, c k • pauliString k) * pauliString t).trace = c t * 2 ^ n := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp only [smul_mul_assoc, Matrix.trace_smul, pauliString_trace_mul, smul_eq_mul]
  rw [Finset.sum_eq_single t]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma linearIndependent_pauliString : LinearIndependent ℂ (pauliString (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have h := trace_sum_mul c t
  rw [hc, zero_mul, Matrix.trace_zero] at h
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  exact (mul_eq_zero.1 h.symm).resolve_right h2

lemma span_pauliString : Submodule.span ℂ (Set.range (pauliString (n := n))) = ⊤ := by
  refine linearIndependent_pauliString.span_eq_top_of_card_eq_finrank ?_
  rw [Module.finrank_matrix]
  simp [PauliIndex, ← mul_pow]

/-- The block's expansion, for every matrix. -/
lemma pauli_expansion (A : Op n) :
    A = ((1 : ℂ) / 2 ^ n) • ∑ k, (A * pauliString k).trace • pauliString k := by
  have hA : A ∈ Submodule.span ℂ (Set.range (pauliString (n := n))) := by
    rw [span_pauliString]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [trace_sum_mul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]
  congr 1
  field_simp

lemma pauli_coeff (A : Op n) (c : PauliIndex n → ℂ) (h : A = ∑ k, c k • pauliString k)
    (k : PauliIndex n) : c k = (A * pauliString k).trace / 2 ^ n := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h, trace_sum_mul]
  field_simp

theorem pauliBasis : PauliBasis := fun _ =>
  ⟨linearIndependent_pauliString, span_pauliString, pauli_expansion, pauli_coeff⟩

/-! ## The characteristic function -/

lemma sqrt_two_pow_mul_self (n : ℕ) :
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ) * ((Real.sqrt (2 ^ n) : ℝ) : ℂ) = 2 ^ n := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

lemma chi_mul_chi (ρ σ : Op n) (k : PauliIndex n) :
    chi ρ k * chi σ k = (ρ * pauliString k).trace * (σ * pauliString k).trace / 2 ^ n := by
  rw [chi, chi, div_mul_div_comm, sqrt_two_pow_mul_self]

/-- FL11 Eq. (2). -/
lemma trace_mul_eq_sum_chi (ρ σ : Op n) : (ρ * σ).trace = ∑ k, chi ρ k * chi σ k := by
  conv_lhs => rw [pauli_expansion σ]
  rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chi_mul_chi, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma chi_im_of_isHermitian {ρ : Op n} (hρ : ρ.IsHermitian) (k : PauliIndex n) :
    (chi ρ k).im = 0 := by
  have h : star (ρ * pauliString k).trace = (ρ * pauliString k).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, pauliString_conjTranspose, hρ.eq,
      Matrix.trace_mul_comm]
  have hr : (ρ * pauliString k).trace = ((ρ * pauliString k).trace.re : ℂ) :=
    (Complex.conj_eq_iff_real.1 h).choose_spec.symm ▸ by simp
  rw [chi, hr, ← Complex.ofReal_div, Complex.ofReal_im]

lemma ketbra_isHermitian (ψ : State n) : (ketbra ψ).IsHermitian := by
  ext x y
  simp [ketbra, conjTranspose_apply, mul_comm]

lemma ketbra_mul_self {ψ : State n} (hψ : ‖ψ‖ = 1) : ketbra ψ * ketbra ψ = ketbra ψ := by
  have h : ∑ z, ψ z * star (ψ z) = 1 := by
    have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h1]; simp
    rw [← h2]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  ext x y
  simp only [Matrix.mul_apply, ketbra, Matrix.of_apply]
  calc ∑ z, ψ x * star (ψ z) * (ψ z * star (ψ y))
      = ψ x * (∑ z, ψ z * star (ψ z)) * star (ψ y) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ = ψ x * star (ψ y) := by rw [h, mul_one]

lemma ketbra_trace {ψ : State n} (hψ : ‖ψ‖ = 1) : (ketbra ψ).trace = 1 := by
  have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h1
  have h2 : ((∑ z, ‖ψ z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h1]; simp
  rw [← h2]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Matrix.diag_apply, ketbra, Matrix.of_apply]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- FL11 Eq. (3): for a pure state, `Pr(k) = χ_ρ(k)²` sums to `1`. -/
lemma sum_chi_sq {ψ : State n} (hψ : ‖ψ‖ = 1) : ∑ k, (chi (ketbra ψ) k).re ^ 2 = 1 := by
  have h := trace_mul_eq_sum_chi (ketbra ψ) (ketbra ψ)
  rw [ketbra_mul_self hψ, ketbra_trace hψ] at h
  have h1 : ∀ k, chi (ketbra ψ) k * chi (ketbra ψ) k = (((chi (ketbra ψ) k).re ^ 2 : ℝ) : ℂ) := by
    intro k
    have him := chi_im_of_isHermitian (ketbra_isHermitian ψ) k
    have hc : chi (ketbra ψ) k = ((chi (ketbra ψ) k).re : ℂ) := Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [hc]
    push_cast
    ring
  simp only [h1] at h
  exact_mod_cast h.symm

theorem characteristicFunction : CharacteristicFunction := fun _ =>
  ⟨trace_mul_eq_sum_chi, fun _ h k => chi_im_of_isHermitian h k, fun _ h => sum_chi_sq h⟩

/-! ## Strings and CIRCUIT's registers and wires -/

lemma pauliString_single (p : Fin 4) : pauliString ![p] = op1 (pauliMat p) := by
  ext x y
  simp [pauliString, op1]

lemma pauliString_append {m k : ℕ} (s : PauliIndex m) (t : PauliIndex k) :
    pauliString (Fin.append s t) =
      reindex (Fin.appendEquiv m k) (Fin.appendEquiv m k) (pauliString s ⊗ₖ pauliString t) := by
  ext z z'
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply]
  simp only [pauliString, Matrix.of_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- A tensor product placed on wires: `embed w (⊗ A) = ⊗`, with `A` on the wires `w`, `I` elsewhere. -/
lemma embed_prodOp {k : ℕ} (w : Fin k ↪ Fin n) (A : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    embed w (prodOp A) = prodOp (Function.extend w A fun _ => 1) := by
  classical
  ext x y
  rw [embed_apply, prodOp_apply, prodOp_apply]
  have hsplit : ∏ j, (Function.extend w A fun _ => 1) j (x j) (y j) =
      (∏ i, A i (x (w i)) (y (w i))) *
        ∏ j ∈ (Finset.univ.image w)ᶜ, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j) := by
    rw [← Finset.prod_compl_mul_prod (Finset.univ.image w), mul_comm]
    congr 1
    · rw [Finset.prod_image fun a _ b _ h => w.injective h]
      exact Finset.prod_congr rfl fun i _ => by rw [w.injective.extend_apply]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : ¬ ∃ i, w i = j := by
        simpa using hj
      rw [Function.extend_apply' _ _ _ hj']
  rw [hsplit]
  by_cases h : Agree w x y
  · have h1 : ∏ j ∈ (Finset.univ.image w)ᶜ, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hj' : ∀ i, w i ≠ j := fun i hi => (by simpa using hj : ∀ i, w i ≠ j) i hi
      rw [h j hj', Matrix.one_apply_eq]
    rw [ite_eq_left h, h1, mul_one]
    rfl
  · rw [ite_eq_right h]
    obtain ⟨j, hj, hne⟩ : ∃ j, (∀ i, w i ≠ j) ∧ x j ≠ y j := by
      simpa [Agree] using h
    have h0 : ∏ j ∈ (Finset.univ.image w)ᶜ, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j) = 0 :=
      Finset.prod_eq_zero (by simpa using hj) (by simp [hne])
    rw [h0, mul_zero]

/-- A Pauli string placed on wires. -/
lemma embed_pauliString {k : ℕ} (w : Fin k ↪ Fin n) (r : PauliIndex k) :
    embed w (pauliString r) = pauliString (Function.extend w r fun _ => 0) := by
  rw [pauliString_eq, embed_prodOp, pauliString_eq]
  congr 1
  funext j
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [w.injective.extend_apply, w.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, pauliMat_zero]

lemma extend_wire (a : Fin n) (r : PauliIndex 1) (s : PauliIndex n) :
    Function.extend (wire a) r s = Function.update s a (r 0) := by
  funext j
  by_cases hj : j = a
  · subst hj
    rw [Function.update_self]
    exact (wire j).injective.extend_apply r s 0
  · rw [Function.update_of_ne hj, Function.extend_apply']
    rintro ⟨i, hi⟩
    exact hj hi.symm

theorem pauliStrings : PauliStrings := by
  refine ⟨fun _ _ s t => pauliString_append s t, pauliString_single, fun n a p => ?_,
    fun _ s => ⟨pauliString_conjTranspose s, pauliString_mul_self s⟩⟩
  rw [← pauliString_single, embed_pauliString, extend_wire]
  rfl

end

end QCertBench.PAULI
