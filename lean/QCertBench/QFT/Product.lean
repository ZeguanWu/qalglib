import QCertBench.QFT.Basic

/-!
# QFT: the product representation (block `product`)

de Wolf §4.5 (arXiv:1907.09415v6, p. 32): the sequence of equalities
`F_N|k⟩ = (1/√N) ∑_j e^{2πijk/2^n}|j⟩ = (1/√2^n) ∑_{j ∈ {0,1}^n} ∏_ℓ e^{2πi j_ℓ k/2^ℓ}|j₁ … jₙ⟩
= ⨂_ℓ (1/√2)(|0⟩ + e^{2πik/2^ℓ}|1⟩)`, which rests on `j/2^n = ∑_ℓ j_ℓ 2^{-ℓ}`; and the note
`e^{2πik/2^ℓ} = e^{2πi 0.k_{n-ℓ+1}⋯k_n}`, because the integer part `k₁ ⋯ k_{n-ℓ}` of `k/2^ℓ`
does not change the exponential (CEMM (4.3)–(4.4) is the same computation).
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {n : ℕ}

/-- The basis vector `|b⟩` of `ℂ²`. -/
def basisVec (b : Fin 2) : Fin 2 → ℂ :=
  fun a => if a = b then 1 else 0

lemma prodState_apply (v : Fin n → Fin 2 → ℂ) (x : Qubits n) :
    prodState v x = ∏ ℓ, v ℓ (x ℓ) :=
  rfl

/-- A basis state is the product of the basis vectors of its bits. -/
lemma ket_eq_prodState (x : Qubits n) : ket x = prodState (fun ℓ => basisVec (x ℓ)) := by
  ext y
  rw [ket_apply, prodState_apply]
  simp [basisVec, Finset.prod_boole, funext_iff]

/-- `(1/√2)(|0⟩ + e^{2πiθ}|1⟩)` has the amplitude `(1/√2) e^{2πiθ b}` at the bit `b`. -/
lemma qubitPhase_apply (θ : ℝ) (b : Fin 2) :
    qubitPhase θ b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) ^ (b : ℕ) := by
  fin_cases b <;> simp [qubitPhase]

/-- The one-qubit vector depends only on `e^{2πiθ}`. -/
lemma qubitPhase_congr {θ θ' : ℝ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (θ' : ℂ))) :
    qubitPhase θ = qubitPhase θ' := by
  rw [qubitPhase, qubitPhase, h]

lemma sqrt_two_pow (n : ℕ) : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
  have h : (2 : ℝ) ^ n = (Real.sqrt 2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n)]

/-- de Wolf's `j/2^n = ∑_ℓ j_ℓ 2^{-ℓ}`, in the exponent: the term of wire `ℓ` (de Wolf's
`ℓ + 1`) of `2πi jk/2^n` is `j_ℓ · 2πi k/2^{ℓ+1}`. -/
lemma exponent_term (ℓ : Fin n) (K : ℕ) (a : ℂ) :
    a * (2 * Real.pi * Complex.I * (((K : ℝ) / 2 ^ ((ℓ : ℕ) + 1) : ℝ) : ℂ)) =
      a * 2 ^ (n - 1 - (ℓ : ℕ)) * K * (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)) := by
  have h : (2 : ℂ) ^ (n - 1 - (ℓ : ℕ)) * 2 ^ ((ℓ : ℕ) + 1) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    have := ℓ.isLt
    omega
  push_cast
  rw [← h]
  field_simp

/-- **de Wolf §4.5**: `F_N|k⟩ = ⨂_{ℓ=1}^{n} (1/√2)(|0⟩ + e^{2πik/2^ℓ}|1⟩)`. -/
lemma act_qftOp_ket_prod (k : Qubits n) :
    act (qftOp n) (ket k) =
      prodState (fun ℓ : Fin n => qubitPhase ((toNat k : ℝ) / 2 ^ ((ℓ : ℕ) + 1))) := by
  ext j
  rw [act_ket, prodState_apply]
  change qftOp n j k = _
  simp only [qftOp_apply, qubitPhase_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [sqrt_two_pow]
    push_cast
    rw [inv_pow]
  · rw [DFT.root, ← Complex.exp_nat_mul]
    simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum]
    congr 1
    have hJ : ((toNat j : ℕ) : ℂ) = ∑ ℓ : Fin n, ((j ℓ : ℕ) : ℂ) * 2 ^ (n - 1 - (ℓ : ℕ)) := by
      simp [CIRCUIT.toNat]
    rw [Nat.cast_mul, hJ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [exponent_term ℓ (toNat k)]

/-- `k/2^m` is an integer plus the binary fraction of the last `m` bits of `k`. -/
lemma toNat_div_eq (k : Qubits n) {m : ℕ} (hm : m ≤ n) :
    (toNat k : ℝ) / 2 ^ m =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ n - m ≤ (i : ℕ)),
        (k i : ℕ) * 2 ^ (n - 1 - (i : ℕ) - m) : ℕ) : ℝ) + binFrac k m := by
  unfold CIRCUIT.toNat
  rw [Nat.cast_sum, Finset.sum_div, binFrac, add_comm, Nat.cast_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => n - m ≤ (i : ℕ))]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : n - m ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
    have := i.isLt
    have h : (2 : ℝ) ^ (n - 1 - (i : ℕ)) * 2 ^ ((i : ℕ) + 1 - (n - m)) = 2 ^ m := by
      rw [← pow_add]
      congr 1
      omega
    push_cast
    rw [← h]
    field_simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : ¬ n - m ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
    have h : (2 : ℝ) ^ (n - 1 - (i : ℕ)) = 2 ^ (n - 1 - (i : ℕ) - m) * 2 ^ m := by
      rw [← pow_add]
      congr 1
      omega
    push_cast
    rw [h]
    field_simp

/-- **de Wolf §4.5**: `e^{2πik/2^m} = e^{2πi 0.k_{n-m+1}⋯k_n}` for `m ≤ n`: "the `n - m` most
significant bits of `k` don't matter for this value, because `e^{2πim} = 1` if `m` is an
integer". -/
lemma exp_toNat_div (k : Qubits n) {m : ℕ} (hm : m ≤ n) :
    Complex.exp (2 * Real.pi * Complex.I * (((toNat k : ℝ) / 2 ^ m : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((binFrac k m : ℝ) : ℂ)) := by
  rw [toNat_div_eq k hm, Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- The binary fraction of the last `m` bits reads only those bits. -/
lemma binFrac_congr {k k' : Qubits n} {m : ℕ} (h : ∀ i : Fin n, n - m ≤ (i : ℕ) → k' i = k i) :
    binFrac k' m = binFrac k m :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_filter.1 hi).2]

/-- **Block `product`**: `F_N|k⟩ = ⨂_{ℓ=1}^{n} (1/√2)(|0⟩ + e^{2πi 0.k_{n-ℓ+1}⋯k_n}|1⟩)`. -/
lemma act_qftOp_ket_binFrac (k : Qubits n) :
    act (qftOp n) (ket k) =
      prodState (fun ℓ : Fin n => qubitPhase (binFrac k ((ℓ : ℕ) + 1))) := by
  rw [act_qftOp_ket_prod]
  congr 1
  funext ℓ
  exact qubitPhase_congr (exp_toNat_div k (by have := ℓ.isLt; omega))

theorem product : Product := by
  intro n k
  refine ⟨act_qftOp_ket_prod k, act_qftOp_ket_binFrac k,
    fun ℓ => exp_toNat_div k (by have := ℓ.isLt; omega), fun k' ℓ h => ?_⟩
  have hm : (ℓ : ℕ) + 1 ≤ n := by have := ℓ.isLt; omega
  apply qubitPhase_congr
  rw [exp_toNat_div k' hm, exp_toNat_div k hm, binFrac_congr h]

end

end QCertBench.QFT
