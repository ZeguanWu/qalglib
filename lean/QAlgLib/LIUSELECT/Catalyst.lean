import QAlgLib.LIUSELECT.Statement

/-!
# LIUSELECT, part 1: the catalyst (proof)

The two claims on the catalyst state (Liu26 pp. 10 and 18): phase kickback (`kickback`) and the
product form (`catalystProduct`). Also the action of `addMod` on basis states, which the circuits
of `Core.lean` use, and the phases `phz B a = e^{2πia/2^{B+1}}` with their rules.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## The phases `e^{2πia/2^{B+1}}` -/

/-- The phase `e^{2πia/2^{B+1}}` that adding `a` to the catalyst register produces. -/
def phz (B : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 2 ^ (B + 1))

lemma phz_add (B : ℕ) (a b : ℤ) : phz B (a + b) = phz B a * phz B b := by
  unfold phz
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phz_zero (B : ℕ) : phz B 0 = 1 := by
  simp [phz]

lemma phz_mul_period (B : ℕ) (m : ℤ) : phz B (2 ^ (B + 1) * m) = 1 := by
  unfold phz
  have h2 : (2 : ℂ) ^ (B + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : 2 * (Real.pi : ℂ) * Complex.I * (((2 ^ (B + 1) * m : ℤ)) : ℂ) / 2 ^ (B + 1) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

lemma phz_emod (B : ℕ) (a : ℤ) : phz B (a % 2 ^ (B + 1)) = phz B a := by
  conv_rhs => rw [← Int.emod_add_ediv_mul a (2 ^ (B + 1)), mul_comm (a / 2 ^ (B + 1))]
  rw [phz_add, phz_mul_period, mul_one]

lemma phz_neg_mul (B : ℕ) (a : ℤ) : phz B (-a) * phz B a = 1 := by
  rw [← phz_add, neg_add_cancel, phz_zero]

lemma norm_phz (B : ℕ) (a : ℤ) : ‖phz B a‖ = 1 := by
  unfold phz
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / 2 ^ (B + 1) =
      ((2 * Real.pi * a / 2 ^ (B + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma phz_ne_zero (B : ℕ) (a : ℤ) : phz B a ≠ 0 :=
  Complex.exp_ne_zero _

lemma star_phz (B : ℕ) (a : ℤ) : star (phz B a) = phz B (-a) := by
  have h1 : star (phz B a) * phz B a = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_phz]
    norm_num
  have h2 := phz_neg_mul B a
  exact mul_right_cancel₀ (phz_ne_zero B a) (h1.trans h2.symm)

/-! ## Labels and integers -/

lemma toNat_lt {n : ℕ} (k : Qubits n) : toNat k < 2 ^ n := by
  rw [toNat_eq]
  exact (finFunctionFinEquiv (k ∘ Fin.rev)).isLt

lemma toNat_injective {n : ℕ} : Function.Injective (toNat (n := n)) := by
  intro x y h
  rw [toNat_eq, toNat_eq] at h
  have e := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  have := congrFun e (Fin.rev i)
  simpa using this

/-- The label of the integer `v mod 2^n` (first wire most significant). -/
def natLab (n v : ℕ) : Qubits n :=
  (finFunctionFinEquiv.symm ⟨v % 2 ^ n, Nat.mod_lt _ (by positivity)⟩) ∘ Fin.rev

lemma toNat_natLab (n v : ℕ) : toNat (natLab n v) = v % 2 ^ n := by
  rw [toNat_eq]
  have e : (natLab n v ∘ Fin.rev) =
      finFunctionFinEquiv.symm ⟨v % 2 ^ n, Nat.mod_lt _ (by positivity)⟩ := by
    funext i
    simp [natLab]
  rw [e, Equiv.apply_symm_apply]

/-- The label after adding `a` modulo `2^{B+1}`. -/
def addLab (B : ℕ) (a : ℤ) (k : Qubits (B + 1)) : Qubits (B + 1) :=
  natLab (B + 1) (((toNat k : ℤ) + a) % 2 ^ (B + 1)).toNat

lemma toNat_addLab (B : ℕ) (a : ℤ) (k : Qubits (B + 1)) :
    (toNat (addLab B a k) : ℤ) = ((toNat k : ℤ) + a) % 2 ^ (B + 1) := by
  have h0 : 0 ≤ ((toNat k : ℤ) + a) % 2 ^ (B + 1) := Int.emod_nonneg _ (by positivity)
  have h1 : ((toNat k : ℤ) + a) % 2 ^ (B + 1) < 2 ^ (B + 1) := Int.emod_lt_of_pos _ (by positivity)
  have h2 : (((toNat k : ℤ) + a) % 2 ^ (B + 1)).toNat < 2 ^ (B + 1) := by
    have : ((((toNat k : ℤ) + a) % 2 ^ (B + 1)).toNat : ℤ) < ((2 ^ (B + 1) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]
      push_cast
      exact h1
    exact_mod_cast this
  rw [addLab, toNat_natLab, Nat.mod_eq_of_lt h2, Int.toNat_of_nonneg h0]

/-- `z = (y + a) mod N` exactly when `y = (z − a) mod N`, for `0 ≤ y, z < N`. -/
lemma emod_swap {N z y a : ℤ} (hz : 0 ≤ z) (hz' : z < N) (hy : 0 ≤ y) (hy' : y < N) :
    z = (y + a) % N ↔ y = (z + -a) % N := by
  constructor
  · intro h
    rw [h, Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt hy hy']
  · intro h
    rw [h, Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt hz hz']

lemma addMod_apply_eq (B : ℕ) (a : ℤ) (z y : Qubits (B + 1)) :
    addMod B a z y = if y = addLab B (-a) z then 1 else 0 := by
  simp only [addMod, Matrix.of_apply]
  have hz0 : (0 : ℤ) ≤ toNat z := Int.natCast_nonneg _
  have hy0 : (0 : ℤ) ≤ toNat y := Int.natCast_nonneg _
  have hz1 : (toNat z : ℤ) < 2 ^ (B + 1) := by exact_mod_cast toNat_lt z
  have hy1 : (toNat y : ℤ) < 2 ^ (B + 1) := by exact_mod_cast toNat_lt y
  have key : (toNat z : ℤ) = ((toNat y : ℤ) + a) % 2 ^ (B + 1) ↔ y = addLab B (-a) z := by
    rw [emod_swap hz0 hz1 hy0 hy1]
    constructor
    · intro h
      apply toNat_injective
      have := toNat_addLab B (-a) z
      exact_mod_cast h.trans this.symm
    · intro h
      rw [h, toNat_addLab]
  by_cases h : y = addLab B (-a) z
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (key.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ (toNat z : ℤ) = ((toNat y : ℤ) + a) % 2 ^ (B + 1) := fun h' => h (key.1 h')
    simp only [h, h', ↓reduceIte]

lemma addLab_neg_addLab (B : ℕ) (a : ℤ) (k : Qubits (B + 1)) :
    addLab B (-a) (addLab B a k) = k := by
  apply toNat_injective
  have h := toNat_addLab B (-a) (addLab B a k)
  rw [toNat_addLab B a k, Int.emod_add_emod, add_neg_cancel_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast toNat_lt k)] at h
  exact_mod_cast h

lemma act_addMod_ket (B : ℕ) (a : ℤ) (k : Qubits (B + 1)) :
    act (addMod B a) (ket k) = ket (addLab B a k) := by
  rw [act_ket]
  ext z
  show addMod B a z k = ket (addLab B a k) z
  rw [addMod_apply_eq, ket_apply]
  by_cases h : z = addLab B a k
  · have h' : k = addLab B (-a) z := by rw [h, addLab_neg_addLab]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ k = addLab B (-a) z := by
      intro h'
      apply h
      have e := addLab_neg_addLab B (-a) z
      rw [neg_neg] at e
      rw [h', e]
    simp only [h, h', ↓reduceIte]

/-! ## The catalyst -/

/-- The normalization `2^{−(B+1)/2}`. -/
def cN (B : ℕ) : ℂ := ((Real.sqrt (2 ^ (B + 1)) : ℝ) : ℂ)⁻¹

lemma sum_smul_ket_apply {n : ℕ} (c : Qubits n → ℂ) (y : Qubits n) :
    (∑ x, c x • ket x : State n) y = c y := by
  simp [ket_apply]

lemma eq_sum_ket {n : ℕ} (φ : State n) : φ = ∑ x : Qubits n, φ x • ket x := by
  ext y
  simp [ket_apply]

lemma catalyst_apply' (B : ℕ) (k : Qubits (B + 1)) :
    catalyst B k = cN B * phz B (-(toNat k : ℤ)) := by
  rw [catalyst, PiLp.smul_apply, sum_smul_ket_apply, smul_eq_mul, cN, phz]
  congr 2
  push_cast
  ring

/-- **Phase kickback** (Liu26 p. 18). -/
theorem kickback : Kickback := by
  intro B a
  ext z
  rw [act_apply]
  simp only [addMod_apply_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [PiLp.smul_apply, smul_eq_mul, catalyst_apply', catalyst_apply']
  have h0 : (0 : ℤ) ≤ ((toNat z : ℤ) + -a) % 2 ^ (B + 1) := Int.emod_nonneg _ (by positivity)
  have e : phz B (-(toNat (addLab B (-a) z) : ℤ)) = phz B a * phz B (-(toNat z : ℤ)) := by
    rw [toNat_addLab, ← phz_add]
    have : -(((toNat z : ℤ) + -a) % 2 ^ (B + 1)) =
        (a + -(toNat z : ℤ)) + 2 ^ (B + 1) * (((toNat z : ℤ) + -a) / 2 ^ (B + 1)) := by
      have := Int.emod_add_ediv_mul ((toNat z : ℤ) + -a) (2 ^ (B + 1))
      linarith
    rw [this, phz_add, phz_mul_period, mul_one]
  rw [e]
  have : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 2 ^ (B + 1)) = phz B a := rfl
  rw [this]
  ring

lemma sqrt_two_pow (n : ℕ) : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by norm_num)]

/-- **The product form** (Liu26 p. 10). -/
theorem catalystProduct : CatalystProduct := by
  intro B k
  rw [catalyst_apply']
  unfold factorAmp
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [cN, sqrt_two_pow, Complex.ofReal_pow, inv_pow]
  · have hf : ∀ i : Fin (B + 1),
        (if k i = 1 then Complex.exp (-(2 * Real.pi * Complex.I / 2 ^ ((i : ℕ) + 1))) else 1) =
          Complex.exp (((k i : ℕ) : ℂ) * (-(2 * Real.pi * Complex.I / 2 ^ ((i : ℕ) + 1)))) := by
      intro i
      rcases Fin.exists_fin_two.mp ⟨k i, rfl⟩ with h | h <;> simp [h]
    rw [Finset.prod_congr rfl fun i _ => hf i, ← Complex.exp_sum, phz]
    congr 1
    have ht : (CIRCUIT.toNat k : ℂ) = ∑ i : Fin (B + 1), ((k i : ℕ) : ℂ) * 2 ^ (B - (i : ℕ)) := by
      unfold CIRCUIT.toNat
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
    have hs : (CIRCUIT.toNat k : ℂ) / 2 ^ (B + 1) =
        ∑ i : Fin (B + 1), ((k i : ℕ) : ℂ) / 2 ^ ((i : ℕ) + 1) := by
      rw [ht, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) ≤ B := Nat.lt_succ_iff.mp i.isLt
      have hp : (2 : ℂ) ^ (B + 1) = 2 ^ (B - (i : ℕ)) * 2 ^ ((i : ℕ) + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have h2 : (2 : ℂ) ^ (B - (i : ℕ)) ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [hp, mul_comm ((k i : ℕ) : ℂ), mul_div_mul_left _ _ h2]
    have key : 2 * (Real.pi : ℂ) * Complex.I * (-(CIRCUIT.toNat k : ℂ)) / 2 ^ (B + 1) =
        ∑ i : Fin (B + 1), ((k i : ℕ) : ℂ) * -(2 * Real.pi * Complex.I / 2 ^ ((i : ℕ) + 1)) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(CIRCUIT.toNat k : ℂ)) / 2 ^ (B + 1) =
          -(2 * Real.pi * Complex.I) * ((CIRCUIT.toNat k : ℂ) / 2 ^ (B + 1)) by ring, hs,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    push_cast
    linear_combination key

end

end QAlgLib.LIUSELECT
