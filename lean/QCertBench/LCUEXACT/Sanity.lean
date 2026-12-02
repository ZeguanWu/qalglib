import QCertBench.LCUEXACT.Main
import QCertBench.CIRCUIT.Gates

/-!
# LCUEXACT: sanity checks

1. **The hypotheses can hold together, for every parameter range.** For every `m ≥ 1`, every
   `b` with `m ≤ 2^b` and every `s`: any weights `a_i ≥ 0`, not all `0`, have a PREPARE unitary
   (`exists_prepare`), so `LCULemma`'s hypotheses hold with any unitaries `U_i`
   (`hyps_hold`). The weights force `m ≥ 1`.
2. **`⌈log₂ m⌉`.** `Nat.clog 2 m = ⌈log₂ m⌉` (`clog_eq_ceil_logb`), and it is the least `b` with
   `m ≤ 2^b` (`clog_le_iff`).
3. **The case `m = 1`.** `⌈log₂ 1⌉ = 0`: no index qubit. PREPARE's state is `|0⟩` for every `b`
   (`prepState_one`), so `A = I` is a PREPARE, and `LogAncilla`'s hypotheses hold (`m_one`).
4. **A nontrivial instance.** For `m = 2` on one index qubit with `a = (1, 1)`, the Hadamard gate
   is a PREPARE (`hadamard_prepare`), and SELECT for `(U_0, U_1) = (I, U)` is item `CIRCUIT`'s
   controlled `U` (`select_two`): the block's "SELECT is a multiply-controlled operation on the
   index register" in its one-qubit case.
5. **The padding reading.** Only SELECT's entries on used labels matter: any `V` that agrees
   with `select b U` there has the same block (`block_eq_of_agree`), so padding SELECT with `I`
   on the unused labels (GSLW Lemma 52's `W`) is not a restriction.
6. **LC16 Eq. (8)**, `‖L‖ ≤ ‖a‖₁`, follows from the block-encoding and item `BLOCKENC`'s norm
   bound (`norm_lcu_le`). It is not part of LC16 Lemma 5 and not in the statement.
-/

namespace QCertBench.LCUEXACT

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {m b s : ℕ}

/-! ## 1. The hypotheses hold together -/

/-- Every unit vector, here PREPARE's state, is `A|0⟩` for a unitary `A`: complete it to an
orthonormal basis and take the basis vectors as the columns of `A`. -/
theorem exists_prepare (hm : m ≤ 2 ^ b) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (ha0 : a ≠ 0) :
    ∃ A : Op b, A ∈ unitaryGroup (Qubits b) ℂ ∧ act A (ket 0) = prepState b a := by
  have hv : Orthonormal ℂ (({0} : Set (Qubits b)).domRestrict fun _ => prepState b a) := by
    refine ⟨fun _ => norm_prepState hm ha ha0, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)) hij
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Qubits b) ℂ).toBasis.toMatrix B,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, ?_⟩
  rw [act_ket, ← hB 0 rfl]
  ext x
  simp [Module.Basis.toMatrix_apply]

/-- `LCULemma`'s hypotheses hold together for every `m ≥ 1`, `b` with `m ≤ 2^b`, and `s`. -/
theorem hyps_hold (hm1 : 1 ≤ m) (hm : m ≤ 2 ^ b) :
    ∃ (a : Fin m → ℝ) (U : Fin m → Op s) (A : Op b),
      (∀ i, 0 ≤ a i) ∧ a ≠ 0 ∧ (∀ i, U i ∈ unitaryGroup (Qubits s) ℂ) ∧
        A ∈ unitaryGroup (Qubits b) ℂ ∧ act A (ket 0) = prepState b a := by
  have ha0 : (fun _ => 1 : Fin m → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hm1⟩)
  obtain ⟨A, hA, hAk⟩ := exists_prepare hm (fun _ => zero_le_one) ha0
  exact ⟨fun _ => 1, fun _ => 1, A, fun _ => zero_le_one, ha0, fun _ => one_mem _, hA, hAk⟩

/-! ## 2. `⌈log₂ m⌉` -/

theorem clog_eq_ceil_logb (m : ℕ) : (Nat.clog 2 m : ℤ) = ⌈Real.logb 2 m⌉ := by
  have h := Real.ceil_logb_natCast (b := 2) (r := (m : ℝ)) (Nat.cast_nonneg m)
  rw [Int.clog_natCast] at h
  rw [← h]
  norm_num

theorem clog_le_iff (m b : ℕ) : Nat.clog 2 m ≤ b ↔ m ≤ 2 ^ b :=
  Nat.clog_le_iff_le_pow (by norm_num)

/-! ## 3. The case `m = 1` -/

lemma toNat_zero : toNat (0 : Qubits b) = 0 := by
  rw [CIRCUIT.toNat]
  simp

lemma toNat_eq_zero_iff (x : Qubits b) : toNat x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ toNat_zero⟩
  exact (toNat_bijOn (n := b)).injOn (Set.mem_univ x) (Set.mem_univ 0) (h.trans toNat_zero.symm)

/-- For `m = 1`, PREPARE's state is `|0⟩`, on any number of index qubits. -/
theorem prepState_one {a : Fin 1 → ℝ} (ha : 0 < a 0) : prepState b a = ket 0 := by
  ext x
  rw [prepState_apply, ket_apply]
  by_cases hx : x = 0
  · subst hx
    have h0 : toNat (0 : Qubits b) < 1 := by rw [toNat_zero]; exact one_pos
    rw [dite_eq_left_of_eq_true (eq_true h0), ite_eq_left rfl]
    have hN : normOne a = a 0 := by
      rw [normOne, Fin.sum_univ_one, abs_of_pos ha]
    have hi : (⟨toNat (0 : Qubits b), h0⟩ : Fin 1) = 0 := Subsingleton.elim _ _
    rw [hi, hN, div_self ha.ne', Real.sqrt_one, Complex.ofReal_one]
  · have h1 : ¬ toNat x < 1 := fun h => hx ((toNat_eq_zero_iff x).1 (Nat.lt_one_iff.1 h))
    rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right hx]

/-- `m = 1`: `⌈log₂ 1⌉ = 0` index qubits, and `A = I` is a PREPARE, so `LogAncilla` gives an
`(a_1, 0, 0)`-block-encoding of `a_1 U_1`. -/
theorem m_one {a : Fin 1 → ℝ} (ha : 0 < a 0) :
    Nat.clog 2 1 = 0 ∧ (1 : Op (Nat.clog 2 1)) ∈ unitaryGroup (Qubits (Nat.clog 2 1)) ℂ ∧
      act (1 : Op (Nat.clog 2 1)) (ket 0) = prepState (Nat.clog 2 1) a := by
  refine ⟨Nat.clog_one_right 2, one_mem _, ?_⟩
  rw [act_one, prepState_one ha, one_apply_eq_self]

/-! ## 4. A nontrivial instance: one index qubit -/

/-- `normOne` of `a = (1, 1)` is `2`. -/
lemma normOne_one_one : normOne (fun _ : Fin 2 => (1 : ℝ)) = 2 := by
  rw [normOne, Fin.sum_univ_two, abs_one]
  norm_num

/-- For `a = (1, 1)`, the Hadamard gate is a PREPARE: `H|0⟩ = (|0⟩ + |1⟩)/√2`. -/
theorem hadamard_prepare : act Gate.H.mat (ket 0) = prepState 1 (fun _ : Fin 2 => (1 : ℝ)) := by
  rw [act_ket]
  ext x
  have hx : toNat x < 2 := toNat_lt x
  have hs : ((Real.sqrt (1 / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [one_div, Real.sqrt_inv, Complex.ofReal_inv]
  rw [prepState_apply, dite_eq_left_of_eq_true (eq_true hx), normOne_one_one, hs]
  simp only [Gate.mat, op1, hadamardMat, of_apply]
  generalize x 0 = c
  fin_cases c <;> simp

lemma toNat_qubit1 (c : Fin 2) : toNat (![c] : Qubits 1) = c := by
  rw [CIRCUIT.toNat]
  simp

/-- SELECT for `(U_0, U_1) = (I, U)` on one index qubit is the controlled `U` of item `CIRCUIT`,
`|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ U`. -/
theorem select_two (U : Op s) : select 1 ![1, U] = controlled U := by
  have h0 : selOp ![1, U] (![0] : Qubits 1) = 1 := by
    simp [selOp, toNat_qubit1]
  have h1 : selOp ![1, U] (![1] : Qubits 1) = U := by
    simp [selOp, toNat_qubit1]
  rw [select, controlled, ← qubit1Equiv.sum_comp, Fin.sum_univ_two, qubit1Equiv_apply,
    qubit1Equiv_apply, h0, h1]

/-! ## 5. The padding of SELECT does not matter -/

lemma prepState_eq_zero {a : Fin m → ℝ} {x : Qubits b} (hx : ¬ toNat x < m) :
    prepState b a x = 0 := by
  rw [prepState_apply, dite_eq_right_of_eq_false (eq_false hx)]

/-- Any `V` that agrees with SELECT on the used labels has the same block: what SELECT does on
the labels `toNat x ≥ m` is irrelevant, because PREPARE puts no amplitude there. -/
theorem block_eq_of_agree {a : Fin m → ℝ} {U : Fin m → Op s} {A : Op b}
    (hA : act A (ket 0) = prepState b a) {V : Op (b + s)}
    (hV : ∀ x x' y y', toNat x < m → toNat x' < m →
      V (Fin.append x y) (Fin.append x' y') = select b U (Fin.append x y) (Fin.append x' y')) :
    block (lcuOp A V) = block (lcuOp A (select b U)) := by
  rw [block_lcuOp, block_lcuOp, hA]
  ext y y'
  rw [ancIn_conj_apply, ancIn_conj_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx : toNat x < m
  · by_cases hx' : toNat x' < m
    · rw [hV x x' y y' hx hx']
    · rw [prepState_eq_zero hx', mul_zero, mul_zero]
  · rw [prepState_eq_zero hx, star_zero, zero_mul, zero_mul, zero_mul, zero_mul]

/-! ## 6. LC16 Eq. (8) -/

/-- `‖L‖ ≤ ‖a‖₁` (LC16 Eq. (8)), from the block-encoding and `BLOCKENC.normBound`. -/
theorem norm_lcu_le {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (ha0 : a ≠ 0) {U : Fin m → Op s}
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits s) ℂ) : ‖lcu a U‖ ≤ normOne a := by
  obtain ⟨A, hA, hAk⟩ := exists_prepare (Nat.le_pow_clog (by norm_num) m) ha ha0
  have h := normBound _ _ _ _ _ _ (logAncilla m s a U A ha ha0 hU hA hAk)
  linarith

end

end QCertBench.LCUEXACT
