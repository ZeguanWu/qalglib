import QCertBench.BELINCOMB.Main
import QCertBench.LCUEXACT.Sanity

/-!
# BELINCOMB: sanity checks

1. **The hypotheses can hold together, for every parameter range.** For every `m`, `b` with
   `m ≤ 2^b`, and `y ≠ 0`, the amplitudes `c_x = √(|y_x|/‖y‖₁)` and `d_x = c_x y_x/|y_x|` give a
   `(β, b, β − ‖y‖₁)`-state-preparation-pair for each `β ≥ ‖y‖₁`, exact when `β = ‖y‖₁`
   (`exists_pair`). Any unitary `V` on `a + s` qubits is an `(α, a, 0)`-block-encoding of
   `α` times its block, and the identity is an `(α, a, ε₂)`-block-encoding of `(α + ε₂)I`, so all
   hypotheses of `Lemma52` hold (`hyps_hold`, `hyps_hold_of_unitaries`).
2. **Item `LCUEXACT` is the special case** `P_L = P_R = A`, `y = a`, `β = ‖a‖₁`
   (`pair_of_prepare`), and for `a = (1, 1)` the Hadamard gate gives an exact pair
   (`hadamard_pair`).
3. **The printed error is false** (issue BE-4): `printed_bound_false`, for each `0 < α < 1`. It holds
   for `α ≥ 1`, as a consequence of `lemma52` (`printed_bound_of_one_le`). The corrected `βε₂` cannot
   be lowered in the same example (`corrected_bound_tight`).
4. **`lemma52` contains item `LCUEXACT`'s block-encoding** (`lcu_instance`), as LCUEXACT's record
   says: `P_L = P_R` a PREPARE, `α = 1`, no ancilla in the `U_j`, all errors `0`.
-/

namespace QCertBench.BELINCOMB

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {m b a s : ℕ}

/-! ## 1. The hypotheses hold together -/

/-- Every unit vector is `P|0⟩` for a unitary `P`. -/
theorem exists_unitary_ket (v : State b) (hv : ‖v‖ = 1) :
    ∃ P : Op b, P ∈ unitaryGroup (Qubits b) ℂ ∧ act P (ket 0) = v := by
  have hv' : Orthonormal ℂ (({0} : Set (Qubits b)).domRestrict fun _ => v) := by
    refine ⟨fun _ => hv, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)) hij
  obtain ⟨B, hB⟩ := hv'.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Qubits b) ℂ).toBasis.toMatrix B,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, ?_⟩
  rw [act_ket, ← hB 0 rfl]
  ext x
  simp [Module.Basis.toMatrix_apply]

/-- `P_R`'s state in `exists_pair`: `d_x = c_x y_x/|y_x|`, with `c_x` PREPARE's amplitude for the
weights `|y_x|`. -/
def phasedState (b : ℕ) (y : Fin m → ℂ) : State b :=
  WithLp.toLp 2 fun x =>
    if h : toNat x < m then
      prepState b (fun j => ‖y j‖) x * (y ⟨toNat x, h⟩ / (‖y ⟨toNat x, h⟩‖ : ℂ))
    else 0

lemma phasedState_apply (y : Fin m → ℂ) (x : Qubits b) :
    phasedState b y x =
      if h : toNat x < m then
        prepState b (fun j => ‖y j‖) x * (y ⟨toNat x, h⟩ / (‖y ⟨toNat x, h⟩‖ : ℂ))
      else 0 :=
  rfl

lemma norm_div_norm_self (z : ℂ) (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

lemma prepState_apply_eq_zero_of_norm (y : Fin m → ℂ) {x : Qubits b} (h : toNat x < m)
    (hy : y ⟨toNat x, h⟩ = 0) : prepState b (fun j => ‖y j‖) x = 0 := by
  rw [prepState_apply, dite_eq_left_of_eq_true (eq_true h)]
  simp [hy]

lemma norm_phasedState_apply (y : Fin m → ℂ) (x : Qubits b) :
    ‖phasedState b y x‖ = ‖prepState b (fun j => ‖y j‖) x‖ := by
  rw [phasedState_apply]
  split_ifs with h
  · by_cases hy : y ⟨toNat x, h⟩ = 0
    · rw [prepState_apply_eq_zero_of_norm y h hy]
      simp
    · rw [norm_mul, norm_div_norm_self _ hy, mul_one]
  · rw [prepState_eq_zero h, norm_zero]

lemma norm_phasedState (hm : m ≤ 2 ^ b) {y : Fin m → ℂ} (hy : y ≠ 0) : ‖phasedState b y‖ = 1 := by
  have ha0 : (fun j => ‖y j‖) ≠ 0 := fun h => hy (funext fun j => norm_eq_zero.1 (congrFun h j))
  have h := norm_prepState (b := b) hm (a := fun j => ‖y j‖) (fun j => norm_nonneg _) ha0
  rw [← h, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp_rw [norm_phasedState_apply]

lemma normOne_norm (y : Fin m → ℂ) : normOne (fun j => ‖y j‖) = ∑ j, ‖y j‖ :=
  normOne_eq_sum fun _ => norm_nonneg _

/-- For the amplitudes of `exists_pair`, `c_x^*d_x = y_x/‖y‖₁` on used labels. -/
lemma star_prepState_mul_phased (y : Fin m → ℂ) {x : Qubits b} (h : toNat x < m) :
    star (prepState b (fun j => ‖y j‖) x) * phasedState b y x =
      ((∑ j, ‖y j‖ : ℝ) : ℂ)⁻¹ * y ⟨toNat x, h⟩ := by
  rw [phasedState_apply, dite_eq_left_of_eq_true (eq_true h), ← mul_assoc,
    star_prepState_mul_self (a := fun j => ‖y j‖) (fun j => norm_nonneg _),
    dite_eq_left_of_eq_true (eq_true h), normOne_norm]
  by_cases hy : y ⟨toNat x, h⟩ = 0
  · simp [hy]
  · have hn : ((‖y ⟨toNat x, h⟩‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 hy
    push_cast
    field_simp

/-- **Definition 51 can hold**: for every `y ≠ 0`, `m ≤ 2^b` and `β ≥ ‖y‖₁` there is a
`(β, b, β − ‖y‖₁)`-state-preparation-pair for `y`; it is exact when `β = ‖y‖₁`. -/
theorem exists_pair (hm : m ≤ 2 ^ b) {y : Fin m → ℂ} (hy : y ≠ 0) {β : ℝ} (hβ : ∑ j, ‖y j‖ ≤ β) :
    ∃ PL PR : Op b, IsStatePrepPair β (β - ∑ j, ‖y j‖) y PL PR := by
  have ha0 : (fun j => ‖y j‖) ≠ 0 := fun h => hy (funext fun j => norm_eq_zero.1 (congrFun h j))
  have hN : 0 < ∑ j, ‖y j‖ := by
    rw [← normOne_norm]
    exact normOne_pos ha0
  obtain ⟨PL, hPL, hL⟩ := exists_prepare (b := b) hm (a := fun j => ‖y j‖)
    (fun j => norm_nonneg _) ha0
  obtain ⟨PR, hPR, hR⟩ := exists_unitary_ket _ (norm_phasedState (b := b) hm hy)
  refine ⟨PL, PR, hPL, hPR, hm, hβ, ?_, fun x hx => ?_⟩
  · have hx : ∀ x : Qubits b,
        (if h : toNat x < m then
          ‖(β : ℂ) * pairWeight PL PR x - y ⟨toNat x, h⟩‖ else 0) =
        if h : toNat x < m then (β / ∑ j, ‖y j‖ - 1) * ‖y ⟨toNat x, h⟩‖ else 0 := fun x => by
      split_ifs with h
      · rw [pairWeight, hL, hR, star_prepState_mul_phased y h]
        have hc : (β : ℂ) * (((∑ j, ‖y j‖ : ℝ) : ℂ)⁻¹ * y ⟨toNat x, h⟩) - y ⟨toNat x, h⟩ =
            ((β / ∑ j, ‖y j‖ - 1 : ℝ) : ℂ) * y ⟨toNat x, h⟩ := by
          push_cast
          ring
        rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
        rw [sub_nonneg, one_le_div hN]
        exact hβ
      · rfl
    rw [Finset.sum_congr rfl fun x _ => hx x,
      sum_labels hm (fun j => (β / ∑ j, ‖y j‖ - 1) * ‖y j‖), ← Finset.mul_sum]
    apply le_of_eq
    field_simp
  · have h : ¬ toNat x < m := not_lt.2 hx
    rw [pairWeight, hL, prepState_eq_zero h, star_zero, zero_mul]

/-- **The case `y = 0`.** With at least one index qubit, `P_L|0⟩ = |0…0⟩` and `P_R|0⟩ = |1…1⟩` have
`c_x^*d_x = 0` for every label, so they form an exact pair for `y = 0` and each `β ≥ 0`. -/
theorem exists_pair_zero (hb : 1 ≤ b) (hm : m ≤ 2 ^ b) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ PL PR : Op b, IsStatePrepPair β 0 (fun _ : Fin m => (0 : ℂ)) PL PR := by
  obtain ⟨PR, hPR, hR⟩ := exists_unitary_ket (ket (fun _ => 1 : Qubits b)) (norm_ket _)
  have hW : ∀ x : Qubits b, pairWeight (1 : Op b) PR x = 0 := fun x => by
    rw [pairWeight, act_one, one_apply_eq_self, hR, ket_apply, ket_apply]
    by_cases h0 : x = 0
    · have h1 : x ≠ fun _ => 1 := fun h =>
        zero_ne_one (congrFun (h0.symm.trans h) ⟨0, hb⟩)
      rw [ite_eq_right h1, mul_zero]
    · rw [ite_eq_right h0, star_zero, zero_mul]
  refine ⟨1, PR, one_mem _, hPR, hm, by simpa using hβ, ?_, fun x _ => hW x⟩
  refine (Finset.sum_eq_zero fun x _ => ?_).le
  split_ifs
  · rw [hW]
    simp
  · rfl

/-- A unitary is an `(α, a, 0)`-block-encoding of `α` times its block. -/
theorem isBlockEncoding_of_unitary {α : ℝ} (hα : 0 < α) {V : Op (a + s)}
    (hV : V ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    IsBlockEncoding α a 0 ((α : ℂ) • block V) V :=
  ⟨hV, hα, le_rfl, by rw [sub_self, norm_zero]⟩

/-- All hypotheses of `Lemma52` hold together, for every `m`, `b` with `m ≤ 2^b`, `a`, `s`, `α > 0`,
`ε₂ ≥ 0`, `y ≠ 0` and `β ≥ ‖y‖₁`. (`y ≠ 0` forces `β > 0`.) -/
theorem hyps_hold (hm : m ≤ 2 ^ b) (a s : ℕ) {α ε₂ β : ℝ} (hα : 0 < α) (hε : 0 ≤ ε₂)
    {y : Fin m → ℂ} (hy : y ≠ 0) (hβ : ∑ j, ‖y j‖ ≤ β) :
    0 < β ∧ ∃ (A : Fin m → Op s) (U : Fin m → Op (a + s)) (PL PR : Op b),
      IsStatePrepPair β (β - ∑ j, ‖y j‖) y PL PR ∧ ∀ j, IsBlockEncoding α a ε₂ (A j) (U j) := by
  have ha0 : (fun j => ‖y j‖) ≠ 0 := fun h => hy (funext fun j => norm_eq_zero.1 (congrFun h j))
  have hN : 0 < ∑ j, ‖y j‖ := by
    rw [← normOne_norm]
    exact normOne_pos ha0
  obtain ⟨PL, PR, h⟩ := exists_pair (b := b) hm hy hβ
  exact ⟨hN.trans_le hβ, fun _ => ((α + ε₂ : ℝ) : ℂ) • 1, fun _ => 1, PL, PR, h,
    fun _ => isBlockEncoding_one s a hα hε⟩

/-- The same with arbitrary unitaries `V_j` as the block-encodings, `ε₂ = 0`. -/
theorem hyps_hold_of_unitaries (hm : m ≤ 2 ^ b) {α β : ℝ} (hα : 0 < α) {y : Fin m → ℂ}
    (hy : y ≠ 0) (hβ : ∑ j, ‖y j‖ ≤ β) {V : Fin m → Op (a + s)}
    (hV : ∀ j, V j ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    ∃ PL PR : Op b, IsStatePrepPair β (β - ∑ j, ‖y j‖) y PL PR ∧
      ∀ j, IsBlockEncoding α a 0 ((α : ℂ) • block (V j)) (V j) := by
  obtain ⟨PL, PR, h⟩ := exists_pair (b := b) hm hy hβ
  exact ⟨PL, PR, h, fun j => isBlockEncoding_of_unitary hα (hV j)⟩

/-- `indexWires` is the first `b` wires, and `assocWires` keeps every wire's position. -/
theorem wires_val (i : Fin b) (j : Fin (b + (a + s))) :
    ((indexWires b a s i : Fin (b + a + s)) : ℕ) = i ∧
      ((assocWires b a s j : Fin (b + a + s)) : ℕ) = j :=
  ⟨rfl, rfl⟩

/-! ## 2. Item `LCUEXACT` as the special case -/

/-- A PREPARE `A` for weights `a_i ≥ 0` gives the exact pair `(A, A)` for `y = a`, `β = ‖a‖₁`:
`c_x^*d_x = a_x/‖a‖₁`. -/
theorem pair_of_prepare (hm : m ≤ 2 ^ b) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0)
    {A : Op b} (hA : A ∈ unitaryGroup (Qubits b) ℂ) (hAk : act A (ket 0) = prepState b c) :
    IsStatePrepPair (normOne c) 0 (fun j => (c j : ℂ)) A A := by
  have hN := normOne_pos hc0
  have hN' : ((normOne c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hW : ∀ x : Qubits b, pairWeight A A x =
      if h : toNat x < m then ((c ⟨toNat x, h⟩ / normOne c : ℝ) : ℂ) else 0 := fun x => by
    rw [pairWeight, hAk, star_prepState_mul_self hc]
  refine ⟨hA, hA, hm, ?_, ?_, fun x hx => ?_⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact le_rfl
  · refine (Finset.sum_eq_zero fun x _ => ?_).le
    split_ifs with h
    · rw [hW, dite_eq_left_of_eq_true (eq_true h), norm_eq_zero, sub_eq_zero]
      push_cast
      field_simp
    · rfl
  · rw [hW, dite_eq_right_of_eq_false (eq_false (not_lt.2 hx))]

/-- `lincomb` on real weights is LCUEXACT's `lcu`. -/
theorem lincomb_ofReal (c : Fin m → ℝ) (U : Fin m → Op s) :
    lincomb (fun j => (c j : ℂ)) U = lcu c U :=
  rfl

/-- For `y = (1, 1)` on one index qubit, `(H, H)` is an exact `(2, 1, 0)`-state-preparation-pair: the
addition of two block-encoded matrices. -/
theorem hadamard_pair :
    IsStatePrepPair (normOne (fun _ : Fin 2 => (1 : ℝ))) 0 (fun _ : Fin 2 => ((1 : ℝ) : ℂ))
      Gate.H.mat Gate.H.mat :=
  pair_of_prepare (by norm_num) (fun _ => zero_le_one)
    (fun h => one_ne_zero (congrFun h 0)) (gates_unitary 1 Gate.H).1 hadamard_prepare

/-! ## 3. The printed error is false -/

lemma isStatePrepPair_one :
    IsStatePrepPair (b := 0) 1 0 (fun _ : Fin 1 => (1 : ℂ)) (1 : Op 0) 1 := by
  have hW : ∀ x : Qubits 0, pairWeight (1 : Op 0) 1 x = 1 := fun x => by
    rw [pairWeight, act_one, one_apply_eq_self, ket_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp
  have ht : ∀ x : Qubits 0, toNat x = 0 := fun x => by
    rw [CIRCUIT.toNat]
    simp
  refine ⟨one_mem _, one_mem _, by norm_num, by simp, ?_, fun x hx => ?_⟩
  · refine (Finset.sum_eq_zero fun x _ => ?_).le
    rw [dite_eq_left_of_eq_true (eq_true (by rw [ht x]; exact one_pos)), hW]
    simp
  · rw [ht x] at hx
    exact absurd hx (by norm_num)

/-- **Issue BE-4: the error `αε₁ + αβε₂` printed in GSLW Lemma 52 is false for `α < 1`.** Take
`m = 1`, `b = 0`, `β = 1`, `y = 1`, `P_L = P_R = I`, `ε₁ = 0`, `U_1 = I`, `A_1 = (α + ε₂)I`. All the
hypotheses hold, and no unitary at all is an `(αβ, b + a, αε₁ + αβε₂)`-block-encoding of `A`, since
Definition 43 would give `‖A‖ ≤ α + αε₂ < α + ε₂ = ‖A‖`. So the printed claim fails for every way of
implementing the encoding, not only for `W̃`. At `α = 1/2` this is the library's counterexample. -/
theorem printed_bound_false (a s : ℕ) {α ε₂ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε₂) :
    IsStatePrepPair (b := 0) 1 0 (fun _ : Fin 1 => (1 : ℂ)) (1 : Op 0) 1 ∧
      (∀ _ : Fin 1, IsBlockEncoding α a ε₂ (((α + ε₂ : ℝ) : ℂ) • (1 : Op s)) (1 : Op (a + s))) ∧
      ∀ V : Op (0 + a + s), ¬ IsBlockEncoding (α * 1) (0 + a) (α * 0 + α * 1 * ε₂)
        (lincomb (fun _ : Fin 1 => (1 : ℂ)) fun _ => ((α + ε₂ : ℝ) : ℂ) • (1 : Op s)) V := by
  refine ⟨isStatePrepPair_one, fun _ => isBlockEncoding_one s a hα hε.le, fun V hV => ?_⟩
  have h := normBound _ _ _ _ _ _ hV
  have hA : lincomb (fun _ : Fin 1 => (1 : ℂ)) (fun _ => ((α + ε₂ : ℝ) : ℂ) • (1 : Op s)) =
      ((α + ε₂ : ℝ) : ℂ) • (1 : Op s) := by
    simp [lincomb]
  rw [hA, norm_bound_attained s hα hε.le] at h
  nlinarith

/-- The printed form follows from `lemma52` for `α ≥ 1`, where `βε₂ ≤ αβε₂`. -/
theorem printed_bound_of_one_le {α β ε₁ ε₂ : ℝ} {y : Fin m → ℂ} {A : Fin m → Op s}
    {U : Fin m → Op (a + s)} {PL PR : Op b} (hα : 1 ≤ α) (hβ : 0 < β) (hε : 0 ≤ ε₂)
    (hP : IsStatePrepPair β ε₁ y PL PR) (hE : ∀ j, IsBlockEncoding α a ε₂ (A j) (U j)) :
    IsBlockEncoding (α * β) (b + a) (α * ε₁ + α * β * ε₂) (lincomb y A)
      (encOp PL PR (select b U)) := by
  obtain ⟨hU, hαβ, h0, hn⟩ := lemma52 m b a s α β ε₁ ε₂ y A U PL PR (by linarith) hβ hε hP hE
  have hle : β * ε₂ ≤ α * β * ε₂ := by
    have : 0 ≤ (α - 1) * (β * ε₂) := mul_nonneg (by linarith) (mul_nonneg hβ.le hε)
    nlinarith
  exact ⟨hU, hαβ, by linarith, by linarith⟩

/-- In the example of `printed_bound_false`, every block-encoding of `A` with `αβ = α` has error at
least `ε₂ = αε₁ + βε₂`: the corrected bound is attained. -/
theorem corrected_bound_tight (a s : ℕ) {α ε₂ δ : ℝ} (hα : 0 < α) (hε : 0 ≤ ε₂)
    {V : Op (0 + a + s)}
    (hV : IsBlockEncoding (α * 1) (0 + a) δ
      (lincomb (fun _ : Fin 1 => (1 : ℂ)) fun _ => ((α + ε₂ : ℝ) : ℂ) • (1 : Op s)) V) :
    ε₂ ≤ δ := by
  have h := normBound _ _ _ _ _ _ hV
  have hA : lincomb (fun _ : Fin 1 => (1 : ℂ)) (fun _ => ((α + ε₂ : ℝ) : ℂ) • (1 : Op s)) =
      ((α + ε₂ : ℝ) : ℂ) • (1 : Op s) := by
    simp [lincomb]
  rw [hA, norm_bound_attained s hα hε] at h
  linarith

/-! ## 4. `lemma52` contains LCUEXACT's block-encoding -/

/-- For weights `c_i ≥ 0`, unitaries `V_i` and a PREPARE `P`, `lemma52` with `P_L = P_R = P`, `α = 1`,
`U_i = V_i` with no ancilla and all errors `0` gives an `(‖c‖₁, b, 0)`-block-encoding of
`∑_i c_i V_i`: LCUEXACT's claim 4, which it says GSLW Lemma 52 proves in a general form. -/
theorem lcu_instance (hm : m ≤ 2 ^ b) {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hc0 : c ≠ 0)
    {V : Fin m → Op s} (hV : ∀ i, V i ∈ unitaryGroup (Qubits s) ℂ) {P : Op b}
    (hP : P ∈ unitaryGroup (Qubits b) ℂ) (hPk : act P (ket 0) = prepState b c) :
    IsBlockEncoding (1 * normOne c) (b + 0) (1 * 0 + normOne c * 0) (lcu c V)
      (encOp P P (select b fun j => trivialEnc (V j))) :=
  lemma52 m b 0 s 1 (normOne c) 0 0 (fun j => (c j : ℂ)) V (fun j => trivialEnc (V j)) P P
    one_pos (normOne_pos hc0) le_rfl (pair_of_prepare hm hc hc0 hP hPk)
    fun j => trivial s (V j) (hV j)

end

end QCertBench.BELINCOMB
