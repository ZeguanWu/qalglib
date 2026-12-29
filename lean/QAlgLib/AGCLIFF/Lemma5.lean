import QAlgLib.AGCLIFF.Tableau

/-!
# AGCLIFF: AG04 Lemma 5 and the sentence before it

Item `AGCLIFF` (`items/AGCLIFF/ITEM.md`). AG04's proof (§VI, p. 9):

* Equal tableaus follow from equivalence ("Clearly"): the computational basis states are stabilizer
  states (`ket_isStabilizer`), so equivalent circuits have the same operator up to the global phase
  (`op_eq_of_equivalent`, which also gives the sentence before Lemma 5, `allStates`), and then the two
  operators conjugate every row alike.
* For the other direction, a unitary stabilizer circuit maps products of Pauli operators to products,
  and the rows of the standard initial tableau, `X_j` and `Z_j`, generate `𝒫ₙ`; so equal final
  tableaus mean that `V = U₂⁻¹ U₁` fixes every `X_j` and `Z_j` under conjugation (`fixed_of_tableau`).
  AG04 ends with "the lemma follows". The step it leaves out, that such a `V` is a global phase, is
  item `PAULI`'s `exists_scalar_of_fixed` (through `fixed_all`, the same argument on products of `X_j`
  and `Z_j`, and the Pauli basis): `exists_phase_of_tableau`.
-/

namespace QAlgLib.AGCLIFF

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.STABSIM (Tableau Row RowIdx initTableau)

noncomputable section

variable {n : ℕ}

/-! ## Computational basis states are stabilizer states -/

/-- The string of `X`s on the wires where `x` is `1`. -/
def xString (x : Qubits n) : PauliIndex n := fun j => if x j = 1 then 1 else 0

lemma xString_entry (b c : Fin 2) :
    pauliMat (if b = 1 then 1 else 0) c 0 = if c = b then 1 else 0 := by
  fin_cases b <;> fin_cases c <;> simp [pauliMat, pauliXMat]

/-- `X^x |0ⁿ⟩ = |x⟩`. -/
lemma act_xString (x : Qubits n) : act (pauliString (xString x)) (ketZero n) = ket x := by
  ext z
  rw [ketZero, act_ket]
  show pauliString (xString x) z (fun _ => 0) = ket x z
  rw [ket_apply]
  simp only [pauliString, Matrix.of_apply, xString, xString_entry]
  rw [Finset.prod_boole]
  simp [funext_iff]

/-- The Pauli group lies in the Clifford group. -/
lemma pauliGroup_le_cliffordGroup : pauliGroup n ≤ cliffordGroup n :=
  Subgroup.le_normalizer

/-- **Computational basis states are stabilizer states** (AG04 Theorem 1, (iii) to (ii), item
`PAULI`): `|x⟩ = X^x |0ⁿ⟩` has as many Pauli stabilizers as `|0ⁿ⟩`, that is `2ⁿ`. -/
lemma ket_isStabilizer (x : Qubits n) : IsStabilizerRunState (ket x) := by
  have hcard : Nat.card (pauliStabilizer (ket x)) = 2 ^ n := by
    refine le_antisymm (card_stab_le (norm_ket x)) ?_
    have h0 := (measRun_card (MeasRun.init (n := n))).2
    rw [← h0, ← act_xString x]
    exact card_le_conj (pauliGroup_le_cliffordGroup (pU_mem (xString x))) (ketZero n)
  exact ((stabilizerTheorem n (ket x) (norm_ket x)).out 3 2).1 hcard

/-! ## Lemma 5 -/

/-- **Equivalent circuits have the same operator up to the global phase**: the computational basis
states are stabilizer states. -/
lemma op_eq_of_equivalent {C₁ C₂ : Circuit CliffordGate n} (h : Equivalent C₁ C₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cliffordOp C₁ = c • cliffordOp C₂ := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  ext x y
  have h1 := congrArg (fun v : State n => v x) (h (ket y) (ket_isStabilizer y))
  simpa [act_ket] using h1

/-- Conjugation by `c • U` with `|c| = 1` is conjugation by `U`. -/
lemma conj_smul_phase {c : ℂ} (hc : ‖c‖ = 1) (U A : Op n) :
    (c • U) * A * (c • U)ᴴ = U * A * Uᴴ := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hcc, one_smul]

/-- **Equal final tableaus**: `V = U₂⁻¹ U₁` fixes every `X_j` and `Z_j` under conjugation. -/
lemma fixed_of_tableau {C₁ C₂ : Circuit CliffordGate n} (h : finalTableau C₁ = finalTableau C₂) :
    Fixed ((uC C₂)⁻¹ * uC C₁) n := by
  have hrows := (finalTableau_eq_iff C₁ C₂).1 h
  have key : ∀ A : Op n, cliffordOp C₁ * A * (cliffordOp C₁)ᴴ = cliffordOp C₂ * A * (cliffordOp C₂)ᴴ →
      (((uC C₂)⁻¹ * uC C₁ : UOp n) : Op n) * A * (((uC C₂)⁻¹ * uC C₁ : UOp n) : Op n)ᴴ = A := by
    intro A hA
    have h2 : (cliffordOp C₂)ᴴ * cliffordOp C₂ = 1 := uOp_conjTranspose_mul (uC C₂)
    rw [coe_uMul, coe_uInv, coe_uC, coe_uC, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (cliffordOp C₂)ᴴ * cliffordOp C₁ * A * ((cliffordOp C₁)ᴴ * cliffordOp C₂)
        = (cliffordOp C₂)ᴴ * (cliffordOp C₁ * A * (cliffordOp C₁)ᴴ) * cliffordOp C₂ := by
          simp only [Matrix.mul_assoc]
      _ = (cliffordOp C₂)ᴴ * (cliffordOp C₂ * A * (cliffordOp C₂)ᴴ) * cliffordOp C₂ := by rw [hA]
      _ = ((cliffordOp C₂)ᴴ * cliffordOp C₂) * A * ((cliffordOp C₂)ᴴ * cliffordOp C₂) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [h2, one_mul, mul_one]
  intro j _
  refine ⟨key _ ?_, key _ ?_⟩
  · have h1 := hrows (.inr j)
    rwa [initTableau_op_inr] at h1
  · have h1 := hrows (.inl j)
    rwa [initTableau_op_inl] at h1

/-- **Equal final tableaus give the same operator up to a global phase** (the step after AG04's
"the lemma follows"; item `PAULI`'s `exists_scalar_of_fixed`). -/
lemma exists_phase_of_tableau {C₁ C₂ : Circuit CliffordGate n}
    (h : finalTableau C₁ = finalTableau C₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cliffordOp C₁ = c • cliffordOp C₂ := by
  obtain ⟨c, hc, hV⟩ := exists_scalar_of_fixed (fixed_of_tableau h)
  refine ⟨c, hc, ?_⟩
  have h2 : cliffordOp C₂ * (cliffordOp C₂)ᴴ = 1 := uOp_mul_conjTranspose (uC C₂)
  rw [coe_uMul, coe_uInv, coe_uC, coe_uC] at hV
  calc cliffordOp C₁ = cliffordOp C₂ * ((cliffordOp C₂)ᴴ * cliffordOp C₁) := by
        rw [← Matrix.mul_assoc, h2, one_mul]
    _ = c • cliffordOp C₂ := by rw [hV, mul_smul_comm, mul_one]

/-- **AG04 Lemma 5**, read with equivalence up to one global phase (`ITEM.md`, R2). -/
theorem lemma5 : Lemma5 := by
  intro n C₁ C₂
  constructor
  · intro h
    obtain ⟨c, hc, hop⟩ := op_eq_of_equivalent h
    refine (finalTableau_eq_iff C₁ C₂).2 fun k => ?_
    rw [hop, conj_smul_phase hc]
  · intro h
    obtain ⟨c, hc, hop⟩ := exists_phase_of_tableau h
    exact ⟨c, hc, fun ψ _ => by rw [hop, act_smul_apply]⟩

/-- **AG04 §VI, the sentence before Lemma 5**: equivalent circuits act alike on all states, up to
one global phase. -/
theorem allStates : AllStates := by
  intro n C₁ C₂ h
  obtain ⟨c, hc, hop⟩ := op_eq_of_equivalent h
  exact ⟨c, hc, fun ψ => by rw [hop, act_smul_apply]⟩

end

end QAlgLib.AGCLIFF
