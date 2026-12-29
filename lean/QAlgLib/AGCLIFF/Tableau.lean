import QAlgLib.AGCLIFF.Statement
import QAlgLib.STABSIM.Main
import QAlgLib.PAULI.Main

/-!
# AGCLIFF: the rows of the final tableau

Item `AGCLIFF` (`items/AGCLIFF/ITEM.md`). The final tableau of a unitary stabilizer circuit `C` is the
tableau that AG04's algorithm (item `STABSIM`'s `simulate`) leaves after the gates of `C`. Here:

* `finalTableau_op`: each of its rows is the row of the standard initial tableau conjugated by the
  operator of `C`, `U R U†`. By induction on the circuit, from item `STABSIM`'s `gateUpdates` (AG04's
  gate procedures replace every row `R` by `U R U†`).
* `initTableau_op_inl`, `initTableau_op_inr`: the rows of the standard initial tableau are `X_j`
  (destabilizers) and `Z_j` (stabilizers), item `STABSIM`'s `initialTableau`.
* `Row.op_injective`: the operator `±P_1 ⋯ P_n` of a row fixes its `2n + 1` bits.
* `finalTableau_eq_iff`: two final tableaus are equal if and only if the two circuits conjugate every
  row of the standard initial tableau alike.
-/

namespace QAlgLib.AGCLIFF

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.STABSIM (Tableau Row RowIdx Machine StabInstr simulate initMachine initTableau)

noncomputable section

variable {n : ℕ}

/-- The rows after the gates of `C`, from any state of the algorithm: each row `R` becomes
`U_C R U_C†`. -/
lemma simulate_gates_op (C : Circuit CliffordGate n) (m : Machine n) (k : RowIdx n) :
    ((simulate (C.map StabInstr.gate) [] m).val.2.tab k).op =
      cliffordOp C * (m.tab k).op * (cliffordOp C)ᴴ := by
  induction C generalizing m with
  | nil =>
    show (m.tab k).op = Circuit.eval cliffordMat [] * (m.tab k).op * (Circuit.eval cliffordMat [])ᴴ
    rw [Circuit.eval_nil, conjTranspose_one, one_mul, mul_one]
  | cons i C ih =>
    rw [List.map_cons, STABSIM.simulate_gate, ih, STABSIM.gateUpdates]
    show cliffordOp C * (i.eval cliffordMat * (m.tab k).op * (i.eval cliffordMat)ᴴ) *
        (cliffordOp C)ᴴ =
      Circuit.eval cliffordMat (i :: C) * (m.tab k).op * (Circuit.eval cliffordMat (i :: C))ᴴ
    rw [Circuit.eval_cons, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **The rows of the final tableau**: row `k` of `finalTableau C` is `U_C R_k U_C†`, with `R_k` row
`k` of the standard initial tableau. -/
lemma finalTableau_op (C : Circuit CliffordGate n) (k : RowIdx n) :
    (finalTableau C k).op = cliffordOp C * (initTableau n k).op * (cliffordOp C)ᴴ :=
  simulate_gates_op C (initMachine n) k

/-- The destabilizer row `j` of the standard initial tableau is `X_j`. -/
lemma initTableau_op_inl (j : Fin n) : (initTableau n (.inl j)).op = pauliString (xAt j) :=
  (STABSIM.initialTableau n j).2

/-- The stabilizer row `j` of the standard initial tableau is `Z_j`. -/
lemma initTableau_op_inr (j : Fin n) : (initTableau n (.inr j)).op = pauliString (zAt j) :=
  (STABSIM.initialTableau n j).1

/-- The sign `(-1)^r` of a row as a power of `i`. -/
lemma neg_one_pow_val_eq (r : ZMod 2) :
    (-1 : ℂ) ^ r.val = Complex.I ^ (((⟨2 * r.val, by have := ZMod.val_lt r; omega⟩ : Fin 4)) : ℕ) :=
  STABSIM.neg_one_pow_eq_I_pow r.val

/-- **A row's operator fixes its bits**: `±P_1 ⋯ P_n` determines `x`, `z` and `r`. -/
lemma Row.op_injective {R S : Row n} (h : R.op = S.op) : R = S := by
  rw [STABSIM.Row.op_eq, STABSIM.Row.op_eq, neg_one_pow_val_eq, neg_one_pow_val_eq] at h
  obtain ⟨hk, hl⟩ := smul_pauliString_inj h
  have hr : R.r = S.r := by
    have h2 : 2 * R.r.val = 2 * S.r.val := congrArg Fin.val hk
    exact ZMod.val_injective _ (by omega)
  have hxz : ∀ j, R.x j = S.x j ∧ R.z j = S.z j := fun j =>
    STABSIM.pauliLabel_inj (congrFun hl j)
  obtain ⟨Rx, Rz, Rr⟩ := R
  obtain ⟨Sx, Sz, Sr⟩ := S
  simp only at hr hxz
  have hx : Rx = Sx := funext fun j => (hxz j).1
  have hz : Rz = Sz := funext fun j => (hxz j).2
  rw [hx, hz, hr]

/-- **Equal final tableaus** are the same as equal conjugated rows of the standard initial
tableau. -/
lemma finalTableau_eq_iff (C₁ C₂ : Circuit CliffordGate n) :
    finalTableau C₁ = finalTableau C₂ ↔
      ∀ k : RowIdx n, cliffordOp C₁ * (initTableau n k).op * (cliffordOp C₁)ᴴ =
        cliffordOp C₂ * (initTableau n k).op * (cliffordOp C₂)ᴴ := by
  constructor
  · intro h k
    rw [← finalTableau_op, ← finalTableau_op, h]
  · intro h
    funext k
    exact Row.op_injective (by rw [finalTableau_op, finalTableau_op, h k])

end

end QAlgLib.AGCLIFF
