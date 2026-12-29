import QAlgLib.AGCLIFF.Statement
import QAlgLib.PAULI.Conj

/-!
# AGCLIFF: sanity checks of the statement

The claims of `Statement` have no hypotheses, so these checks are about the definitions:

* `ketZero_isStabilizer`: stabilizer states exist (`|0ⁿ⟩`);
* `equivalent_refl`: every circuit is equivalent to itself, so `Equivalent` is not empty;
* `finalTableau_nil`: the empty circuit leaves AG04's standard initial tableau;
* `not_equivalent_H`: the empty circuit and one Hadamard gate on one qubit are not equivalent, so
  `Equivalent` does not hold for every pair;
* `printed_reading_false`: with the printed definition of equivalence (exact equality on every
  stabilizer state), Lemma 5 is false. The circuit `H, P, P, H, P, P, H, P, P, H, P, P` on one qubit
  has the operator `ZXZX = −I` and the final tableau of the empty circuit, but maps `|0⟩` to `−|0⟩`
  (`ITEM.md`, R2 and AGCLIFF-1). Its final tableau is computed by AG04's algorithm, with `decide`.
-/

namespace QAlgLib.AGCLIFF.Sanity

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI QAlgLib.AGCLIFF

noncomputable section

/-- `|0ⁿ⟩` is a stabilizer state. -/
theorem ketZero_isStabilizer (n : ℕ) : IsStabilizerRunState (ketZero n) :=
  ⟨ketZero n, MeasRun.init, 1, by simp, by simp⟩

/-- Every circuit is equivalent to itself. -/
theorem equivalent_refl {n : ℕ} (C : Circuit CliffordGate n) : Equivalent C C :=
  ⟨1, by simp, fun ψ _ => by simp⟩

/-- The empty circuit leaves AG04's standard initial tableau. -/
theorem finalTableau_nil (n : ℕ) :
    finalTableau ([] : Circuit CliffordGate n) = STABSIM.initTableau n :=
  rfl

/-! ## Circuits on one qubit -/

/-- On one qubit, `wire 0` places a gate on the only wire. -/
lemma wire_zero_eq : wire (0 : Fin 1) = Function.Embedding.refl (Fin 1) := by
  ext i
  exact congrArg Fin.val (Subsingleton.elim (0 : Fin 1) i)

lemma instr_eval_one (g : CliffordGate 1) :
    Instr.eval cliffordMat (⟨g, wire 0⟩ : Instr CliffordGate 1) = cliffordMat 1 g := by
  show embed (wire 0) (cliffordMat 1 g) = _
  rw [wire_zero_eq, embed_refl]

/-- Hadamard on the only wire. -/
def hI0 : Instr CliffordGate 1 := ⟨.H, wire 0⟩

/-- The phase gate on the only wire. -/
def pI0 : Instr CliffordGate 1 := ⟨.P, wire 0⟩

lemma hI0_eval : Instr.eval cliffordMat hI0 = op1 hadamardMat := instr_eval_one .H

lemma pI0_eval : Instr.eval cliffordMat pI0 = op1 !![1, 0; 0, Complex.I] := by
  rw [pI0, instr_eval_one, cliffordMat_P]

lemma act_ketZero_apply (U : Op 1) (x : Qubits 1) : act U (ketZero 1) x = U x (fun _ => 0) := by
  rw [ketZero, act_ket]

lemma sqrt2_inv_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
  have h : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 h)

/-- **Not every pair is equivalent**: the empty circuit and one Hadamard gate on one qubit. -/
theorem not_equivalent_H : ¬ Equivalent ([] : Circuit CliffordGate 1) [hI0] := by
  rintro ⟨c, hc, h⟩
  have h0 := congrArg (fun v : State 1 => v (fun _ => 1)) (h (ketZero 1) (ketZero_isStabilizer 1))
  simp only [cliffordOp, Circuit.eval_nil, Circuit.eval_cons, one_mul, hI0_eval] at h0
  rw [PiLp.smul_apply, act_ketZero_apply, act_ketZero_apply, Matrix.one_apply_ne (by
    intro h'; exact absurd (congrFun h' 0) (by decide))] at h0
  have h1 : op1 hadamardMat (fun _ => 1) (fun _ => 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp [op1, hadamardMat]
  rw [h1, smul_eq_mul] at h0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  exact mul_ne_zero hc0 sqrt2_inv_ne_zero h0.symm

/-! ## The printed reading is false -/

/-- `H, P, P, H`: the operator `H Z H = X`. -/
def xCirc : Circuit CliffordGate 1 := [hI0, pI0, pI0, hI0]

/-- `P, P`: the operator `Z`. -/
def zCirc : Circuit CliffordGate 1 := [pI0, pI0]

/-- `H, P, P, H, P, P, H, P, P, H, P, P`: the operator `ZXZX = −I`. -/
def minusI : Circuit CliffordGate 1 := xCirc ++ zCirc ++ xCirc ++ zCirc

lemma p_sq : (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, Complex.I] =
    !![1, 0; 0, -1] := by
  simp

lemma sqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma h_z_h : hadamardMat * !![1, 0; 0, -1] * hadamardMat = !![0, 1; 1, 0] := by
  have h := sqrt2_inv_sq
  simp only [hadamardMat, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linear_combination 2 * h

lemma z_x_z_x : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] *
    (!![1, 0; 0, -1] * !![0, 1; 1, 0]) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma cliffordOp_zCirc : cliffordOp zCirc = op1 !![1, 0; 0, -1] := by
  simp only [cliffordOp, zCirc, Circuit.eval_cons, Circuit.eval_nil, one_mul, pI0_eval]
  rw [← op1_mul, p_sq]

lemma cliffordOp_xCirc : cliffordOp xCirc = op1 !![0, 1; 1, 0] := by
  simp only [cliffordOp, xCirc, Circuit.eval_cons, Circuit.eval_nil, one_mul, pI0_eval, hI0_eval]
  rw [← op1_mul, ← op1_mul, ← op1_mul, ← h_z_h, ← p_sq]
  simp only [Matrix.mul_assoc]

lemma cliffordOp_minusI : cliffordOp minusI = -1 := by
  have hZ := cliffordOp_zCirc
  have hX := cliffordOp_xCirc
  simp only [cliffordOp] at hZ hX ⊢
  rw [minusI, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, hZ, hX,
    ← op1_mul, ← op1_mul, ← op1_mul, ← Matrix.mul_assoc, z_x_z_x,
    show (-1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp,
    ← op1_smul, op1_one, neg_one_smul]

/-- **The printed definition of equivalence makes Lemma 5 false** (`ITEM.md`, R2, AGCLIFF-1): the
circuit `minusI` and the empty circuit have the same final tableau, but they do not give the same
state on the stabilizer state `|0⟩`: `minusI` maps it to `−|0⟩`. -/
theorem printed_reading_false :
    finalTableau minusI = finalTableau ([] : Circuit CliffordGate 1) ∧
      ¬ ∀ ψ : State 1, IsStabilizerRunState ψ →
        act (cliffordOp minusI) ψ = act (cliffordOp ([] : Circuit CliffordGate 1)) ψ := by
  refine ⟨by decide, ?_⟩
  intro h
  have h0 := h (ketZero 1) (ketZero_isStabilizer 1)
  rw [cliffordOp_minusI] at h0
  have h1 := congrArg (fun v : State 1 => v (fun _ => 0)) h0
  simp only [act_ketZero_apply, Circuit.eval_nil, Matrix.neg_apply, Matrix.one_apply_eq] at h1
  norm_num at h1

end

end QAlgLib.AGCLIFF.Sanity
