import QCertBench.GRAPHSTATE.Basic
import QCertBench.PAULI.Conj

/-!
# GRAPHSTATE: `|+⟩` and the phase gate `U_ab`

The claims `PlusState` and `PhaseGate`: `|+⟩ = (|0⟩ + |1⟩)/√2` is a unit vector fixed by `σ_x`;
CIRCUIT's `ctrl (phase π)` is `diag(1, 1, 1, -1)` (from CIRCUIT's gate actions), placed on `a, b`
it is `U_ab`, and `U_ab = P^a_{z,+} + P^a_{z,-} σ_z^b` (HDERVB06 Eq. (22)); `U_ab` is a symmetric,
self-adjoint involution, and all of them commute (they are diagonal).
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG VLocal

noncomputable section

set_option linter.unusedSectionVars false

universe u

/-! ## `|+⟩` -/

theorem plus_eq : plus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0] + ket ![1]) := by
  ext x
  rw [qubits1_eq x]
  generalize x 0 = b
  fin_cases b <;> simp [plus_entry, ket_apply]

theorem norm_plus : ‖plus‖ = 1 :=
  norm_eq_one_of_entries (V := Fin 1) (ψ := plus) fun x => by
    rw [plus_entry, Fintype.card_fin, pow_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem act_X_plus : act (op1 pauliXMat) plus = plus := by
  have hX : op1 pauliXMat = vPauli (fun _ : Fin 1 => (1 : Fin 4)) := by
    ext x y
    rw [vPauli_apply, Fin.prod_univ_one]
    rfl
  have hp : plus = prodState fun _ : Fin 1 => plus := by
    ext x
    show plus x = ∏ a : Fin 1, plus ![x a]
    rw [Fin.prod_univ_one]
    rfl
  rw [hX, hp]
  exact vPauli_prodState_plus (V := Fin 1) fun _ => Or.inr rfl

theorem plusState : PlusState :=
  ⟨plus_eq, norm_plus, act_X_plus⟩

/-! ## CIRCUIT's controlled phase gate -/

lemma pair_eq_iff (p q r t : Fin 2) : (![p, q] : Fin 2 → Fin 2) = ![r, t] ↔ p = r ∧ q = t := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `ctrl (phase π)` on `|a b⟩`: the phase `-1` exactly for `a = b = 1` (CIRCUIT's gate actions). -/
lemma czMat_ket (a b : Fin 2) :
    act (Gate.ctrl (Gate.phase Real.pi)).mat (ket ![a, b]) =
      (if a = 1 ∧ b = 1 then (-1 : ℂ) else 1) • ket ![a, b] := by
  have hP := gate_actions.2.2.1 Real.pi
  rw [Complex.exp_pi_mul_I] at hP
  rw [vec2_eq_append, ← tensor_ket]
  show act (controlled (Gate.phase Real.pi).mat) _ = _
  rw [act_controlled_tensor]
  have hneg : ∀ u v : State 1, tensor u (-v) = -tensor u v := fun u v => by
    rw [← neg_one_smul ℂ v, tensor_smul_right, neg_one_smul]
  fin_cases a <;> fin_cases b
  · simp [act_one]
  · simp [act_one]
  · simp [hP.1]
  · simp [hP.2, hneg]

lemma czMat_apply (x y : Qubits 2) :
    (Gate.ctrl (Gate.phase Real.pi)).mat x y =
      if x = y then (if y = ![1, 1] then -1 else 1) else 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, y = ![a, b] := ⟨y 0, y 1, qubits2_eq y⟩
  have h := congrArg (fun v : State 2 => v x) (czMat_ket a b)
  simp only [act_ket, PiLp.toLp_apply, PiLp.smul_apply, ket_apply, smul_eq_mul] at h
  rw [h]
  simp only [pair_eq_iff]
  by_cases hx : x = ![a, b]
  · rw [ite_eq_left hx, ite_eq_left hx, mul_one]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

/-- **`ctrl (phase π) = diag(1, 1, 1, -1)`** (HDERVB06 p. 13; HEB04 Eq. (10)). -/
theorem czMat_eq : (Gate.ctrl (Gate.phase Real.pi)).mat =
    Matrix.diagonal (fun y => if y = ![1, 1] then -1 else 1) := by
  ext x y
  rw [czMat_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp [h]

/-! ## `U_ab` -/

section Vertex

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The diagonal of `U_ab`. -/
def czSign (a b : V) (x : VQubits V) : ℂ :=
  if x a = 1 ∧ x b = 1 then -1 else 1

lemma cz_eq_diag (a b : V) : cz a b = Matrix.diagonal (czSign a b) :=
  rfl

lemma czSign_mul_self (a b : V) (x : VQubits V) : czSign a b x * czSign a b x = 1 := by
  unfold czSign
  split_ifs <;> norm_num

lemma cz_mul_self (a b : V) : cz a b * cz a b = 1 := by
  rw [cz_eq_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun x => czSign_mul_self a b x)

lemma cz_conjTranspose (a b : V) : (cz a b)ᴴ = cz a b := by
  rw [cz_eq_diag, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  simp only [Pi.star_apply, czSign]
  split_ifs <;> simp

lemma cz_commute (a b c d : V) : Commute (cz a b) (cz c d) := by
  show cz a b * cz c d = cz c d * cz a b
  rw [cz_eq_diag, cz_eq_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun x => mul_comm _ _)

/-- **`U_ab` is CIRCUIT's `ctrl (phase π)` placed on `a, b`.** -/
theorem cz_eq_place (a b : V) (h : a ≠ b) :
    cz a b = place (sitePair a b h) (Gate.ctrl (Gate.phase Real.pi)).mat := by
  ext x y
  have hw : ∀ z : VQubits V, z ∘ (sitePair a b h) = ![z a, z b] := fun z => by
    funext i
    fin_cases i <;> rfl
  simp only [place, Matrix.of_apply, hw, czMat_apply, cz, Matrix.diagonal_apply, pair_eq_iff]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    split_ifs with h1 h2 h3 <;> try rfl
    all_goals
      exfalso
      apply hxy
      funext c
      by_cases hca : c = a
      · rw [hca]
        exact h2.1
      · by_cases hcb : c = b
        · rw [hcb]
          exact h2.2
        · refine h1 c fun i => ?_
          fin_cases i
          · exact Ne.symm hca
          · exact Ne.symm hcb

/-- **HDERVB06 Eq. (22)**: `U_ab = P^a_{z,+} + P^a_{z,-} σ_z^b`, `P_{z,±} = (1 ± σ_z)/2`. -/
theorem cz_eq_proj (a b : V) (_h : a ≠ b) :
    cz a b = onSite a ((1 / 2 : ℂ) • (1 + pauliZMat)) +
      onSite a ((1 / 2 : ℂ) • (1 - pauliZMat)) * onSite b pauliZMat := by
  have hp : ∀ i j : Fin 2, i ≠ j → ((1 / 2 : ℂ) • (1 + pauliZMat)) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pauliZMat]
  have hm : ∀ i j : Fin 2, i ≠ j → ((1 / 2 : ℂ) • (1 - pauliZMat)) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pauliZMat]
  rw [onSite_diag a hp, onSite_diag a hm, onSite_Z, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_add, cz_eq_diag]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  unfold czSign
  generalize x a = i
  generalize x b = j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat] <;> norm_num

end Vertex

theorem phaseGate : PhaseGate.{u} :=
  ⟨czMat_eq, fun _ _ _ =>
    ⟨cz_eq_place, cz_eq_proj, cz_comm, cz_mul_self, cz_conjTranspose, cz_commute,
      fun _ _ => rfl⟩⟩

end

end QCertBench.GRAPHSTATE
