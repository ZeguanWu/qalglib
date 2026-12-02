import QCertBench.AMPTRANS.Statement
import QCertBench.ADDERS.Basic
import QCertBench.QFT.Circuit

/-!
# AMPTRANS: the blocks of the comparator on basis states

* One-qubit operators on a wire (`act_embed_one`), hence the Hadamard, the outcome projection and
  `CZ` on basis states.
* The uncomputation of a logical-AND by measurement (Gidney Fig. 3, bottom): whatever the outcome,
  it resets the AND qubit with the factor `1/√2`, provided that qubit holds the AND of the controls
  (`act_andUncompute`).
* The two halves of Gidney's Fig. 2 (`act_blockUp`, `act_blockDown`).
* The carry chain computes `a < b` (`carryOut_eq_one_iff`).
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS

noncomputable section

variable {M : ℕ}

/-! ## Runs -/

lemma evalM_append (C₁ C₂ : Circuit MGate M) : evalM (C₁ ++ C₂) = evalM C₂ * evalM C₁ :=
  Circuit.eval_append _ C₁ C₂

lemma evalG_append (C₁ C₂ : Circuit Gate M) : evalG (C₁ ++ C₂) = evalG C₂ * evalG C₁ :=
  Circuit.eval_append _ C₁ C₂

lemma evalM_lift (C : Circuit Gate M) : evalM (lift C) = evalG C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    show evalM (lift C) * _ = evalG C * _
    rw [ih]
    rfl

lemma lift_append (C₁ C₂ : Circuit Gate M) : lift (C₁ ++ C₂) = lift C₁ ++ lift C₂ :=
  List.map_append

lemma act_evalM_append (C₁ C₂ : Circuit MGate M) (φ : State M) :
    act (evalM (C₁ ++ C₂)) φ = act (evalM C₂) (act (evalM C₁) φ) := by
  rw [evalM_append, act_mul_apply]

lemma act_evalG_append (C₁ C₂ : Circuit Gate M) (φ : State M) :
    act (evalG (C₁ ++ C₂)) φ = act (evalG C₂) (act (evalG C₁) φ) := by
  rw [evalG_append, act_mul_apply]

/-! ## One-qubit operators on a wire -/

/-- A one-qubit operator on the wire `t`, on a basis state. -/
lemma act_embed_one (w : Fin 1 ↪ Fin M) (t : Fin M) (hw : ∀ i, w i = t) (U : Op 1) (y : Qubits M) :
    act (embed w U) (ket y) =
      U ![0] ![y t] • ket (Function.update y t 0) + U ![1] ![y t] • ket (Function.update y t 1) := by
  have hcomp : ∀ z : Qubits M, z ∘ w = ![z t] := by
    intro z
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [hw]
  ext x
  rw [act_ket]
  show embed w U x y = _
  rw [embed_apply, hcomp, hcomp]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hA : Agree w x y
  · have hne : ∀ j, j ≠ t → x j = y j := fun j hj => hA j fun i hi => hj (by rw [← hi, hw])
    have hx : ∀ v : Fin 2, x = Function.update y t v ↔ x t = v := by
      intro v
      constructor
      · intro h
        rw [h, Function.update_self]
      · intro h
        funext j
        by_cases hj : j = t
        · subst hj
          rw [Function.update_self, h]
        · rw [Function.update_of_ne hj, hne j hj]
    rw [ite_eq_left hA]
    simp only [hx]
    rcases Fin.exists_fin_two.1 ⟨x t, rfl⟩ with h | h <;> simp [h]
  · have hx : ∀ v : Fin 2, x ≠ Function.update y t v := by
      intro v h
      apply hA
      intro j hj
      have hjt : j ≠ t := fun e => hj 0 (by rw [hw, e])
      rw [h, Function.update_of_ne hjt]
    rw [ite_eq_right hA, ite_eq_right (hx 0), ite_eq_right (hx 1)]
    simp

/-- The Hadamard on a wire, on a basis state. -/
lemma act_hC (t : Fin M) (y : Qubits M) :
    act (evalG (hC t)) (ket y) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (Function.update y t 0) + (-1 : ℂ) ^ (y t : ℕ) • ket (Function.update y t 1)) := by
  have h : evalG (hC t) = embed (QFT.wire1 t) (op1 hadamardMat) := by
    show Circuit.eval _ [QFT.hInstr t] = _
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  rw [h, act_embed_one _ t (fun _ => rfl)]
  rcases Fin.exists_fin_two.1 ⟨y t, rfl⟩ with h | h <;>
    simp [h, op1, hadamardMat, smul_add]

/-- The projection on outcome `m` of a wire, on a basis state. -/
lemma act_outcome (t : Fin M) (m : Fin 2) (y : Qubits M) :
    act (Instr.eval (fun _ g => MGate.mat g) (⟨MGate.outcome m, wire t⟩ : Instr MGate M)) (ket y) =
      if y t = m then ket y else 0 := by
  show act (embed (wire t) (proj ![m])) (ket y) = _
  rw [act_embed_one _ t (fun _ => rfl)]
  have hp : ∀ u v : Fin 2, proj ![m] ![u] ![v] = if u = m ∧ v = m then (1 : ℂ) else 0 := by
    intro u v
    fin_cases m <;> fin_cases u <;> fin_cases v <;>
      simp [proj, funext_iff]
  simp only [hp]
  have hself : ∀ v, y t = v → Function.update y t v = y := by
    intro v hv
    rw [← hv, Function.update_eq_self]
  fin_cases m <;> rcases Fin.exists_fin_two.1 ⟨y t, rfl⟩ with h | h <;>
    simp [h, hself]

/-- `CZ` on its own two qubits. -/
lemma act_cz_ket (a b : Fin 2) :
    act czGate.mat (ket ![a, b]) = (-1 : ℂ) ^ ((a : ℕ) * (b : ℕ)) • ket ![a, b] := by
  have hsplit : (![a, b] : Qubits 2) = Fin.append ![a] ![b] := by
    funext i
    fin_cases i <;> rfl
  have hφ : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hph := (gate_actions.2.2.1 Real.pi)
  rw [hφ] at hph
  rw [hsplit]
  clear hsplit
  show act (controlled (Gate.phase Real.pi).mat) (ket (Fin.append ![a] ![b])) = _
  rw [← tensor_ket, act_controlled_tensor]
  revert a b
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor
  · simp [act_one]
  · simp [act_one]
  · simp only [Fin.val_one, pow_one, Fin.val_zero, mul_zero, pow_zero, one_smul]
    rw [hph.1]
  · simp only [Fin.val_one, pow_one, mul_one]
    rw [hph.2, tensor_smul_right]

/-- `CZ` on two distinct wires, on a basis state: the sign `(-1)^{y_a y_b}`. -/
lemma act_czC {a b : Fin M} (h : a ≠ b) (y : Qubits M) :
    act (evalG (czC a b)) (ket y) = (-1 : ℂ) ^ ((y a : ℕ) * (y b : ℕ)) • ket y := by
  have heval : evalG (czC a b) = embed ⟨![a, b], injective_vec2 h⟩ czGate.mat := by
    show Circuit.eval _ (czC a b) = _
    rw [czC, dite_eq_right h, Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  have hent : ∀ u v : Qubits 2, czGate.mat u v =
      if u = v then (-1 : ℂ) ^ ((v 0 : ℕ) * (v 1 : ℕ)) else 0 := by
    intro u v
    have hv : (![v 0, v 1] : Qubits 2) = v := (qubits2_eq v).symm
    have h1 := congrArg (fun φ : State 2 => φ u) (act_cz_ket (v 0) (v 1))
    rw [hv, act_ket] at h1
    simpa [ket_apply] using h1
  rw [heval]
  set w : Fin 2 ↪ Fin M := ⟨![a, b], injective_vec2 h⟩ with hw
  ext x
  rw [act_ket]
  show embed w czGate.mat x y = _
  rw [embed_apply, hent]
  have h0 : (y ∘ w) 0 = y a := rfl
  have h1 : (y ∘ w) 1 = y b := rfl
  rw [h0, h1]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Agree]
  · rw [ite_eq_right hxy, mul_zero]
    by_cases hA : Agree w x y
    · rw [ite_eq_left hA, ite_eq_right]
      intro hc
      exact hxy (eq_of_agree_of_comp_eq hA hc)
    · rw [ite_eq_right hA]

/-! ## The uncomputation of a logical-AND (Gidney Fig. 3, bottom) -/

/-- Whatever the outcome `m`, the uncomputation resets the AND qubit, with the factor `1/√2`. -/
lemma act_andUncompute {a b t : Fin M} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (m : Fin 2)
    (y : Qubits M) (hy : y t = y a * y b) :
    act (evalM (andUncompute a b t m)) (ket y) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket (Function.update y t 0) := by
  rw [andUncompute, act_evalM_append, act_evalM_append, evalM_lift, act_hC]
  have hout : ∀ φ : State M, act (evalM [⟨MGate.outcome m, wire t⟩]) φ =
      act (Instr.eval (fun _ g => MGate.mat g) (⟨MGate.outcome m, wire t⟩ : Instr MGate M)) φ := by
    intro φ
    show act (Circuit.eval _ [_]) φ = _
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rw [hout, map_smul, map_add, map_smul, map_smul, act_outcome, act_outcome]
  simp only [Function.update_self]
  rcases Fin.exists_fin_two.1 ⟨m, rfl⟩ with rfl | rfl
  · have hE : evalM ((if (0 : Fin 2) = 1 then lift (czC a b) ++ lift (xC t) else []) :
        Circuit MGate M) = 1 := by
      rw [ite_eq_right (by decide)]
      rfl
    rw [hE, act_one]
    simp
  · rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl, zero_add,
      act_evalM_append, evalM_lift, evalM_lift, map_smul, map_smul, act_czC hab]
    have hx : ∀ z : Qubits M, act (evalG (xC t)) (ket z) = ket (Function.update z t (1 - z t)) :=
      act_xC t
    rw [map_smul, hx, Function.update_of_ne hat, Function.update_of_ne hbt, Function.update_self,
      Function.update_idem]
    have hs : (-1 : ℂ) ^ (y t : ℕ) * (-1 : ℂ) ^ ((y a : ℕ) * (y b : ℕ)) = 1 := by
      rw [hy]
      generalize y a = u
      generalize y b = v
      revert u v
      rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor <;> simp
    rw [smul_smul, smul_smul, mul_assoc, hs, mul_one, sub_self]

/-! ## Carries -/

/-- The value of the incoming carry; none means `0`. -/
def cv (y : Qubits M) : Option (Fin M) → Fin 2
  | none => 0
  | some s => y s

lemma cv_update {c : Option (Fin M)} {t : Fin M} (h : c ≠ some t) (y : Qubits M) (v : Fin 2) :
    cv (Function.update y t v) c = cv y c := by
  cases c with
  | none => rfl
  | some s =>
    have hs : s ≠ t := fun e => h (by rw [e])
    exact Function.update_of_ne hs _ _

lemma act_carryCnot {c : Option (Fin M)} {t : Fin M} (h : c ≠ some t) (y : Qubits M) :
    act (evalG (carryCnot c t)) (ket y) = ket (Function.update y t (y t + cv y c)) := by
  cases c with
  | none =>
    show act 1 (ket y) = _
    rw [act_one]
    simp [cv]
  | some s =>
    have hs : s ≠ t := fun e => h (by rw [e])
    exact act_cnotC hs y

/-- The outgoing carry of `¬a + b + v`, as Fig. 2's block computes it. -/
def maj3 (a b v : Fin 2) : Fin 2 :=
  (1 - a + v) * (b + v) + v

/-- The carry out of the digits, least significant first. -/
def carryOut : Fin 2 → (k : ℕ) → (Fin k → Fin 2) → (Fin k → Fin 2) → Fin 2
  | v, 0, _, _ => v
  | v, k + 1, a, b => carryOut (maj3 (a 0) (b 0) v) k (a ∘ Fin.succ) (b ∘ Fin.succ)

/-- The carry chain compares: its carry is `1` exactly when `a < b + v`. -/
lemma carryOut_eq_one_iff : ∀ (k : ℕ) (v : Fin 2) (a b : Fin k → Fin 2),
    carryOut v k a b = 1 ↔ regVal a < regVal b + (v : ℕ)
  | 0, v, a, b => by
    rw [regVal_zero_length a, regVal_zero_length b]
    fin_cases v <;> simp [carryOut]
  | k + 1, v, a, b => by
    rw [carryOut, carryOut_eq_one_iff k, regVal_succ a, regVal_succ b]
    generalize regVal (a ∘ Fin.succ) = A
    generalize regVal (b ∘ Fin.succ) = B
    generalize a 0 = u
    generalize b 0 = w
    fin_cases u <;> fin_cases w <;> fin_cases v <;> simp [maj3] <;> omega

/-! ## The two halves of Fig. 2 -/

/-- The first half of the block, on a basis state. -/
lemma act_blockUp {c : Option (Fin M)} {a b c' : Fin M} (hab : a ≠ b) (hac' : a ≠ c') (hbc' : b ≠ c')
    (hca : c ≠ some a) (hcb : c ≠ some b) (hcc' : c ≠ some c') (y : Qubits M) :
    act (evalG (blockUp c a b c')) (ket y) =
      ket (Function.update (Function.update (Function.update y a (1 - y a + cv y c)) b
        (y b + cv y c)) c' (y c' + (1 - y a + cv y c) * (y b + cv y c) + cv y c)) := by
  rw [blockUp, act_evalG_append, act_evalG_append, act_evalG_append, act_evalG_append]
  have hx : act (evalG (xC a)) (ket y) = ket (Function.update y a (1 - y a)) := act_xC a y
  have ht : act (evalG (toffC a b c')) = act (Circuit.eval (fun _ s => s.mat) (toffC a b c')) := rfl
  rw [hx, act_carryCnot hca, act_carryCnot hcb, ht, act_toffC hab hac' hbc', act_carryCnot hcc']
  simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
    Function.update_of_ne hac'.symm, Function.update_of_ne hbc'.symm, Function.update_idem,
    cv_update hcc', cv_update hcb, cv_update hca]

/-- The second half of the block, on a basis state whose outgoing carry holds the block's value. -/
lemma act_blockDown {c : Option (Fin M)} {a b c' : Fin M} (hab : a ≠ b) (hac' : a ≠ c')
    (hbc' : b ≠ c') (hca : c ≠ some a) (hcb : c ≠ some b) (hcc' : c ≠ some c') (m : Fin 2)
    (z : Qubits M) (hz : z c' = z a * z b + cv z c) :
    act (evalM (blockDown c a b c' m)) (ket z) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        ket (Function.update (Function.update (Function.update z c' 0) b (z b + cv z c)) a
          (1 - (z a + cv z c))) := by
  rw [blockDown, act_evalM_append, act_evalM_append, evalM_lift, evalM_lift, act_carryCnot hcc',
    act_andUncompute hab hac' hbc', map_smul, act_evalG_append, act_evalG_append, act_carryCnot hcb,
    act_carryCnot hca]
  · have hx : ∀ y : Qubits M, act (evalG (xC a)) (ket y) = ket (Function.update y a (1 - y a)) :=
      act_xC a
    rw [hx]
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hac',
      Function.update_idem, cv_update hcb, cv_update hcc', Function.update_of_ne hbc']
  · rw [Function.update_self, Function.update_of_ne hac', Function.update_of_ne hbc', hz]
    generalize z a * z b = u
    generalize cv z c = v
    revert u v
    decide

end

end QCertBench.AMPTRANS
