import QCertBench.MCGATE.Basic
import QCertBench.LKSPREP.Toffoli
import QCertBench.MBU.Cost
import QCertBench.EXACTUNIV.Multi

/-!
# MCGATE: the Toffoli gate of NC Fig. 4.9 (proof of claim (1))

NC Fig. 4.9 is `H_t`, a middle part `M`, `H_t`, and a tail `R` on the wires `a`, `b` only. `R` maps
basis states to phases times basis states and does not touch `t`, so it commutes with `H_t`
(`gateOp_H_tail`). Then the circuit is `H_t (M R) H_t`, and `M R` multiplies `|y⟩` by
`(-1)^{y_a y_b y_t}` (`act_midTail`, the phase identity
`4abc = a + b + c − (a⊕b) − (a⊕c) − (b⊕c) + (a⊕b⊕c)` checked bit by bit), so the circuit is
`H_t · CCZ · H_t`, the Toffoli gate. The phase calculus `DP` and the last step `final_combine` are
item LKSPREP's (its own Toffoli circuit is a different, 15-gate one).
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT QCertBench.MBU QCertBench.LKSPREP

noncomputable section

variable {n : ℕ}

/-- Gates 2–11 of Fig. 4.9, between the two `H` gates. -/
def ncMid (a b t : Fin n) : Circuit Gate n :=
  ARITH.cnotC b t ++ oneC MBU.Tdg t ++ ARITH.cnotC a t ++ oneC MBU.T t ++ ARITH.cnotC b t ++
    oneC MBU.Tdg t ++ ARITH.cnotC a t ++ oneC MBU.Tdg b ++ oneC MBU.T t ++ ARITH.cnotC a b

/-- Gates 13–16 of Fig. 4.9, after the second `H`; they act on `a` and `b` only. -/
def ncTail (a b : Fin n) : Circuit Gate n :=
  oneC MBU.Tdg b ++ ARITH.cnotC a b ++ oneC MBU.T a ++ oneC MBU.S b

lemma ncToffoli_eq (a b t : Fin n) :
    ncToffoli a b t = oneC Gate.H t ++ ncMid a b t ++ oneC Gate.H t ++ ncTail a b := by
  simp only [ncToffoli, ncMid, ncTail, List.append_assoc]

lemma DP_S (a : Fin n) : DP (oneC MBU.S a) (fun y => pv (Real.pi / 2) (y a)) id := fun y =>
  act_S_wire a y

/-! ## The tail commutes with `H_t` -/

/-- A phase-and-relabel circuit that does not read or write wire `t` commutes with `H_t`. -/
lemma DP_comm_H {C : Circuit Gate n} {f : Qubits n → ℂ} {σ : Qubits n → Qubits n} (t : Fin n)
    (hC : DP C f σ) (hf : ∀ y c, f (Function.update y t c) = f y)
    (hσ : ∀ y c, σ (Function.update y t c) = Function.update (σ y) t c) :
    gateOp (oneC Gate.H t ++ C) = gateOp (C ++ oneC Gate.H t) := by
  refine AA.op_ext fun y => ?_
  have hσt : σ y t = y t := by
    have := congrFun (hσ y (y t)) t
    rw [Function.update_eq_self, Function.update_self] at this
    exact this
  rw [act_app, act_app, act_H_wire, hC y, map_smul, map_smul, map_add, map_smul, hC, hC, hf, hf,
    hσ, hσ, act_H_wire, hσt]
  module

lemma DP_ncTail {a b : Fin n} (hab : a ≠ b) :
    DP (ncTail a b)
      (fun y => pv (Real.pi / 2) (y b + y a) * (pv (Real.pi / 4) (y a) * pv (-(Real.pi / 4)) (y b)))
      (fun y => Function.update y b (y b + y a)) := by
  intro y
  have h := (((DP_Tdg b).append (DP_cnot hab)).append (DP_T a)).append (DP_S b) y
  rw [ncTail, h]
  congr 1
  simp only [id, Function.update_apply, hab, ite_false, ite_true, one_mul]

lemma gateOp_H_tail {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    gateOp (oneC Gate.H t ++ ncTail a b) = gateOp (ncTail a b ++ oneC Gate.H t) := by
  refine DP_comm_H t (DP_ncTail hab) (fun y c => ?_) (fun y c => ?_)
  · simp only [Function.update_of_ne hat, Function.update_of_ne hbt]
  · rw [Function.update_of_ne hbt, Function.update_of_ne hat, Function.update_comm hbt]

/-! ## The middle and the tail together: `CCZ` -/

lemma fin2_add_self (p : Fin 2) : p + p = 0 := by
  fin_cases p <;> rfl

lemma fin2_add_self_add (p q : Fin 2) : p + (p + q) = q := by
  fin_cases p <;> fin_cases q <;> rfl

lemma act_midTail {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits n) :
    act (gateOp (ncMid a b t ++ ncTail a b)) (ket y) = sgn (y a * y b * y t) • ket y := by
  have hflat : ncMid a b t ++ ncTail a b =
      ARITH.cnotC b t ++ oneC MBU.Tdg t ++ ARITH.cnotC a t ++ oneC MBU.T t ++ ARITH.cnotC b t ++
        oneC MBU.Tdg t ++ ARITH.cnotC a t ++ oneC MBU.Tdg b ++ oneC MBU.T t ++ ARITH.cnotC a b ++
        oneC MBU.Tdg b ++ ARITH.cnotC a b ++ oneC MBU.T a ++ oneC MBU.S b := by
    simp only [ncMid, ncTail, List.append_assoc]
  have h := (((((((((((((DP_cnot hbt).append (DP_Tdg t)).append (DP_cnot hat)).append
    (DP_T t)).append (DP_cnot hbt)).append (DP_Tdg t)).append (DP_cnot hat)).append
    (DP_Tdg b)).append (DP_T t)).append (DP_cnot hab)).append (DP_Tdg b)).append
    (DP_cnot hab)).append (DP_T a)).append (DP_S b) y
  rw [hflat, h]
  congr 1
  · simp only [id, Function.update_apply, hab, hat, hbt, ite_false, ite_true, mul_one, one_mul]
    generalize y a = p
    generalize y b = q
    generalize y t = r
    rcases QROM.bit_cases p with rfl | rfl <;> rcases QROM.bit_cases q with rfl | rfl <;>
      rcases QROM.bit_cases r with rfl | rfl <;>
      simp only [pv, sgn, Fin.isValue, add_zero, zero_add, one_add_one_fin2, mul_zero,
        mul_one, one_mul, ite_true, ite_false, zero_ne_one, ← Complex.exp_add] <;>
      first
        | exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_zero
        | exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_mul_I
  · congr 1
    funext x
    simp only [id, Function.update_apply]
    split_ifs <;> simp_all [add_comm, add_left_comm, fin2_add_self_add]

/-! ## The whole circuit -/

/-- **NC Fig. 4.9** on basis states: the Toffoli gate. -/
lemma act_ncToffoli_ket {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits n) :
    act (gateOp (ncToffoli a b t)) (ket y) = ket (Function.update y t (y t + y a * y b)) := by
  have hop : gateOp (ncToffoli a b t) =
      gateOp (oneC Gate.H t ++ (ncMid a b t ++ ncTail a b) ++ oneC Gate.H t) := by
    rw [ncToffoli_eq, List.append_assoc (oneC Gate.H t ++ ncMid a b t), gateOp, Circuit.eval_append,
      ← gateOp, gateOp_H_tail hab hat hbt, gateOp, ← Circuit.eval_append]
    simp only [List.append_assoc]
  have hA : ∀ c : Fin 2, (Function.update y t c) a = y a := fun c => Function.update_of_ne hat _ _
  have hB : ∀ c : Fin 2, (Function.update y t c) b = y b := fun c => Function.update_of_ne hbt _ _
  have hT : ∀ c : Fin 2, (Function.update y t c) t = c := fun c => Function.update_self ..
  rw [hop, act_app, act_app, act_H_wire]
  simp only [map_add, map_smul, act_midTail hab hat hbt, hA, hB, hT, act_H_wire,
    Function.update_idem]
  rw [final_combine]
  split_ifs with h
  · rw [h]
  · rw [show y t + y a * y b = 1 from (QROM.bit_cases _).resolve_left h]

/-- The Toffoli instruction on the wires `a, b, t`. -/
lemma gateOp_toffC {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    gateOp (ARITH.toffC a b t) =
      embed ⟨![a, b, t], ARITH.injective_vec3 hab hat hbt⟩ (Gate.ctrl (Gate.ctrl Gate.X)).mat := by
  rw [ARITH.toffC]
  split_ifs with h
  · rw [gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
    rfl
  · exact absurd ⟨hab, hat, hbt⟩ h

lemma gateOp_ncToffoli {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    gateOp (ncToffoli a b t) = gateOp (ARITH.toffC a b t) :=
  AA.op_ext fun y => by rw [act_ncToffoli_ket hab hat hbt, ARITH.act_toffC hab hat hbt]

/-- `ncToffoli` as the basis permutation of EXACTUNIV's `toffMap`. -/
lemma gateOp_ncToffoli_perm {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    gateOp (ncToffoli a b t) = EXACTUNIV.perm (EXACTUNIV.toffMap a b t) := by
  refine AA.op_ext fun y => ?_
  rw [act_ncToffoli_ket hab hat hbt, act_ket]
  ext x
  simp only [EXACTUNIV.perm, ket_apply]
  congr 1
  unfold EXACTUNIV.toffMap
  rcases QROM.bit_cases (y a) with ha | ha <;> rcases QROM.bit_cases (y b) with hb | hb <;>
    simp [ha, hb]

/-! ## Counts -/

lemma isS_T : isS MBU.T = false := by
  simp only [MBU.T, isS, decide_eq_false_iff_not]
  intro h
  linarith [Real.pi_pos]

lemma isS_Tdg : isS MBU.Tdg = false := by
  simp only [MBU.Tdg, isS, decide_eq_false_iff_not]
  intro h
  linarith [Real.pi_pos]

lemma isS_S : isS MBU.S = true := by
  simp [MBU.S, isS]

lemma isT_S : isT MBU.S = false := by
  simp only [MBU.S, isT, decide_eq_false_iff_not, not_or]
  constructor <;> intro h <;> linarith [Real.pi_pos]

lemma count_append (p : ∀ k, Gate k → Bool) (C₁ C₂ : Circuit Gate n) :
    Circuit.count p (C₁ ++ C₂) = Circuit.count p C₁ + Circuit.count p C₂ :=
  List.countP_append

lemma count_oneC (p : ∀ k, Gate k → Bool) (g : Gate 1) (a : Fin n) :
    Circuit.count p (oneC g a) = if p 1 g then 1 else 0 := by
  simp [Circuit.count, oneC]

lemma count_cnotC (p : ∀ k, Gate k → Bool) {s t : Fin n} (h : s ≠ t) :
    Circuit.count p (ARITH.cnotC s t) = if p 2 Gate.CNOT then 1 else 0 := by
  simp [Circuit.count, ARITH.cnotC, h]

lemma size_ncToffoli {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    Circuit.size (ncToffoli a b t) = 16 := by
  simp only [ncToffoli, size_append, size_oneC, size_cnotC hab, size_cnotC hat, size_cnotC hbt]

lemma twoQubit_ncToffoli (a b t : Fin n) : TwoQubit (ncToffoli a b t) := by
  simp only [ncToffoli, twoQubit_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨twoQubit_oneC _ _, twoQubit_cnotC _ _⟩, twoQubit_oneC _ _⟩,
    twoQubit_cnotC _ _⟩, twoQubit_oneC _ _⟩, twoQubit_cnotC _ _⟩, twoQubit_oneC _ _⟩,
    twoQubit_cnotC _ _⟩, twoQubit_oneC _ _⟩, twoQubit_oneC _ _⟩, twoQubit_cnotC _ _⟩,
    twoQubit_oneC _ _⟩, twoQubit_oneC _ _⟩, twoQubit_cnotC _ _⟩, twoQubit_oneC _ _⟩,
    twoQubit_oneC _ _⟩

/-- **Claim (1)**, NC Fig. 4.9. -/
theorem toffoli_claim : Toffoli := by
  intro N a b t hab hat hbt
  refine ⟨(gateOp_ncToffoli hab hat hbt).trans (gateOp_toffC hab hat hbt),
    size_ncToffoli hab hat hbt, twoQubit_ncToffoli a b t, ?_, ?_, ?_, ?_⟩
  · simp only [ncToffoli, count_append, count_oneC, count_cnotC _ hab, count_cnotC _ hat,
      count_cnotC _ hbt]
    rfl
  · simp only [ncToffoli, count_append, count_oneC, count_cnotC _ hab, count_cnotC _ hat,
      count_cnotC _ hbt]
    rfl
  · simp only [tCount, ncToffoli, count_append, count_oneC, count_cnotC _ hab, count_cnotC _ hat,
      count_cnotC _ hbt, isT_T, isT_Tdg, isT_S]
    rfl
  · simp only [ncToffoli, count_append, count_oneC, count_cnotC _ hab, count_cnotC _ hat,
      count_cnotC _ hbt, isS_T, isS_Tdg, isS_S]
    rfl

end

end QCertBench.MCGATE
