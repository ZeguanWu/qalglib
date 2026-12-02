import QCertBench.LKSPREP.Statement
import QCertBench.QROM.Main

/-!
# LKSPREP: the printed Toffoli circuit (App. B.2.3)

`toffT a b t` is `H_t`, a middle part of `CNOT`s and `T`/`T†` gates, `H_t`, `CNOT_{a→b}`. The middle part
maps each basis state `|y⟩` to `(-1)^{y_a y_b y_t} |y with b ⊕= a⟩` (phase identity
`4abt = a + b + t - (a⊕b) - (a⊕t) - (b⊕t) + (a⊕b⊕t)`), so the whole circuit is `H_t · CCZ · H_t`, the
Toffoli gate. `ToffoliCircuit` is proved here (`toffoli_circuit`).
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

variable {n : ℕ}

/-! ## Circuits that map basis states to phases times basis states -/

/-- `C` maps each `|y⟩` to `f y • |σ y⟩`. -/
def DP (C : Circuit Gate n) (f : Qubits n → ℂ) (σ : Qubits n → Qubits n) : Prop :=
  ∀ y, act (gateOp C) (ket y) = f y • ket (σ y)

lemma DP.append {C₁ C₂ : Circuit Gate n} {f₁ f₂ : Qubits n → ℂ} {σ₁ σ₂ : Qubits n → Qubits n}
    (h₁ : DP C₁ f₁ σ₁) (h₂ : DP C₂ f₂ σ₂) :
    DP (C₁ ++ C₂) (fun y => f₂ (σ₁ y) * f₁ y) (fun y => σ₂ (σ₁ y)) := by
  intro y
  rw [act_app, h₁, map_smul, h₂, smul_smul, mul_comm]

lemma DP_cnot {s t : Fin n} (h : s ≠ t) :
    DP (cnotC s t) (fun _ => 1) (fun y => Function.update y t (y t + y s)) := fun y => by
  rw [one_smul]
  exact act_cnotC h y

lemma DP_T (a : Fin n) : DP (oneC T a) (fun y => pv (Real.pi / 4) (y a)) id := fun y =>
  act_T_wire a y

lemma DP_Tdg (a : Fin n) : DP (oneC Tdg a) (fun y => pv (-(Real.pi / 4)) (y a)) id := fun y =>
  act_Tdg_wire a y

/-! ## The middle part -/

/-- The gates of `toffT` between the two `H`s. -/
def toffMid (a b t : Fin n) : Circuit Gate n :=
  cnotC b t ++ oneC Tdg t ++ cnotC a t ++ oneC T t ++ cnotC b t ++
    oneC T b ++ oneC Tdg t ++ cnotC a t ++ cnotC a b ++ oneC T t ++
    oneC T a ++ oneC Tdg b

lemma toffT_eq (a b t : Fin n) :
    toffT a b t = oneC Gate.H t ++ toffMid a b t ++ oneC Gate.H t ++ cnotC a b := by
  simp only [toffT, toffMid, List.append_assoc]

lemma one_add_one_fin2 : (1 : Fin 2) + 1 = 0 := by decide

lemma mid_label {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits n) :
    (let y1 := Function.update y t (y t + y b)
     let y2 := Function.update y1 t (y1 t + y1 a)
     let y3 := Function.update y2 t (y2 t + y2 b)
     let y4 := Function.update y3 t (y3 t + y3 a)
     Function.update y4 b (y4 b + y4 a)) = Function.update y b (y b + y a) := by
  funext x
  simp only [Function.update_apply, hab, hat, hbt, Ne.symm hab, Ne.symm hat, Ne.symm hbt,
    ite_false, ite_true]
  by_cases hxb : x = b
  · subst hxb
    simp [hbt]
  · by_cases hxt : x = t
    · subst hxt
      simp only [hxb, ite_false, ite_true]
      generalize y x = r
      generalize y a = p
      generalize y b = q
      revert p q r
      decide
    · simp [hxb, hxt]

/-- **The middle part**: `|y⟩ ↦ (-1)^{y_a y_b y_t} |y with b ⊕= a⟩`. -/
lemma act_toffMid {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits n) :
    act (gateOp (toffMid a b t)) (ket y) =
      sgn (y a * y b * y t) • ket (Function.update y b (y b + y a)) := by
  have h := ((((((((((((DP_cnot hbt).append (DP_Tdg t)).append (DP_cnot hat)).append
    (DP_T t)).append (DP_cnot hbt)).append (DP_T b)).append (DP_Tdg t)).append
    (DP_cnot hat)).append (DP_cnot hab)).append (DP_T t)).append (DP_T a)).append (DP_Tdg b)) y
  rw [toffMid, h]
  congr 1
  · simp only [id, Function.update_apply, hab, hat, hbt, Ne.symm hab, Ne.symm hat, Ne.symm hbt,
      ite_false, ite_true, eq_self_iff_true, mul_one, one_mul]
    generalize y a = p
    generalize y b = q
    generalize y t = r
    rcases bit_cases p with rfl | rfl <;> rcases bit_cases q with rfl | rfl <;>
      rcases bit_cases r with rfl | rfl <;>
      simp only [pv, sgn, Fin.isValue, add_zero, zero_add, one_add_one_fin2, mul_zero, zero_mul,
        mul_one, one_mul, ite_true, ite_false, zero_ne_one, one_ne_zero, eq_self_iff_true,
        ← Complex.exp_add] <;>
      first
        | rfl
        | exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_zero
        | exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_mul_I
  · congr 1
    simpa only [id] using mid_label hab hat hbt y

/-! ## The whole circuit -/

lemma act_H_ket (t : Fin n) (y : Qubits n) :
    act (gateOp (oneC Gate.H t)) (ket y) =
      κ • (ket (Function.update y t 0) + sgn (y t) • ket (Function.update y t 1)) :=
  act_H_wire t y

/-- The two `H` branches recombine. -/
lemma final_combine (K0 K1 : State n) (r m : Fin 2) :
    κ • (sgn (m * 0) • κ • (K0 + sgn 0 • K1) + sgn r • sgn (m * 1) • κ • (K0 + sgn 1 • K1)) =
      if r + m = 0 then K0 else K1 := by
  have hk : κ * κ = 1 / 2 := κ_mul_κ
  rcases bit_cases r with rfl | rfl <;> rcases bit_cases m with rfl | rfl <;>
    simp only [sgn, mul_zero, mul_one, zero_add, add_zero, one_add_one_fin2, Fin.isValue,
      zero_ne_one, one_ne_zero, ite_false, ite_true, smul_add, smul_smul, one_mul, smul_neg,
      neg_mul, neg_neg, hk, neg_smul, one_smul] <;> module

/-- **App. B.2.3**: on basis states, `toffT` is the Toffoli gate. -/
lemma act_toffT_ket {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (y : Qubits n) :
    act (gateOp (toffT a b t)) (ket y) = ket (Function.update y t (y t + y a * y b)) := by
  have hA : ∀ c : Fin 2, (Function.update y t c) a = y a := fun c => Function.update_of_ne hat _ _
  have hB : ∀ c : Fin 2, (Function.update y t c) b = y b := fun c => Function.update_of_ne hbt _ _
  have hT : ∀ c : Fin 2, (Function.update y t c) t = c := fun c => Function.update_self ..
  -- after the middle part and the second `H`
  have hmid : ∀ c : Fin 2,
      act (gateOp (oneC Gate.H t)) (act (gateOp (toffMid a b t)) (ket (Function.update y t c))) =
        sgn (y a * y b * c) • κ • (ket (Function.update (Function.update y t 0) b (y b + y a)) +
          sgn c • ket (Function.update (Function.update y t 1) b (y b + y a))) := by
    intro c
    rw [act_toffMid hab hat hbt, hA, hB, hT, map_smul, act_H_ket]
    have e1 : ∀ d : Fin 2, Function.update (Function.update (Function.update y t c) b (y b + y a)) t d
        = Function.update (Function.update y t d) b (y b + y a) := by
      intro d
      rw [Function.update_comm hbt, Function.update_idem]
    rw [e1, e1, Function.update_of_ne (Ne.symm hbt), hT]
  -- the final `CNOT`
  have hcnot : ∀ d : Fin 2, act (gateOp (cnotC a b))
      (ket (Function.update (Function.update y t d) b (y b + y a))) = ket (Function.update y t d) := by
    intro d
    rw [act_cnotC hab]
    congr 1
    rw [Function.update_self, Function.update_of_ne hab, hA, Function.update_idem,
      add_add_cancel, Function.update_eq_self_iff.2 (hB d).symm]
  rw [toffT_eq, act_app, act_app, act_app, act_H_ket]
  simp only [map_add, map_smul, hmid, hcnot]
  rw [final_combine]
  split_ifs with h
  · rw [h]
  · rw [show y t + y a * y b = 1 from (bit_cases _).resolve_left h]

/-- **`ToffoliCircuit`** (App. B.2.3). -/
theorem toffoli_circuit : ToffoliCircuit := by
  intro n a b t hab hat hbt
  refine ⟨op_ext fun y => ?_, ?_, ?_, ?_⟩
  · rw [act_toffT_ket hab hat hbt]
    exact (act_toffC hab hat hbt y).symm
  · simp [toffT, Circuit.size, oneC, cnotC, hab, hat, hbt]
  · simp only [toffT, MBU.tCount_append, tCount_oneC, tCount_cnotC, isT_T, isT_Tdg]
    simp [isT]
  · intro i hi
    simp only [toffT, List.mem_append, oneC, List.mem_singleton] at hi
    rcases hi with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
      first
        | exact Or.inr (mem_cnotC_clifford h)
        | (subst h; first | exact Or.inl isT_T | exact Or.inl isT_Tdg | exact Or.inr rfl)

end

end QCertBench.LKSPREP

