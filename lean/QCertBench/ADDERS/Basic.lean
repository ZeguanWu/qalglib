import QCertBench.ADDERS.Statement
import QCertBench.UNCOMPUTE.Bennett

/-!
# ADDERS: register values, CARRY and SUM on basis states, reversed networks

* `regVal f = Σ_i f_i 2^i` is the number with the digits `f`, least significant first (VBE §II).
  CIRCUIT's `toNat x` is `regVal (x ∘ Fin.rev)` (`toNat_eq_regVal`); the most significant digit
  is `1` exactly when the value is at least `2^m` (`last_eq_one_iff`).
* CARRY and SUM (VBE Fig. 3) on basis states (`act_carryC`, `act_sumC`), and the claim `CarrySum`.
* A reversed network undoes the network on basis states (`act_reversed_of_act`): its operator is
  the adjoint (CIRCUIT's `Circuit.eval_inverse`) of a unitary.
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.UNCOMPUTE Matrix

noncomputable section

variable {M m n : ℕ}

/-! ## Values of digit strings -/

/-- The number with the digits `f`, least significant first: `Σ_i f_i 2^i` (VBE §II). -/
def regVal {m : ℕ} (f : Fin m → Fin 2) : ℕ :=
  ∑ i : Fin m, (f i : ℕ) * 2 ^ (i : ℕ)

lemma regVal_eq (f : Fin m → Fin 2) : regVal f = (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  rfl

lemma regVal_lt (f : Fin m → Fin 2) : regVal f < 2 ^ m := by
  rw [regVal_eq]
  exact (finFunctionFinEquiv f).isLt

lemma regVal_injective : Function.Injective (regVal (m := m)) := by
  intro f g h
  rw [regVal_eq, regVal_eq] at h
  exact finFunctionFinEquiv.injective (Fin.ext h)

lemma exists_regVal {v : ℕ} (hv : v < 2 ^ m) : ∃ f : Fin m → Fin 2, regVal f = v :=
  ⟨finFunctionFinEquiv.symm ⟨v, hv⟩, by rw [regVal_eq, Equiv.apply_symm_apply]⟩

/-- CIRCUIT's `toNat` reads the digits from the last wire. -/
lemma toNat_eq_regVal (x : Qubits n) : toNat x = regVal (x ∘ Fin.rev) := by
  rw [toNat_eq, regVal_eq]

lemma regVal_zero_length (f : Fin 0 → Fin 2) : regVal f = 0 := by
  simp [regVal]

lemma regVal_zero : regVal (0 : Fin m → Fin 2) = 0 := by
  simp [regVal]

lemma regVal_succ (f : Fin (m + 1) → Fin 2) :
    regVal f = (f 0 : ℕ) + 2 * regVal (f ∘ Fin.succ) := by
  unfold regVal
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Function.comp_apply, pow_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma regVal_castSucc (f : Fin (m + 1) → Fin 2) :
    regVal f = regVal (f ∘ Fin.castSucc) + (f (Fin.last m) : ℕ) * 2 ^ m := by
  unfold regVal
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Function.comp_apply]

/-- The most significant digit is `1` exactly when the value is at least `2^m`. -/
lemma last_eq_one_iff (f : Fin (m + 1) → Fin 2) : f (Fin.last m) = 1 ↔ 2 ^ m ≤ regVal f := by
  rw [regVal_castSucc]
  have h := regVal_lt (f ∘ Fin.castSucc)
  have hv : (f (Fin.last m) : ℕ) < 2 := (f (Fin.last m)).isLt
  rw [Fin.ext_iff, Fin.val_one]
  constructor
  · intro h1
    rw [h1]
    omega
  · intro h2
    by_contra h3
    have h0 : (f (Fin.last m) : ℕ) = 0 := by omega
    rw [h0] at h2
    omega

/-! ## Bits -/

/-- The sum of three bits is their XOR plus twice their carry, as CARRY computes it. -/
lemma digit_sum (a b c : Fin 2) :
    (a : ℕ) + b + c = ((b + a + c : Fin 2) : ℕ) + 2 * ((a * b + c * (b + a) : Fin 2) : ℕ) := by
  revert a b c
  decide

lemma carryBit_eq (a b c : Fin 2) : a * b + c * (b + a) = carryBit a b c := by
  revert a b c
  decide

lemma fin2_eq_of_iff {x y : Fin 2} (h : x = 1 ↔ y = 1) : x = y := by
  revert x y
  decide

/-! ## CARRY and SUM on basis states -/

/-- **CARRY** (VBE Fig. 3 i): `b ← b ⊕ a` and `c' ← c' ⊕ ab ⊕ c(a ⊕ b)`. -/
lemma act_carryC {c a b c' : Fin M} (hab : a ≠ b) (hac' : a ≠ c') (hbc' : b ≠ c') (hcb : c ≠ b)
    (hcc' : c ≠ c') (y : Qubits M) :
    act (Circuit.eval (fun _ s => s.mat) (carryC c a b c')) (ket y) =
      ket (Function.update (Function.update y b (y b + y a)) c'
        (y c' + (y a * y b + y c * (y b + y a)))) := by
  rw [carryC, act_append_ket, act_append_ket, act_toffC hab hac' hbc', act_cnotC hab,
    act_toffC hcb hcc' hbc']
  congr 1
  funext w
  by_cases h1 : w = c'
  · subst h1
    simp only [Function.update_self, Function.update_of_ne hbc', Function.update_of_ne hbc'.symm,
      Function.update_of_ne hac', Function.update_of_ne hcc', Function.update_of_ne hcb]
    rw [add_assoc]
  · by_cases h2 : w = b
    · subst h2
      simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne hac']
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2]

/-- **SUM** (VBE Fig. 3 ii): `b ← b ⊕ a ⊕ c`. -/
lemma act_sumC {c a b : Fin M} (hab : a ≠ b) (hcb : c ≠ b) (y : Qubits M) :
    act (Circuit.eval (fun _ s => s.mat) (sumC c a b)) (ket y) =
      ket (Function.update y b (y b + y a + y c)) := by
  rw [sumC, act_append_ket, act_cnotC hab, act_cnotC hcb, Function.update_idem,
    Function.update_self, Function.update_of_ne hcb]

/-- **The claim `CarrySum`** (VBE Fig. 3). -/
theorem carry_sum : CarrySum := by
  refine ⟨fun c a b c' => ?_, fun c a b => ?_⟩
  · rw [act_carryC (by decide) (by decide) (by decide) (by decide) (by decide)]
    congr 1
    revert c a b c'
    decide
  · rw [act_sumC (by decide) (by decide)]
    congr 1
    revert c a b
    decide

/-! ## Reversed networks -/

/-- The reversed network undoes the network on basis states. -/
lemma act_reversed_of_act {C : Circuit Gate M} {y z : Qubits M}
    (h : act (Circuit.eval (fun _ s => s.mat) C) (ket y) = ket z) :
    act (Circuit.eval (fun _ s => s.mat) (reversed C)) (ket z) = ket y := by
  rw [reversed, Circuit.eval_inverse _ _ (fun k s => (gates_unitary k s).2), ← h,
    act_conjTranspose_act (Circuit.eval_mem_unitaryGroup _ (fun k s => (gates_unitary k s).1) _)]

lemma length_reversed (C : Circuit Gate M) : (reversed C).length = C.length := by
  simp [reversed, Circuit.inverse]

lemma inGateSet_of_mem_reversed {C : Circuit Gate M} (hC : ∀ i ∈ C, InGateSet i)
    {i : Instr Gate M} (hi : i ∈ reversed C) : InGateSet i := by
  simp only [reversed, Circuit.inverse, List.mem_reverse, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  exact inGateSet_adjoint (hC j hj)

/-! ## Arithmetic -/

lemma mod_two_mul (s X P : ℕ) (hs : s < 2) (hP : 0 < P) :
    (s + 2 * X) % (2 * P) = s + 2 * (X % P) := by
  conv_lhs => rw [← Nat.mod_add_div X P]
  have h : s + 2 * (X % P + P * (X / P)) = (s + 2 * (X % P)) + (2 * P) * (X / P) := by ring
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt X hP
  omega

lemma mod_eq_ite {x P : ℕ} (h : x < 2 * P) : x % P = if P ≤ x then x - P else x := by
  split_ifs with hx
  · rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

end

end QCertBench.ADDERS
