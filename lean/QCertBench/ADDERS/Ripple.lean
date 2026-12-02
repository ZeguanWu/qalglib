import QCertBench.ADDERS.Basic

/-!
# ADDERS: the plain adder network on any wires (VBE Fig. 2)

The proof is VBE's §III A argument, digit by digit: CARRY writes the carry `c_{i+1}` (the carry of
`a_i + b_i + c_i`) and leaves `a_i ⊕ b_i` on `b_i`; the network for the higher digits adds them,
with `c_{i+1}` as incoming carry; CARRY reversed returns `c_{i+1}` to `0` and `b_i` to its value;
SUM writes `a_i ⊕ b_i ⊕ c_i` on `b_i`. The last carry is XORed into the most significant qubit of
the second register, so the network adds modulo `2^{n+1}` for any content of that register.

* `act_ripple`: the network for `k + 1` digits with incoming carry `c_0` (`act_ripple`).
* `act_adderOn`: `|a, b, 0⟩ ↦ |a, (a + b) mod 2^{n+1}, 0⟩` on any distinct wires.
* `act_subOn`: the reversed network subtracts, `|a, b, 0⟩ ↦ |a, (b - a) mod 2^{n+1}, 0⟩`.
* Gate counts and the gate set.
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA

noncomputable section

variable {M : ℕ}

/-- The wires of a plain adder are distinct. -/
structure Distinct {n : ℕ} (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M) (c : Fin n → Fin M) :
    Prop where
  injA : Function.Injective A
  injB : Function.Injective B
  injC : Function.Injective c
  ab : ∀ i j, A i ≠ B j
  ac : ∀ i j, A i ≠ c j
  bc : ∀ i j, B i ≠ c j

lemma Distinct.succ {k : ℕ} {A : Fin (k + 2) → Fin M} {B : Fin (k + 3) → Fin M}
    {c : Fin (k + 2) → Fin M} (h : Distinct A B c) :
    Distinct (A ∘ Fin.succ) (B ∘ Fin.succ) (c ∘ Fin.succ) :=
  ⟨h.injA.comp (Fin.succ_injective _), h.injB.comp (Fin.succ_injective _),
    h.injC.comp (Fin.succ_injective _), fun _ _ => h.ab _ _, fun _ _ => h.ac _ _,
    fun _ _ => h.bc _ _⟩

lemma regVal_one (f : Fin 1 → Fin 2) : regVal f = f 0 := by
  rw [regVal_succ, regVal_zero_length]
  simp

lemma regVal_two (f : Fin 2 → Fin 2) : regVal f = (f 0 : ℕ) + 2 * f 1 := by
  rw [regVal_succ, regVal_one]
  rfl

lemma base_val (a b c d : Fin 2) :
    ((b + a + a + a + c : Fin 2) : ℕ) + 2 * ((d + (a * b + c * (b + a)) : Fin 2) : ℕ) =
      ((a : ℕ) + ((b : ℕ) + 2 * d) + c) % 4 := by
  revert a b c d
  decide

/-! ## The network for `k + 1` digits -/

/-- **VBE Fig. 2, digit by digit.** On distinct wires, with the carries `c_1, …, c_k` in `|0⟩`,
the network for `k + 1` digits adds `a`, `b` and the incoming carry `c_0` into the second register
modulo `2^{k+2}`, and changes no other wire. -/
theorem act_ripple : ∀ (k : ℕ) (A : Fin (k + 1) → Fin M) (B : Fin (k + 2) → Fin M)
    (c : Fin (k + 1) → Fin M), Distinct A B c → ∀ y : Qubits M,
    (∀ j : Fin (k + 1), j ≠ 0 → y (c j) = 0) →
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (ripple k A B c)) (ket y) = ket y' ∧
      (∀ w, (∀ i, B i ≠ w) → y' w = y w) ∧
      regVal (y' ∘ B) = (regVal (y ∘ A) + regVal (y ∘ B) + (y (c 0) : ℕ)) % 2 ^ (k + 2)
  | 0, A, B, c, h, y, _ => by
    have hB : B 0 ≠ B 1 := h.injB.ne (by decide)
    refine ⟨Function.update (Function.update y (B 0)
      (y (B 0) + y (A 0) + y (A 0) + y (A 0) + y (c 0))) (B 1)
      (y (B 1) + (y (A 0) * y (B 0) + y (c 0) * (y (B 0) + y (A 0)))), ?_, ?_, ?_⟩
    · rw [ripple, act_append_ket, act_append_ket,
        act_carryC (h.ab 0 0) (h.ab 0 1) hB (h.bc 0 0).symm (h.bc 1 0).symm,
        act_cnotC (h.ab 0 0), act_sumC (h.ab 0 0) (h.bc 0 0).symm]
      congr 1
      funext w
      by_cases h1 : w = B 1
      · subst h1
        simp only [Function.update_self, Function.update_of_ne hB.symm]
      · by_cases h2 : w = B 0
        · subst h2
          simp only [Function.update_self, Function.update_of_ne hB, Function.update_of_ne (h.ab 0 0), Function.update_of_ne (h.ab 0 1),
            Function.update_of_ne (h.bc 0 0).symm, Function.update_of_ne (h.bc 1 0).symm]
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
    · intro w hw
      rw [Function.update_of_ne (hw 1).symm, Function.update_of_ne (hw 0).symm]
    · rw [regVal_two, regVal_two, regVal_one]
      simp only [Function.comp_apply, Function.update_self, Function.update_of_ne hB]
      exact base_val _ _ _ _
  | k + 1, A, B, c, h, y, hy => by
    have hc01 : c 0 ≠ c 1 := h.injC.ne (by simp)
    have hB0 : ∀ i : Fin (k + 2), B (Fin.succ i) ≠ B 0 := fun i => h.injB.ne (Fin.succ_ne_zero i)
    have hc1 : y (c 1) = 0 := hy 1 (by simp)
    -- CARRY on `c_0, a_0, b_0, c_1`
    obtain ⟨y1, e1, hy1⟩ : ∃ y1, act (Circuit.eval (fun _ s => s.mat)
        (carryC (c 0) (A 0) (B 0) (c 1))) (ket y) = ket y1 ∧
        y1 = Function.update (Function.update y (B 0) (y (B 0) + y (A 0))) (c 1)
          (y (c 1) + (y (A 0) * y (B 0) + y (c 0) * (y (B 0) + y (A 0)))) :=
      ⟨_, act_carryC (h.ab 0 0) (h.ac 0 1) (h.bc 0 1) (h.bc 0 0).symm hc01 y, rfl⟩
    have y1_of_ne : ∀ w, w ≠ B 0 → w ≠ c 1 → y1 w = y w := fun w hw1 hw2 => by
      rw [hy1, Function.update_of_ne hw2, Function.update_of_ne hw1]
    have y1_B0 : y1 (B 0) = y (B 0) + y (A 0) := by
      rw [hy1, Function.update_of_ne (h.bc 0 1), Function.update_self]
    have y1_c1 : y1 (c 1) = y (c 1) + (y (A 0) * y (B 0) + y (c 0) * (y (B 0) + y (A 0))) := by
      rw [hy1, Function.update_self]
    -- the higher digits
    obtain ⟨y2, e2, o2, v2⟩ := act_ripple k (A ∘ Fin.succ) (B ∘ Fin.succ) (c ∘ Fin.succ) h.succ y1
      (fun j hj => by
        have hj' : Fin.succ j ≠ 1 := by
          intro h'
          exact hj (Fin.succ_injective _ (h'.trans (by simp)))
        rw [Function.comp_apply, y1_of_ne _ (h.bc 0 _).symm (h.injC.ne hj')]
        exact hy _ (Fin.succ_ne_zero j))
    have o2' : ∀ w, (∀ i : Fin (k + 2), B (Fin.succ i) ≠ w) → y2 w = y1 w := fun w hw => o2 w hw
    have y2_A0 : y2 (A 0) = y (A 0) :=
      (o2' _ fun i => (h.ab 0 _).symm).trans (y1_of_ne _ (h.ab 0 0) (h.ac 0 1))
    have y2_c0 : y2 (c 0) = y (c 0) :=
      (o2' _ fun i => h.bc _ 0).trans (y1_of_ne _ (h.bc 0 0).symm hc01)
    have y2_B0 : y2 (B 0) = y (B 0) + y (A 0) := (o2' _ hB0).trans y1_B0
    have y2_c1 : y2 (c 1) = y (c 1) + (y (A 0) * y (B 0) + y (c 0) * (y (B 0) + y (A 0))) :=
      (o2' _ fun i => h.bc _ 1).trans y1_c1
    -- CARRY reversed
    set z := Function.update (Function.update y2 (B 0) (y (B 0))) (c 1) 0 with hz
    have z_B0 : z (B 0) = y (B 0) := by
      rw [hz, Function.update_of_ne (h.bc 0 1), Function.update_self]
    have z_A0 : z (A 0) = y (A 0) := by
      rw [hz, Function.update_of_ne (h.ac 0 1), Function.update_of_ne (h.ab 0 0), y2_A0]
    have z_c0 : z (c 0) = y (c 0) := by
      rw [hz, Function.update_of_ne hc01, Function.update_of_ne (h.bc 0 0).symm, y2_c0]
    have e3 : act (Circuit.eval (fun _ s => s.mat)
        (reversed (carryC (c 0) (A 0) (B 0) (c 1)))) (ket y2) = ket z := by
      refine act_reversed_of_act ?_
      rw [act_carryC (h.ab 0 0) (h.ac 0 1) (h.bc 0 1) (h.bc 0 0).symm hc01, z_B0, z_A0, z_c0]
      congr 1
      funext w
      by_cases h1 : w = c 1
      · subst h1
        rw [Function.update_self, y2_c1, hc1, hz, Function.update_self]
      · by_cases h2 : w = B 0
        · subst h2
          rw [Function.update_of_ne h1, Function.update_self, y2_B0]
        · rw [Function.update_of_ne h1, Function.update_of_ne h2, hz, Function.update_of_ne h1,
            Function.update_of_ne h2]
    -- SUM
    have e4 := act_sumC (h.ab 0 0) (h.bc 0 0).symm z
    refine ⟨Function.update z (B 0) (z (B 0) + z (A 0) + z (c 0)), ?_, ?_, ?_⟩
    · rw [ripple, act_append_ket, act_append_ket, act_append_ket, e1, e2, e3, e4]
    · intro w hw
      rw [Function.update_of_ne (hw 0).symm]
      by_cases h1 : w = c 1
      · subst h1
        rw [hz, Function.update_self, hc1]
      · rw [hz, Function.update_of_ne h1, Function.update_of_ne (hw 0).symm,
          o2' _ fun i => hw _, y1_of_ne _ (hw 0).symm h1]
    · have hcomp : (Function.update z (B 0) (z (B 0) + z (A 0) + z (c 0)) ∘ B) ∘ Fin.succ =
          y2 ∘ (B ∘ Fin.succ) := by
        funext i
        simp only [Function.comp_apply]
        rw [Function.update_of_ne (hB0 i), hz, Function.update_of_ne (h.bc _ 1),
          Function.update_of_ne (hB0 i)]
      have hA1 : y1 ∘ (A ∘ Fin.succ) = (y ∘ A) ∘ Fin.succ := by
        funext i
        exact y1_of_ne _ (h.ab _ 0) (h.ac _ 1)
      have hB1 : y1 ∘ (B ∘ Fin.succ) = (y ∘ B) ∘ Fin.succ := by
        funext i
        exact y1_of_ne _ (hB0 i) (h.bc _ 1)
      have hc1' : y1 ((c ∘ Fin.succ) 0) = y (A 0) * y (B 0) + y (c 0) * (y (B 0) + y (A 0)) := by
        rw [Function.comp_apply, show Fin.succ (0 : Fin (k + 1)) = 1 by simp, y1_c1, hc1,
          zero_add]
      rw [regVal_succ, hcomp, v2, hA1, hB1, hc1', regVal_succ (y ∘ A), regVal_succ (y ∘ B)]
      simp only [Function.comp_apply, Function.update_self, z_B0, z_A0, z_c0]
      have hd := digit_sum (y (A 0)) (y (B 0)) (y (c 0))
      have hs : ((y (B 0) + y (A 0) + y (c 0) : Fin 2) : ℕ) < 2 := Fin.isLt _
      have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
      rw [hpow, ← mod_two_mul _ _ _ hs (by positivity)]
      congr 1
      omega

/-! ## The plain adder and the subtractor on any wires -/

/-- **The plain adder** (VBE Eq. (9), Fig. 2) on distinct wires, with the carries in `|0⟩`: the
second register becomes `(a + b) mod 2^{n+1}`, and no other wire changes. -/
theorem act_adderOn : ∀ (n : ℕ) (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M)
    (c : Fin n → Fin M), Distinct A B c → ∀ y : Qubits M, (∀ j, y (c j) = 0) →
    ∃ y' : Qubits M, act (Circuit.eval (fun _ s => s.mat) (adderOn n A B c)) (ket y) = ket y' ∧
      (∀ w, (∀ i, B i ≠ w) → y' w = y w) ∧
      regVal (y' ∘ B) = (regVal (y ∘ A) + regVal (y ∘ B)) % 2 ^ (n + 1)
  | 0, A, B, c, _, y, _ => by
    refine ⟨y, ?_, fun _ _ => rfl, ?_⟩
    · rw [adderOn, Circuit.eval_nil, act_one]
      rfl
    · rw [regVal_zero_length, Nat.zero_add (regVal (y ∘ B)), Nat.mod_eq_of_lt (regVal_lt (y ∘ B))]
  | k + 1, A, B, c, h, y, hy => by
    obtain ⟨y', e, o, v⟩ := act_ripple k A B c h y fun j _ => hy j
    exact ⟨y', e, o, by rw [v, hy 0, Fin.val_zero, add_zero]⟩

/-- **The subtractor** (VBE §III A: the network "run backwards") on distinct wires, with the
carries in `|0⟩`: the second register becomes `(b - a) mod 2^{n+1}`, and no other wire changes. -/
theorem act_subOn (n : ℕ) (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M) (c : Fin n → Fin M)
    (h : Distinct A B c) (y : Qubits M) (hy : ∀ j, y (c j) = 0) :
    ∃ y' : Qubits M,
      act (Circuit.eval (fun _ s => s.mat) (reversed (adderOn n A B c))) (ket y) = ket y' ∧
      (∀ w, (∀ i, B i ≠ w) → y' w = y w) ∧
      regVal (y' ∘ B) = (regVal (y ∘ B) + (2 ^ (n + 1) - regVal (y ∘ A))) % 2 ^ (n + 1) := by
  have hP : 0 < 2 ^ (n + 1) := by positivity
  obtain ⟨f, hf⟩ := exists_regVal (Nat.mod_lt
    (regVal (y ∘ B) + (2 ^ (n + 1) - regVal (y ∘ A))) hP)
  set W : Fin (n + 1) ↪ Fin M := ⟨B, h.injB⟩
  set y0 := fill W f y with hy0
  have o0 : ∀ w, (∀ i, B i ≠ w) → y0 w = y w := fun w hw => ((agree_fill W f y) w hw).symm
  have c0 : y0 ∘ B = f := fill_comp W f y
  have hA0 : y0 ∘ A = y ∘ A := funext fun i => o0 _ fun j => (h.ab i j).symm
  obtain ⟨y1, e1, o1, v1⟩ := act_adderOn n A B c h y0
    (fun j => (o0 _ fun i => h.bc i j).trans (hy j))
  have hy1 : y1 = y := by
    have hB : y1 ∘ B = y ∘ B := by
      refine regVal_injective ?_
      rw [v1, hA0, c0, hf, Nat.add_mod_mod]
      have hA := regVal_lt (y ∘ A)
      have hB := regVal_lt (y ∘ B)
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [show regVal (y ∘ A) + (regVal (y ∘ B) + (2 ^ (n + 1) - regVal (y ∘ A))) =
        regVal (y ∘ B) + 2 ^ (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hB]
    funext w
    by_cases hw : ∃ i, B i = w
    · obtain ⟨i, rfl⟩ := hw
      exact congrFun hB i
    · have hw' : ∀ i, B i ≠ w := fun i hi => hw ⟨i, hi⟩
      rw [o1 w hw', o0 w hw']
  rw [hy1] at e1
  exact ⟨y0, act_reversed_of_act e1, o0, by rw [c0, hf]⟩

/-! ## Gate counts and the gate set -/

lemma length_carryC_le (c a b c' : Fin M) : (carryC c a b c').length ≤ 3 := by
  simp only [carryC, List.length_append]
  have := length_toffC_le a b c'
  have := length_cnotC_le a b
  have := length_toffC_le c b c'
  omega

lemma length_sumC_le (c a b : Fin M) : (sumC c a b).length ≤ 2 := by
  simp only [sumC, List.length_append]
  have := length_cnotC_le a b
  have := length_cnotC_le c b
  omega

lemma length_ripple_le : ∀ (k : ℕ) (A : Fin (k + 1) → Fin M) (B : Fin (k + 2) → Fin M)
    (c : Fin (k + 1) → Fin M), (ripple k A B c).length ≤ 8 * k + 6
  | 0, A, B, c => by
    simp only [ripple, List.length_append]
    have := length_carryC_le (c 0) (A 0) (B 0) (B 1)
    have := length_cnotC_le (A 0) (B 0)
    have := length_sumC_le (c 0) (A 0) (B 0)
    omega
  | k + 1, A, B, c => by
    simp only [ripple, List.length_append, length_reversed]
    have := length_carryC_le (c 0) (A 0) (B 0) (c 1)
    have := length_ripple_le k (A ∘ Fin.succ) (B ∘ Fin.succ) (c ∘ Fin.succ)
    have := length_sumC_le (c 0) (A 0) (B 0)
    omega

lemma length_adderOn_le : ∀ (n : ℕ) (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M)
    (c : Fin n → Fin M), (adderOn n A B c).length ≤ 8 * n
  | 0, _, _, _ => by simp [adderOn]
  | k + 1, A, B, c => by
    have := length_ripple_le k A B c
    simp only [adderOn]
    omega

lemma inGateSet_of_mem_carryC {c a b c' : Fin M} {i : Instr Gate M} (hi : i ∈ carryC c a b c') :
    InGateSet i := by
  simp only [carryC, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact inGateSet_of_mem_toffC hi
  · exact inGateSet_of_mem_cnotC hi
  · exact inGateSet_of_mem_toffC hi

lemma inGateSet_of_mem_sumC {c a b : Fin M} {i : Instr Gate M} (hi : i ∈ sumC c a b) :
    InGateSet i := by
  simp only [sumC, List.mem_append] at hi
  rcases hi with hi | hi
  · exact inGateSet_of_mem_cnotC hi
  · exact inGateSet_of_mem_cnotC hi

lemma inGateSet_of_mem_ripple : ∀ (k : ℕ) (A : Fin (k + 1) → Fin M) (B : Fin (k + 2) → Fin M)
    (c : Fin (k + 1) → Fin M) (i : Instr Gate M), i ∈ ripple k A B c → InGateSet i
  | 0, A, B, c, i, hi => by
    simp only [ripple, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact inGateSet_of_mem_carryC hi
    · exact inGateSet_of_mem_cnotC hi
    · exact inGateSet_of_mem_sumC hi
  | k + 1, A, B, c, i, hi => by
    simp only [ripple, List.mem_append] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · exact inGateSet_of_mem_carryC hi
    · exact inGateSet_of_mem_ripple k _ _ _ i hi
    · exact inGateSet_of_mem_reversed (fun _ h => inGateSet_of_mem_carryC h) hi
    · exact inGateSet_of_mem_sumC hi

lemma inGateSet_of_mem_adderOn : ∀ (n : ℕ) (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M)
    (c : Fin n → Fin M) (i : Instr Gate M), i ∈ adderOn n A B c → InGateSet i
  | 0, _, _, _, i, hi => by simp [adderOn] at hi
  | k + 1, A, B, c, i, hi => inGateSet_of_mem_ripple k A B c i hi

end

end QCertBench.ADDERS
