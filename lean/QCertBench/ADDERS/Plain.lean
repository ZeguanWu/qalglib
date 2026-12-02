import QCertBench.ADDERS.Ripple

/-!
# ADDERS: the plain adder and the subtractor on the registers `a, b, c`

The wires of the layout are distinct (`plain_distinct`), and a label that agrees with
`|a, b, z⟩` off the second register is `|a, s, z⟩` for the `s` it holds there
(`plain_eq_append`). With `act_adderOn` and `act_subOn` this proves the claims `PlainAdderWrap`,
`PlainAdder` and `Subtractor`.
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA

noncomputable section

variable {n : ℕ}

/-- The wires of the plain adder's registers are distinct. -/
lemma plain_distinct (n : ℕ) : Distinct (plainA n) (plainB n) (plainC n) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_,
    fun i j h => ?_⟩ <;>
  · simp only [plainA, plainB, plainC, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
      Fin.val_rev] at h ⊢
    omega

lemma plain_comp_A (a : Qubits n) (b : Qubits (n + 1)) (z : Qubits n) :
    Fin.append (Fin.append a b) z ∘ plainA n = a ∘ Fin.rev := by
  funext i
  simp [plainA]

lemma plain_comp_B (a : Qubits n) (b : Qubits (n + 1)) (z : Qubits n) :
    Fin.append (Fin.append a b) z ∘ plainB n = b ∘ Fin.rev := by
  funext i
  simp [plainB]

lemma plain_C (a : Qubits n) (b : Qubits (n + 1)) (z : Qubits n) (i : Fin n) :
    Fin.append (Fin.append a b) z (plainC n i) = z i.rev := by
  simp [plainC]

/-- A label that agrees with `|a, b, z⟩` off the second register is `|a, s, z⟩`, where `s` is what
it holds on the second register. -/
lemma plain_eq_append {a : Qubits n} {b : Qubits (n + 1)} {z : Qubits n}
    {y' : Qubits (n + (n + 1) + n)}
    (h : ∀ w, (∀ i, plainB n i ≠ w) → y' w = Fin.append (Fin.append a b) z w) :
    y' = Fin.append (Fin.append a fun ℓ => y' (plainB n ℓ.rev)) z := by
  funext w
  induction w using Fin.addCases with
  | left u =>
    induction u using Fin.addCases with
    | left p =>
      rw [h _ fun i hi => ?_]
      · simp
      · simp only [plainB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
        omega
    | right q => simp [plainB]
  | right v =>
    rw [h _ fun i hi => ?_]
    · simp
    · simp only [plainB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
      omega

lemma toNat_plain_out (y' : Qubits (n + (n + 1) + n)) :
    toNat (fun ℓ => y' (plainB n ℓ.rev)) = regVal (y' ∘ plainB n) := by
  rw [toNat_eq_regVal]
  congr 1
  funext i
  simp

/-- **The claim `PlainAdderWrap`.** -/
theorem plain_adder_wrap : PlainAdderWrap := by
  intro n a b
  obtain ⟨y', e, o, v⟩ := act_adderOn n (plainA n) (plainB n) (plainC n) (plain_distinct n)
    (Fin.append (Fin.append a b) (0 : Qubits n)) fun j => by rw [plain_C]; rfl
  refine ⟨fun ℓ => y' (plainB n ℓ.rev), ?_, ?_⟩
  · rw [toNat_plain_out, v, plain_comp_A, plain_comp_B, toNat_eq_regVal a, toNat_eq_regVal b]
  · rw [plainAdder, e, ← plain_eq_append o]

/-- **The claim `PlainAdder`** (VBE Eq. (9)). -/
theorem plain_adder : PlainAdder := by
  intro n a b hb
  obtain ⟨s, hs, e⟩ := plain_adder_wrap n a b
  refine ⟨s, ?_, e⟩
  rw [hs, Nat.mod_eq_of_lt]
  have := toNat_lt a
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- The value of the reversed network's output, by cases. -/
lemma sub_cases {a b Q : ℕ} (ha : a < Q) (hb : b < Q) :
    (a ≤ b → (b + (2 * Q - a)) % (2 * Q) = b - a) ∧
      (b < a → (b + (2 * Q - a)) % (2 * Q) = 2 * Q - (a - b)) ∧
      (Q ≤ (b + (2 * Q - a)) % (2 * Q) ↔ b < a) := by
  by_cases hab : a ≤ b
  · have h1 : 2 * Q ≤ b + (2 * Q - a) := by omega
    have h2 : b + (2 * Q - a) - 2 * Q < 2 * Q := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
    omega
  · have h1 : b + (2 * Q - a) < 2 * Q := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega

/-- **The claim `Subtractor`** (VBE §III A, last paragraph, as the network supports it). -/
theorem subtractor_claim : Subtractor := by
  intro n a b hb
  obtain ⟨y', e, o, v⟩ := act_subOn n (plainA n) (plainB n) (plainC n) (plain_distinct n)
    (Fin.append (Fin.append a b) (0 : Qubits n)) fun j => by rw [plain_C]; rfl
  have hs : toNat (fun ℓ => y' (plainB n ℓ.rev)) =
      (toNat b + (2 * 2 ^ n - toNat a)) % (2 * 2 ^ n) := by
    rw [toNat_plain_out, v, plain_comp_A, plain_comp_B, ← toNat_eq_regVal, ← toNat_eq_regVal,
      show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
  obtain ⟨h1, h2, h3⟩ := sub_cases (toNat_lt a) hb
  refine ⟨fun ℓ => y' (plainB n ℓ.rev), ?_, fun h => hs.trans (h1 h), fun h => ?_, ?_⟩
  · rw [subtractor, plainAdder, e, ← plain_eq_append o]
  · rw [hs, h2 h, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
  · have h0 : (fun ℓ : Fin (n + 1) => y' (plainB n ℓ.rev)) 0 =
        ((fun ℓ : Fin (n + 1) => y' (plainB n ℓ.rev)) ∘ Fin.rev) (Fin.last n) := by
      simp
    rw [h0, last_eq_one_iff, ← toNat_eq_regVal, hs]
    exact h3

end

end QCertBench.ADDERS
