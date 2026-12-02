import QCertBench.ADDERS.Modular

/-!
# ADDERS: the adder modulo `N` on its registers, gate counts and the gate set

* The modular adder's wires are distinct (`mod_distinct`), and a label that agrees with
  `|a, b, N, 0, 0⟩` off the second register is `|a, s, N, 0, 0⟩` for the `s` it holds there
  (`mod_eq_append`). With `act_modAdderOn` this proves the claim `ModularAdder`.
* The plain adder has at most `8n` gates, the adder modulo `N` at most `42n + 4`
  (`length_adderOn_le`, `length_modAdderOn_le`), so `LinearSize` holds with `C = 46`; every gate
  is a NOT, a CNOT or a Toffoli gate (`GateSet`).
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA

noncomputable section

variable {M n : ℕ}

/-! ## The registers `a, b, N, t, c` -/

/-- The wires of the modular adder's registers are distinct. -/
lemma mod_distinct (n : ℕ) : ModDistinct (modA n) (modB n) (modN n) (modT n) (modC n) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (intro i j h
     simp only [modA, modB, modN, modC, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
       Fin.val_rev] at h ⊢
     omega)
  | (intro i h
     simp only [modA, modB, modN, modT, modC, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
       Fin.val_rev] at h ⊢
     omega)

/-- A label that agrees with `|a, b, N, 0, 0⟩` off the second register is `|a, s, N, 0, 0⟩`,
where `s` is what it holds on the second register. -/
lemma mod_eq_append {a N : Qubits n} {b : Qubits (n + 1)} {y' : Qubits (n + (n + 1) + n + 1 + n)}
    (h : ∀ w, (∀ i, modB n i ≠ w) → y' w =
      Fin.append (Fin.append (Fin.append (Fin.append a b) N) (0 : Qubits 1)) (0 : Qubits n) w) :
    y' = Fin.append (Fin.append (Fin.append (Fin.append a fun ℓ => y' (modB n ℓ.rev)) N)
      (0 : Qubits 1)) (0 : Qubits n) := by
  funext w
  induction w using Fin.addCases with
  | right v =>
    rw [h _ fun i hi => ?_]
    · simp
    · simp only [modB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
      omega
  | left u =>
    induction u using Fin.addCases with
    | right v =>
      rw [h _ fun i hi => ?_]
      · simp
      · simp only [modB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
        omega
    | left u =>
      induction u using Fin.addCases with
      | right v =>
        rw [h _ fun i hi => ?_]
        · simp
        · simp only [modB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
          omega
      | left u =>
        induction u using Fin.addCases with
        | left p =>
          rw [h _ fun i hi => ?_]
          · simp
          · simp only [modB, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_rev] at hi
            omega
        | right q => simp [modB]

/-- **The claim `ModularAdder`** (VBE Eq. (10), Fig. 4). -/
theorem modular_adder : ModularAdder := by
  intro n N a b ha hb
  have hA : Fin.append (Fin.append (Fin.append (Fin.append a b) N) (0 : Qubits 1)) (0 : Qubits n) ∘
      modA n = a ∘ Fin.rev := by
    funext i
    simp [modA]
  have hB : Fin.append (Fin.append (Fin.append (Fin.append a b) N) (0 : Qubits 1)) (0 : Qubits n) ∘
      modB n = b ∘ Fin.rev := by
    funext i
    simp [modB]
  have hd : regVal (fun i => N i.rev) = toNat N := (toNat_eq_regVal N).symm
  obtain ⟨y', e, o, v⟩ := act_modAdderOn (mod_distinct n) (fun i => N i.rev)
    (Fin.append (Fin.append (Fin.append (Fin.append a b) N) (0 : Qubits 1)) (0 : Qubits n))
    (fun j => by simp [modC]) (by simp [modT]) (fun i => by simp [modN])
    (by rw [hA, ← toNat_eq_regVal, hd]; exact ha) (by rw [hB, ← toNat_eq_regVal, hd]; exact hb)
  refine ⟨fun ℓ => y' (modB n ℓ.rev), ?_, ?_⟩
  · have hs : (fun ℓ : Fin (n + 1) => y' (modB n ℓ.rev)) ∘ Fin.rev = y' ∘ modB n := by
      funext i
      simp
    rw [toNat_eq_regVal, hs, v, hA, hB, ← toNat_eq_regVal, ← toNat_eq_regVal, hd]
  · rw [modAdder, e, ← mod_eq_append o]

/-! ## Gate counts -/

lemma length_resetC_le (t : Fin M) (W : Fin n → Fin M) (d : Fin n → Fin 2) :
    (resetC t W d).length ≤ n := by
  rw [resetC, List.length_flatMap]
  have h := List.sum_le_length_nsmul
    (List.map (fun i => (if d i = 1 then cnotC t (W i) else []).length) (List.finRange n)) 1
    (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      split
      · exact length_cnotC_le _ _
      · simp)
  simpa using h

lemma length_modAdderOn_le (A : Fin n → Fin M) (B : Fin (n + 1) → Fin M) (W : Fin n → Fin M)
    (t : Fin M) (c : Fin n → Fin M) (d : Fin n → Fin 2) :
    (modAdderOn A B W t c d).length ≤ 42 * n + 4 := by
  simp only [modAdderOn, List.length_append, length_reversed, length_xC]
  have := length_adderOn_le n A B c
  have := length_adderOn_le n W B c
  have := length_resetC_le t W d
  have := length_cnotC_le (B (Fin.last n)) t
  omega

/-- **The claim `LinearSize`** (VBE §IV), with `C = 46`. -/
theorem linear_size : LinearSize := by
  refine ⟨46, fun n N hn => ⟨?_, ?_, ?_⟩⟩
  · have := length_adderOn_le n (plainA n) (plainB n) (plainC n)
    show (plainAdder n).length ≤ 46 * n
    rw [plainAdder]
    omega
  · have := length_adderOn_le n (plainA n) (plainB n) (plainC n)
    show (subtractor n).length ≤ 46 * n
    rw [subtractor, length_reversed, plainAdder]
    omega
  · have := length_modAdderOn_le (modA n) (modB n) (modN n) (modT n) (modC n) fun i => N i.rev
    show (modAdder n N).length ≤ 46 * n
    rw [modAdder]
    omega

/-! ## The gate set -/

lemma inGateSet_of_mem_resetC {t : Fin M} {W : Fin n → Fin M} {d : Fin n → Fin 2}
    {i : Instr Gate M} (hi : i ∈ resetC t W d) : InGateSet i := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hi
  split at hj
  · exact inGateSet_of_mem_cnotC hj
  · simp at hj

lemma inGateSet_of_mem_modAdderOn {A : Fin n → Fin M} {B : Fin (n + 1) → Fin M}
    {W : Fin n → Fin M} {t : Fin M} {c : Fin n → Fin M} {d : Fin n → Fin 2} {i : Instr Gate M}
    (hi : i ∈ modAdderOn A B W t c d) : InGateSet i := by
  simp only [modAdderOn, List.mem_append] at hi
  rcases hi with (((((((((hi | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi) | hi
  all_goals first
    | exact inGateSet_of_mem_adderOn _ _ _ _ _ hi
    | exact inGateSet_of_mem_reversed (fun j hj => inGateSet_of_mem_adderOn _ _ _ _ j hj) hi
    | exact inGateSet_of_mem_xC hi
    | exact inGateSet_of_mem_cnotC hi
    | exact inGateSet_of_mem_resetC hi

/-- **The claim `GateSet`** (VBE §III, Fig. 1). -/
theorem gate_set : GateSet := fun n _ =>
  ⟨fun i hi => inGateSet_of_mem_adderOn n _ _ _ i hi,
    fun _ hi => inGateSet_of_mem_reversed (fun j hj => inGateSet_of_mem_adderOn n _ _ _ j hj) hi,
    fun _ hi => inGateSet_of_mem_modAdderOn hi⟩

end

end QCertBench.ADDERS
