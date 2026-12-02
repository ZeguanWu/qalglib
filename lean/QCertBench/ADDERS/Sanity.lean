import QCertBench.ADDERS.Main

/-!
# ADDERS: sanity checks of the statement

* **The networks are VBE's.** For two-digit numbers the plain adder unfolds to the gate blocks of
  Fig. 2 in Fig. 2's order (`plainAdder_two`); a reversed network is the reversed sequence of the
  same gates (`reversed_eq_reverse`); gate counts for small cases.
* **Non-vacuity.** For every `n ≥ 1` the hypotheses of `ModularAdder` hold together
  (`modular_hyps`), and those of `PlainAdder` and `Subtractor` hold with `b = 0` for every `n`;
  worked examples: `3 + 2 = 5`, and `2 + 2 mod 3 = 1`.
* **Issue ARITH-5.** VBE's printed carry relation "`c_i ← a_i AND b_i AND c_{i-1}`" is not what
  CARRY computes: on `|c, a, b, c'⟩ = |0, 1, 1, 0⟩` CARRY writes the carry `1`, while
  `a AND b AND c = 0`; the carry is what makes the sum correct (`carry_digit`).
* **Issue ARITH-6.** VBE's printed outputs of the reversed network have `a` and `b` exchanged:
  on `(a, b) = (1, 0)` it outputs `3`, not `a - b = 1` (`printed_subtraction_false`), and on
  `(0, 1)` it outputs `b - a = 1` with most significant qubit `0`, not `2^{n+1} - (b - a) = 3`
  with that qubit `1` (`printed_overflow_false`).
* **Issue ARITH-2.** The precondition `a, b < N` cannot be dropped: for `N = 1` the map
  `|a, b⟩ ↦ |a, a + b mod N⟩` sends `|0, 0⟩` and `|0, 1⟩` to the same state, which no unitary
  does (`precondition_needed`).
-/

namespace QCertBench.ADDERS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.UNCOMPUTE Matrix

noncomputable section

/-! ## The networks are VBE's -/

/-- **Fig. 2 for two-digit numbers**: CARRY on `c_0, a_0, b_0, c_1`, CARRY on
`c_1, a_1, b_1, b_2` (into the most significant qubit of the second register), the CNOT from `a_1`
to `b_1`, SUM on `c_1, a_1, b_1`, CARRY reversed on `c_0, a_0, b_0, c_1`, SUM on `c_0, a_0, b_0`. -/
theorem plainAdder_two : plainAdder 2 =
    carryC (plainC 2 0) (plainA 2 0) (plainB 2 0) (plainC 2 1) ++
      (carryC (plainC 2 1) (plainA 2 1) (plainB 2 1) (plainB 2 2) ++
        cnotC (plainA 2 1) (plainB 2 1) ++ sumC (plainC 2 1) (plainA 2 1) (plainB 2 1)) ++
      reversed (carryC (plainC 2 0) (plainA 2 0) (plainB 2 0) (plainC 2 1)) ++
      sumC (plainC 2 0) (plainA 2 0) (plainB 2 0) :=
  rfl

/-- An `X`, CNOT or Toffoli instruction is its own adjoint instruction. -/
lemma adjoint_instr_eq {M : ℕ} {i : Instr Gate M} (h : InGateSet i) :
    (⟨i.gate.adjoint, i.wires⟩ : Instr Gate M) = i := by
  obtain ⟨g, w⟩ := i
  rcases h with h | h | h <;> cases h <;> rfl

/-- **The reversed network is the reversed sequence of the same gates** (VBE Fig. 2 caption: "the
reversed sequence of elementary gates"). -/
theorem reversed_eq_reverse {M : ℕ} (C : Circuit Gate M) (hC : ∀ i ∈ C, InGateSet i) :
    reversed C = C.reverse := by
  rw [reversed, Circuit.inverse]
  congr 1
  conv_rhs => rw [← List.map_id C]
  exact List.map_congr_left fun i hi => adjoint_instr_eq (hC i hi)

/-- Gate counts: `8n - 2` for the plain adder, and `5 (8n - 2) + 2 · (number of 1-digits of N) + 4`
for the adder modulo `N`. -/
example : Circuit.size (plainAdder 1) = 6 ∧ Circuit.size (plainAdder 2) = 14 ∧
    Circuit.size (modAdder 2 ![1, 1]) = 78 ∧ Circuit.size (modAdder 2 ![1, 0]) = 76 := by
  decide

/-! ## Non-vacuity -/

lemma toNat_zero (n : ℕ) : toNat (0 : Qubits n) = 0 := by
  simp [CIRCUIT.toNat]

/-- The hypotheses of `PlainAdder` and `Subtractor` hold with `b = 0`, for every `n`. -/
example (n : ℕ) : toNat (0 : Qubits (n + 1)) < 2 ^ n := by
  rw [toNat_zero]
  positivity

/-- The hypotheses of `ModularAdder` hold together for every `n ≥ 1`. -/
theorem modular_hyps (n : ℕ) (hn : 1 ≤ n) :
    ∃ (N a : Qubits n) (b : Qubits (n + 1)), toNat a < toNat N ∧ toNat b < toNat N := by
  obtain ⟨N, _, hN⟩ := toNat_bijOn.surjOn (show 1 ∈ Set.Iio (2 ^ n) from
    Nat.one_lt_two_pow (by omega))
  refine ⟨N, 0, 0, ?_, ?_⟩ <;> rw [toNat_zero, hN] <;> omega

/-- **Example, VBE Eq. (9)**: `3 + 2 = 5` with two-digit numbers. -/
example : ∃ s : Qubits 3, toNat s = 5 ∧
    act (Circuit.eval (fun _ g => g.mat) (plainAdder 2))
        (ket (Fin.append (Fin.append (![1, 1] : Qubits 2) (![0, 1, 0] : Qubits 3)) 0)) =
      ket (Fin.append (Fin.append (![1, 1] : Qubits 2) s) 0) := by
  obtain ⟨s, hs, e⟩ := plain_adder 2 ![1, 1] ![0, 1, 0] (by decide)
  exact ⟨s, by rw [hs]; decide, e⟩

/-- **Example, VBE Eq. (10)**: `2 + 2 mod 3 = 1`. -/
example : ∃ s : Qubits 3, toNat s = 1 ∧
    act (Circuit.eval (fun _ g => g.mat) (modAdder 2 ![1, 1]))
        (ket (Fin.append (Fin.append (Fin.append (Fin.append (![1, 0] : Qubits 2)
          (![0, 1, 0] : Qubits 3)) (![1, 1] : Qubits 2)) (0 : Qubits 1)) (0 : Qubits 2))) =
      ket (Fin.append (Fin.append (Fin.append (Fin.append (![1, 0] : Qubits 2) s)
        (![1, 1] : Qubits 2)) (0 : Qubits 1)) (0 : Qubits 2)) := by
  obtain ⟨s, hs, e⟩ := modular_adder 2 ![1, 1] ![1, 0] ![0, 1, 0] (by decide) (by decide)
  exact ⟨s, by rw [hs]; decide, e⟩

/-! ## Issue ARITH-5: the printed carry relation -/

/-- CARRY on `|0, 1, 1, 0⟩` writes the carry `1` into `c'`. -/
example : act (Circuit.eval (fun _ g => g.mat) (carryC (0 : Fin 4) 1 2 3)) (ket ![0, 1, 1, 0]) =
    ket ![0, 1, 0, 1] := by
  rw [carry_sum.1]
  congr 1

/-- VBE's printed relation `a AND b AND c` differs from the carry at `a = b = 1`, `c = 0`. -/
example : carryBit 1 1 0 = 1 ∧ min (min (1 : Fin 2) 1) 0 = 0 := by
  decide

/-- The carry is what makes the sum of three bits: `a + b + c = (a ⊕ b ⊕ c) + 2 · carry`. -/
theorem carry_digit (a b c : Fin 2) :
    (a : ℕ) + b + c = ((a + b + c : Fin 2) : ℕ) + 2 * (carryBit a b c : ℕ) := by
  revert a b c
  decide

/-! ## Issue ARITH-6: the printed outputs of the reversed network -/

/-- On `(a, b) = (1, 0)` the reversed network outputs `2^{n+1} - (a - b) = 3`; VBE print
`(a, a - b)` when `a ≥ b`, which is `1`. -/
theorem printed_subtraction_false : ∃ s : Qubits 2,
    act (Circuit.eval (fun _ g => g.mat) (subtractor 1))
        (ket (Fin.append (Fin.append (![1] : Qubits 1) (![0, 0] : Qubits 2)) 0)) =
      ket (Fin.append (Fin.append (![1] : Qubits 1) s) 0) ∧
      toNat s = 3 ∧ toNat s ≠ toNat (![1] : Qubits 1) - toNat (![0, 0] : Qubits 2) := by
  obtain ⟨s, e, _, h2, _⟩ := subtractor_claim 1 ![1] ![0, 0] (by decide)
  have hs : toNat s = 3 := by
    rw [h2 (by decide)]
    decide
  exact ⟨s, e, hs, by rw [hs]; decide⟩

/-- On `(a, b) = (0, 1)` the reversed network outputs `b - a = 1`, and its most significant qubit
is `0`; VBE print `(a, 2^{n+1} - (b - a)) = 3` when `a < b`, with that qubit always `1`. -/
theorem printed_overflow_false : ∃ s : Qubits 2,
    act (Circuit.eval (fun _ g => g.mat) (subtractor 1))
        (ket (Fin.append (Fin.append (![0] : Qubits 1) (![0, 1] : Qubits 2)) 0)) =
      ket (Fin.append (Fin.append (![0] : Qubits 1) s) 0) ∧
      toNat s = 1 ∧ toNat s ≠ 2 ^ 2 - (toNat (![0, 1] : Qubits 2) - toNat (![0] : Qubits 1)) ∧
      s 0 ≠ 1 := by
  obtain ⟨s, e, h1, _, h3⟩ := subtractor_claim 1 ![0] ![0, 1] (by decide)
  have hs : toNat s = 1 := by
    rw [h1 (by decide)]
    decide
  refine ⟨s, e, hs, by rw [hs]; decide, fun h => ?_⟩
  have := h3.1 h
  revert this
  decide

/-! ## Issue ARITH-2: the precondition `a, b < N` -/

/-- A unitary maps distinct basis states to distinct states. -/
lemma eq_of_act_ket_eq {k : ℕ} {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) {x1 x2 : Qubits k}
    (h : act U (ket x1) = act U (ket x2)) : x1 = x2 := by
  have h' := congrArg (act Uᴴ) h
  rw [act_conjTranspose_act hU, act_conjTranspose_act hU] at h'
  by_contra hne
  have := congrArg (fun φ => φ x1) h'
  simp [ket_apply, hne] at this

/-- Without `a, b < N`, Eq. (10) fails: for `N = 1`, `|0, 0⟩` and `|0, 1⟩` would both go to
`|0, 0⟩`, but the network is unitary. -/
theorem precondition_needed : ¬ ∀ (a : Qubits 1) (b : Qubits 2), ∃ s : Qubits 2,
    toNat s = (toNat a + toNat b) % toNat (![1] : Qubits 1) ∧
      act (Circuit.eval (fun _ g => g.mat) (modAdder 1 ![1]))
          (ket (Fin.append (Fin.append (Fin.append (Fin.append a b) (![1] : Qubits 1))
            (0 : Qubits 1)) (0 : Qubits 1))) =
        ket (Fin.append (Fin.append (Fin.append (Fin.append a s) (![1] : Qubits 1))
          (0 : Qubits 1)) (0 : Qubits 1)) := by
  intro h
  obtain ⟨s1, hs1, e1⟩ := h ![0] ![0, 0]
  obtain ⟨s2, hs2, e2⟩ := h ![0] ![0, 1]
  have hN : toNat (![1] : Qubits 1) = 1 := by decide
  have hs : s1 = s2 := by
    refine toNat_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    rw [hs1, hs2, hN, Nat.mod_one, Nat.mod_one]
  subst hs
  have hx := eq_of_act_ket_eq
    (Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _) (e1.trans e2.symm)
  have := congrFun hx (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd 1 (1 : Fin 2)))))
  simp only [Fin.append_left, Fin.append_right] at this
  exact absurd this (by decide)

end

end QCertBench.ADDERS
