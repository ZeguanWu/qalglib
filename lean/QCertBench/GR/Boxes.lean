import QCertBench.GR.Count

/-!
# GR: boxes from classical circuits

Proof of `ClassicalBoxes`: on the levels `m + 1`, Bennett's circuit of UNCOMPUTE on the Boolean
circuit `c m` (as in FIXEDPOINT's `ClassicalEvaluation` and CROT's `ComputedRotation`), with
`K = 6`. Level `0` has no input, and item `ARITH`'s Boolean model has no constants, so its angle
register, a constant, is loaded by `X` gates on the wires where it holds `1` (AA's `act_xList`).
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.Query QCertBench.StatePrep QCertBench.CROT Matrix

noncomputable section

variable {d' g : ℕ}

/-- The wires of the angle register at level `0`. -/
def angleWire (d' g : ℕ) (j : Fin d') : Fin (0 + d' + g) :=
  Fin.castAdd g (Fin.natAdd 0 j)

lemma angleWire_injective : Function.Injective (angleWire d' g) := fun a b h => by
  have := congrArg Fin.val h
  simpa [angleWire, Fin.ext_iff] using this

/-- The wires on which the constant `y` holds `1`. -/
def loadWires (d' g : ℕ) (y : Qubits d') : List (Fin (0 + d' + g)) :=
  ((List.finRange d').filter fun j => y j = 1).map (angleWire d' g)

/-- `X` on the wires where the constant `y` holds `1`. -/
def loadCircuit (d' g : ℕ) (y : Qubits d') : Circuit Gate (0 + d' + g) :=
  (loadWires d' g y).map fun i => ⟨Gate.X, AA.wire i⟩

lemma mem_loadWires (y : Qubits d') (j : Fin d') :
    angleWire d' g j ∈ loadWires d' g y ↔ y j = 1 := by
  simp [loadWires, angleWire_injective.eq_iff]

lemma act_loadCircuit (y : Qubits d') (i : Qubits 0) :
    act (Circuit.eval (fun _ s => s.mat) (loadCircuit d' g y))
        (ket (Fin.append (Fin.append i (0 : Qubits d')) (0 : Qubits g))) =
      ket (Fin.append (Fin.append i y) (0 : Qubits g)) := by
  have hnd : (loadWires d' g y).Nodup := ((List.nodup_finRange d').filter _).map angleWire_injective
  rw [loadCircuit, AA.act_xList _ hnd]
  congr 1
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · refine Fin.addCases (fun t => absurd t.isLt (Nat.not_lt_zero _)) (fun j => ?_) t
    show (if angleWire d' g j ∈ loadWires d' g y then _ else _) = _
    simp only [mem_loadWires]
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
    have hj : y j = 0 ∨ y j = 1 := by omega
    rcases hj with h | h <;> simp [h]
  · have hn : Fin.natAdd (0 + d') t ∉ loadWires d' g y := by
      intro hc
      rw [loadWires, List.mem_map] at hc
      obtain ⟨j, _, hj⟩ := hc
      have := congrArg Fin.val hj
      simp [angleWire] at this
      omega
    simp [hn]

lemma length_loadCircuit (y : Qubits d') : Circuit.size (loadCircuit d' g y) ≤ d' := by
  have h := List.length_filter_le (fun j => y j = 1) (List.finRange d')
  simpa [Circuit.size, loadCircuit, loadWires] using h

/-- The circuit of level `m`: `X` gates at level `0`, Bennett's circuit on the others. -/
def levelCircuit (y : Qubits d') (c : ∀ m : ℕ, BoolCircuit (m + 1) d' g) :
    ∀ m : ℕ, Circuit Gate (m + d' + g)
  | 0 => loadCircuit d' g y
  | m + 1 => UNCOMPUTE.bennett (c m)

lemma levelCircuit_gates (y : Qubits d') (c : ∀ m : ℕ, BoolCircuit (m + 1) d' g) :
    ∀ (m : ℕ), ∀ i ∈ levelCircuit y c m, InGateSet i
  | 0, i, hi => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi
    exact Or.inl rfl
  | m + 1, _, hi => UNCOMPUTE.inGateSet_of_mem_bennett (c m) hi

lemma levelCircuit_size (y : Qubits d') (c : ∀ m : ℕ, BoolCircuit (m + 1) d' g) :
    ∀ m : ℕ, Circuit.size (levelCircuit y c m) ≤ 6 * (g + d')
  | 0 => (length_loadCircuit y).trans (by omega)
  | m + 1 => UNCOMPUTE.length_bennett_le (c m)

/-- **Claim `ClassicalBoxes`**, with `K = 6`. -/
theorem classical_boxes : ClassicalBoxes := by
  refine ⟨6, fun n d' g F c hc => ?_⟩
  have hsize := fun m : Fin n => levelCircuit_size (F 0 0) c (m : ℕ)
  refine ⟨fun m => levelCircuit (F 0 0) c (m : ℕ), fun m => levelCircuit_gates _ c m, hsize, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    refine ⟨eval_gate_mem_unitaryGroup _, fun i => ?_⟩
    cases m with
    | zero =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact act_loadCircuit _ _
    | succ m =>
      have h := UNCOMPUTE.act_bennett (c m) i (0 : Qubits d')
      rw [zero_add, hc] at h
      exact h
  · rw [gateCost_grProgram]
    have hsum : ∑ m : Fin n, Circuit.size (levelCircuit (F 0 0) c (m : ℕ)) ≤
        n * (6 * (g + d')) := by
      calc _ ≤ ∑ _m : Fin n, 6 * (g + d') := Finset.sum_le_sum fun m _ => hsize m
        _ = n * (6 * (g + d')) := by simp
    show n * d' + 2 * ∑ m : Fin n, Circuit.size (levelCircuit (F 0 0) c (m : ℕ)) ≤ _
    omega

end

end QCertBench.GR
