import QCertBench.BBSTATEPREP.Amplify

/-!
# BBSTATEPREP: the cost (claim `Cost`)

The counts are read off the runs: AMPTRANS's `run` has `n` Toffoli gates and `n` measurements
(AMPTRANS's `Cost`); the Hadamards and the reflections (`X`, phase gates and AA's multi-controlled
`mcz`) have none; each `𝒜` and `𝒜⁻¹` calls `amp` once. The bounds use `θ ≥ sin θ = ‖α̃‖₂/√d`.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS

noncomputable section

variable {k n : ℕ}

/-! ## Counting through the alphabet -/

lemma count_ofRun (p : ∀ j, BSym k n j → Bool) (C : Circuit MGate (Size k n)) :
    Circuit.count p (ofRun C) = Circuit.count (fun j g => p j (BSym.run g)) C := by
  simp only [Circuit.count, ofRun, List.countP_map]
  rfl

lemma count_callAmp (p : ∀ j, BSym k n j → Bool) :
    Circuit.count p ([callAmp k n] : BProgram k n) =
      if p (k + n) (BSym.box BoxSym.fwd) then 1 else 0 := by
  simp [Circuit.count, callAmp]

/-- Gates of `X`, `H`, the phase gates and AA's `mcz` are not Toffoli gates. -/
lemma mcz_not_toffoli : ∀ j : ℕ, isToffoli ⟨(AA.mcz j).1, MGate.gate (AA.mcz j).2⟩ = false
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

lemma count_lift_eq_zero {M : ℕ} (p : (Σ j, MGate j) → Bool) (C : Circuit Gate M)
    (h : ∀ i ∈ C, p ⟨i.arity, MGate.gate i.gate⟩ = false) :
    Circuit.count (fun j s => p ⟨j, s⟩) (lift C) = 0 := by
  simp only [Circuit.count, lift, List.countP_map]
  rw [List.countP_eq_zero]
  intro i hi
  simpa using h i hi

lemma toff_zeroRefl : ∀ (N : ℕ) (i : Instr Gate N), i ∈ AA.zeroRefl N →
    isToffoli ⟨i.arity, MGate.gate i.gate⟩ = false
  | 0, i, hi => by simp [AA.zeroRefl] at hi
  | j + 1, i, hi => by
    simp only [AA.zeroRefl, List.mem_append, AA.xLayer, AA.negOne, List.mem_map,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with ((⟨t, -, rfl⟩ | rfl) | ⟨t, -, rfl⟩) | (rfl | rfl | rfl | rfl)
    all_goals first | rfl | exact mcz_not_toffoli j

lemma count_toff_reflGood :
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (lift (reflGood k n)) = 0 := by
  refine count_lift_eq_zero _ _ fun i hi => ?_
  simp only [reflGood, Circuit.mapWires, List.mem_map, List.mem_append] at hi
  obtain ⟨i', hi', rfl⟩ := hi
  rcases hi' with hi' | hi'
  · exact toff_zeroRefl (n + 1) i' hi'
  · simp only [AA.negOne, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl <;> rfl

lemma count_toff_reflZero :
    Circuit.count (fun j s => isToffoli ⟨j, s⟩) (lift (reflZero k n)) = 0 :=
  count_lift_eq_zero _ _ fun i hi => toff_zeroRefl _ i hi

lemma count_toff_outH : Circuit.count (fun j s => isToffoli ⟨j, s⟩) (lift (outH k n)) = 0 := by
  refine count_lift_eq_zero _ _ fun i hi => ?_
  simp only [outH, List.mem_map] at hi
  obtain ⟨t, -, rfl⟩ := hi
  rfl

lemma count_meas_lift {M : ℕ} (C : Circuit Gate M) :
    Circuit.count (fun j s => isMeasurement ⟨j, s⟩) (lift C) = 0 :=
  count_lift_eq_zero _ _ fun _ _ => rfl

/-! ## The counts of the pieces -/

lemma counts_prepA (o : Fin n → Fin 2) :
    Circuit.count isAmp (prepA k n o) = 1 ∧ Circuit.count isToff (prepA k n o) = n ∧
      Circuit.count isMeas (prepA k n o) = n := by
  obtain ⟨hc, -⟩ := cost k n
  obtain ⟨-, hT, -, hM, -⟩ := hc o
  refine ⟨?_, ?_, ?_⟩
  · rw [prepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    simp [isAmp, Circuit.count]
  · rw [prepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    exact by simpa [isToff, count_toff_outH] using hT
  · rw [prepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    exact by simpa [isMeas, count_meas_lift] using hM

lemma counts_unprepA (o : Fin n → Fin 2) :
    Circuit.count isAmp (unprepA k n o) = 1 ∧ Circuit.count isToff (unprepA k n o) = n ∧
      Circuit.count isMeas (unprepA k n o) = n := by
  obtain ⟨hc, -⟩ := cost k n
  obtain ⟨-, hT, -, hM, -⟩ := hc o
  refine ⟨?_, ?_, ?_⟩
  · rw [unprepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    simp [isAmp, Circuit.count]
  · rw [unprepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    exact by simpa [isToff, count_toff_outH] using hT
  · rw [unprepA, AA.count_append, AA.count_append, ofGates, count_ofRun, count_ofRun,
      count_callAmp]
    exact by simpa [isMeas, count_meas_lift] using hM

lemma counts_round (o₁ o₂ : Fin n → Fin 2) :
    Circuit.count isAmp (round k n o₁ o₂) = 2 ∧ Circuit.count isToff (round k n o₁ o₂) = 2 * n ∧
      Circuit.count isMeas (round k n o₁ o₂) = 2 * n := by
  obtain ⟨a1, t1, m1⟩ := counts_unprepA (k := k) o₁
  obtain ⟨a2, t2, m2⟩ := counts_prepA (k := k) o₂
  refine ⟨?_, ?_, ?_⟩
  · rw [round, AA.count_append, AA.count_append, AA.count_append, a1, a2, ofGates, ofGates,
      count_ofRun, count_ofRun]
    simp [isAmp, Circuit.count]
  · rw [round, AA.count_append, AA.count_append, AA.count_append, t1, t2, ofGates, ofGates,
      count_ofRun, count_ofRun]
    have h1 := count_toff_reflGood (k := k) (n := n)
    have h2 := count_toff_reflZero (k := k) (n := n)
    simp only [isToff] at h1 h2 ⊢
    rw [h1, h2]
    ring
  · rw [round, AA.count_append, AA.count_append, AA.count_append, m1, m2, ofGates, ofGates,
      count_ofRun, count_ofRun]
    have h1 := count_meas_lift (reflGood k n)
    have h2 := count_meas_lift (reflZero k n)
    simp only [isMeas] at h1 h2 ⊢
    rw [h1, h2]
    ring

lemma count_rounds (p : ∀ j, BSym k n j → Bool) (c : ℕ)
    (hc : ∀ o₁ o₂ : Fin n → Fin 2, Circuit.count p (round k n o₁ o₂) = c) {β : Type}
    (g₁ g₂ : β → Fin n → Fin 2) :
    ∀ l : List β, Circuit.count p (l.map fun r => round k n (g₁ r) (g₂ r)).flatten = l.length * c
  | [] => by simp [Circuit.count]
  | r :: l => by
    rw [List.map_cons, List.flatten_cons, AA.count_append, hc, count_rounds p c hc g₁ g₂ l,
      List.length_cons]
    ring

/-! ## The bound on the rounds -/

lemma rounds_bound {val : Qubits k → Qubits n} (hne : ∃ e, val e ≠ 0) {θ : ℝ}
    (hθ : Real.sin θ ^ 2 = norm2 (tilde val) ^ 2 / 2 ^ k) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) :
    (⌊Real.pi / (4 * θ)⌋₊ : ℝ) ≤ Real.pi / 4 * (Real.sqrt (2 ^ k) / norm2 (tilde val)) := by
  have hS := norm2_tilde_pos hne
  have h2k : (0 : ℝ) < Real.sqrt (2 ^ k) := Real.sqrt_pos.2 (by positivity)
  have hsin : Real.sin θ = norm2 (tilde val) / Real.sqrt (2 ^ k) := by
    have hs0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    rw [← Real.sqrt_sq hs0, hθ, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hS.le]
  have hsinpos : 0 < Real.sin θ := by
    rw [hsin]
    positivity
  have hθpos : 0 < θ := lt_of_lt_of_le hsinpos (Real.sin_le hθ0)
  calc (⌊Real.pi / (4 * θ)⌋₊ : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
    _ ≤ Real.pi / (4 * Real.sin θ) := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        linarith [Real.sin_le hθ0]
    _ = Real.pi / 4 * (Real.sqrt (2 ^ k) / norm2 (tilde val)) := by
        rw [hsin]
        field_simp

/-- **Claim `Cost`.** -/
theorem cost_claim : Cost := by
  refine ⟨fun k n m o => ?_, fun k n val hne θ hθ hθ0 hθ1 => ?_⟩
  · obtain ⟨a0, t0, m0⟩ := counts_prepA (k := k) (o ⟨0, by omega⟩)
    have hl : (List.finRange m).length = m := List.length_finRange
    refine ⟨?_, ?_, ?_⟩
    · rw [bbRun, AA.count_append, AA.count_append, a0,
        count_rounds isAmp 2 (fun o₁ o₂ => (counts_round o₁ o₂).1) _ _, hl, count_callAmp]
      simp only [isAmp, if_true]
      ring
    · rw [bbRun, AA.count_append, AA.count_append, t0,
        count_rounds isToff (2 * n) (fun o₁ o₂ => (counts_round o₁ o₂).2.1) _ _, hl,
        count_callAmp]
      simp only [isToff, Bool.false_eq_true, if_false]
      ring
    · rw [bbRun, AA.count_append, AA.count_append, m0,
        count_rounds isMeas (2 * n) (fun o₁ o₂ => (counts_round o₁ o₂).2.2) _ _, hl,
        count_callAmp]
      simp only [isMeas, Bool.false_eq_true, if_false]
      ring
  · have hb := rounds_bound hne hθ hθ0 hθ1
    set m := ⌊Real.pi / (4 * θ)⌋₊
    set q := Real.sqrt (2 ^ k) / norm2 (tilde val)
    constructor
    · push_cast
      linarith
    · push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have := mul_le_mul_of_nonneg_left hb hn
      nlinarith

end

end QCertBench.BBSTATEPREP
