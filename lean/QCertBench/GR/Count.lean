import QCertBench.GR.Run

/-!
# GR: the cost, from the program

Proof of `Cost`: the instruction lists of `grLevel` and `grLevels` are counted directly, so calls,
queries, gates and `gateCost` all come from the program whose run `QCertBench.GR.Run` follows.
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.Query QCertBench.StatePrep QCertBench.CROT Matrix

noncomputable section

variable {n d' w m : ℕ}

/-! ## The rotation part -/

/-- The rotation part of level `m`. -/
abbrev rotPartOf (n d' w m : ℕ) (hm : m < n) : GRProgram n d' w :=
  Program.ofCircuit ((rotCircuit Real.pi d').mapWires (rotSignalWires n d' w m hm))

lemma length_rotPartOf (hm : m < n) : (rotPartOf n d' w m hm).length = d' := by
  simp [Program.ofCircuit, Circuit.mapWires, rotCircuit]

lemma rotPartOf_props (T : Fin n → ℕ) (hm : m < n) {i : Instr _ (n + (d' + w))}
    (hi : i ∈ rotPartOf n d' w m hm) :
    isProgCtrlRy i.arity i.gate = true ∧ instrCost T i = 1 := by
  obtain ⟨i1, hi1, rfl⟩ := List.mem_map.1 hi
  obtain ⟨i2, hi2, rfl⟩ := List.mem_map.1 hi1
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi2
  exact ⟨rfl, rfl⟩

lemma sum_map_eq_length {α : Type*} (f : α → ℕ) :
    ∀ L : List α, (∀ a ∈ L, f a = 1) → (L.map f).sum = L.length
  | [], _ => rfl
  | a :: L, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      sum_map_eq_length f L fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons, add_comm]

/-! ## One level -/

lemma calls_grLevel (m' : Fin n) (c : Call) (hm : m < n) :
    Program.calls m' c (grLevel n d' w m hm) =
      (if m = (m' : ℕ) ∧ c = Call.fwd then 1 else 0) +
        if m = (m' : ℕ) ∧ c = Call.inv then 1 else 0 := by
  rw [grLevel, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit, add_zero]
  congr 1
  · simp only [Program.calls, Circuit.count, List.countP_cons, List.countP_nil, zero_add,
      Sum.elim_inr, BoxSym.call, decide_eq_true_eq, Fin.ext_iff, eq_comm (a := Call.fwd)]
  · simp only [Program.calls, Circuit.count, List.countP_cons, List.countP_nil, zero_add,
      Sum.elim_inr, BoxSym.call, decide_eq_true_eq, Fin.ext_iff, eq_comm (a := Call.inv)]

lemma queries_grLevel (hm : m < n) : Program.queries (grLevel n d' w m hm) = 2 := by
  rw [grLevel, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit]
  rfl

lemma count_grLevel (hm : m < n) :
    Circuit.count isProgCtrlRy (grLevel n d' w m hm) = d' := by
  simp only [grLevel, Circuit.count, List.countP_append]
  have h : List.countP (fun i : Instr _ (n + (d' + w)) => isProgCtrlRy i.arity i.gate)
      (rotPartOf n d' w m hm) = d' := by
    rw [List.countP_eq_length.2 fun i hi => ?_, length_rotPartOf]
    exact (rotPartOf_props (fun _ => 0) hm hi).1
  rw [h]
  simp [isProgCtrlRy]

lemma length_grLevel (hm : m < n) : (grLevel n d' w m hm).length = 2 + d' := by
  rw [grLevel, List.length_append, List.length_append, length_rotPartOf]
  simp only [List.length_cons, List.length_nil]
  omega

lemma gateCost_grLevel (T : Fin n → ℕ) (hm : m < n) :
    gateCost T (grLevel n d' w m hm) = d' + 2 * T ⟨m, hm⟩ := by
  have h : (List.map (instrCost T) (rotPartOf n d' w m hm)).sum = d' := by
    rw [sum_map_eq_length _ _ fun i hi => (rotPartOf_props T hm hi).2, length_rotPartOf]
  rw [gateCost, grLevel, List.map_append, List.map_append, List.sum_append, List.sum_append, h]
  show T ⟨m, hm⟩ + 0 + d' + (T ⟨m, hm⟩ + 0) = _
  omega

lemma props_grLevel (hm : m < n) (i : Instr _ (n + (d' + w))) (hi : i ∈ grLevel n d' w m hm) :
    i.gate.isRight = true ∨ isProgCtrlRy i.arity i.gate = true := by
  rw [grLevel, List.mem_append, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · rw [List.mem_singleton] at hi
    subst hi
    exact Or.inl rfl
  · exact Or.inr (rotPartOf_props (fun _ => 0) hm hi).1
  · rw [List.mem_singleton] at hi
    subst hi
    exact Or.inl rfl

/-! ## All levels -/

lemma grLevels_succ (k : ℕ) (hk : k + 1 ≤ n) :
    grLevels n d' w (k + 1) hk =
      grLevels n d' w k (Nat.le_of_succ_le hk) ++ grLevel n d' w k (Nat.lt_of_succ_le hk) :=
  rfl

lemma calls_grLevels (m' : Fin n) (c : Call) :
    ∀ (k : ℕ) (hk : k ≤ n), Program.calls m' c (grLevels n d' w k hk) =
      if (m' : ℕ) < k then (if c = Call.fwd then 1 else 0) + (if c = Call.inv then 1 else 0) else 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [grLevels_succ, UNCOMPUTE.calls_append, calls_grLevels m' c k, calls_grLevel]
    by_cases h1 : (m' : ℕ) < k
    · have h2 : k ≠ (m' : ℕ) := by omega
      have h3 : (m' : ℕ) < k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : k = (m' : ℕ)
      · have h3 : (m' : ℕ) < k + 1 := by omega
        simp [h2]
      · have h3 : ¬ (m' : ℕ) < k + 1 := by omega
        simp [h1, h2, h3]

lemma queries_grLevels : ∀ (k : ℕ) (hk : k ≤ n), Program.queries (grLevels n d' w k hk) = 2 * k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [grLevels_succ, UNCOMPUTE.queries_append, queries_grLevels k, queries_grLevel]
    ring

lemma count_grLevels :
    ∀ (k : ℕ) (hk : k ≤ n), Circuit.count isProgCtrlRy (grLevels n d' w k hk) = k * d'
  | 0, _ => by simp [grLevels, Circuit.count]
  | k + 1, hk => by
    have h1 := count_grLevels k (Nat.le_of_succ_le hk)
    have h2 := count_grLevel (d' := d') (w := w) (Nat.lt_of_succ_le hk)
    simp only [Circuit.count] at h1 h2 ⊢
    rw [grLevels_succ, List.countP_append, h1, h2]
    ring

lemma length_grLevels : ∀ (k : ℕ) (hk : k ≤ n), (grLevels n d' w k hk).length = 2 * k + k * d'
  | 0, _ => by simp [grLevels]
  | k + 1, hk => by
    rw [grLevels_succ, List.length_append, length_grLevels k, length_grLevel]
    ring

lemma props_grLevels :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Instr _ (n + (d' + w))), i ∈ grLevels n d' w k hk →
      i.gate.isRight = true ∨ isProgCtrlRy i.arity i.gate = true
  | 0, _, _, hi => by simp [grLevels] at hi
  | k + 1, hk, i, hi => by
    rw [grLevels_succ, List.mem_append] at hi
    rcases hi with hi | hi
    · exact props_grLevels k _ i hi
    · exact props_grLevel _ i hi

lemma gateCost_grLevels (T : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), gateCost T (grLevels n d' w k hk) =
      k * d' + 2 * ∑ j ∈ Finset.range k, if h : j < n then T ⟨j, h⟩ else 0
  | 0, _ => by simp [gateCost, grLevels]
  | k + 1, hk => by
    have h1 := gateCost_grLevels T k (Nat.le_of_succ_le hk)
    have h2 := gateCost_grLevel (d' := d') (w := w) T (Nat.lt_of_succ_le hk)
    have hlt : k < n := Nat.lt_of_succ_le hk
    simp only [gateCost] at h1 h2 ⊢
    rw [grLevels_succ, List.map_append, List.sum_append, h1, h2, Finset.sum_range_succ,
      dite_eq_left hlt]
    ring

lemma gateCost_grProgram (T : Fin n → ℕ) :
    gateCost T (grProgram n d' w) = n * d' + 2 * ∑ m, T m := by
  rw [grProgram, gateCost_grLevels T n le_rfl, ← Fin.sum_univ_eq_sum_range]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dite_eq_left m.isLt]

/-- **Claim `Cost`**. -/
theorem cost : Cost := by
  intro n d' w
  refine ⟨fun m => ?_, queries_grLevels n le_rfl, count_grLevels n le_rfl,
    props_grLevels n le_rfl, ?_, gateCost_grProgram⟩
  · simp [grProgram, calls_grLevels, m.isLt]
  · exact length_grLevels n le_rfl

end

end QCertBench.GR
