import QCertBench.APPROXREFL.Statement
import QCertBench.UNCOMPUTE.Basic
import QCertBench.AE.Program

/-!
# APPROXREFL: the calls of `R(P)`

Counted from the program: each copy of phase estimation makes `∑_{j<s} 2^j = 2^s − 1` calls of
controlled `W`; the `k` copies make `k(2^s − 1)`; the flip makes none; the inverse copies make as
many calls of controlled `W†`.
-/

namespace QCertBench.APPROXREFL

open QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {q : ℕ}

lemma calls_flatMap {α : Type} {n : ℕ} (c : Call) (f : α → WProgram q n) :
    ∀ l : List α, Program.calls () c (l.flatMap f) = (l.map fun a => Program.calls () c (f a)).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, UNCOMPUTE.calls_append, calls_flatMap c f l, List.map_cons,
      List.sum_cons]

lemma queries_flatMap {α : Type} {n : ℕ} (f : α → WProgram q n) :
    ∀ l : List α, Program.queries (l.flatMap f) = (l.map fun a => Program.queries (f a)).sum
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, UNCOMPUTE.queries_append, queries_flatMap f l, List.map_cons,
      List.sum_cons]

lemma calls_ctrlPow (s : ℕ) (j : Fin s) (c : Call) :
    Program.calls () c (ctrlPow s q j) = if c = Call.ctrl then 2 ^ (j : ℕ) else 0 := by
  simp only [Program.calls, Circuit.count, ctrlPow, List.countP_replicate]
  cases c <;> rfl

lemma queries_ctrlPow (s : ℕ) (j : Fin s) : Program.queries (ctrlPow s q j) = 2 ^ (j : ℕ) := by
  simp only [Program.queries, Circuit.count, ctrlPow, List.countP_replicate]
  rfl

lemma sum_two_pow : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_two_pow n, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

lemma sum_fin_two_pow (s : ℕ) : ((List.finRange s).map fun j : Fin s => 2 ^ (j : ℕ)).sum = 2 ^ s - 1 := by
  rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) s, sum_two_pow]

lemma calls_phaseEst (s : ℕ) (c : Call) :
    Program.calls () c (phaseEst s q) = if c = Call.ctrl then 2 ^ s - 1 else 0 := by
  rw [phaseEst, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, UNCOMPUTE.calls_ofCircuit,
    UNCOMPUTE.calls_ofCircuit, calls_flatMap]
  simp only [calls_ctrlPow, zero_add, add_zero]
  by_cases hc : c = Call.ctrl
  · simp only [hc, if_true]
    exact sum_fin_two_pow s
  · simp [hc]

lemma queries_phaseEst (s : ℕ) : Program.queries (phaseEst s q) = 2 ^ s - 1 := by
  rw [phaseEst, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, UNCOMPUTE.queries_ofCircuit,
    UNCOMPUTE.queries_ofCircuit, queries_flatMap]
  simp only [queries_ctrlPow, zero_add, add_zero]
  exact sum_fin_two_pow s

lemma sum_fin_const (k m : ℕ) : ((List.finRange k).map fun _ : Fin k => m).sum = k * m := by
  rw [← Fin.sum_univ_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma calls_estimates (k s : ℕ) (c : Call) :
    Program.calls () c (estimates k s q) = k * (if c = Call.ctrl then 2 ^ s - 1 else 0) := by
  rw [estimates, calls_flatMap]
  have h : ∀ i : Fin k, Program.calls () c
      (Circuit.mapWires (copyWires k s q i) (phaseEst s q)) = Program.calls () c (phaseEst s q) :=
    fun i => AE.count_mapWires _ _ _
  simp only [h, calls_phaseEst]
  exact sum_fin_const k _

lemma queries_estimates (k s : ℕ) : Program.queries (estimates k s q) = k * (2 ^ s - 1) := by
  rw [estimates, queries_flatMap]
  have h : ∀ i : Fin k, Program.queries
      (Circuit.mapWires (copyWires k s q i) (phaseEst s q)) = Program.queries (phaseEst s q) :=
    fun i => AE.count_mapWires _ _ _
  simp only [h, queries_phaseEst]
  exact sum_fin_const k _

/-- The call of the inverse: `W ↔ W†`, controlled `W ↔` controlled `W†`. -/
def flipCall : Call → Call
  | .fwd => .inv
  | .inv => .fwd
  | .ctrl => .ctrlInv
  | .ctrlInv => .ctrl

lemma calls_dagger {n : ℕ} (P : WProgram q n) (c : Call) :
    Program.calls () c (dagger P) = Program.calls () (flipCall c) P := by
  simp only [Program.calls, Circuit.count, dagger, Circuit.inverse, List.countP_reverse,
    List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩
  · rfl
  · cases i
    cases b <;> cases c <;> rfl

lemma queries_dagger {n : ℕ} (P : WProgram q n) :
    Program.queries (dagger P) = Program.queries P := by
  simp only [Program.queries, Circuit.count, dagger, Circuit.inverse, List.countP_reverse,
    List.countP_map]
  congr 1
  funext i
  obtain ⟨g, w⟩ := i
  rcases g with g | ⟨i, b⟩ <;> rfl

lemma calls_approxRefl (k s : ℕ) (c : Call) :
    Program.calls () c (approxRefl k s q) =
      Program.calls () c (estimates k s q) + Program.calls () (flipCall c) (estimates k s q) := by
  rw [approxRefl, UNCOMPUTE.calls_append, UNCOMPUTE.calls_append, flip,
    UNCOMPUTE.calls_ofCircuit, calls_dagger, add_zero]

/-- **The calls of `R(P)`** (Theorem 6, property 1). -/
theorem calls : Calls := by
  intro k s q
  have hq : Program.queries (approxRefl k s q) = 2 * k * (2 ^ s - 1) := by
    rw [approxRefl, UNCOMPUTE.queries_append, UNCOMPUTE.queries_append, flip,
      UNCOMPUTE.queries_ofCircuit, queries_dagger, add_zero, queries_estimates]
    ring
  refine ⟨?_, ?_, ?_, ?_, hq, ?_⟩
  · rw [calls_approxRefl, calls_estimates, calls_estimates]
    simp [flipCall]
  · rw [calls_approxRefl, calls_estimates, calls_estimates]
    simp [flipCall]
  · rw [calls_approxRefl, calls_estimates, calls_estimates]
    simp [flipCall]
  · rw [calls_approxRefl, calls_estimates, calls_estimates]
    simp [flipCall]
  · rw [hq]
    calc 2 * k * (2 ^ s - 1) ≤ 2 * k * 2 ^ s := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = k * 2 ^ (s + 1) := by ring

end

end QCertBench.APPROXREFL
