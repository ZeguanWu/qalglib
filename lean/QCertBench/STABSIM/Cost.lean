import QCertBench.STABSIM.Simulation

/-!
# STABSIM: the step counts

Counted on the programs of `Model.lean`:
* a gate: `2n` steps, one per row (`gateStep_cost`);
* `rowsum`: `2n + 1` (`rowsum_cost`);
* a measurement: `findP` takes `n`; Case I at most `2n(2n + 2)` for the `rowsum` loop and `n + 1` for
  each of the two row writes; Case II `n + 1` for clearing the scratch row and at most `n(2n + 2)` for
  its loop. In all, at most `4n² + 7n + 2 ≤ 7(n + 1)²`.

`costs` takes `K = 7`.
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

variable {n : ℕ}

lemma measRandom_cost_le (a q : Fin n) (coin : ZMod 2) (T : Tableau n) :
    (measRandom a q coin T).cost ≤ 2 * n * (2 * n + 2) + 2 * (n + 1) := by
  simp only [measRandom, Costed.cost_bind, writeRow_cost]
  have hloop := forEach_cost_le (allRows n)
    (fun T i => if i ≠ .inr q ∧ (T i).x a = 1 then do
        let R ← rowsum (T i) (T (.inr q))
        pure (Function.update T i R)
      else pure T) (2 * n + 1) (fun T i => by
        split_ifs
        · simp [rowsum_cost]
        · simp) T
  rw [length_allRows, show 2 * n + 1 + 1 = 2 * n + 2 by ring] at hloop
  omega

lemma measDet_cost_le (a : Fin n) (T : Tableau n) (S : Row n) :
    (measDet a T S).cost ≤ (n + 1) + n * (2 * n + 2) := by
  simp only [measDet, Costed.cost_bind, writeBits_cost]
  have hloop := forEach_cost_le (List.finRange n)
    (fun S i => if (T (.inl i)).x a = 1 then rowsum S (T (.inr i)) else pure S) (2 * n + 1)
    (fun S i => by
      split_ifs
      · simp [rowsum_cost]
      · simp) ((writeBits (zeroRow n) S).val)
  rw [List.length_finRange, show 2 * n + 1 + 1 = 2 * n + 2 by ring] at hloop
  omega

lemma measStep_cost_le (a : Fin n) (coin : ZMod 2) (m : Machine n) :
    (measStep a coin m).cost ≤ 7 * (n + 1) ^ 2 := by
  simp only [measStep, Costed.cost_bind, findP_cost]
  rcases h : (findP a m.tab).val with _ | q
  · simp only [Costed.cost_bind, Costed.cost_pure, add_zero]
    have := measDet_cost_le a m.tab m.scratch
    nlinarith
  · simp only [Costed.cost_bind, Costed.cost_pure, add_zero]
    have := measRandom_cost_le a q coin m.tab
    nlinarith

lemma simulate_cost_le (C : StabCircuit n) :
    ∀ (cs : List (ZMod 2)) (m : Machine n),
      (simulate C cs m).cost ≤ 7 * ((n + 1) * C.numGates + (n + 1) ^ 2 * C.numMeas) := by
  induction C with
  | nil => intro cs m; simp [simulate]
  | cons ins C ih =>
    intro cs m
    cases ins with
    | gate i =>
      rw [numGates_gate, numMeas_gate]
      show (gateStep i m.tab).cost + (simulate C cs ⟨(gateStep i m.tab).val, m.scratch⟩).cost ≤ _
      rw [gateStep_cost]
      have := ih cs ⟨(gateStep i m.tab).val, m.scratch⟩
      nlinarith
    | meas a =>
      rw [numGates_meas, numMeas_meas]
      show (measStep a (cs.headD 0) m).cost +
        ((simulate C cs.tail (measStep a (cs.headD 0) m).val.2).cost + 0) ≤ _
      have h1 := measStep_cost_le a (cs.headD 0) m
      have h2 := ih cs.tail (measStep a (cs.headD 0) m).val.2
      nlinarith

/-- **AG04's costs**: `O(n)` per gate and `O(n²)` per measurement, with `K = 7`. -/
theorem costs : Costs := by
  refine ⟨7, fun n => ⟨fun i T => ?_, fun a coin m => measStep_cost_le a coin m,
    fun C cs m => simulate_cost_le C cs m⟩⟩
  rw [gateStep_cost]
  omega

/-- **AG04's storage**: `2n(2n + 1)` bits. -/
theorem tableauBits : TableauBits := by
  intro n
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_congr (Row.equivProd n), Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, ← pow_succ, ← pow_add, ← pow_mul]
  congr 1
  ring

end QCertBench.STABSIM
