import QCertBench.STABSIM.Measure

/-!
# STABSIM: the simulation theorem

By induction over the circuit, for every machine whose tableau satisfies the invariant for `ψ`:
* `good_simulate`: after every run the invariant holds for the state of the branch;
* `count_simulate`: the fraction of random bit strings that give the outcomes `o` is `qProb C o ψ`.

Then `gottesmanKnill`, `measurementCases`, `proposition3`.
-/

namespace QCertBench.STABSIM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

variable {n : ℕ}

/-! ## One measurement -/

lemma measStep_some (a : Fin n) (coin : ZMod 2) (m : Machine n) {q : Fin n}
    (h : (findP a m.tab).val = some q) :
    (measStep a coin m).val = (coin, ⟨(measRandom a q coin m.tab).val, m.scratch⟩) := by
  simp only [measStep, Costed.val_bind, h, Costed.val_pure]
  rw [measRandom_val, Function.update_self]
  rfl

lemma measStep_none (a : Fin n) (coin : ZMod 2) (m : Machine n)
    (h : (findP a m.tab).val = none) :
    (measStep a coin m).val =
      ((measDet a m.tab m.scratch).val.r, ⟨m.tab, (measDet a m.tab m.scratch).val⟩) := by
  simp only [measStep, Costed.val_bind, h, Costed.val_pure]

lemma post_caseII {T : Tableau n} {ψ : State n} (hG : Good T ψ) (a : Fin n)
    (hnone : ∀ q, (T (.inr q)).x a ≠ 1) (S0 : Row n) :
    post (measProj (wire a)) ψ ![(measDet a T S0).val.r] = ψ ∧
      prob (measProj (wire a)) ψ ![(measDet a T S0).val.r] = 1 := by
  have h := measProj_caseII hG a hnone S0 (measDet a T S0).val.r
  rw [ite_eq_left rfl] at h
  refine ⟨?_, ?_⟩
  · rw [post, h, hG.norm]
    simp
  · rw [prob, h, hG.norm]
    norm_num

lemma none_iff (a : Fin n) (T : Tableau n) :
    (findP a T).val = none → ∀ q, (T (.inr q)).x a ≠ 1 :=
  (findP_none_iff a T).1

/-- The invariant after one measurement, for every random bit. -/
lemma good_measStep {m : Machine n} {ψ : State n} (hG : Good m.tab ψ) (a : Fin n)
    (coin : ZMod 2) :
    Good (measStep a coin m).val.2.tab (post (measProj (wire a)) ψ ![(measStep a coin m).val.1]) := by
  rcases h : (findP a m.tab).val with _ | q
  · rw [measStep_none a coin m h]
    rw [(post_caseII hG a (none_iff a m.tab h) m.scratch).1]
    exact hG
  · rw [measStep_some a coin m h]
    exact good_caseI hG (findP_some a m.tab h) coin

/-! ## Unfolding `simulate` -/

lemma simulate_gate (i : Instr CliffordGate n) (C : StabCircuit n) (cs : List (ZMod 2))
    (m : Machine n) :
    (simulate (.gate i :: C) cs m).val = (simulate C cs ⟨(gateStep i m.tab).val, m.scratch⟩).val :=
  rfl

lemma simulate_meas (a : Fin n) (C : StabCircuit n) (cs : List (ZMod 2)) (m : Machine n) :
    (simulate (.meas a :: C) cs m).val =
      ((measStep a (cs.headD 0) m).val.1 ::
          (simulate C cs.tail (measStep a (cs.headD 0) m).val.2).val.1,
        (simulate C cs.tail (measStep a (cs.headD 0) m).val.2).val.2) :=
  rfl

/-! ## The invariant on every run -/

theorem good_simulate (C : StabCircuit n) :
    ∀ (m : Machine n) (ψ : State n), Good m.tab ψ → ∀ cs : List (ZMod 2),
      Good (simulate C cs m).val.2.tab (qState C (simulate C cs m).val.1 ψ) := by
  induction C with
  | nil => intro m ψ hG cs; exact hG
  | cons ins C ih =>
    intro m ψ hG cs
    cases ins with
    | gate i =>
      rw [simulate_gate]
      exact ih _ _ (good_gate hG i) cs
    | meas a =>
      rw [simulate_meas]
      exact ih _ _ (good_measStep hG a _) _

/-! ## The distribution -/

lemma numMeas_gate (i : Instr CliffordGate n) (C : StabCircuit n) :
    StabCircuit.numMeas (.gate i :: C) = C.numMeas := by
  simp [StabCircuit.numMeas, StabInstr.isMeas]

lemma numMeas_meas (a : Fin n) (C : StabCircuit n) :
    StabCircuit.numMeas (.meas a :: C) = C.numMeas + 1 := by
  simp [StabCircuit.numMeas, List.countP_cons, StabInstr.isMeas]

lemma numGates_gate (i : Instr CliffordGate n) (C : StabCircuit n) :
    StabCircuit.numGates (.gate i :: C) = C.numGates + 1 := by
  simp [StabCircuit.numGates, StabInstr.isMeas]

lemma numGates_meas (a : Fin n) (C : StabCircuit n) :
    StabCircuit.numGates (.meas a :: C) = C.numGates := by
  simp [StabCircuit.numGates, StabInstr.isMeas]

/-- Splitting a random bit string into its first bit and the rest. -/
lemma card_filter_succ (k : ℕ) (P : (Fin (k + 1) → ZMod 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ x : ZMod 2, (Finset.univ.filter fun c : Fin k → ZMod 2 => P (Fin.cons x c)).card := by
  rw [Finset.card_filter, ← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]
  rfl

lemma ofFn_cons (k : ℕ) (x : ZMod 2) (c : Fin k → ZMod 2) :
    List.ofFn (Fin.cons x c : Fin (k + 1) → ZMod 2) = x :: List.ofFn c := by
  rw [List.ofFn_succ]
  simp

theorem count_simulate (C : StabCircuit n) :
    ∀ (m : Machine n) (ψ : State n), Good m.tab ψ → ∀ (k : ℕ), k = C.numMeas →
      ∀ o : List (ZMod 2),
        ((Finset.univ.filter fun c : Fin k → ZMod 2 =>
            (simulate C (List.ofFn c) m).val.1 = o).card : ℝ) / 2 ^ k = qProb C o ψ := by
  induction C with
  | nil =>
    intro m ψ _ k hk o
    simp only [StabCircuit.numMeas, List.countP_nil] at hk
    subst hk
    cases o with
    | nil =>
      simp [qProb, simulate]
    | cons b o =>
      simp [qProb, simulate]
  | cons ins C ih =>
    intro m ψ hG k hk o
    cases ins with
    | gate i =>
      rw [numMeas_gate] at hk
      exact ih ⟨(gateStep i m.tab).val, m.scratch⟩ _ (good_gate hG i) k hk o
    | meas a =>
      rw [numMeas_meas] at hk
      subst hk
      rw [card_filter_succ]
      simp only [ofFn_cons, simulate_meas, List.headD_cons, List.tail_cons]
      cases o with
      | nil =>
        simp [qProb]
      | cons b o =>
        simp only [List.cons.injEq]
        rcases h : (findP a m.tab).val with _ | q
        · -- Case II: the outcome does not depend on the random bit
          simp only [measStep_none a _ m h]
          have hnone := none_iff a m.tab h
          obtain ⟨hpost, hprob⟩ := post_caseII hG a hnone m.scratch
          set r := (measDet a m.tab m.scratch).val.r with hr
          have hG' : Good (⟨m.tab, (measDet a m.tab m.scratch).val⟩ : Machine n).tab ψ := hG
          have hIH := ih _ _ hG' (StabCircuit.numMeas C) rfl o
          by_cases hb : r = b
          · subst hb
            simp only [true_and, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            rw [qProb, hprob, hpost, ← hIH, pow_succ]
            push_cast
            field_simp
          · simp only [hb, false_and, Finset.filter_false, Finset.card_empty, Finset.sum_const_zero,
              Nat.cast_zero, zero_div]
            rw [qProb]
            have hm := measProj_caseII hG a hnone m.scratch b
            rw [ite_eq_right (Ne.symm hb)] at hm
            rw [prob, hm]
            simp
        · -- Case I: the outcome is the random bit
          simp only [measStep_some a _ m h]
          have hq := findP_some a m.tab h
          have hsum : ∀ f : ZMod 2 → ℕ, (∑ x : ZMod 2,
              (Finset.univ.filter fun c : Fin (StabCircuit.numMeas C) → ZMod 2 =>
                x = b ∧ (simulate C (List.ofFn c)
                  ⟨(measRandom a q x m.tab).val, m.scratch⟩).val.1 = o).card) =
              (Finset.univ.filter fun c : Fin (StabCircuit.numMeas C) → ZMod 2 =>
                (simulate C (List.ofFn c) ⟨(measRandom a q b m.tab).val, m.scratch⟩).val.1 = o).card := by
            intro _
            rw [Finset.sum_eq_single b]
            · simp
            · intro x _ hx
              simp [hx]
            · simp
          rw [hsum (fun _ => 0)]
          have hG' : Good (⟨(measRandom a q b m.tab).val, m.scratch⟩ : Machine n).tab
              (post (measProj (wire a)) ψ ![b]) := good_caseI hG hq b
          rw [qProb, prob_caseI hG hq b, ← ih _ _ hG' (StabCircuit.numMeas C) rfl o, pow_succ]
          field_simp

/-! ## The claims -/

/-- **The Gottesman–Knill theorem** with AG04's algorithm. -/
theorem gottesmanKnill : GottesmanKnill := by
  intro n C
  refine ⟨fun o => count_simulate C (initMachine n) (ketZero n) (good_init n) C.numMeas rfl o,
    fun c => ?_⟩
  have hG := good_simulate C (initMachine n) (ketZero n) (good_init n) (List.ofFn c)
  exact ⟨hG.norm, hG.fix, fun φ hφ hfix => hG.unique φ hφ hfix⟩

/-- **AG04's two cases of a measurement.** -/
theorem measurementCases : MeasurementCases := by
  intro n C c a
  have hG := good_simulate C (initMachine n) (ketZero n) (good_init n) (List.ofFn c)
  refine ⟨fun hsome b => ?_, fun hnone => ?_⟩
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hsome
    exact prob_caseI hG (findP_some a _ hq) b
  · exact (post_caseII hG a (none_iff a _ hnone) _).2

/-- **AG04 Proposition 3**, with `i·I` in (i)'s second clause. -/
theorem proposition3 : Proposition3 := by
  intro n C c
  have hG := good_simulate C (initMachine n) (ketZero n) (good_init n) (List.ofFn c)
  refine ⟨hG.closure_stab_eq, hG.closure_rows_eq, fun h k => ?_, fun h => ?_, fun i h hih => ?_⟩
  · exact (op_commute_iff _ _).2 (hG.symp_dd h k)
  · refine (op_anticommute_iff _ _).2 ?_
    rw [hG.symp_ds, ite_eq_left rfl]
  · refine (op_commute_iff _ _).2 ?_
    rw [hG.symp_ds, ite_eq_right hih]

end QCertBench.STABSIM
