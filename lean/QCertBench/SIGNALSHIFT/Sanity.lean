import QCertBench.SIGNALSHIFT.Statement

/-!
# SIGNALSHIFT: sanity checks

1. **The hypotheses of `DepthMonotone` hold together, with a real shift**
   (`ex_valid`, `ex_nemc`, `ex_onlyXY`): the pattern `ex` on qubits `0, 1, 2` (input `0`, output
   `2`), in run order `E_01, E_12, M_0^0, ^{s_0}[M_1^0], X_2^{s_1}, Z_2^{s_0}`, is valid, in standard
   form and measures in the `(X, Y)` plane, and its measurement of `1` has a Z-dependency.
2. **What signal shifting does to it** (`ex_shift`): the Z-signal of `M_1` becomes `0`, the
   correction `X_2^{s_1}` becomes `X_2^{s_0 + s_1}`, and `Z_2^{s_0}` is unchanged.
3. **Its depth** (`ex_path`, `ex_shift_no_arc`): `0 → 1 → 2` is a path of three vertices of the
   execution digraph of `ex`; after signal shifting no arc enters `1` (BK09's example, p. 10, has the
   same effect: "signal shifting has decreased the depth by one").
4. **The rules** (`ex_rule5`, `rule5_needs_ne_zero`): rule (5) applies to `^{s_0}[M_1^0]`, and it
   applies to no measurement whose Z-signal is `0` (DKP07: "when we write a `t` explicitly on the
   upper left of an `M`, we mean that `t ≠ 0`").
-/

namespace QCertBench.SIGNALSHIFT.Sanity

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.SIGNALSHIFT

/-- The example pattern, in run order: `E_01, E_12, M_0^0, ^{s_0}[M_1^0], X_2^{s_1}, Z_2^{s_0}`. -/
def ex : Pattern ℕ :=
  ⟨{0, 1, 2}, {0}, {2},
    [.E 0 1 (by decide), .E 1 2 (by decide), .M 0 .XY 0 Signal.zero Signal.zero,
      .M 1 .XY 0 Signal.zero (Signal.out 0), .X 2 (Signal.out 1), .Z 2 (Signal.out 0)]⟩

lemma ex_valid : ex.Valid :=
  of_decide_eq_true (by rfl)

lemma ex_nemc : NEMC ex.cmds :=
  ⟨[], [.E 0 1 (by decide), .E 1 2 (by decide)],
    [.M 0 .XY 0 Signal.zero Signal.zero, .M 1 .XY 0 Signal.zero (Signal.out 0)],
    [.X 2 (Signal.out 1), .Z 2 (Signal.out 0)], rfl, by simp,
    by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

lemma ex_onlyXY : OnlyXY ex := by
  intro c hc i p α s t h
  simp only [ex, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> cases h <;> rfl

/-- The measurement of `1` in `ex` has a Z-dependency. -/
lemma ex_zdep : Cmd.M 1 .XY 0 Signal.zero (Signal.out 0) ∈ ex.cmds ∧
    (Signal.out 0 : Signal ℕ) ≠ Signal.zero := by
  refine ⟨by simp [ex], fun h => ?_⟩
  have := congrArg Signal.dom h
  simp [Signal.out, Signal.zero] at this

/-- **What signal shifting does to `ex`**. -/
lemma ex_shift : (signalShift ex).cmds =
    [.E 0 1 (by decide), .E 1 2 (by decide), .M 0 .XY 0 Signal.zero Signal.zero,
      .M 1 .XY 0 Signal.zero Signal.zero, .X 2 ⟨0, {0, 1}⟩, .Z 2 (Signal.out 0)] := by
  simp [signalShift, ex, shiftList, shiftCmd, shiftSig, Signal.out, Signal.zero,
    HAdd.hAdd, Add.add, Signal.add, Finset.mem_symmDiff, Signal.mk.injEq]
  decide

/-- `0 → 1 → 2` is a path of the execution digraph of `ex`. -/
lemma ex_path : IsPath ex [0, 1, 2] := by
  refine ⟨by simp, by decide, by decide, ?_⟩
  refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
  · exact ⟨.M 1 .XY 0 Signal.zero (Signal.out 0), by simp [ex], rfl, by
      simp [Cmd.dom, Signal.out, Signal.zero]⟩
  · exact ⟨.X 2 (Signal.out 1), by simp [ex], rfl, by simp [Cmd.dom, Signal.out]⟩

/-- After signal shifting, no arc of the execution digraph enters `1`. -/
lemma ex_shift_no_arc (a : ℕ) : ¬ ExecArc (signalShift ex) a 1 := by
  rintro ⟨c, hc, ht, ha⟩
  rw [ex_shift] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [cmdTarget, Cmd.dom, Signal.zero]

/-- Rule (5) applies to `^{s_0}[M_1^0]`. -/
lemma ex_rule5 :
    SStep (embed [Cmd.M 1 .XY 0 Signal.zero (Signal.out 0)])
      [.cmd (.M 1 .XY 0 Signal.zero Signal.zero), .shift 1 (Signal.out 0)] :=
  Or.inl ⟨[], _, _, [], SRule.meas 1 0 Signal.zero (Signal.out 0) ex_zdep.2, rfl, rfl⟩

/-- Rule (5) applies to no measurement whose Z-signal is `0`. -/
lemma rule5_needs_ne_zero {Q : Type*} [DecidableEq Q] (i : Q) (α : ℝ) (s : Signal Q)
    (rhs : List (SCmd Q)) : ¬ SRule [.cmd (.M i .XY α s Signal.zero)] rhs := by
  intro h
  cases h with
  | meas _ _ _ _ ht => exact ht rfl

end QCertBench.SIGNALSHIFT.Sanity
