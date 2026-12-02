import QCertBench.STANDARD.Statement

/-!
# STANDARD: sanity checks

1. **The hypotheses of `EMCForm` hold together with real rewriting** (`example_hyps`,
   `example_rewrites`): the pattern `[X_1^1, E_12, M_1^0]` (run order) satisfies (D1), has no `N`
   command and measures in the `(X, Y)` plane; it rewrites by `EX`, `MX` and a free commutation of
   a correction to `[E_12, M_1, Z_2^1]` (the measurement with X-signal `0 + 1`), which is standard
   and in EMC form.
2. **Each condition of `EMCForm` is needed** (DKP07 Theorem 3 prints none of them):
   * an `N` command (`withPrep`): `[M_1, N_3, E_34]` is a definite pattern that is standard and not
     in NEMC form, so with explicit preparations the printed conclusion fails (issue MC-4: DKP07
     elides the `N` commands);
   * a measurement outside the `(X, Y)` plane (`xzPlane`): `[X_1^1, M_1^{(X,Z),0}]` is standard and
     not in EMC form, since `MX` is a rule for `(X, Y)` measurements only;
   * (D1) violated (`notD1`): `[M_1, E_12]` is standard and not in EMC form.
-/

namespace QCertBench.STANDARD.Sanity

open QCertBench.PATTERN QCertBench.STANDARD

/-! ## Tools: standardness by adjacent pairs, EMC form by ranks -/

section Tools

variable {Q : Type*} [DecidableEq Q]

lemma rule_lhs_length {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) : lhs.length = 2 := by
  cases h <;> rfl

/-- A pattern is standard if no two adjacent commands form the left side of a rule. -/
lemma standard_of_pairs (P : Pattern Q)
    (h : ∀ (pre : List (Cmd Q)) (a b : Cmd Q) (post rhs : List (Cmd Q)),
      P.cmds = pre ++ [a, b] ++ post → ¬ Rule [a, b] rhs) : Standard P := by
  rintro P' ⟨-, -, -, pre, lhs, rhs, post, hr, hl, -⟩
  have hlen := rule_lhs_length hr
  rcases lhs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · exact h pre a b _ rhs hl hr
  · simp at hlen

/-- The rank of a command in NEMC order. -/
def rank : Cmd Q → ℕ
  | .N _ => 0
  | .E _ _ _ => 1
  | .M _ _ _ _ _ => 2
  | .X _ _ => 3
  | .Z _ _ => 3

omit [DecidableEq Q] in
lemma rank_of_isPrep {c : Cmd Q} (h : IsPrep c) : rank c = 0 := by
  cases c <;> simp_all [IsPrep, rank]

omit [DecidableEq Q] in
lemma rank_of_isEnt {c : Cmd Q} (h : IsEnt c) : rank c = 1 := by
  cases c <;> simp_all [IsEnt, rank]

omit [DecidableEq Q] in
lemma rank_of_isMeas {c : Cmd Q} (h : IsMeas c) : rank c = 2 := by
  cases c <;> simp_all [IsMeas, rank]

omit [DecidableEq Q] in
lemma rank_of_isCorr {c : Cmd Q} (h : IsCorr c) : rank c = 3 := by
  cases c <;> simp_all [IsCorr, rank]

omit [DecidableEq Q] in
/-- A list in NEMC form is sorted by rank. -/
lemma sorted_of_nemc {l : List (Cmd Q)} (h : NEMC l) :
    l.Pairwise (fun a b => rank a ≤ rank b) := by
  obtain ⟨ns, es, ms, cs, rfl, hn, he, hm, hc⟩ := h
  have rn : ∀ c ∈ ns, rank c = 0 := fun c hc => rank_of_isPrep (hn c hc)
  have re : ∀ c ∈ es, rank c = 1 := fun c hc => rank_of_isEnt (he c hc)
  have rm : ∀ c ∈ ms, rank c = 2 := fun c hc => rank_of_isMeas (hm c hc)
  have rc : ∀ c ∈ cs, rank c = 3 := fun c hcs => rank_of_isCorr (hc c hcs)
  have const : ∀ (L : List (Cmd Q)) (r : ℕ), (∀ c ∈ L, rank c = r) →
      L.Pairwise (fun a b => rank a ≤ rank b) := by
    intro L r h
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.pairwise_cons]
      exact ⟨fun b hb => by rw [h x (by simp), h b (by simp [hb])],
        ih (fun c hc => h c (by simp [hc]))⟩
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2
    ⟨const ns 0 rn, const es 1 re, ?_⟩, const ms 2 rm, ?_⟩, const cs 3 rc, ?_⟩
  · intro a ha b hb; rw [rn a ha, re b hb]; omega
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · rw [rn a ha, rm b hb]; omega
    · rw [re a ha, rm b hb]; omega
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · rw [rn a ha, rc b hb]; omega
      · rw [re a ha, rc b hb]; omega
    · rw [rm a ha, rc b hb]; omega

omit [DecidableEq Q] in
lemma nemc_of_emc {l : List (Cmd Q)} (h : EMC l) : NEMC l := by
  obtain ⟨es, ms, cs, rfl, he, hm, hc⟩ := h
  exact ⟨[], es, ms, cs, by simp, by simp, he, hm, hc⟩

omit [DecidableEq Q] in
lemma sorted_of_emc {l : List (Cmd Q)} (h : EMC l) : l.Pairwise (fun a b => rank a ≤ rank b) :=
  sorted_of_nemc (nemc_of_emc h)

end Tools

/-! ## 1. The hypotheses of `EMCForm` hold together, with real rewriting -/

/-- The pattern `[X_1^1, E_12, M_1^0]` in run order: inputs `{1}`, outputs `{2}`; the
correction runs before the entanglement, so `EX` applies. -/
noncomputable def P₀ : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [.X 1 Signal.one, .E 1 2 (by decide), .M 1 .XY 0 Signal.zero Signal.zero]⟩

/-- After `EX`: `[E_12, Z_2^1, X_1^1, M_1^0]`. -/
noncomputable def P₁ : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [.E 1 2 (by decide), .Z 2 Signal.one, .X 1 Signal.one,
    .M 1 .XY 0 Signal.zero Signal.zero]⟩

/-- After `MX`: `[E_12, Z_2^1, M_1]` with X-signal `0 + 1`. -/
noncomputable def P₂ : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [.E 1 2 (by decide), .Z 2 Signal.one,
    .M 1 .XY 0 (Signal.zero + Signal.one) Signal.zero]⟩

/-- After the free commutation of `Z_2^1` past the measurement: `[E_12, M_1, Z_2^1]`. -/
noncomputable def P₃ : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [.E 1 2 (by decide), .M 1 .XY 0 (Signal.zero + Signal.one) Signal.zero,
    .Z 2 Signal.one]⟩

theorem example_hyps : P₀.D1 ∧ NoPrep P₀ ∧ OnlyXY P₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk i hi
    simp only [P₀, List.length_cons, List.length_nil] at hk
    interval_cases k <;> simp_all [P₀, Pattern.measuredBefore, measuredIn, Cmd.qubits, Cmd.measOf]
  · intro c hc
    simp only [P₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [IsPrep]
  · intro c hc i p α s t he
    simp only [P₀, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp_all

theorem example_rewrites :
    Rewrites P₀ P₁ ∧ Rewrites P₁ P₂ ∧ Rewrites P₂ P₃ ∧ RewritesStar P₀ P₃ := by
  have h01 : Rewrites P₀ P₁ :=
    ⟨rfl, rfl, rfl, [], _, _, [.M 1 .XY 0 Signal.zero Signal.zero],
      Rule.ex₁ 1 2 (by decide) Signal.one, rfl, rfl⟩
  have h12 : Rewrites P₁ P₂ :=
    ⟨rfl, rfl, rfl, [.E 1 2 (by decide), .Z 2 Signal.one], _, _, [],
      Rule.mx 1 0 Signal.zero Signal.zero Signal.one, rfl, rfl⟩
  have h23 : Rewrites P₂ P₃ :=
    ⟨rfl, rfl, rfl, [.E 1 2 (by decide)], _, _, [],
      Rule.commC (.Z 2 Signal.one) (.M 1 .XY 0 (Signal.zero + Signal.one) Signal.zero)
        trivial (fun h => h) (by simp [Cmd.qubits]), rfl, rfl⟩
  exact ⟨h01, h12, h23, .tail (.tail (.single h01) h12) h23⟩

theorem example_standard_emc : Standard P₃ ∧ EMC P₃.cmds := by
  refine ⟨standard_of_pairs _ ?_, ?_⟩
  · intro pre a b post rhs hl hr
    rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, pre⟩⟩⟩ <;>
      simp only [P₃, List.cons_append, List.nil_append, List.cons.injEq] at hl
    · obtain ⟨rfl, rfl, -⟩ := hl
      cases hr
      all_goals simp_all [IsCorr]
    · obtain ⟨-, rfl, rfl, -⟩ := hl
      cases hr
      all_goals simp_all [IsCorr]
    · obtain ⟨-, -, rfl, h⟩ := hl
      simp at h
    · obtain ⟨-, -, -, h⟩ := hl
      simp at h
  · exact ⟨[.E 1 2 (by decide)], [.M 1 .XY 0 (Signal.zero + Signal.one) Signal.zero],
      [.Z 2 Signal.one], rfl, by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩

/-! ## 2. Each condition of `EMCForm` is needed -/

/-- **An `N` command** (issue MC-4). `[M_1, N_3, E_34]` (run order) with inputs `{1, 4}` and outputs
`{3, 4}`: definite, measurements in the `(X, Y)` plane, standard (`E_34` cannot pass `N_3`, which
acts on qubit `3`, and no rule moves a measurement past a preparation), and not in NEMC form. -/
noncomputable def withPrep : Pattern ℕ :=
  ⟨{1, 3, 4}, {1, 4}, {3, 4}, [.M 1 .XY 0 Signal.zero Signal.zero, .N 3, .E 3 4 (by decide)]⟩

theorem withPrep_counterexample :
    withPrep.D1 ∧ OnlyXY withPrep ∧ Standard withPrep ∧ ¬ NEMC withPrep.cmds := by
  refine ⟨?_, ?_, standard_of_pairs _ ?_, ?_⟩
  · intro k hk i hi
    simp only [withPrep, List.length_cons, List.length_nil] at hk
    interval_cases k <;>
      simp_all [withPrep, Pattern.measuredBefore, measuredIn, Cmd.qubits, Cmd.measOf]
    all_goals omega
  · intro c hc i p α s t he
    simp only [withPrep, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp_all
  · intro pre a b post rhs hl hr
    rcases pre with _ | ⟨x, _ | ⟨y, _ | ⟨z, pre⟩⟩⟩ <;>
      simp only [withPrep, List.cons_append, List.nil_append, List.cons.injEq] at hl
    · obtain ⟨rfl, rfl, -⟩ := hl
      cases hr
      all_goals simp_all [IsCorr]
    · obtain ⟨-, rfl, rfl, -⟩ := hl
      cases hr <;> simp_all [IsCorr, Cmd.qubits]
    · obtain ⟨-, -, rfl, h⟩ := hl
      simp at h
    · obtain ⟨-, -, -, h⟩ := hl
      simp at h
  · intro h
    have := sorted_of_nemc h
    simp [withPrep, rank] at this

/-- **A measurement outside the `(X, Y)` plane.** `[X_1^1, M_1^{(X,Z),0}]` (run order), input and
computation space `{1}`, no output: (D1), no `N` command, standard (`MX` is for `(X, Y)`
measurements only, and the two commands share qubit `1`), and not in EMC form. -/
noncomputable def xzPlane : Pattern ℕ :=
  ⟨{1}, {1}, ∅, [.X 1 Signal.one, .M 1 .XZ 0 Signal.zero Signal.zero]⟩

theorem xzPlane_counterexample :
    xzPlane.D1 ∧ NoPrep xzPlane ∧ Standard xzPlane ∧ ¬ EMC xzPlane.cmds := by
  refine ⟨?_, ?_, standard_of_pairs _ ?_, ?_⟩
  · intro k hk i hi
    simp only [xzPlane, List.length_cons, List.length_nil] at hk
    interval_cases k <;>
      simp_all [xzPlane, Pattern.measuredBefore, measuredIn, Cmd.qubits, Cmd.measOf]
  · intro c hc
    simp only [xzPlane, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [IsPrep]
  · intro pre a b post rhs hl hr
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;>
      simp only [xzPlane, List.cons_append, List.nil_append, List.cons.injEq] at hl
    · obtain ⟨rfl, rfl, -⟩ := hl
      cases hr
      all_goals simp_all [IsCorr, Cmd.qubits]
    · obtain ⟨-, rfl, h⟩ := hl
      simp at h
    · obtain ⟨-, -, h⟩ := hl
      simp at h
  · intro h
    have := sorted_of_emc h
    simp [xzPlane, rank] at this

/-- **(D1) violated.** `[M_1, E_12]` (run order): the entanglement acts on the measured qubit `1`;
no `N` command, `(X, Y)` measurement, standard (the commands share qubit `1`), not in EMC form. -/
noncomputable def notD1 : Pattern ℕ :=
  ⟨{1, 2}, {1, 2}, {2}, [.M 1 .XY 0 Signal.zero Signal.zero, .E 1 2 (by decide)]⟩

theorem notD1_counterexample :
    ¬ notD1.D1 ∧ NoPrep notD1 ∧ OnlyXY notD1 ∧ Standard notD1 ∧ ¬ EMC notD1.cmds := by
  refine ⟨?_, ?_, ?_, standard_of_pairs _ ?_, ?_⟩
  · intro h
    have := h 1 (by simp [notD1]) 1 (by simp [notD1, Cmd.qubits])
    simp [notD1, Pattern.measuredBefore, measuredIn, Cmd.measOf] at this
  · intro c hc
    simp only [notD1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [IsPrep]
  · intro c hc i p α s t he
    simp only [notD1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp_all
  · intro pre a b post rhs hl hr
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;>
      simp only [notD1, List.cons_append, List.nil_append, List.cons.injEq] at hl
    · obtain ⟨rfl, rfl, -⟩ := hl
      cases hr <;> simp_all [IsCorr, Cmd.qubits]
    · obtain ⟨-, rfl, h⟩ := hl
      simp at h
    · obtain ⟨-, -, h⟩ := hl
      simp at h
  · intro h
    have := sorted_of_emc h
    simp [notD1, rank] at this

end QCertBench.STANDARD.Sanity
