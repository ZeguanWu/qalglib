import QCertBench.BKDEPTH.Std

/-!
# BKDEPTH: "`D′ ≤ D`" is false (proof of `DepthBoundFalse`, issue MBU-4(a))

* The circuit `J(α)` on one wire has depth `1`: a path of gates has strictly increasing positions in
  a circuit of one instruction (`circDepth_singleJ`).
* Its translation is item JGADGET's `𝔍(α) = X_1^{s_0} M_0^{−α} E_01` (run order `E_01, M_0^{−α},
  X_1^{s_0}`), in `EMC` form. A list in `EMC` form admits no rewrite step: every rule's left side has a
  command of higher rank (`E < M < X, Z`) before one of lower rank, or a preparation second
  (`standard_of_emc`). So the translation is its own standard form, and every standard pattern it
  rewrites to is itself.
* Signal shifting leaves it as it is (its measurement has Z-signal `0`), and its execution digraph
  has the arc `0 → 1` from `X_1^{s_0}`. The path `0, 1` is the longest on two qubits, so the
  quantum depth is `2`.
-/

namespace QCertBench.BKDEPTH

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT
  QCertBench.JUNIV QCertBench.CIRCTOPATTERN QCertBench.JGADGET

section Rank

variable {Q : Type*} [DecidableEq Q]

/-- The rank of a command in the order of the `EMC` form (`N` has none: rank `3`). -/
def rank : Cmd Q → ℕ
  | .N _ => 3
  | .E _ _ _ => 0
  | .M _ _ _ _ _ => 1
  | .X _ _ => 2
  | .Z _ _ => 2

omit [DecidableEq Q] in
lemma emc_rank {l : List (Cmd Q)} (h : EMC l) {x y : Cmd Q} (hs : [x, y].Sublist l) :
    rank x ≤ rank y ∧ rank y ≤ 2 := by
  obtain ⟨es, ms, cs, rfl, hes, hms, hcs⟩ := h
  have re : ∀ c ∈ es, rank c = 0 := fun c hc => by
    have := hes c hc
    cases c <;> simp_all [IsEnt, rank]
  have rm : ∀ c ∈ ms, rank c = 1 := fun c hc => by
    have := hms c hc
    cases c <;> simp_all [IsMeas, rank]
  have rc : ∀ c ∈ cs, rank c = 2 := fun c hc => by
    have := hcs c hc
    cases c <;> simp_all [IsCorr, rank]
  have hx : x ∈ [x, y] := by simp
  have hy : y ∈ [x, y] := by simp
  rw [List.append_assoc, pair_sublist_append, pair_sublist_append] at hs
  rcases hs with h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | h
  · rw [re x (h.subset hx), re y (h.subset hy)]
    omega
  · rw [re x h1]
    rcases List.mem_append.1 h2 with h2 | h2
    · rw [rm y h2]
      omega
    · rw [rc y h2]
      omega
  · rw [rm x (h.subset hx), rm y (h.subset hy)]
    omega
  · rw [rm x h1, rc y h2]
    omega
  · rw [rc x (h.subset hx), rc y (h.subset hy)]
    omega

omit [DecidableEq Q] in
lemma rank_pos_of_not_ent {a : Cmd Q} (h : ¬ IsEnt a) : 0 < rank a := by
  cases a <;> simp_all [IsEnt, rank]

omit [DecidableEq Q] in
lemma rank_of_not_corr {a : Cmd Q} (h : ¬ IsCorr a) : rank a < 2 ∨ rank a = 3 := by
  cases a <;> simp_all [IsCorr, rank]

/-- Every rule's left side is two commands, the second of lower rank or a preparation. -/
lemma rule_rank {lhs rhs : List (Cmd Q)} (hr : Rule lhs rhs) :
    ∃ x y, lhs = [x, y] ∧ (rank y < rank x ∨ rank y = 3) := by
  cases hr with
  | ex₁ => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | ex₂ => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | ez₁ => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | ez₂ => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | mx => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | mz => exact ⟨_, _, rfl, Or.inl (by simp [rank])⟩
  | commE a i j h ha hd => exact ⟨_, _, rfl, Or.inl (by simpa [rank] using rank_pos_of_not_ent ha)⟩
  | commC c a hc ha hd =>
    refine ⟨_, _, rfl, ?_⟩
    have h2 : rank c = 2 := by cases c <;> simp_all [IsCorr, rank]
    rcases rank_of_not_corr ha with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h

/-- **A pattern in `EMC` form is standard**: no rewrite step applies. -/
theorem standard_of_emc {P : Pattern Q} (h : EMC P.cmds) : Standard P := by
  rintro P' ⟨-, -, -, pre, lhs, rhs, post, hr, hl, -⟩
  obtain ⟨x, y, rfl, hxy⟩ := rule_rank hr
  have hs : [x, y].Sublist P.cmds := by
    rw [hl]
    exact (List.sublist_append_right pre _).trans (List.sublist_append_left _ post)
  have := emc_rank h hs
  omega

end Rank

/-! ## The one-gate circuit -/

lemma translate_singleJ' (α : ℝ) : translate (singleJ α) = jPattern 0 1 (by decide) α := by
  simp [CIRCTOPATTERN.translate, CIRCTOPATTERN.run, singleJ, CIRCTOPATTERN.TState.step,
    CIRCTOPATTERN.TState.init, jPattern]
  decide

/-- **The circuit `J(α)` has depth `1`.** -/
lemma circDepth_singleJ (α : ℝ) : circDepth (singleJ α) = 1 := by
  have hl : (singleJ α).length = 1 := rfl
  have hlen : ∀ π : List (Fin (singleJ α).length), IsGatePath (singleJ α) π → π.length ≤ 1 := by
    intro π hπ
    match π, hπ with
    | [], _ => simp
    | [_], _ => simp
    | a :: b :: _, h =>
      have hab := (List.isChain_cons_cons.1 h).1.1
      have ha := a.isLt
      have hb := b.isLt
      rw [Fin.lt_def] at hab
      omega
  have h0 : 0 < (singleJ α).length := by rw [hl]; exact Nat.one_pos
  have hmem : 1 ∈ {k | ∃ π, IsGatePath (singleJ α) π ∧ π.length = k} :=
    ⟨[⟨0, h0⟩], List.IsChain.singleton _, rfl⟩
  refine le_antisymm (csSup_le ⟨1, hmem⟩ ?_) (le_csSup ⟨1, ?_⟩ hmem)
  · rintro k ⟨π, hπ, rfl⟩
    exact hlen π hπ
  · rintro k ⟨π, hπ, rfl⟩
    exact hlen π hπ

/-- The signal-shifted `𝔍(α)`: the same commands, the X-signal of the correction written as
`s_0 + 0`. -/
lemma signalShift_jPattern (α : ℝ) :
    (signalShift (jPattern 0 1 (by decide) α)).cmds =
      [.E 0 1 (by decide), .M 0 .XY (-α) Signal.zero Signal.zero,
        .X 1 (shiftSig 0 Signal.zero (Signal.out 0))] := by
  have hE : ¬ IsXYMeas (Cmd.E (0 : ℕ) 1 (by decide)) := by
    rintro ⟨_, _, _, _, h⟩
    cases h
  have hX : ¬ IsXYMeas (Cmd.X (1 : ℕ) (shiftSig 0 Signal.zero (Signal.out 0))) := by
    rintro ⟨_, _, _, _, h⟩
    cases h
  simp only [signalShift, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rw [shiftList_cons_of_not _ _ hE, shiftList_cons_M, List.map_cons, List.map_nil]
  simp only [shiftCmd]
  rw [shiftList_cons_of_not _ _ hX, shiftList_nil]

/-- **"`D′ ≤ D`" is false** (BK09 Proposition 7.4 and Theorem 7.9; issue MBU-4(a)). -/
theorem depthBoundFalse : DepthBoundFalse := by
  intro α
  refine ⟨circDepth_singleJ α, fun P' hstar hstd => ?_⟩
  have hT := translate_singleJ' α
  have hemc : EMC (translate (singleJ α)).cmds := by
    rw [hT]
    exact ⟨[.E 0 1 (by decide)], [.M 0 .XY (-α) Signal.zero Signal.zero], [.X 1 (Signal.out 0)],
      rfl, by simp [IsEnt], by simp [IsMeas], by simp [IsCorr]⟩
  have hP' : P' = translate (singleJ α) := by
    rcases Relation.ReflTransGen.cases_head hstar with h | ⟨c, hc, -⟩
    · exact h.symm
    · exact absurd hc (standard_of_emc hemc c)
  subst hP'
  rw [hT]
  set R := signalShift (jPattern 0 1 (by decide) α)
  have hV : R.V = {0, 1} := rfl
  have hcmds := signalShift_jPattern α
  have hpath : IsPath R [0, 1] := by
    refine ⟨by simp, by simp, by simp [hV], ?_⟩
    refine List.IsChain.cons_cons ?_ (List.IsChain.singleton _)
    refine ⟨.X 1 (shiftSig 0 Signal.zero (Signal.out 0)), by rw [hcmds]; simp, rfl, ?_⟩
    decide
  refine le_antisymm ?_ (le_qdepth R hpath)
  refine csSup_le ⟨2, [0, 1], hpath, rfl⟩ ?_
  rintro n ⟨π, hπ, rfl⟩
  exact (path_length_le R hπ).trans (by rw [hV]; rfl)

end QCertBench.BKDEPTH
