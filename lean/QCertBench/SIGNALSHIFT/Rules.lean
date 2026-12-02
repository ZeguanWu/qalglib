import QCertBench.SIGNALSHIFT.Basic
import QCertBench.SIGNALSHIFT.Statement

/-!
# SIGNALSHIFT: the rules `⇒_S` (proofs of `Rules` and `NoZDependency`)

In standard form, everything after a measurement is a measurement or a correction, so a signal
shift created by rule (5) passes the rest of the list by rules (6)–(8) (`push`) and is then discarded
at the end. Doing this for each `(X, Y)` measurement in run order is `shiftList`
(`sstar_shiftList`). The result has no signal shift and no measurement with a Z-signal, so no rule
applies to it (`irreducible_of_zsig`).
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.STANDARD

universe u

variable {Q : Type*} [DecidableEq Q]

/-! ## Steps in a context -/

lemma sstep_cons {l l' : List (SCmd Q)} (x : SCmd Q) (h : SStep l l') : SStep (x :: l) (x :: l') := by
  unfold SStep at h ⊢
  rcases h with ⟨pre, lhs, rhs, post, hr, h1, h2⟩ | ⟨pre, i, t, h1, h2⟩
  · exact Or.inl ⟨x :: pre, lhs, rhs, post, hr, by simp [h1], by simp [h2]⟩
  · exact Or.inr ⟨x :: pre, i, t, by simp [h1], by simp [h2]⟩

lemma sstar_cons {l l' : List (SCmd Q)} (x : SCmd Q) (h : SStar l l') : SStar (x :: l) (x :: l') := by
  unfold SStar at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (sstep_cons x hs)

/-! ## Pushing a signal shift to the end -/

/-- A command that a signal shift passes by rules (6)–(8): a correction or an `(X, Y)`
measurement. -/
def Passable (c : Cmd Q) : Prop :=
  (∃ j s, c = .X j s) ∨ (∃ j s, c = .Z j s) ∨ ∃ j α s t, c = .M j .XY α s t

/-- **Rules (6)–(8)**: `S_i^t` passes a list of corrections and `(X, Y)` measurements, which get the
substitution `s[t + s_i/s_i]`. -/
theorem push (i : Q) (t : Signal Q) : ∀ (rest : List (Cmd Q)) (pre : List (SCmd Q)),
    (∀ c ∈ rest, Passable c) →
      SStar (pre ++ SCmd.shift i t :: embed rest)
        (pre ++ embed (rest.map (shiftCmd i t)) ++ [SCmd.shift i t])
  | [], pre, _ => by simp [embed]; exact Relation.ReflTransGen.refl
  | c :: rest, pre, h => by
    have hstep : SStep (pre ++ SCmd.shift i t :: embed (c :: rest))
        ((pre ++ [SCmd.cmd (shiftCmd i t c)]) ++ SCmd.shift i t :: embed rest) := by
      refine Or.inl ⟨pre, [.shift i t, .cmd c], [.cmd (shiftCmd i t c), .shift i t], embed rest,
        ?_, by simp [embed], by simp⟩
      rcases h c List.mem_cons_self with ⟨j, s, rfl⟩ | ⟨j, s, rfl⟩ | ⟨j, α, s, r, rfl⟩
      · exact SRule.passX i j t s
      · exact SRule.passZ i j t s
      · exact SRule.passM i j α t s r
    refine Relation.ReflTransGen.head hstep (?_ : SStar _ _)
    have := push i t rest (pre ++ [SCmd.cmd (shiftCmd i t c)])
      (fun d hd => h d (List.mem_cons_of_mem _ hd))
    simpa [embed] using this

/-! ## Standard form after a measurement -/

omit [DecidableEq Q] in
lemma nemc_tail {c : Cmd Q} {l : List (Cmd Q)} (h : NEMC (c :: l)) : NEMC l := by
  obtain ⟨ns, es, ms, cs, hl, hn, he, hm, hc⟩ := h
  rcases ns with _ | ⟨n, ns⟩
  · rcases es with _ | ⟨e, es⟩
    · rcases ms with _ | ⟨m, ms⟩
      · rcases cs with _ | ⟨d, cs⟩
        · simp at hl
        · simp only [List.nil_append, List.cons.injEq] at hl
          exact ⟨[], [], [], cs, by simp [hl.2], by simp, by simp, by simp,
            fun x hx => hc x (List.mem_cons_of_mem _ hx)⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
        exact ⟨[], [], ms, cs, by simp [hl.2], by simp, by simp,
          fun x hx => hm x (List.mem_cons_of_mem _ hx), hc⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      exact ⟨[], es, ms, cs, by simp [hl.2], by simp, fun x hx => he x (List.mem_cons_of_mem _ hx),
        hm, hc⟩
  · simp only [List.cons_append, List.cons.injEq] at hl
    exact ⟨ns, es, ms, cs, by simp [hl.2], fun x hx => hn x (List.mem_cons_of_mem _ hx), he, hm,
      hc⟩

omit [DecidableEq Q] in
/-- In standard form, a measurement is followed only by measurements and corrections. -/
lemma passable_of_nemc_meas {i : Q} {α : ℝ} {s t : Signal Q} {l : List (Cmd Q)}
    (hN : NEMC (.M i .XY α s t :: l)) (hX : OnlyXYL l) : ∀ d ∈ l, Passable d := by
  have hmc : ∀ d ∈ l, IsMeas d ∨ IsCorr d := by
    obtain ⟨ns, es, ms, cs, hl, hn, he, hm, hc⟩ := hN
    rcases ns with _ | ⟨n, ns⟩
    · rcases es with _ | ⟨e, es⟩
      · rcases ms with _ | ⟨m, ms⟩
        · rcases cs with _ | ⟨d, cs⟩
          · simp at hl
          · simp only [List.nil_append, List.cons.injEq] at hl
            obtain ⟨rfl, -⟩ := hl
            exact absurd (hc (.M i .XY α s t) List.mem_cons_self) (by simp [IsCorr])
        · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
          obtain ⟨-, rfl⟩ := hl
          intro d hd
          rcases List.mem_append.1 hd with h | h
          · exact Or.inl (hm d (List.mem_cons_of_mem _ h))
          · exact Or.inr (hc d h)
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, -⟩ := hl
        exact absurd (he (.M i .XY α s t) List.mem_cons_self) (by simp [IsEnt])
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      exact absurd (hn (.M i .XY α s t) List.mem_cons_self) (by simp [IsPrep])
  intro d hd
  rcases hmc d hd with h | h
  · cases d with
    | M j p β u v =>
      have hp := hX _ hd j p β u v rfl
      subst hp
      exact Or.inr (Or.inr ⟨j, β, u, v, rfl⟩)
    | N _ => simp [IsMeas] at h
    | E _ _ _ => simp [IsMeas] at h
    | X _ _ => simp [IsMeas] at h
    | Z _ _ => simp [IsMeas] at h
  · cases d with
    | X j u => exact Or.inl ⟨j, u, rfl⟩
    | Z j u => exact Or.inr (Or.inl ⟨j, u, rfl⟩)
    | N _ => simp [IsCorr] at h
    | E _ _ _ => simp [IsCorr] at h
    | M _ _ _ _ _ => simp [IsCorr] at h

/-! ## The whole of signal shifting is a rewriting by `⇒_S` -/

/-- **A pattern in standard form rewrites by `⇒_S⋆` to its signal-shifted form**: for each `(X, Y)`
measurement in run order, rule (5) (when the Z-signal is not `0`), rules (6)–(8) to the end, and
the discarding of the shift. -/
theorem sstar_shiftList : ∀ l : List (Cmd Q), NEMC l → OnlyXYL l →
    SStar (embed l) (embed (shiftList l))
  | [], _, _ => by rw [shiftList_nil]; exact Relation.ReflTransGen.refl
  | c :: l, hN, hX => by
    have hN' : NEMC l := nemc_tail hN
    have hX' : OnlyXYL l := fun d hd => hX d (List.mem_cons_of_mem _ hd)
    by_cases hc : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hc
      rw [shiftList_cons_M]
      have hrest := sstar_shiftList (l.map (shiftCmd i t)) (nemc_map_shiftCmd i t hN')
        (onlyXYL_map_shiftCmd i t hX')
      by_cases ht : t = Signal.zero
      · subst ht
        have hid : l.map (shiftCmd i Signal.zero) = l := by
          rw [List.map_congr_left fun c _ => shiftCmd_zero i c, List.map_id']
        rw [hid] at hrest ⊢
        exact sstar_cons _ hrest
      · have h5 : SStep (embed (.M i .XY α s t :: l))
            ([SCmd.cmd (.M i .XY α s Signal.zero)] ++ SCmd.shift i t :: embed l) :=
          Or.inl ⟨[], _, _, embed l, SRule.meas i α s t ht, rfl, by simp⟩
        have hp := push i t l [SCmd.cmd (.M i .XY α s Signal.zero)] (passable_of_nemc_meas hN hX')
        have hd : SStep ([SCmd.cmd (.M i .XY α s Signal.zero)] ++ embed (l.map (shiftCmd i t)) ++
            [SCmd.shift i t]) ([SCmd.cmd (.M i .XY α s Signal.zero)] ++ embed (l.map (shiftCmd i t))) :=
          Or.inr ⟨_, i, t, rfl, rfl⟩
        exact Relation.ReflTransGen.head h5 (hp.trans (Relation.ReflTransGen.head hd
          (sstar_cons _ hrest)))
    · rw [shiftList_cons_of_not c l hc]
      exact sstar_cons _ (sstar_shiftList l hN' hX')
  termination_by l => l.length
  decreasing_by all_goals simp

/-! ## The result is irreducible -/

omit [DecidableEq Q] in
lemma shift_not_mem_embed (l : List (Cmd Q)) (i : Q) (t : Signal Q) : SCmd.shift i t ∉ embed l := by
  simp [embed]

/-- **No rule of `⇒_S` applies** to a command list without a measurement with a Z-signal. -/
theorem irreducible_of_zsig (L : List (Cmd Q))
    (hz : ∀ c ∈ L, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t →
      t = Signal.zero) :
    ∀ l', ¬ SStep (embed L) l' := by
  rintro l' (⟨pre, lhs, rhs, post, hr, hl, -⟩ | ⟨pre, i, t, hl, -⟩)
  · cases hr with
    | meas i α s t ht =>
      have hm : SCmd.cmd (.M i .XY α s t) ∈ embed L := by rw [hl]; simp
      simp only [embed, List.mem_map, SCmd.cmd.injEq, exists_eq_right] at hm
      exact ht (hz _ hm i .XY α s t rfl)
    | passX i j t s => exact shift_not_mem_embed L i t (by rw [hl]; simp)
    | passZ i j t s => exact shift_not_mem_embed L i t (by rw [hl]; simp)
    | passM i j α r s t => exact shift_not_mem_embed L i r (by rw [hl]; simp)
    | passS i j s t => exact shift_not_mem_embed L j t (by rw [hl]; simp)
  · exact shift_not_mem_embed L i t (by rw [hl]; simp)

/-- **The claim `Rules`.** -/
theorem rules : Rules.{u} := by
  intro Q _ P hN hX
  exact ⟨sstar_shiftList P.cmds hN hX, irreducible_of_zsig _ (zsig_shiftList P.cmds hX)⟩

/-- **The claim `NoZDependency`.** -/
theorem noZDependency : NoZDependency.{u} :=
  fun _ _ P _ hX => zsig_shiftList P.cmds hX

end QCertBench.SIGNALSHIFT
