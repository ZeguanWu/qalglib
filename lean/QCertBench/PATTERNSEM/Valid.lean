import QCertBench.PATTERNSEM.Run

/-!
# PATTERNSEM: the run of a valid pattern

Proof module. For a valid pattern (item `PATTERN`'s `Valid`), the run of `runCmds P` from the
inputs fits every command, ends on the outputs, measures exactly the qubits of `V ∖ O`, each once,
and no command reads an outcome measured at its position or later (`runCmds_facts`). This is
DKP07's "This will always be the case during the run of a pattern because of condition (D)"
(p. 9), which DKP07 asserts without proof; it is a lemma here (rule 5: not a claim), built on
item `PATTERN`'s proved `liveStep`, `live_zero`, `live_length`, `measuredIn_eq`, `nodup_measured`.
The syntactic live sets of the run are `PATTERN`'s live sets (`liveAfter_startCmds`,
`fitsAll_of_family`).
-/

namespace QCertBench.PATTERNSEM

open QCertBench.PATTERN

variable {Q : Type*} [DecidableEq Q]

lemma LiveStep.eq_nextLive {c : Cmd Q} {S S' : Finset Q} (h : c.LiveStep S S') :
    S' = nextLive c S := by
  cases c with
  | N i => exact h.2
  | E i j _ => exact h.2.2
  | M i _ _ _ _ => exact h.2
  | X i _ => exact h.2
  | Z i _ => exact h.2

lemma liveStep_nextLive {c : Cmd Q} {S S' : Finset Q} (h : c.LiveStep S S') :
    c.LiveStep S (nextLive c S) := by
  rw [← LiveStep.eq_nextLive h]
  exact h

/-- A family of sets along the list, each command stepping from one to the next: the list fits
from the first set and its live sets are the family. -/
lemma fitsAll_of_family : ∀ (l : List (Cmd Q)) (F : ℕ → Finset Q),
    (∀ k (hk : k < l.length), l[k].LiveStep (F k) (F (k + 1))) →
    FitsAll l (F 0) ∧ liveAfter l (F 0) = F l.length
  | [], _, _ => ⟨trivial, rfl⟩
  | c :: l, F, h => by
    have h0 : c.LiveStep (F 0) (F 1) := h 0 (Nat.succ_pos _)
    have hF1 : F 1 = nextLive c (F 0) := LiveStep.eq_nextLive h0
    obtain ⟨hfit, hlive⟩ := fitsAll_of_family l (fun k => F (k + 1))
      fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    refine ⟨⟨liveStep_nextLive h0, ?_⟩, ?_⟩
    · rw [← hF1]
      exact hfit
    · show liveAfter l (nextLive c (F 0)) = F (l.length + 1)
      rw [← hF1]
      exact hlive

/-- Preparations of distinct qubits not yet live fit, and add their qubits. -/
lemma fitsAll_map_N : ∀ (ns : List Q) (S : Finset Q), ns.Nodup → (∀ a ∈ ns, a ∉ S) →
    FitsAll (ns.map Cmd.N) S ∧ liveAfter (ns.map Cmd.N) S = S ∪ ns.toFinset
  | [], S, _, _ => ⟨trivial, by simp⟩
  | a :: ns, S, hnd, hS => by
    have ha : a ∉ S := hS a (by simp)
    obtain ⟨hfit, hlive⟩ := fitsAll_map_N ns (insert a S) (List.nodup_cons.1 hnd).2
      fun b hb => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hb), hS b (by simp [hb])⟩
    refine ⟨⟨⟨ha, rfl⟩, hfit⟩, ?_⟩
    show liveAfter (ns.map Cmd.N) (insert a S) = _
    rw [hlive]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

lemma liveAfter_append : ∀ (l₁ l₂ : List (Cmd Q)) (S : Finset Q),
    liveAfter (l₁ ++ l₂) S = liveAfter l₂ (liveAfter l₁ S)
  | [], _, _ => rfl
  | c :: l₁, l₂, S => liveAfter_append l₁ l₂ (nextLive c S)

/-- `castReg` from a set to itself is the identity. -/
lemma castReg_self (S : Finset Q) (v : Reg S) : castReg S S v = v := by
  rw [castReg, dif_pos rfl]
  rfl

/-- **A run of `l₁ ++ l₂` is the run of `l₁`, then that of `l₂`** (with the identification of the
registers of the equal live sets `liveAfter l₂ (liveAfter l₁ S)` and `liveAfter (l₁ ++ l₂) S`). -/
lemma run_append (σ : Q → Fin 2) : ∀ (l₁ l₂ : List (Cmd Q)) (S : Finset Q) (v : Reg S),
    run σ (l₁ ++ l₂) S v =
      castReg (liveAfter l₂ (liveAfter l₁ S)) (liveAfter (l₁ ++ l₂) S)
        (run σ l₂ (liveAfter l₁ S) (run σ l₁ S v))
  | [], l₂, S, v => (castReg_self _ _).symm
  | c :: l₁, l₂, S, v => run_append σ l₁ l₂ (nextLive c S) (step σ c S v)

lemma fitsAll_append : ∀ (l₁ l₂ : List (Cmd Q)) (S : Finset Q),
    FitsAll l₁ S → FitsAll l₂ (liveAfter l₁ S) → FitsAll (l₁ ++ l₂) S
  | [], _, _, _, h => h
  | _ :: l₁, l₂, _, ⟨h1, h2⟩, h => ⟨h1, fitsAll_append l₁ l₂ _ h2 h⟩

lemma causal_of_getElem : ∀ (l : List (Cmd Q)),
    (∀ k (hk : k < l.length), Disjoint l[k].dom (measuredIn (l.drop k))) → Causal l
  | [], _ => trivial
  | _ :: l, h => ⟨h 0 (Nat.succ_pos _),
      causal_of_getElem l fun k hk => h (k + 1) (Nat.succ_lt_succ hk)⟩

lemma causal_map_N_append : ∀ (ns : List Q) (l : List (Cmd Q)), Causal l →
    Causal (ns.map Cmd.N ++ l)
  | [], _, h => h
  | _ :: ns, l, h => ⟨by simp [Cmd.dom], causal_map_N_append ns l h⟩

/-- Under (D), no command reads an outcome measured at its position or later. -/
lemma causal_cmds (P : Pattern Q) (hD : P.Definite) : Causal P.cmds := by
  apply causal_of_getElem
  intro k hk
  have hdom : P.cmds[k].dom ⊆ measuredIn (P.cmds.take k) := hD.1 k hk
  have hnd := P.nodup_measured hD
  rw [← List.take_append_drop k P.cmds, List.filterMap_append] at hnd
  have hdisj : Disjoint (measuredIn (P.cmds.take k)) (measuredIn (P.cmds.drop k)) :=
    List.disjoint_toFinset_iff_disjoint.2 (List.disjoint_of_nodup_append hnd)
  exact Finset.disjoint_of_subset_left hdom hdisj

lemma filterMap_measOf_runCmds (P : Pattern Q) :
    (runCmds P).filterMap Cmd.measOf = P.cmds.filterMap Cmd.measOf := by
  simp [runCmds, startCmds, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Cmd.measOf]

lemma liveAfter_startCmds (P : Pattern Q) : liveAfter (startCmds P) P.I = P.live 0 := by
  have h := fitsAll_map_N P.implicitPrep.toList P.I (Finset.nodup_toList _)
    fun a ha => ((P.mem_implicitPrep).1 (Finset.mem_toList.1 ha)).2.1
  rw [startCmds, h.2, Finset.toList_toFinset, P.live_zero]

/-- **The run of a valid pattern** (DKP07 p. 9, "because of condition (D)"): every command fits,
the run ends on the outputs, the measured qubits are `V ∖ O`, each measured once, and no command
reads a later outcome. -/
theorem runCmds_facts (P : Pattern Q) (hP : P.Valid) :
    FitsAll (runCmds P) P.I ∧ liveAfter (runCmds P) P.I = P.O ∧
      measuredIn (runCmds P) = P.V \ P.O ∧ ((runCmds P).filterMap Cmd.measOf).Nodup ∧
      Causal (runCmds P) := by
  obtain ⟨hOn, hD, hF⟩ := hP
  have hstart := fitsAll_map_N P.implicitPrep.toList P.I (Finset.nodup_toList _)
    fun a ha => ((P.mem_implicitPrep).1 (Finset.mem_toList.1 ha)).2.1
  have hfam := fitsAll_of_family P.cmds P.live fun k hk => P.liveStep ⟨hOn, hD, hF⟩ k hk
  refine ⟨fitsAll_append _ _ _ hstart.1 ?_, ?_, ?_, ?_, ?_⟩
  · rw [liveAfter_startCmds P]
    exact hfam.1
  · rw [runCmds, liveAfter_append, liveAfter_startCmds, hfam.2, P.live_length hOn hD]
  · rw [measuredIn, filterMap_measOf_runCmds]
    exact P.measuredIn_eq hOn hD
  · rw [filterMap_measOf_runCmds]
    exact P.nodup_measured hD
  · exact causal_map_N_append _ _ (causal_cmds P hD)

end QCertBench.PATTERNSEM
