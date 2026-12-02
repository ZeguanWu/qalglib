import QCertBench.SIGNALSHIFT.Defs
import QCertBench.PATTERN.Signals
import QCertBench.PATTERN.Syntax
import QCertBench.PATTERNSEM.Valid

/-!
# SIGNALSHIFT: the substitution and the shape of signal shifting

* **The substitution** `s[t + s_i/s_i]` (`shiftSig`): its value on the outcome map with the outcome
  of `i` shifted by `t` is the old value (`eval_shiftSig`), its domain (`dom_shiftSig`), and the
  shift by `0` changes nothing (`shiftCmd_zero`).
* **The skeleton of a command** (`skel`, its signals replaced by `0`): signal shifting changes only
  signals, so the skeletons of a list and of its signal-shifted list agree (`map_skel_shiftList`);
  hence the length, the prepared and measured qubits, the kinds of the commands and the planes
  agree.
* **No Z-dependency is left** (`zsig_shiftList`).
-/

namespace QCertBench.SIGNALSHIFT

open QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.STANDARD

variable {Q : Type*} [DecidableEq Q]

/-! ## The substitution `s[t + s_i/s_i]` -/

lemma add_zero_sig (u : Signal Q) : u + Signal.zero = u := by
  obtain ⟨c, d⟩ := u
  show Signal.add _ _ = _
  simp [Signal.add, Signal.zero]

lemma shiftSig_zero (i : Q) (u : Signal Q) : shiftSig i Signal.zero u = u := by
  unfold shiftSig
  split_ifs <;> simp [add_zero_sig]

/-- The shift by the signal `0` changes nothing. -/
lemma shiftCmd_zero (i : Q) (c : Cmd Q) : shiftCmd i Signal.zero c = c := by
  cases c <;> simp [shiftCmd, shiftSig_zero]

/-- Shifting the outcome of `i` by `x` changes the value of a signal by `x` when `i` is in its
domain. -/
lemma eval_update_add (u : Signal Q) (σ : Q → Fin 2) (i : Q) (x : Fin 2) :
    u.eval (Function.update σ i (σ i + x)) = u.eval σ + if i ∈ u.dom then x else 0 := by
  fin_cases x
  · simp
  · simpa using Signal.eval_update u σ i

/-- A signal that does not depend on `i` has the same value after the outcome of `i` is changed. -/
lemma eval_update_of_not_mem (u : Signal Q) (σ : Q → Fin 2) {i : Q} (hi : i ∉ u.dom) (b : Fin 2) :
    u.eval (Function.update σ i b) = u.eval σ :=
  Signal.eval_congr u fun a ha => Function.update_of_ne (by rintro rfl; exact hi ha) _ _

/-- **The substitution lemma**: `s[t + s_i/s_i]` on the outcome map with the outcome of `i` shifted
by `t` has the value of `s` on the old outcome map (`t` does not depend on `s_i`). -/
lemma eval_shiftSig (i : Q) (t u : Signal Q) (σ : Q → Fin 2) (ht : i ∉ t.dom) :
    (shiftSig i t u).eval (Function.update σ i (σ i + t.eval σ)) = u.eval σ := by
  have htu := eval_update_of_not_mem t σ ht (σ i + t.eval σ)
  unfold shiftSig
  split_ifs with hi
  · rw [Signal.eval_add, eval_update_add, htu]
    simp [hi, add_assoc, Signal.fin2_add_self]
  · rw [eval_update_add]
    simp [hi]

lemma dom_shiftSig {i : Q} {t u : Signal Q} {a : Q} (h : a ∈ (shiftSig i t u).dom) :
    a ∈ u.dom ∨ (a ∈ t.dom ∧ i ∈ u.dom) := by
  unfold shiftSig at h
  split_ifs at h with hi
  · rcases Finset.mem_symmDiff.1 (show a ∈ symmDiff u.dom t.dom from h) with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, hi⟩
  · exact Or.inl h

/-- The qubits a shifted command depends on: its own, and those of `t` if it depended on `i`. -/
lemma dom_shiftCmd {i : Q} {t : Signal Q} {c : Cmd Q} {a : Q} (h : a ∈ (shiftCmd i t c).dom) :
    a ∈ c.dom ∨ (a ∈ t.dom ∧ i ∈ c.dom) := by
  cases c with
  | N j => simp [shiftCmd, Cmd.dom] at h
  | E j k hjk => simp [shiftCmd, Cmd.dom] at h
  | M j p α s r =>
    simp only [shiftCmd, Cmd.dom, Finset.mem_union] at h ⊢
    rcases h with h | h
    · rcases dom_shiftSig h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨h.1, Or.inl h.2⟩
    · rcases dom_shiftSig h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨h.1, Or.inr h.2⟩
  | X j s => exact dom_shiftSig h
  | Z j s => exact dom_shiftSig h

/-! ## The skeleton of a command -/

/-- The command with its signals replaced by `0`. -/
def skel : Cmd Q → Cmd Q
  | .N j => .N j
  | .E j k h => .E j k h
  | .M j p α _ _ => .M j p α Signal.zero Signal.zero
  | .X j _ => .X j Signal.zero
  | .Z j _ => .Z j Signal.zero

omit [DecidableEq Q] in
lemma measOf_skel (c : Cmd Q) : (skel c).measOf = c.measOf := by cases c <;> rfl

omit [DecidableEq Q] in
lemma prepOf_skel (c : Cmd Q) : (skel c).prepOf = c.prepOf := by cases c <;> rfl

lemma qubits_skel (c : Cmd Q) : (skel c).qubits = c.qubits := by cases c <;> rfl

omit [DecidableEq Q] in
lemma target_skel (c : Cmd Q) : cmdTarget (skel c) = cmdTarget c := by cases c <;> rfl

lemma skel_shiftCmd (i : Q) (t : Signal Q) (c : Cmd Q) : skel (shiftCmd i t c) = skel c := by
  cases c <;> rfl

omit [DecidableEq Q] in
lemma isPrep_skel (c : Cmd Q) : IsPrep (skel c) ↔ IsPrep c := by cases c <;> rfl

omit [DecidableEq Q] in
lemma isEnt_skel (c : Cmd Q) : IsEnt (skel c) ↔ IsEnt c := by cases c <;> rfl

omit [DecidableEq Q] in
lemma isMeas_skel (c : Cmd Q) : IsMeas (skel c) ↔ IsMeas c := by cases c <;> rfl

omit [DecidableEq Q] in
lemma isCorr_skel (c : Cmd Q) : IsCorr (skel c) ↔ IsCorr c := by cases c <;> rfl

/-! ## Unfolding `shiftList` -/

lemma shiftList_cons_M (i : Q) (α : ℝ) (s t : Signal Q) (l : List (Cmd Q)) :
    shiftList (.M i .XY α s t :: l) = .M i .XY α s Signal.zero :: shiftList (l.map (shiftCmd i t)) := by
  rw [shiftList]

/-- A command is an `(X, Y)` measurement, or not. -/
def IsXYMeas (c : Cmd Q) : Prop :=
  ∃ (i : Q) (α : ℝ) (s t : Signal Q), c = .M i .XY α s t

lemma shiftList_cons_of_not (c : Cmd Q) (l : List (Cmd Q)) (hc : ¬ IsXYMeas c) :
    shiftList (c :: l) = c :: shiftList l := by
  rw [shiftList]
  rintro i α s t rfl
  exact hc ⟨i, α, s, t, rfl⟩

lemma shiftList_nil : shiftList ([] : List (Cmd Q)) = [] := by
  rw [shiftList]

/-- The preparations at the start pass unchanged. -/
lemma shiftList_map_N_append : ∀ (ns : List Q) (l : List (Cmd Q)),
    shiftList (ns.map Cmd.N ++ l) = ns.map Cmd.N ++ shiftList l
  | [], _ => rfl
  | a :: ns, l => by
    rw [List.map_cons, List.cons_append, shiftList_cons_of_not _ _ (by rintro ⟨_, _, _, _, h⟩; cases h),
      shiftList_map_N_append ns l, List.cons_append]

/-! ## Signal shifting keeps the skeleton -/

theorem map_skel_shiftList : ∀ l : List (Cmd Q), (shiftList l).map skel = l.map skel
  | [] => by rw [shiftList_nil]
  | c :: l => by
    by_cases hc : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hc
      rw [shiftList_cons_M, List.map_cons, List.map_cons, map_skel_shiftList (l.map (shiftCmd i t)),
        List.map_map]
      congr 1
      exact List.map_congr_left fun c _ => skel_shiftCmd i t c
    · rw [shiftList_cons_of_not c l hc, List.map_cons, List.map_cons, map_skel_shiftList l]
  termination_by l => l.length
  decreasing_by all_goals simp

lemma length_shiftList (l : List (Cmd Q)) : (shiftList l).length = l.length := by
  rw [← List.length_map (f := skel), map_skel_shiftList, List.length_map]

lemma filterMap_skel {β : Type*} (f : Cmd Q → Option β) (hf : ∀ c, f (skel c) = f c)
    (l : List (Cmd Q)) : (shiftList l).filterMap f = l.filterMap f := by
  have h1 : (shiftList l).filterMap f = ((shiftList l).map skel).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun c _ => (hf c).symm
  have h2 : l.filterMap f = (l.map skel).filterMap f := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun c _ => (hf c).symm
  rw [h1, h2, map_skel_shiftList]

lemma measOf_shiftList (l : List (Cmd Q)) :
    (shiftList l).filterMap Cmd.measOf = l.filterMap Cmd.measOf :=
  filterMap_skel _ measOf_skel l

lemma measuredIn_shiftList (l : List (Cmd Q)) : measuredIn (shiftList l) = measuredIn l := by
  rw [measuredIn, measuredIn, measOf_shiftList]

lemma preparedIn_shiftList (l : List (Cmd Q)) : preparedIn (shiftList l) = preparedIn l := by
  rw [preparedIn, preparedIn, filterMap_skel _ prepOf_skel l]

lemma measuredIn_map_shiftCmd (i : Q) (t : Signal Q) (l : List (Cmd Q)) :
    measuredIn (l.map (shiftCmd i t)) = measuredIn l := by
  have : (l.map (shiftCmd i t)).filterMap Cmd.measOf = l.filterMap Cmd.measOf := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun c _ => by
      simp only [Function.comp_apply, ← measOf_skel (shiftCmd i t c), skel_shiftCmd, measOf_skel]
  rw [measuredIn, measuredIn, this]

/-- A command of the signal-shifted list has the skeleton of a command of the list. -/
lemma exists_skel_of_mem {l : List (Cmd Q)} {c : Cmd Q} (hc : c ∈ shiftList l) :
    ∃ d ∈ l, skel d = skel c := by
  have : skel c ∈ l.map skel := by
    rw [← map_skel_shiftList]
    exact List.mem_map_of_mem hc
  simpa using this

/-! ## The kinds of commands -/

omit [DecidableEq Q] in
/-- If two lists have the same skeleton, standard form passes from one to the other. -/
lemma nemc_of_map_skel {l l' : List (Cmd Q)} (h : l'.map skel = l.map skel) (hl : NEMC l) :
    NEMC l' := by
  obtain ⟨ns, es, ms, cs, rfl, hn, he, hm, hc⟩ := hl
  simp only [List.map_append] at h
  obtain ⟨a₁, cs', rfl, h₁, hcs⟩ := List.map_eq_append_iff.1 h
  obtain ⟨a₂, ms', rfl, h₂, hms⟩ := List.map_eq_append_iff.1 h₁
  obtain ⟨ns', es', rfl, hns, hes⟩ := List.map_eq_append_iff.1 h₂
  have tr : ∀ (L L' : List (Cmd Q)) (p : Cmd Q → Prop), (∀ c, p (skel c) ↔ p c) →
      L'.map skel = L.map skel → (∀ c ∈ L, p c) → ∀ c ∈ L', p c := by
    intro L L' p hp hLL hL c hc
    have : skel c ∈ L.map skel := hLL ▸ List.mem_map_of_mem hc
    obtain ⟨d, hd, hdc⟩ := List.mem_map.1 this
    rw [← hp, ← hdc, hp]
    exact hL d hd
  exact ⟨ns', es', ms', cs', rfl, tr _ _ _ isPrep_skel hns hn, tr _ _ _ isEnt_skel hes he,
    tr _ _ _ isMeas_skel hms hm, tr _ _ _ isCorr_skel hcs hc⟩

lemma nemc_shiftList {l : List (Cmd Q)} (h : NEMC l) : NEMC (shiftList l) :=
  nemc_of_map_skel (map_skel_shiftList l) h

lemma nemc_map_shiftCmd (i : Q) (t : Signal Q) {l : List (Cmd Q)} (h : NEMC l) :
    NEMC (l.map (shiftCmd i t)) :=
  nemc_of_map_skel (by rw [List.map_map]; exact List.map_congr_left fun c _ => skel_shiftCmd i t c)
    h

/-- `(X, Y)` measurements only, for a command list. -/
def OnlyXYL (l : List (Cmd Q)) : Prop :=
  ∀ c ∈ l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q), c = .M i p α s t → p = .XY

omit [DecidableEq Q] in
lemma onlyXYL_of_map_skel {l l' : List (Cmd Q)} (h : l'.map skel = l.map skel) (hl : OnlyXYL l) :
    OnlyXYL l' := by
  rintro c hc i p α s t rfl
  have : skel (.M i p α s t) ∈ l.map skel := h ▸ List.mem_map_of_mem hc
  obtain ⟨d, hd, hdc⟩ := List.mem_map.1 this
  cases d with
  | M j q β u v =>
    simp only [skel, Cmd.M.injEq] at hdc
    exact hdc.2.1 ▸ hl _ hd j q β u v rfl
  | N _ => cases hdc
  | E _ _ _ => cases hdc
  | X _ _ => cases hdc
  | Z _ _ => cases hdc

lemma onlyXYL_map_shiftCmd (i : Q) (t : Signal Q) {l : List (Cmd Q)} (h : OnlyXYL l) :
    OnlyXYL (l.map (shiftCmd i t)) :=
  onlyXYL_of_map_skel (by rw [List.map_map]; exact List.map_congr_left fun c _ => skel_shiftCmd i t c)
    h

/-! ## No Z-dependency is left -/

/-- In the signal-shifted list of a list with `(X, Y)` measurements, every measurement has the
Z-signal `0`. -/
theorem zsig_shiftList : ∀ l : List (Cmd Q), OnlyXYL l →
    ∀ c ∈ shiftList l, ∀ (i : Q) (p : Plane) (α : ℝ) (s t : Signal Q),
      c = .M i p α s t → t = Signal.zero
  | [], _ => by simp [shiftList_nil]
  | c :: l, hl => by
    have htail : OnlyXYL l := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    by_cases hc : IsXYMeas c
    · obtain ⟨i, α, s, t, rfl⟩ := hc
      rw [shiftList_cons_M]
      rintro d hd j p β u v rfl
      rcases List.mem_cons.1 hd with h | h
      · cases h
        rfl
      · exact zsig_shiftList (l.map (shiftCmd i t)) (onlyXYL_map_shiftCmd i t htail) _ h j p β u v
          rfl
    · rw [shiftList_cons_of_not c l hc]
      rintro d hd j p β u v rfl
      rcases List.mem_cons.1 hd with h | h
      · have hp := hl c (List.mem_cons_self) j p β u v h.symm
        subst hp
        exact absurd ⟨j, β, u, v, h.symm⟩ hc
      · exact zsig_shiftList l htail _ h j p β u v rfl
  termination_by l => l.length
  decreasing_by all_goals simp

end QCertBench.SIGNALSHIFT
