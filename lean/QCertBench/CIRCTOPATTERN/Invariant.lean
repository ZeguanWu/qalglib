import QCertBench.CIRCTOPATTERN.Statement

/-!
# CIRCTOPATTERN: the invariant of the translation

The translation is built gate by gate (`TState.step`). After every prefix of the circuit:

* the current qubits of the wires are distinct and below the next fresh qubit;
* a replaced (*dead*) vertex `v` — below the next fresh qubit and current on no wire — has its
  successor `succ v` above it, below the next fresh qubit, not an input, and joined to it;
* the successor is injective on dead vertices;
* every edge `{x, y}` of `G_C` joins two distinct vertices below the next fresh qubit, and if `x` is
  dead then `y` is its successor or below it (the edge was made while `x` was current);
* the `E` commands of the pattern are exactly the edges of `G_C`;
* every measurement is `M_i^{a}` in the `(X, Y)` plane on a dead vertex `i`, with `a` the angle of
  `i`; there is one per `J` gate so far.

This is BK09's construction (Definition 7.2): each `J` gate turns the current vertex of its wire into
a dead one with a fresh successor; each `∧Z` joins two current vertices.
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV
  QCertBench.JGADGET

variable {n : ℕ}

/-- A dead vertex: below the next fresh qubit and current on no wire. -/
def TState.Dead (s : TState n) (v : ℕ) : Prop :=
  v < s.next ∧ ∀ t, s.cur t ≠ v

/-- The invariant of the translation. -/
structure Inv (s : TState n) : Prop where
  le : n ≤ s.next
  cur_lt : ∀ t, s.cur t < s.next
  cur_inj : Function.Injective s.cur
  succ_spec : ∀ v, s.Dead v →
    v < s.succ v ∧ s.succ v < s.next ∧ n ≤ s.succ v ∧ s(v, s.succ v) ∈ s.edges
  succ_inj : ∀ v w, s.Dead v → s.Dead w → s.succ v = s.succ w → v = w
  edge_spec : ∀ x y, s(x, y) ∈ s.edges →
    x ≠ y ∧ x < s.next ∧ y < s.next ∧ (s.Dead x → s.succ x = y ∨ y < s.succ x)
  edges_eq : edgesIn s.cmds = s.edges
  meas_spec : ∀ (i : ℕ) (p : Plane) (a : ℝ) (σ τ : Signal ℕ), Cmd.M i p a σ τ ∈ s.cmds →
    p = .XY ∧ a = s.angle i ∧ s.Dead i
  meas_count : (s.cmds.filterMap Cmd.measOf).length + n = s.next

theorem inv_init (n : ℕ) : Inv (TState.init n) where
  le := le_rfl
  cur_lt := fun t => t.2
  cur_inj := Fin.val_injective
  succ_spec := fun v hv => absurd rfl (hv.2 ⟨v, hv.1⟩)
  succ_inj := fun v _ hv => absurd rfl (hv.2 ⟨v, hv.1⟩)
  edge_spec := fun x y h => by simp [TState.init] at h
  edges_eq := by simp [TState.init, edgesIn]
  meas_spec := fun i p a σ τ h => by simp [TState.init] at h
  meas_count := by simp [TState.init]

/-! ## A `J` gate -/

section J

variable {s : TState n} (hs : Inv s) (α : ℝ) (w : Fin 1 ↪ Fin n)
include hs

theorem cur_ne_next (t : Fin n) : s.cur t ≠ s.next :=
  (hs.cur_lt t).ne

/-- The dead vertices after a `J` gate on wire `t`: the old ones and the old current vertex of `t`. -/
theorem dead_stepJ (x : ℕ) :
    (s.step ⟨.J α, w⟩).Dead x ↔ s.Dead x ∨ x = s.cur (w 0) := by
  simp only [TState.Dead, TState.step]
  constructor
  · rintro ⟨hx, hcur⟩
    by_cases hxv : x = s.cur (w 0)
    · exact Or.inr hxv
    · left
      refine ⟨?_, fun t ht => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
        · exact hx
        · exact absurd (by rw [Function.update_self, hx]) (hcur (w 0))
      · by_cases htw : t = w 0
        · exact hxv (htw ▸ ht.symm)
        · exact hcur t (by rw [Function.update_of_ne htw]; exact ht)
  · rintro (⟨hx, hcur⟩ | rfl)
    · refine ⟨Nat.lt_succ_of_lt hx, fun t ht => ?_⟩
      by_cases htw : t = w 0
      · subst htw
        rw [Function.update_self] at ht
        exact absurd (ht ▸ hx) (lt_irrefl _)
      · exact hcur t (by rw [Function.update_of_ne htw] at ht; exact ht)
    · refine ⟨Nat.lt_succ_of_lt (hs.cur_lt _), fun t ht => ?_⟩
      by_cases htw : t = w 0
      · subst htw
        rw [Function.update_self] at ht
        exact cur_ne_next hs _ ht.symm
      · rw [Function.update_of_ne htw] at ht
        exact htw (hs.cur_inj ht)

theorem inv_stepJ : Inv (s.step ⟨.J α, w⟩) := by
  have hv := hs.cur_lt (w 0)
  have hvu := cur_ne_next hs (w 0)
  have hdead := dead_stepJ hs α w
  -- the current vertex of `w 0` is not dead
  have hvnd : ¬ s.Dead (s.cur (w 0)) := fun h => h.2 (w 0) rfl
  constructor
  · exact Nat.le_succ_of_le hs.le
  · intro t
    simp only [TState.step]
    by_cases htw : t = w 0
    · subst htw
      rw [Function.update_self]
      exact Nat.lt_succ_self _
    · rw [Function.update_of_ne htw]
      exact Nat.lt_succ_of_lt (hs.cur_lt t)
  · intro a b hab
    simp only [TState.step] at hab
    by_cases ha : a = w 0 <;> by_cases hb : b = w 0
    · rw [ha, hb]
    · subst ha
      rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (cur_ne_next hs b)
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (cur_ne_next hs a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hs.cur_inj hab
  · intro x hx
    simp only [TState.step]
    rcases (hdead x).1 hx with hx | rfl
    · have hxv : x ≠ s.cur (w 0) := fun h => hvnd (h ▸ hx)
      obtain ⟨h1, h2, h3, h4⟩ := hs.succ_spec x hx
      rw [Function.update_of_ne hxv]
      exact ⟨h1, Nat.lt_succ_of_lt h2, h3, Finset.mem_insert_of_mem h4⟩
    · rw [Function.update_self]
      exact ⟨hv, Nat.lt_succ_self _, hs.le, Finset.mem_insert_self _ _⟩
  · intro x y hx hy hxy
    simp only [TState.step] at hxy
    rcases (hdead x).1 hx with hx | rfl <;> rcases (hdead y).1 hy with hy | rfl
    · have hxv : x ≠ s.cur (w 0) := fun h => hvnd (h ▸ hx)
      have hyv : y ≠ s.cur (w 0) := fun h => hvnd (h ▸ hy)
      rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at hxy
      exact hs.succ_inj x y hx hy hxy
    · have hxv : x ≠ s.cur (w 0) := fun h => hvnd (h ▸ hx)
      rw [Function.update_of_ne hxv, Function.update_self] at hxy
      exact absurd hxy (hs.succ_spec x hx).2.1.ne
    · have hyv : y ≠ s.cur (w 0) := fun h => hvnd (h ▸ hy)
      rw [Function.update_of_ne hyv, Function.update_self] at hxy
      exact absurd hxy.symm (hs.succ_spec y hy).2.1.ne
    · rfl
  · intro x y hxy
    simp only [TState.step] at hxy
    rcases Finset.mem_insert.1 hxy with he | he
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hvu, Nat.lt_succ_of_lt hv, Nat.lt_succ_self _, fun _ => Or.inl ?_⟩
        simp only [TState.step, Function.update_self]
      · refine ⟨hvu.symm, Nat.lt_succ_self _, Nat.lt_succ_of_lt hv, fun h => ?_⟩
        exact absurd ((hdead _).1 h) (by
          rintro (h | h)
          · exact absurd h.1 (lt_irrefl _)
          · exact hvu h.symm)
    · obtain ⟨h1, h2, h3, h4⟩ := hs.edge_spec x y he
      refine ⟨h1, Nat.lt_succ_of_lt h2, Nat.lt_succ_of_lt h3, fun h => ?_⟩
      simp only [TState.step]
      rcases (hdead x).1 h with hx | rfl
      · have hxv : x ≠ s.cur (w 0) := fun h => hvnd (h ▸ hx)
        rw [Function.update_of_ne hxv]
        exact h4 hx
      · rw [Function.update_self]
        exact Or.inr h3
  · simp only [TState.step, dite_eq_left hvu, edgesIn, List.filterMap_append, List.toFinset_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.filterMap_cons, edgeOf, List.filterMap_nil]
    rw [← hs.edges_eq]
    ext e
    simp only [edgesIn, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons,
      List.mem_nil_iff, or_false]
    tauto
  · intro i p a σ τ hi
    simp only [TState.step, dite_eq_left hvu, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hi
    rcases hi with hi | hi | hi | hi
    · obtain ⟨h1, h2, h3⟩ := hs.meas_spec i p a σ τ hi
      have hiv : i ≠ s.cur (w 0) := fun h => hvnd (h ▸ h3)
      refine ⟨h1, ?_, (hdead i).2 (Or.inl h3)⟩
      simp only [TState.step, Function.update_of_ne hiv]
      exact h2
    · cases hi
    · cases hi
      refine ⟨rfl, ?_, (hdead _).2 (Or.inr rfl)⟩
      simp only [TState.step, Function.update_self]
    · cases hi
  · simp only [TState.step, dite_eq_left hvu, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.filterMap_append, List.filterMap_cons,
      Cmd.measOf, List.filterMap_nil, List.length_append, List.length_cons, List.length_nil]
    have := hs.meas_count
    omega

end J

/-! ## A `∧Z` gate -/

section CZ

variable {s : TState n} (hs : Inv s) (w : Fin 2 ↪ Fin n)
include hs

theorem inv_stepCZ : Inv (s.step ⟨.CZ, w⟩) := by
  have hab : s.cur (w 0) ≠ s.cur (w 1) := fun h =>
    absurd (w.injective (hs.cur_inj h)) (by decide)
  have hnd : ∀ t, ¬ s.Dead (s.cur t) := fun t h => h.2 t rfl
  constructor
  · exact hs.le
  · exact hs.cur_lt
  · exact hs.cur_inj
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hs.succ_spec x hx
    exact ⟨h1, h2, h3, Finset.mem_insert_of_mem h4⟩
  · exact hs.succ_inj
  · intro x y hxy
    simp only [TState.step] at hxy
    rcases Finset.mem_insert.1 hxy with he | he
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, hs.cur_lt _, hs.cur_lt _, fun h => absurd h (hnd _)⟩
      · exact ⟨hab.symm, hs.cur_lt _, hs.cur_lt _, fun h => absurd h (hnd _)⟩
    · exact hs.edge_spec x y he
  · simp only [TState.step, dite_eq_left hab, edgesIn, List.filterMap_append, List.toFinset_append,
      List.filterMap_cons, edgeOf, List.filterMap_nil]
    rw [← hs.edges_eq]
    ext e
    simp only [edgesIn, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons,
      List.mem_nil_iff, or_false]
    tauto
  · intro i p a σ τ hi
    simp only [TState.step, dite_eq_left hab, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hi
    rcases hi with hi | hi
    · exact hs.meas_spec i p a σ τ hi
    · cases hi
  · simp only [TState.step, dite_eq_left hab, List.filterMap_append, List.filterMap_cons, Cmd.measOf,
      List.filterMap_nil, List.append_nil]
    exact hs.meas_count

end CZ

/-! ## The whole circuit -/

theorem inv_step {s : TState n} (hs : Inv s) (i : Instr JGate n) : Inv (s.step i) := by
  cases i with
  | mk g w =>
    cases g with
    | J α => exact inv_stepJ hs α w
    | CZ => exact inv_stepCZ hs w

theorem inv_foldl : ∀ (l : List (Instr JGate n)) (s : TState n), Inv s → Inv (l.foldl TState.step s)
  | [], _, hs => hs
  | i :: l, _, hs => inv_foldl l _ (inv_step hs i)

theorem inv_run (C : Circuit JGate n) : Inv (run C) :=
  inv_foldl C _ (inv_init n)

theorem next_step (s : TState n) (i : Instr JGate n) :
    (s.step i).next = s.next + if isJGate i then 1 else 0 := by
  cases i with
  | mk g w =>
    cases g with
    | J α => rfl
    | CZ => rfl

theorem next_foldl : ∀ (l : List (Instr JGate n)) (s : TState n),
    (l.foldl TState.step s).next = s.next + l.countP isJGate
  | [], _ => rfl
  | i :: l, s => by
    rw [List.foldl_cons, next_foldl l, next_step, List.countP_cons]
    ring

/-- **`n + G₂` qubits**: the next fresh qubit after the circuit is `n + G₂`. -/
theorem next_run (C : Circuit JGate n) : (run C).next = n + numJ C :=
  next_foldl C _

end QCertBench.CIRCTOPATTERN
