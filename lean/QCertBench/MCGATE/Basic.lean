import QCertBench.MCGATE.Statement

/-!
# MCGATE: two-qubit gates and sizes of the small circuits (proof)

`TwoQubit` of appends, flat maps, wire maps and inverses; the sizes and arities of `oneC`, `cnotC`,
`ctrlC` and `xOn`.
-/

namespace QCertBench.MCGATE

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {G : ℕ → Type} {N : ℕ}

/-! ## `TwoQubit` -/

lemma twoQubit_nil : TwoQubit ([] : Circuit G N) := fun _ h => absurd h List.not_mem_nil

lemma twoQubit_append {C₁ C₂ : Circuit G N} :
    TwoQubit (C₁ ++ C₂) ↔ TwoQubit C₁ ∧ TwoQubit C₂ := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩
  · rintro ⟨h₁, h₂⟩ i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact h₁ i hi
    · exact h₂ i hi

lemma twoQubit_flatMap {α : Type*} (l : List α) (f : α → Circuit G N)
    (h : ∀ a ∈ l, TwoQubit (f a)) : TwoQubit (l.flatMap f) := by
  intro i hi
  obtain ⟨a, ha, hi⟩ := List.mem_flatMap.1 hi
  exact h a ha i hi

lemma twoQubit_mapWires {m : ℕ} (e : Fin m ↪ Fin N) {C : Circuit G m} (h : TwoQubit C) :
    TwoQubit (Circuit.mapWires e C) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact h j hj

lemma twoQubit_inverse (adj : ∀ k, G k → G k) {C : Circuit G N} (h : TwoQubit C) :
    TwoQubit (Circuit.inverse adj C) := by
  intro i hi
  rw [Circuit.inverse, List.mem_reverse] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  exact h j hj

lemma size_inverse (adj : ∀ k, G k → G k) (C : Circuit G N) :
    Circuit.size (Circuit.inverse adj C) = Circuit.size C := by
  simp [Circuit.inverse, Circuit.size]

lemma size_append (C₁ C₂ : Circuit G N) :
    Circuit.size (C₁ ++ C₂) = Circuit.size C₁ + Circuit.size C₂ :=
  List.length_append

lemma size_mapWires {m : ℕ} (e : Fin m ↪ Fin N) (C : Circuit G m) :
    Circuit.size (Circuit.mapWires e C) = Circuit.size C := by
  simp [Circuit.mapWires, Circuit.size]

lemma size_flatMap {α : Type*} (l : List α) (f : α → Circuit G N) :
    Circuit.size (l.flatMap f) = (l.map fun a => Circuit.size (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, size_append, ih, List.map_cons, List.sum_cons]

/-! ## The small circuits -/

lemma twoQubit_oneC (g : Gate 1) (a : Fin N) : TwoQubit (MBU.oneC g a) := by
  intro i hi
  rw [MBU.oneC, List.mem_singleton] at hi
  subst hi
  show 1 ≤ 2
  omega

lemma size_oneC (g : Gate 1) (a : Fin N) : Circuit.size (MBU.oneC g a) = 1 := rfl

lemma twoQubit_cnotC (s t : Fin N) : TwoQubit (ARITH.cnotC s t) := by
  intro i hi
  unfold ARITH.cnotC at hi
  split_ifs at hi with h
  · exact absurd hi List.not_mem_nil
  · rw [List.mem_singleton] at hi
    subst hi
    show 1 + 1 ≤ 2
    omega

lemma size_cnotC {s t : Fin N} (h : s ≠ t) : Circuit.size (ARITH.cnotC s t) = 1 := by
  simp [ARITH.cnotC, h, Circuit.size]

lemma twoQubit_ctrlC (g : Gate 1) (c t : Fin N) : TwoQubit (ctrlC g c t) := by
  intro i hi
  unfold ctrlC at hi
  split_ifs at hi with h
  · exact absurd hi List.not_mem_nil
  · rw [List.mem_singleton] at hi
    subst hi
    show 1 + 1 ≤ 2
    omega

lemma size_ctrlC (g : Gate 1) {c t : Fin N} (h : c ≠ t) : Circuit.size (ctrlC g c t) = 1 := by
  simp [ctrlC, h, Circuit.size]

lemma twoQubit_xOn (zs : List (Fin N)) : TwoQubit (xOn zs) :=
  twoQubit_flatMap zs _ fun j _ => twoQubit_oneC Gate.X j

lemma size_xOn (zs : List (Fin N)) : Circuit.size (xOn zs) = zs.length := by
  rw [xOn, size_flatMap]
  simp [size_oneC]

end

end QCertBench.MCGATE
