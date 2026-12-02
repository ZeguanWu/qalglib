import QCertBench.BKDEPTH.Prep

/-!
# BKDEPTH: the level invariant of rewriting (for Theorem 4.1)

BK09's proof of Theorem 4.1 (p. 9) argues three things:
* `E_ij X_i^s ⇒ X_i^s Z_j^s E_ij` adds a correction that "does not contribute to the depth";
* the rules (3)–(4) are "edge contractions" of the execution digraph;
* free commutations change nothing.

Here these become one invariant of a command list `l`, for a level function `H` on the qubits
(`LevelInv`):
* every arc `a → j` of the execution digraph of `l` (BK09 Definition 3.2) goes up: `H a < H j`
  (`ArcsUp`);
* for every correction `X_i^s` that comes before an `E` on `i` (`[X_i^s, E_uv]` a sublist of `l`), the
  domain of `s` lies below the other qubit of the `E` (`XBeforeE`): this is the arc that EX creates
  when it moves the `E` before the `X`.

Every rewrite rule keeps the invariant (`levelInv_step`, `levelInv_star`):
* EX's new `Z_j^s` is covered by the second clause;
* MX and MZ only merge signals, whose domains come from the two commands they merge;
* no rule puts an `X` before an `E` that was not already after it (`sublist_transfer`).

The arcs from qubits in a set `M₀` are not constrained; `M₀` stays fixed through the rewriting, and
the levels of `Levels.lean` use it for qubits measured before a part of the pattern.
-/

namespace QCertBench.BKDEPTH

open QCertBench.PATTERN QCertBench.STANDARD QCertBench.SIGNALSHIFT

variable {Q : Type*} [DecidableEq Q]

/-- **The arcs go up**: every arc `a → j` of the execution digraph of `l` with `a ∉ M₀` has
`H a < H j`. -/
def ArcsUp (M₀ : Finset Q) (H : Q → ℕ) (l : List (Cmd Q)) : Prop :=
  ∀ c ∈ l, ∀ j, cmdTarget c = some j → ∀ a ∈ c.dom, a ∉ M₀ → H a < H j

/-- **A correction `X_i^s` before an `E` on `i`**: the domain of `s` (outside `M₀`) lies below the
other qubit of the `E`. -/
def XBeforeE (M₀ : Finset Q) (H : Q → ℕ) (l : List (Cmd Q)) : Prop :=
  ∀ (i : Q) (s : Signal Q) (u v : Q) (h : u ≠ v), [Cmd.X i s, Cmd.E u v h].Sublist l →
    ∀ a ∈ s.dom, a ∉ M₀ → (i = u → H a < H v) ∧ (i = v → H a < H u)

/-- **The level invariant.** -/
def LevelInv (M₀ : Finset Q) (H : Q → ℕ) (l : List (Cmd Q)) : Prop :=
  ArcsUp M₀ H l ∧ XBeforeE M₀ H l

/-! ## Two-element sublists -/

omit [DecidableEq Q] in
@[simp] lemma pair_sublist_cons {α : Type*} {x y a : α} {L : List α} :
    [x, y].Sublist (a :: L) ↔ (x = a ∧ y ∈ L) ∨ [x, y].Sublist L := by
  rw [List.sublist_cons_iff]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · exact Or.inr h
    · simp only [List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact Or.inl ⟨rfl, List.singleton_sublist.1 h⟩
  · rintro (⟨rfl, h⟩ | h)
    · exact Or.inr ⟨[y], rfl, List.singleton_sublist.2 h⟩
    · exact Or.inl h

omit [DecidableEq Q] in
lemma pair_sublist_append {α : Type*} {x y : α} {A B : List α} :
    [x, y].Sublist (A ++ B) ↔ [x, y].Sublist A ∨ (x ∈ A ∧ y ∈ B) ∨ [x, y].Sublist B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.cons_append, pair_sublist_cons, pair_sublist_cons, ih]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro (⟨rfl, hy | hy⟩ | h | h | h)
      · exact Or.inl (Or.inl ⟨rfl, hy⟩)
      · exact Or.inr (Or.inl ⟨Or.inl rfl, hy⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl ⟨Or.inr h.1, h.2⟩)
      · exact Or.inr (Or.inr h)
    · rintro ((⟨rfl, hy⟩ | h) | ⟨rfl | hx, hy⟩ | h)
      · exact Or.inl ⟨rfl, Or.inl hy⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨rfl, Or.inr hy⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr h))

omit [DecidableEq Q] in
/-- A two-element sublist of a list with a block replaced: if the block's new commands `x` and `y`
were in the old block and `[x, y]` is not a sublist of the new block, it was a sublist before. -/
lemma sublist_transfer {α : Type*} {x y : α} {pre lhs rhs post : List α}
    (hx : x ∈ rhs → x ∈ lhs) (hy : y ∈ rhs → y ∈ lhs) (hxy : ¬ [x, y].Sublist rhs)
    (h : [x, y].Sublist (pre ++ rhs ++ post)) : [x, y].Sublist (pre ++ lhs ++ post) := by
  rw [List.append_assoc, pair_sublist_append, pair_sublist_append] at h
  rw [List.append_assoc, pair_sublist_append, pair_sublist_append]
  rcases h with h | ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | h
  · exact Or.inl h
  · rcases List.mem_append.1 h2 with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, List.mem_append.2 (Or.inl (hy h2))⟩)
    · exact Or.inr (Or.inl ⟨h1, List.mem_append.2 (Or.inr h2)⟩)
  · exact absurd h hxy
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx h1, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-! ## The rules keep the invariant -/

lemma mem_dom_add {s r : Signal Q} {a : Q} (h : a ∈ (s + r).dom) : a ∈ s.dom ∨ a ∈ r.dom := by
  have h' : a ∈ symmDiff s.dom r.dom := h
  rcases Finset.mem_symmDiff.1 h' with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Every new command of a rule has its arcs going up, given the invariant on the old block. -/
lemma rule_arcs {M₀ : Finset Q} {H : Q → ℕ} {lhs rhs : List (Cmd Q)} (hr : Rule lhs rhs)
    (hA : ArcsUp M₀ H lhs) (hX : XBeforeE M₀ H lhs) : ArcsUp M₀ H rhs := by
  have sub : ∀ {c}, c ∈ rhs → c ∈ lhs → ∀ j, cmdTarget c = some j → ∀ a ∈ c.dom, a ∉ M₀ →
      H a < H j := fun _ hc => hA _ hc
  cases hr with
  | ex₁ i j h s =>
    intro c hc k hk a ha haM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp [cmdTarget] at hk
    · simp only [cmdTarget, Option.some.injEq] at hk
      subst hk
      exact (hX i s i j h (List.Sublist.refl _) a ha haM).1 rfl
    · exact hA _ (by simp) k hk a ha haM
  | ex₂ i j h s =>
    intro c hc k hk a ha haM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · simp [cmdTarget] at hk
    · simp only [cmdTarget, Option.some.injEq] at hk
      subst hk
      exact (hX j s i j h (List.Sublist.refl _) a ha haM).2 rfl
    · exact hA _ (by simp) k hk a ha haM
  | ez₁ i j h s =>
    intro c hc
    exact hA c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)
  | ez₂ i j h s =>
    intro c hc
    exact hA c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)
  | mx i α s t r =>
    intro c hc k hk a ha haM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp only [cmdTarget, Option.some.injEq] at hk
    subst hk
    simp only [Cmd.dom, Finset.mem_union] at ha
    rcases ha with ha | ha
    · rcases mem_dom_add ha with ha | ha
      · exact hA (.M i .XY α s t) (by simp) i rfl a (by simp [Cmd.dom, ha]) haM
      · exact hA (.X i r) (by simp) i rfl a (by simpa [Cmd.dom] using ha) haM
    · exact hA (.M i .XY α s t) (by simp) i rfl a (by simp [Cmd.dom, ha]) haM
  | mz i α s t r =>
    intro c hc k hk a ha haM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp only [cmdTarget, Option.some.injEq] at hk
    subst hk
    simp only [Cmd.dom, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact hA (.M i .XY α s t) (by simp) i rfl a (by simp [Cmd.dom, ha]) haM
    · rcases mem_dom_add ha with ha | ha
      · exact hA (.Z i r) (by simp) i rfl a (by simpa [Cmd.dom] using ha) haM
      · exact hA (.M i .XY α s t) (by simp) i rfl a (by simp [Cmd.dom, ha]) haM
  | commE a i j h ha hd =>
    intro c hc
    exact hA c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢; tauto)
  | commC c a hc ha hd =>
    intro d hdm
    exact hA d (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm ⊢; tauto)

/-- No rule creates an `X` before an `E`: the pairs `[X_i^s, E_uv]` of the new list were pairs of
the old one. -/
lemma rule_pairs {lhs rhs : List (Cmd Q)} (hr : Rule lhs rhs) (i : Q) (s : Signal Q) (u v : Q)
    (huv : u ≠ v) :
    (Cmd.X i s ∈ rhs → Cmd.X i s ∈ lhs) ∧ (Cmd.E u v huv ∈ rhs → Cmd.E u v huv ∈ lhs) ∧
      ¬ [Cmd.X i s, Cmd.E u v huv].Sublist rhs := by
  cases hr with
  | ex₁ => refine ⟨?_, ?_, ?_⟩ <;> simp
  | ex₂ => refine ⟨?_, ?_, ?_⟩ <;> simp
  | ez₁ => refine ⟨?_, ?_, ?_⟩ <;> simp
  | ez₂ => refine ⟨?_, ?_, ?_⟩ <;> simp
  | mx => refine ⟨?_, ?_, ?_⟩ <;> simp
  | mz => refine ⟨?_, ?_, ?_⟩ <;> simp
  | commE a i' j' h ha hd =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp only [pair_sublist_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.sublist_nil, reduceCtorEq, false_and, and_false, or_self, not_false_eq_true]
  | commC c a hc ha hd =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp only [pair_sublist_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.sublist_nil]
      rintro (⟨rfl, rfl⟩ | ⟨-, h⟩ | h)
      · exact ha trivial
      · exact h
      · simp at h

/-- **One rewrite step keeps the invariant.** -/
theorem levelInv_step {M₀ : Finset Q} {H : Q → ℕ} {l l' : List (Cmd Q)} (h : LevelInv M₀ H l)
    (hs : ListStep l l') : LevelInv M₀ H l' := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := hs
  have hA : ArcsUp M₀ H lhs := fun c hc => h.1 c (by simp [hc])
  have hX : XBeforeE M₀ H lhs := fun i s u v huv hsub =>
    h.2 i s u v huv (hsub.trans ((List.sublist_append_right pre lhs).trans
      (List.sublist_append_left _ post)))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact h.1 c (by simp [hc])
    · exact rule_arcs hr hA hX c hc
    · exact h.1 c (by simp [hc])
  · intro i s u v huv hsub
    obtain ⟨hx, hy, hxy⟩ := rule_pairs hr i s u v huv
    exact h.2 i s u v huv (sublist_transfer hx hy hxy hsub)

/-- **Rewriting keeps the invariant.** -/
theorem levelInv_star {M₀ : Finset Q} {H : Q → ℕ} {P P' : Pattern Q} (h : RewritesStar P P')
    (hI : LevelInv M₀ H P.cmds) : LevelInv M₀ H P'.cmds := by
  induction h with
  | refl => exact hI
  | tail _ hs ih => exact levelInv_step ih hs.2.2.2

end QCertBench.BKDEPTH
