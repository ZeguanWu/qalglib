import QCertBench.STANDARD.Statement

/-!
# STANDARD: rewrite steps on command lists (basic facts)

Every rule has a left side of two commands (`Rule.lhs_eq`), so a rewrite step of `c :: l` either
rewrites the first two commands or is a step of `l` (`listStep_cons_iff`). Steps lift through a
prefix, a suffix and `cons`, and so do sequences of steps.
-/

namespace QCertBench.STANDARD

open QCertBench.PATTERN Relation

variable {Q : Type*} [DecidableEq Q]

lemma Rule.lhs_eq {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) : ∃ a b, lhs = [a, b] := by
  cases h <;> exact ⟨_, _, rfl⟩

lemma Rule.listStep {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) (pre post : List (Cmd Q)) :
    ListStep (pre ++ lhs ++ post) (pre ++ rhs ++ post) :=
  ⟨pre, lhs, rhs, post, h, rfl, rfl⟩

lemma Rule.listStep' {lhs rhs : List (Cmd Q)} (h : Rule lhs rhs) (post : List (Cmd Q)) :
    ListStep (lhs ++ post) (rhs ++ post) := by
  simpa using h.listStep [] post

lemma ListStep.cons {l l' : List (Cmd Q)} (c : Cmd Q) (h : ListStep l l') :
    ListStep (c :: l) (c :: l') := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  exact ⟨c :: pre, lhs, rhs, post, hr, by simp, by simp⟩

lemma ListStep.append_left {l l' : List (Cmd Q)} (p : List (Cmd Q)) (h : ListStep l l') :
    ListStep (p ++ l) (p ++ l') := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  exact ⟨p ++ pre, lhs, rhs, post, hr, by simp, by simp⟩

lemma ListStep.append_right {l l' : List (Cmd Q)} (s : List (Cmd Q)) (h : ListStep l l') :
    ListStep (l ++ s) (l' ++ s) := by
  obtain ⟨pre, lhs, rhs, post, hr, rfl, rfl⟩ := h
  exact ⟨pre, lhs, rhs, post ++ s, hr, by simp, by simp⟩

lemma not_listStep_nil (l' : List (Cmd Q)) : ¬ ListStep [] l' := by
  rintro ⟨pre, lhs, rhs, post, hr, hl, -⟩
  obtain ⟨a, b, rfl⟩ := hr.lhs_eq
  simp at hl

lemma not_listStep_single (c : Cmd Q) (l' : List (Cmd Q)) : ¬ ListStep [c] l' := by
  rintro ⟨pre, lhs, rhs, post, hr, hl, -⟩
  obtain ⟨a, b, rfl⟩ := hr.lhs_eq
  rcases pre with _ | ⟨x, pre⟩ <;> simp at hl

/-- **A step of `c :: l`** rewrites the first two commands, or is a step of `l`. -/
lemma listStep_cons_iff {c : Cmd Q} {l l' : List (Cmd Q)} :
    ListStep (c :: l) l' ↔
      (∃ b post rhs, l = b :: post ∧ Rule [c, b] rhs ∧ l' = rhs ++ post) ∨
        (∃ l'', ListStep l l'' ∧ l' = c :: l'') := by
  constructor
  · rintro ⟨pre, lhs, rhs, post, hr, hl, rfl⟩
    obtain ⟨a, b, rfl⟩ := hr.lhs_eq
    rcases pre with _ | ⟨x, pre⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact Or.inl ⟨b, post, rhs, rfl, hr, by simp⟩
    · simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact Or.inr ⟨pre ++ rhs ++ post, ⟨pre, [a, b], rhs, post, hr, rfl, rfl⟩, by simp⟩
  · rintro (⟨b, post, rhs, rfl, hr, rfl⟩ | ⟨l'', hs, rfl⟩)
    · exact ⟨[], [c, b], rhs, post, hr, by simp, by simp⟩
    · exact hs.cons c

/-! ## Sequences of steps -/

lemma RewStar.cons {l l' : List (Cmd Q)} (c : Cmd Q) (h : ReflTransGen ListStep l l') :
    ReflTransGen ListStep (c :: l) (c :: l') :=
  h.lift (c :: ·) fun _ _ hs => hs.cons c

lemma RewStar.append_left {l l' : List (Cmd Q)} (p : List (Cmd Q))
    (h : ReflTransGen ListStep l l') : ReflTransGen ListStep (p ++ l) (p ++ l') :=
  h.lift (p ++ ·) fun _ _ hs => hs.append_left p

lemma RewStar.append_right {l l' : List (Cmd Q)} (s : List (Cmd Q))
    (h : ReflTransGen ListStep l l') : ReflTransGen ListStep (l ++ s) (l' ++ s) :=
  h.lift (· ++ s) fun _ _ hs => hs.append_right s

/-! ## Patterns -/

/-- The pattern with the type of `P` and the commands `l`. -/
def withCmds (P : Pattern Q) (l : List (Cmd Q)) : Pattern Q :=
  ⟨P.V, P.I, P.O, l⟩

lemma rewrites_withCmds {P : Pattern Q} {l l' : List (Cmd Q)} :
    Rewrites (withCmds P l) (withCmds P l') ↔ ListStep l l' := by
  simp [Rewrites, withCmds]

lemma Rewrites.eq_withCmds {P P' : Pattern Q} (h : Rewrites P P') : P' = withCmds P P'.cmds := by
  obtain ⟨hV, hI, hO, -⟩ := h
  cases P'
  simp_all [withCmds]

omit [DecidableEq Q] in
lemma withCmds_cmds (P : Pattern Q) : withCmds P P.cmds = P := rfl

omit [DecidableEq Q] in
lemma withCmds_withCmds (P : Pattern Q) (l l' : List (Cmd Q)) :
    withCmds (withCmds P l) l' = withCmds P l' := rfl

/-- A sequence of steps of the commands is a sequence of rewrites of the pattern. -/
lemma rewritesStar_withCmds {P : Pattern Q} {l l' : List (Cmd Q)}
    (h : ReflTransGen ListStep l l') : RewritesStar (withCmds P l) (withCmds P l') :=
  h.lift (withCmds P) fun _ _ hs => rewrites_withCmds.2 hs

/-- Along a sequence of rewrites the type is kept and the commands take steps. -/
lemma RewritesStar.cmds {P P' : Pattern Q} (h : RewritesStar P P') :
    P' = withCmds P P'.cmds ∧ ReflTransGen ListStep P.cmds P'.cmds := by
  have key : P'.V = P.V ∧ P'.I = P.I ∧ P'.O = P.O ∧ ReflTransGen ListStep P.cmds P'.cmds := by
    induction h with
    | refl => exact ⟨rfl, rfl, rfl, .refl⟩
    | tail _ hs ih =>
      obtain ⟨a, b, c, d⟩ := ih
      obtain ⟨a', b', c', d'⟩ := hs
      exact ⟨a'.trans a, b'.trans b, c'.trans c, d.tail d'⟩
  obtain ⟨a, b, c, d⟩ := key
  refine ⟨?_, d⟩
  cases P'
  simp_all [withCmds]

end QCertBench.STANDARD
