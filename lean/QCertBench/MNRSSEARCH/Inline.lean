import QCertBench.MNRSSEARCH.Walk

/-!
# MNRSSEARCH: `R(P)` with the walk built from the updates

* `eval_inline`: a program over item APPROXREFL's walk box, with every call replaced by the
  programs of Proposition 2, has the operator of the original program with `walkProg` as the box.
* `counts_inline`: it makes four update calls per call of the walk, and no set-up or check call.
-/

namespace QCertBench.MNRSSEARCH

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {r n : ℕ}

lemma calls_mapWires {m : ℕ} (b : Box) (c : Call) (f : Fin m ↪ Fin n) (C : MProgram r m) :
    Program.calls b c (Circuit.mapWires f C) = Program.calls b c C := by
  unfold Program.calls
  exact AE.count_mapWires _ f C

lemma queries_mapWires {m : ℕ} (f : Fin m ↪ Fin n) (C : MProgram r m) :
    Program.queries (Circuit.mapWires f C) = Program.queries C := by
  unfold Program.queries
  exact AE.count_mapWires _ f C

lemma inline_nil : inline ([] : APPROXREFL.WProgram (r + r) n) = [] := rfl

lemma inline_cons (i : Instr (APPROXREFL.WSym (r + r)) n) (C : APPROXREFL.WProgram (r + r) n) :
    inline (i :: C) = inlineSym i.gate i.wires ++ inline C := by
  simp [inline]

lemma eval_inlineSym {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB)) :
    ∀ {k : ℕ} (g : APPROXREFL.WSym (r + r) k) (w : Fin k ↪ Fin n),
      Program.eval U (inlineSym g w) =
        embed w (interp (fun _ : Unit => Program.eval U (walkProg r)) k g)
  | _, .inl g, w => by
    rw [inlineSym, eval_singleton]
    rfl
  | _, .inr ⟨_, .fwd⟩, w => by
    rw [inlineSym, inlineBox, eval_mapWires_prog]
    rfl
  | _, .inr ⟨_, .inv _⟩, w => by
    rw [inlineSym, inlineBox, eval_mapWires_prog, eval_walkInvProg_eq]
    rfl
  | _, .inr ⟨_, .ctrl _⟩, w => by
    rw [inlineSym, inlineBox, eval_mapWires_prog, eval_ctrlWalkProg hU]
    rfl
  | _, .inr ⟨_, .ctrlInv _ _⟩, w => by
    rw [inlineSym, inlineBox, eval_mapWires_prog, eval_ctrlWalkInvProg hU]
    rfl

/-- **The inlined program has the operator of the original with `walkProg` as the walk box.** -/
theorem eval_inline {P : Matrix X X ℝ} {e : X ↪ Qubits r} {x₀ : X}
    {U : ∀ b : Box, Op (size r b)} (hU : IsUpdates P e x₀ (U .updA) (U .updB))
    (C : APPROXREFL.WProgram (r + r) n) :
    Program.eval U (inline C) = Program.eval (fun _ : Unit => Program.eval U (walkProg r)) C := by
  induction C with
  | nil => rfl
  | cons i C ih =>
    rw [inline_cons, AA.Program.eval_append, ih, eval_inlineSym hU, AA.Program.eval_cons]
    rfl

/-- The calls of one replaced symbol. -/
lemma counts_inlineSym :
    ∀ {k : ℕ} (g : APPROXREFL.WSym (r + r) k) (w : Fin k ↪ Fin n),
      updates (inlineSym g w) = 4 * (if g.isRight then 1 else 0) ∧
        setups (inlineSym g w) = 0 ∧ checks (inlineSym g w) = 0 ∧
        Program.queries (inlineSym g w) = 4 * (if g.isRight then 1 else 0)
  | _, .inl g, w => by
    simp [inlineSym, updates, setups, checks, Program.calls, Program.queries, Circuit.count]
  | _, .inr ⟨_, b⟩, w => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := counts_walkProg (r := r)
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := setups_checks_walkProg (r := r)
    cases b <;>
      simp only [inlineSym, inlineBox, updates, setups, checks, calls_mapWires, queries_mapWires,
        Sum.isRight_inr, ite_true, mul_one] <;>
      simp only [updates, setups, checks] at c1 c2 c3 c4 d1 d2 d3 d4 d5 d6 d7 d8 <;>
      omega

lemma queries_cons_W (i : Instr (APPROXREFL.WSym (r + r)) n) (C : APPROXREFL.WProgram (r + r) n) :
    Program.queries (i :: C) = (if i.gate.isRight then 1 else 0) + Program.queries C := by
  unfold Program.queries Circuit.count
  rw [List.countP_cons, add_comm]

/-- **The calls of an inlined program**: four update calls per call of the walk. -/
theorem counts_inline (C : APPROXREFL.WProgram (r + r) n) :
    updates (inline C) = 4 * Program.queries C ∧ setups (inline C) = 0 ∧ checks (inline C) = 0 ∧
      Program.queries (inline C) = 4 * Program.queries C := by
  induction C with
  | nil =>
    simp [inline_nil, updates, setups, checks, Program.calls, Program.queries, Circuit.count]
  | cons i C ih =>
    obtain ⟨h1, h2, h3, h4⟩ := counts_inlineSym i.gate i.wires (n := n)
    obtain ⟨i1, i2, i3, i4⟩ := ih
    simp only [updates, setups, checks] at h1 h2 h3 i1 i2 i3 ⊢
    simp only [inline_cons, calls_append, queries_append, queries_cons_W]
    omega

end

end QCertBench.MNRSSEARCH
