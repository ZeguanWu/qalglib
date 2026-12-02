import QCertBench.INTPICSIM.Statement
import QCertBench.CASQLSP.Block
import QCertBench.UNCOMPUTE.Basic

/-!
# INTPICSIM: the round program

One round is item DYSONSIM's segment program, relabeled to the two-box alphabet (`liftProg`), followed by
one call of `e^{−iAτ}` on the system wires (`roundProg`). Its operator is `(𝟙 ⊗ O_A)·P` (`eval_roundProg`),
so its block is `O_A` times DYSONSIM's block (`block_roundProg`); its calls are DYSONSIM's and one of
`e^{−iAτ}` (`calls_roundProg`, `queries_roundProg`).
-/

namespace QCertBench.INTPICSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query

noncomputable section

variable {a d s n : ℕ}

/-- Item DYSONSIM's symbols as symbols of the two-box alphabet: its box is `HAM-T`. -/
def liftSym {j : ℕ} :
    QSym DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access j → QSym Box (size a d s) access j
  | .inl g => .inl g
  | .inr ⟨.hamT, b⟩ => .inr ⟨.hamT, b⟩

/-- Item DYSONSIM's program on the two-box alphabet. -/
def liftProg (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access n) :
    Program Box (size a d s) access n :=
  P.map fun i => ⟨liftSym i.gate, i.wires⟩

/-- The call of `e^{−iAτ}` on the last `s` wires of `n + s`. -/
def expAInstr (a d s n : ℕ) : Instr (QSym Box (size a d s) access) (n + s) :=
  ⟨Sum.inr ⟨Box.expA, BoxSym.fwd⟩, (Fin.natAddEmb n : Fin s ↪ Fin (n + s))⟩

/-- One round: DYSONSIM's program, then `e^{−iAτ}` on the system wires. -/
def roundProg (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access (n + s)) :
    Program Box (size a d s) access (n + s) :=
  liftProg P ++ [expAInstr a d s n]

lemma interp_liftSym (OH : Op (a + (d + s))) (OA : Op s) {j : ℕ}
    (g : QSym DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access j) :
    interp (boxes OH OA) j (liftSym g) = interp (DYSONSIM.boxes OH) j g := by
  rcases g with g | ⟨⟨⟩, b⟩ <;> rfl

lemma eval_liftProg (OH : Op (a + (d + s))) (OA : Op s)
    (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access n) :
    (liftProg P).eval (boxes OH OA) = P.eval (DYSONSIM.boxes OH) := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    simp only [Program.eval, liftProg, List.map_cons, Circuit.eval_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [Instr.eval]
    rw [interp_liftSym]

/-- The operator of a round: `(𝟙 ⊗ O_A)` after DYSONSIM's program. -/
lemma eval_roundProg (OH : Op (a + (d + s))) (OA : Op s)
    (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access (n + s)) :
    (roundProg P).eval (boxes OH OA) = embed (Fin.natAddEmb n) OA * P.eval (DYSONSIM.boxes OH) := by
  have h1 : (liftProg P ++ [expAInstr a d s n]).eval (boxes OH OA) =
      Circuit.eval (interp (boxes OH OA)) [expAInstr a d s n] * (liftProg P).eval (boxes OH OA) :=
    Circuit.eval_append _ _ _
  rw [roundProg, h1, eval_liftProg, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

/-- The block of a round is `O_A` times DYSONSIM's block. -/
lemma block_roundProg (OH : Op (a + (d + s))) (OA : Op s)
    (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access (n + s)) :
    block ((roundProg P).eval (boxes OH OA)) = OA * block (P.eval (DYSONSIM.boxes OH)) := by
  rw [eval_roundProg, CASQLSP.block_embed_mul]

lemma calls_liftProg_hamT (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access n)
    (c : Call) : (liftProg P).calls Box.hamT c = P.calls DYSONSIM.Box.hamT c := by
  simp only [Program.calls, Circuit.count, liftProg, List.countP_map]
  congr 1
  funext x
  obtain ⟨g, w⟩ := x
  rcases g with g | ⟨⟨⟩, b⟩
  · simp [liftSym]
  · simp only [liftSym, Function.comp_apply, Sum.elim_inr]
    rfl

lemma calls_liftProg_expA (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access n)
    (c : Call) : (liftProg P).calls Box.expA c = 0 := by
  simp only [Program.calls, Circuit.count, liftProg, List.countP_map, List.countP_eq_zero]
  intro x _
  obtain ⟨g, w⟩ := x
  rcases g with g | ⟨⟨⟩, b⟩ <;> simp [liftSym]

lemma queries_liftProg (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access n) :
    (liftProg P).queries = P.queries := by
  simp only [Program.queries, Circuit.count, liftProg, List.countP_map]
  congr 1
  funext x
  obtain ⟨g, w⟩ := x
  rcases g with g | ⟨⟨⟩, b⟩ <;> rfl

/-- The calls of a round: DYSONSIM's calls of `HAM-T`, and one forward call of `e^{−iAτ}`. -/
lemma calls_roundProg (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access (n + s))
    (i : Box) (c : Call) :
    (roundProg P).calls i c =
      match i with
      | .hamT => P.calls DYSONSIM.Box.hamT c
      | .expA => if c = Call.fwd then 1 else 0 := by
  rw [roundProg, UNCOMPUTE.calls_append]
  cases i with
  | hamT =>
    rw [calls_liftProg_hamT]
    simp [Program.calls, Circuit.count, expAInstr]
  | expA =>
    rw [calls_liftProg_expA, zero_add]
    cases c <;> simp [Program.calls, Circuit.count, expAInstr, BoxSym.call]

/-- A round makes DYSONSIM's queries and one more. -/
lemma queries_roundProg (P : Program DYSONSIM.Box (DYSONSIM.size a d s) DYSONSIM.access (n + s)) :
    (roundProg P).queries = P.queries + 1 := by
  rw [roundProg, UNCOMPUTE.queries_append, queries_liftProg]
  rfl

end

end QCertBench.INTPICSIM
