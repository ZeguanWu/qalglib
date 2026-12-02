import QCertBench.CIRCTOPATTERN.Statement
import QCertBench.STANDARD.Main

/-!
# CIRCTOPATTERN: sanity checks

Not part of the proof. They check the definitions against the source and show that the hypotheses
can hold:

* **The hypotheses hold**: every circuit's translation rewrites to itself, and to a standard pattern
  (item STANDARD's `uniqueStandard`), the pattern of Definition 7.1 before signal shifting.
* **One `J` gate** (`n = 1`): the translation is exactly item JGADGET's `𝔍(α)` on the qubits `0, 1`
  (BK09 Eq. (13)), `G_C` is the edge `{0, 1}`, and the wire sends `0` to `1`.
* **"`n` corrections commands" fails** (Proposition 7.4, reading choice R8): for the empty circuit on
  `n` wires the translation is standard, signal shifting leaves it unchanged, and it has no command at
  all, so no correction command, for every `n ≥ 1`.
-/

namespace QCertBench.CIRCTOPATTERN

open QCertBench.CIRCUIT QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.JUNIV
  QCertBench.JGADGET QCertBench.STANDARD

noncomputable section

/-- **The hypotheses hold**: the translation rewrites to itself, and to a standard pattern. -/
theorem hypotheses {n : ℕ} (C : Circuit JGate n) :
    RewritesStar (translate C) (translate C) ∧
      ∃ P : Pattern ℕ, RewritesStar (translate C) P ∧ Standard P :=
  ⟨Relation.ReflTransGen.refl, (STANDARD.uniqueStandard.{0} ℕ (translate C)).exists⟩

/-- The circuit `J(α)` on one wire. -/
def oneJ (α : ℝ) : Circuit JGate 1 :=
  [⟨JGate.J α, Function.Embedding.refl (Fin 1)⟩]

/-- **One `J` gate**: the translation is item JGADGET's `𝔍(α)` on `0, 1` (BK09 Eq. (13)). -/
theorem translate_oneJ (α : ℝ) :
    translate (oneJ α) = jPattern 0 1 (by decide) α := by
  simp [translate, run, oneJ, TState.step, TState.init, jPattern]
  decide


/-- **One `J` gate**: `G_C` is the edge `{0, 1}`, the wire sends `0` to `1`, the angle at `0` is
`−α`, and the output is `1`. -/
theorem gc_oneJ (α : ℝ) :
    gcEdges (oneJ α) = {s(0, 1)} ∧ (run (oneJ α)).succ 0 = 1 ∧ (run (oneJ α)).angle 0 = -α ∧
      gcOut (oneJ α) = {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gcEdges, gcOut, run, oneJ, TState.step, TState.init]

/-- The translation of the empty circuit is standard: no rule applies to the empty command list. -/
theorem empty_standard (n : ℕ) : Standard (translate ([] : Circuit JGate n)) := by
  rintro P' ⟨-, -, -, pre, lhs, rhs, post, hr, hl, -⟩
  have h0 : (translate ([] : Circuit JGate n)).cmds = [] := rfl
  rw [h0] at hl
  cases hr <;> simp at hl

/-- **"`n` corrections commands" fails** (BK09 Proposition 7.4, reading choice R8): the pattern of
Definition 7.1 of the empty circuit on `n` wires (its standard form, signal shifted) has no command,
so no correction command, whatever `n`. -/
theorem empty_no_corrections (n : ℕ) (P : Pattern ℕ)
    (h : RewritesStar (translate ([] : Circuit JGate n)) P) (hstd : Standard P) :
    (SIGNALSHIFT.signalShift P).cmds = [] := by
  have hP : P = translate ([] : Circuit JGate n) :=
    (STANDARD.uniqueStandard.{0} ℕ (translate ([] : Circuit JGate n))).unique ⟨h, hstd⟩
      ⟨Relation.ReflTransGen.refl, empty_standard n⟩
  subst hP
  simp [SIGNALSHIFT.signalShift, translate, run, TState.init, SIGNALSHIFT.shiftList]

end

end QCertBench.CIRCTOPATTERN
