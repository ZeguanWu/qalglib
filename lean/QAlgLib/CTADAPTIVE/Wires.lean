import QAlgLib.CTADAPTIVE.Basic
import QAlgLib.AE.Program

/-!
# CTADAPTIVE: moving a word to other wires

`I ⊗ 𝒜` and the circuit of Claim 4.5 run the branches of `𝒜` on some wires of a larger register. The
operator of a moved word is `embed` of the operator, and its T-count is the same.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

variable {N M : ℕ}

/-- A step on the wires `e` of a larger register. -/
def Step.mapWires (e : Fin N ↪ Fin M) : Step N → Step M
  | .gate g => .gate ⟨g.gate, g.wires.trans e⟩
  | .meas q b => .meas (e q) b

lemma Step.op_mapWires (e : Fin N ↪ Fin M) (s : Step N) : (s.mapWires e).op = embed e s.op := by
  cases s with
  | gate g => exact AE.embed_trans g.wires e _
  | meas q b => exact AE.embed_trans (AA.wire q) e _

lemma Step.isT_mapWires (e : Fin N ↪ Fin M) (s : Step N) : (s.mapWires e).isT = s.isT := by
  cases s <;> rfl

lemma stepsOp_mapWires (e : Fin N ↪ Fin M) (w : List (Step N)) :
    stepsOp (w.map (Step.mapWires e)) = embed e (stepsOp w) := by
  induction w with
  | nil => exact (embed_one e).symm
  | cons s w ih => rw [List.map_cons, stepsOp, ih, s.op_mapWires, stepsOp, embed_mul]

lemma stepsT_mapWires (e : Fin N ↪ Fin M) (w : List (Step N)) :
    stepsT (w.map (Step.mapWires e)) = stepsT w := by
  rw [stepsT, List.countP_map, stepsT]
  congr 1
  funext s
  exact s.isT_mapWires e

end

end QAlgLib.CTADAPTIVE
