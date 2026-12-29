import QAlgLib.YZZUSYN.Statement
import QAlgLib.EXACTAMP.Amplify
import QAlgLib.CTMODEL.Main

/-!
# YZZUSYN: a sequence of letters as one Clifford+T program

Lemma V.3 (item `EXACTAMP`) replaces each signal rotation of a sequence by a program `R φ`, and keeps the calls to
`𝒲 = W̃` and `𝒲† = W̃†` exact. Here `W̃` is itself a Clifford+T program (Lemma IV.2), and `W̃†` is its inverse
program, with the same T-count (item `TANPROD`). `seqProg` writes the whole sequence as one program: its operator is
the sequence's operator (`progOp_seqProg`), and its T-count is the number of calls times the T-count of `W̃` plus the
T-counts of the rotations (`tCount_seqProg`).
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.EXACTAMP (Letter seqOp calls angles)

noncomputable section

/-- A letter as a program on `N` wires: the call `W̃` or `W̃†` on the first `M` wires, or the rotation's program. -/
def letterProg {M N : ℕ} (h : M ≤ N) (Wp Wi : Program M) (R : ℝ → Program N) : Letter → Program N
  | .W => Circuit.mapWires (Fin.castLEEmb h) Wp
  | .Wdag => Circuit.mapWires (Fin.castLEEmb h) Wi
  | .rot φ => R φ

/-- **A sequence as one program**: the first letter is applied last, as in the product `seqOp`. -/
def seqProg {M N : ℕ} (h : M ≤ N) (Wp Wi : Program M) (R : ℝ → Program N) : List Letter → Program N
  | [] => []
  | x :: w => seqProg h Wp Wi R w ++ letterProg h Wp Wi R x

/-- **The program's operator is the sequence's operator**, when `W̃†` is the adjoint of `W̃`. -/
theorem progOp_seqProg {M N : ℕ} (h : M ≤ N) (Wp Wi : Program M) (R : ℝ → Program N)
    (hWi : progOp Wi = star (progOp Wp)) (w : List Letter) :
    progOp (seqProg h Wp Wi R w) = seqOp (pad h (progOp Wp)) (fun φ => progOp (R φ)) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [seqProg, progOp_append, ih, EXACTAMP.seqOp_cons]
    congr 1
    cases x with
    | W => exact progOp_mapWires _ _
    | Wdag =>
      rw [letterProg, progOp_mapWires, hWi, Letter.val, pad, star_eq_conjTranspose,
        star_eq_conjTranspose]
      exact embed_conjTranspose _ _
    | rot φ => rfl

/-- **The program's T-count**: each call costs the T-count of `W̃`, each rotation that of its program. -/
theorem tCount_seqProg {M N : ℕ} (h : M ≤ N) (Wp Wi : Program M) (R : ℝ → Program N)
    (hT : tCount Wi = tCount Wp) (w : List Letter) :
    tCount (seqProg h Wp Wi R w) =
      (calls w).length * tCount Wp + ((angles w).map fun φ => tCount (R φ)).sum := by
  induction w with
  | nil =>
    rw [seqProg, tCount_nil, show calls [] = [] from rfl, show angles [] = [] from rfl]
    simp
  | cons x w ih =>
    rw [seqProg, tCount_append, ih]
    cases x with
    | W =>
      rw [letterProg, tCount_mapWires, show calls (.W :: w) = .W :: calls w from rfl,
        show angles (.W :: w) = angles w from rfl, List.length_cons]
      ring
    | Wdag =>
      rw [letterProg, tCount_mapWires, hT, show calls (.Wdag :: w) = .Wdag :: calls w from rfl,
        show angles (.Wdag :: w) = angles w from rfl, List.length_cons]
      ring
    | rot φ =>
      rw [letterProg, show calls (.rot φ :: w) = calls w from rfl,
        show angles (.rot φ :: w) = φ :: angles w from rfl, List.map_cons, List.sum_cons]
      ring

end

end QAlgLib.YZZUSYN
