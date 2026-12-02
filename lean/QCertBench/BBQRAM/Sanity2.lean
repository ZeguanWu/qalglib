import QCertBench.BBQRAM.Main

/-!
# BBQRAM: checks that need the proof

Written after the freeze. `decide +kernel` cannot evaluate bucket-brigade runs at `n ≥ 2` (see
`QCertBench.BBQRAM.Sanity`), so these instances come from the proved claims.

* **Fig. 2** (the address `010`): after the three loads, a signal from the root follows `010`
  (`fig2_route`) and reaches the third cell (`Sanity.fig2_cell`, `toNat 010 = 2`); the switches
  set are the root, its left child and that node's right child, set to `left`, `right`, `left`
  (`fig2_root`, `fig2_level1`, `fig2_level2`); the route stops at level `1` when only the root is set
  (`fig2_stop`).
* **Counts at `n = 2`** (`N = 4`): the bucket brigade activates 2 switches on the address `01`
  (`bb_active_two`); the conventional design activates 3 (`Sanity.fan_active_two`).
-/

namespace QCertBench.BBQRAM.Sanity2

open QCertBench.BBQRAM
open QCertBench.CIRCUIT (Qubits toNat)

/-- The address of Fig. 2. -/
def a010 : Qubits 3 := ![0, 1, 0]

lemma fig2_route : route (carvedUpTo a010 3) 3 = some a010 := by
  have h := (routing_claim 3 a010 3 le_rfl).1 3 le_rfl
  rwa [(routing_claim 3 a010 3 le_rfl).2.2] at h

lemma fig2_stop : route (carvedUpTo a010 1) 2 = none :=
  (routing_claim 3 a010 1 (by norm_num)).2.1 (by norm_num)

lemma fig2_root : carvedUpTo a010 3 (pathNode a010 0) = Trit.left := by
  refine (carvedUpTo_pathNode a010 3 0 (by norm_num)).trans ?_
  rw [if_pos (by norm_num)]
  decide

lemma fig2_level1 : carvedUpTo a010 3 (pathNode a010 1) = Trit.right := by
  refine (carvedUpTo_pathNode a010 3 1 (by norm_num)).trans ?_
  rw [if_pos (by norm_num)]
  decide

lemma fig2_level2 : carvedUpTo a010 3 (pathNode a010 2) = Trit.left := by
  refine (carvedUpTo_pathNode a010 3 2 (by norm_num)).trans ?_
  rw [if_pos (by norm_num)]
  decide

/-- The nodes `pathNode a010 1` and `pathNode a010 2` are the root's left child and that node's
right child. -/
lemma fig2_nodes :
    pathNode a010 1 = ⟨1, ![0]⟩ ∧ pathNode a010 2 = ⟨2, ![0, 1]⟩ := by
  refine ⟨Sigma.ext rfl (heq_of_eq ?_), Sigma.ext rfl (heq_of_eq ?_)⟩ <;>
    funext i <;> fin_cases i <;> rfl

lemma bb_active_two :
    (active (n := 2) 0 (fun _ => (![0] : Qubits 1)) (bbProgram 2) ⟨![0, 1], allWait, ![0]⟩).card
      = 2 := by
  rw [(activeSwitches_claim 2 1 0 _ ![0, 1] ![0]).1]
  exact (activeSwitches_claim 2 1 0 (fun _ => ![0]) ![0, 1] ![0]).2

end QCertBench.BBQRAM.Sanity2
