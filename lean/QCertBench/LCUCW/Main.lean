import QCertBench.LCUCW.Theorem3
import QCertBench.LCUCW.Instance

/-!
# LCUCW: main theorem

`statement` is the theorem of item `LCUCW`: the conjunction of the claims of
`QCertBench.LCUCW.Statement`. The proof modules:

* `Layers`: ancilla layers; the key identity `pZero_act_zeros` (projecting every ancilla onto `|0⟩`
  leaves the block);
* `Chain`: one addition (`block_protocol`, from item LCU2's `transform`), `sums : Sums` by induction
  on the list, and the chain bound `convex_bound` (`1 − ‖(∑c_iU_i/∑c_i)ψ‖² ≤ (|L| − 1)Δ²/4`);
* `Generic`: Theorem 3's algorithm for any two chains (`twoChainMain`) and for one chain
  (`oneChain`), with the joint analysis of the three outcomes;
* `Terms`: the positive, negative and absolute terms as sums over `q`;
* `Theorem3`: `theorem3`, `allPositive`, `allNegative`;
* `Instance`: `proofSteps`, the instance on which (9) read conditionally and the middle of (10) fail.
-/

namespace QCertBench.LCUCW

theorem statement : Statement :=
  ⟨sums, theorem3, allPositive, allNegative, proofSteps⟩

end QCertBench.LCUCW
