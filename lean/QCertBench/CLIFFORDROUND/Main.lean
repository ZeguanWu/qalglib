import QCertBench.CLIFFORDROUND.Cluster
import QCertBench.CLIFFORDROUND.Theorem4

/-!
# CLIFFORDROUND: the statement

`statement : Statement`: the cluster version of RBB03 §II I and RB02 §5.1 (`cliffordGadgetsPauli`,
`cliffordOneRound`, module `Cluster`), DKP07 Lemma 14 for standard patterns (`lemma14Standard`,
module `Lemma14`), and DKP07 Theorem 4's "if" direction for standard patterns (`theorem4If`, modules
`Frame` and `Theorem4`).

Helpers for later items: `dropX` and `branchMap_dropX` (Eqs. (15)–(16) on branches), `xsig_shiftList`
(signal shifting keeps zero X-signals), `qdepth_le_two` (independent measurements in standard form
give quantum depth at most `2`), `frame`, `frame_run`, `branchMap_frame` and `realize_frame` (a Pauli
frame through a run with independent `M^x`, `M^y` measurements), `eq_smul_of_conj_eq` (equal
conjugation channels) and `clifford_of_conj` (a unitary that sends every `X_k`, `Z_k` to a Pauli
operator is a Clifford unitary).
-/

namespace QCertBench.CLIFFORDROUND

universe u

/-- **The statement of item `CLIFFORDROUND`.** -/
theorem statement : Statement.{u} :=
  ⟨cliffordGadgetsPauli, cliffordOneRound, lemma14Standard, theorem4If⟩

end QCertBench.CLIFFORDROUND
