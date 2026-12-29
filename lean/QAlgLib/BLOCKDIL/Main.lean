import QAlgLib.BLOCKDIL.Compile

/-!
# BLOCKDIL: the main theorem

`statement : Statement` proves the frozen statement of item `BLOCKDIL` (library block `blockdil`),
YZZ26 (arXiv:2608.17846v2) §IV:
* `W` is unitary and Lemma IV.1 hold with no flagged hypothesis (`Compile.lean`, `unitaryW`;
  `Encode.lean`, `lemmaIV1`);
* Lemma IV.2 holds under the flagged single-qubit Clifford+T synthesis (`Compile.lean`, `lemmaIV2`).
-/

namespace QAlgLib.BLOCKDIL

/-- **The statement of item `BLOCKDIL`**: `W` is unitary, YZZ26 Lemma IV.1 and Lemma IV.2. -/
theorem statement : Statement :=
  ⟨unitaryW, lemmaIV1, lemmaIV2⟩

end QAlgLib.BLOCKDIL
