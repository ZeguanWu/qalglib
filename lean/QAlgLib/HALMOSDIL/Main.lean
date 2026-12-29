import QAlgLib.HALMOSDIL.Qubit

/-!
# HALMOSDIL: the main theorem

`statement : Statement` proves the frozen statement of item `HALMOSDIL` (library block
`halmosdil`, the Julia–Halmos dilation of a contraction, family USYN), along the route of YZZ26
(P. Yuan, S. Zhang, W. Zi, arXiv:2608.17846v2, §IV, Eqs. (43)–(47), p. 5):
* `Basic.lean`: `unitarity_claim` (Eq. (47), direct block multiplication), `corner_claim`
  (Eq. (44)) and `intertwining_claim` (Eqs. (45)–(46), from a singular value decomposition of
  item SVD and item FIDELITY's square-root lemmas), for any finite index type;
* `Qubit.lean`: `qubitBlockEncoding_claim`, `scaledBlockEncoding_claim`, `flagZeroAction_claim`
  and `padding_claim`, the dilation on `1 + k` qubits with the flag on the first wire (YZZ26 p. 5
  and Eqs. (53)–(55); Liu26, arXiv:2610.18589v1, pp. 8 and 16).

Neither the statement nor this proof uses the flagged proposition
`QAlgLib.FLAGGED.SingleQubitCliffordTApprox`.
-/

namespace QAlgLib.HALMOSDIL

/-- **The statement of item `HALMOSDIL`**: the Julia–Halmos dilation of a contraction is unitary,
has the contraction as its flag-`0` block, and satisfies the intertwining identity (YZZ26
Eqs. (44)–(47)); on qubits it is an exact block encoding, also of `K` by `Hal(K/g)`, it acts on
`|0⟩ ⊗ ψ` as Liu26 p. 16 writes, and `Hal(0) = X ⊗ I`. -/
theorem statement : Statement :=
  ⟨unitarity_claim, corner_claim, intertwining_claim, qubitBlockEncoding_claim,
    scaledBlockEncoding_claim, flagZeroAction_claim, padding_claim⟩

end QAlgLib.HALMOSDIL
