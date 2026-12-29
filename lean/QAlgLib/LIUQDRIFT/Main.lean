import QAlgLib.LIUQDRIFT.Lemma4
import QAlgLib.LIUQDRIFT.Lemma6
import QAlgLib.LIUQDRIFT.Lemma8
import QAlgLib.LIUQDRIFT.Lemma5
import QAlgLib.LIUQDRIFT.Lemma5Bound
import QAlgLib.LIUQDRIFT.Lemma8QSVT

/-!
# LIUQDRIFT: the target, parts 1 to 3 (main theorems)

`statementPart1 : StatementPart1` proves Lemma 4, Lemma 6 and the first clause of Lemma 8 of `Liu26`
(arXiv:2610.18589v1), by the source's own proofs:

* `lemma4` (`Lemma4.lean`, App. A1 p. 13): the bias bound of the qDRIFT product (`Bias.lean`) and the
  matrix Freedman tail of its fluctuation (`Freedman.lean`);
* `lemma6` (`Lemma6.lean`, App. B2 pp. 15–16): the random block-sparse split, by matrix Bernstein
  (`MATCONC2.matrixBernstein_of_le`) and the scalar Chernoff bound (`MATCONC2.binomialChernoff`), with
  the block algebra in `Blocks.lean` and the binomial law of the block counts in `Binomial.lean`;
* `lemma8Sampling` (`Lemma8.lean`, App. D p. 19): Lemma 4 at failure probability `p/2`, (D2) and
  Markov's inequality for the weighted evolution time, and the union bound.

Part 2 (`Statement2.lean`, Lemma 5): `statementPart2`, from `lemma5Algebra` and `lemma5Circuits`
(`Lemma5.lean`, App. B1 p. 15) and the block bound (12), `lemma5BlockBound` (`Lemma5Bound.lean`,
App. B1 p. 15): the diagonal part by Fact 1 (`FlatDiag.lean`, item MATCONC3's Hanson-Wright
inequality), the off-diagonal part for fixed `σ` by Facts 3 and 2 (`FlatOff.lean`, item MATCONC3's
decoupling inequality and item MATCONC2's matrix Rademacher tail), with the split of `P H Pᵀ` in
`FlatSplit.lean` and the conditioning on sign patterns in `SignPatterns.lean`.

Part 3 (`Statement3.lean`, Lemma 8, second clause): `statementPart3`, by `lemma8QSVT`
(`Lemma8QSVT.lean`, App. D p. 19): Lemma 3 per segment (item LIUQSVTSIM) and the composition rule
(item CTMODEL).
-/

namespace QAlgLib.LIUQDRIFT

/-- **The target, part 1** (`Statement.lean`): Lemma 4, Lemma 6 and the first clause of Lemma 8. -/
theorem statementPart1 : StatementPart1 :=
  ⟨lemma4, lemma6, lemma8Sampling⟩

/-- **The target, part 2, given Eq. (12)** (`Statement2.lean`): the algebra and the circuits of Lemma 5
are proved here, so part 2 follows from its block bound (12) alone. -/
theorem statementPart2_of_blockBound (h12 : Lemma5BlockBound) : StatementPart2 :=
  ⟨lemma5Algebra, h12, lemma5Circuits⟩

/-- **The target, part 2** (`Statement2.lean`): Lemma 5, with its block bound (12). -/
theorem statementPart2 : StatementPart2 :=
  statementPart2_of_blockBound lemma5BlockBound

/-- **The target, part 3** (`Statement3.lean`): the second clause of Lemma 8. -/
theorem statementPart3 : StatementPart3 :=
  ⟨lemma8QSVT⟩

end QAlgLib.LIUQDRIFT
