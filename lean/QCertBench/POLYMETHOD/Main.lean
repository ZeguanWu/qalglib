import QCertBench.POLYMETHOD.OrParity
import QCertBench.SYMMPOLY.Main

/-!
# POLYMETHOD: main theorem

`statement` is the theorem of item `POLYMETHOD`: the conjunction of the claims of
`QCertBench.POLYMETHOD.Statement`. The proof modules:

* `Basic`: probabilities of a network (the final state is a unit vector), multilinear polynomials,
  the polynomials of OR and PARITY, weights, and symmetrization (`sym_avg`);
* `General`: `theorem43`, `theorem48`, `theorem45_of`;
* `OrParity`: `degOr_of`, `prop61_of`, `cor62_of`, `lemma63_of`, `prop64_of`.

The symmetrization steps use item SYMMPOLY's `SymValue` and `Lemma32`, supplied here by
`SYMMPOLY.statement`.
-/

namespace QCertBench.POLYMETHOD

theorem symValue' : SYMMPOLY.SymValue := SYMMPOLY.statement.1

theorem lemma32' : SYMMPOLY.Lemma32 := SYMMPOLY.statement.2.2.2.2.2.2

theorem statement : Statement :=
  ⟨theorem43, theorem45_of symValue' lemma32', theorem48, degOr_of symValue' lemma32',
    prop61_of symValue' lemma32', cor62_of symValue' lemma32', lemma63_of symValue' lemma32',
    prop64_of symValue' lemma32'⟩

end QCertBench.POLYMETHOD
