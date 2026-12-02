import QCertBench.TAYLORGATES.Cont
import QCertBench.MCGATE.Refl

/-!
# TAYLORGATES: the main theorem

`statement : Statement` proves the frozen statement of item `TAYLORGATES` (library block `taylorgates`). It is
`statement_of MCGATE.reflection_claim`: `statement_of : MCGATE.Reflection → Statement` was proved first (the
review package of commit `c793a9cc` holds it), while item MCGATE's claim (3) (frozen at `5559245e`) was proved
only on MCGATE's branch; that branch (`17336503`) was merged on 2026-11-23 and `statement` closed:
* `prep` (`Prep.lean`): `B_t` maps `|0⟩` to TAYLORSIM's `vB` for equal weights, in `1 + K + K d` two-qubit
  gates (BCCKS15 p. 3's "easily achieved in `O(K)`");
* `calls` (`Program.lean`): `2K` controlled `select(H)` and `K` controlled `select(H)†` calls per segment;
* `implements_of` (`Program.lean`, uses MCGATE (3)): the segment implements TAYLORSIM's `segProg` operator
  `−W R W† R W` with clean work qubits;
* `gates_of` (`Program.lean`, uses MCGATE (3)): the exact gate count, all gates of arity at most 2, at most
  `80(d + 1)K + 80` gates and `(d + 1)K + 1` work qubits;
* `segError` (`Error.lean`): `28δ` per segment and `28rδ` for `r` segments on every density operator;
* `orderClaim` (`Error.lean`): TAYLORSIM's `order` gives the tail bound and `OrderBound`;
* `continuity` (`Cont.lean`): the operators and the channel iterates are continuous in `t`.
-/

namespace QCertBench.TAYLORGATES

/-- **The statement of item `TAYLORGATES`**, from MCGATE's claim (3). -/
theorem statement_of (hR : MCGATE.Reflection) : Statement :=
  ⟨prep, calls, implements_of hR, gates_of hR, segError, orderClaim, continuity⟩

/-- **The statement of item `TAYLORGATES`.** -/
theorem statement : Statement :=
  statement_of MCGATE.reflection_claim

end QCertBench.TAYLORGATES
