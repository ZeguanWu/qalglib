import QCertBench.TROTTERCOMM.Theorem11

/-!
# TROTTERCOMM: main theorem

`statement2` is the theorem of item `TROTTERCOMM`: the second reading `Statement2`, CSTWZ Theorem 11 for
the additive error (reading R13 in `ITEM.md`), proved in `QCertBench.TROTTERCOMM.Theorem11` from
`Refined` (the remainder of Theorem 10 times the forward exponentials), `Words` (the counting
(190)–(191)), `Product` (`𝒮′ = G𝒮`), `Order` (the low orders vanish) and `Labels` (the bound on
`𝒮′ − H𝒮`).

`statement` proves the superseded first reading `Statement` (which adds the multiplicative error and
Corollary 12). It is still proved, so no frozen statement is left unproved; it is no longer the target,
and its extra claims are not counted (issues TC-1, TC-2).
-/

namespace QCertBench.TROTTERCOMM

/-- **The item's theorem**: CSTWZ Theorem 11 for the additive error. -/
theorem statement2 : Statement2 :=
  theorem11Additive

/-- The superseded first reading, still proved; it is no longer the target (R13). -/
theorem statement : Statement :=
  ⟨theorem11, corollary12⟩

end QCertBench.TROTTERCOMM
