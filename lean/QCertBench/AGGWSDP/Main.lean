import QCertBench.AGGWSDP.Lemma6
import QCertBench.AGGWSDP.Sparse
import QCertBench.AGGWSDP.Bullets
import QCertBench.AGGWSDP.Oracle

/-!
# AGGWSDP: the main theorem

`QCertBench.AGGWSDP.statement : Statement`, from `Lemma6` (AGGW17 Lemma 6, the printed proof), `Sparse`
(Lemma 15, with the LP sparsity fact proved as a support reduction), `Bullets` (the two bullets after Lemma 15) and
`Oracle` (Lemma 16, simple version, with its classical cost; the geometry is in `Plane`).
-/

namespace QCertBench.AGGWSDP

universe u v

/-- **The main theorem.** -/
theorem statement : Statement.{u, v} :=
  ⟨lemma6, lemma15, bullets, lemma16⟩

end QCertBench.AGGWSDP
