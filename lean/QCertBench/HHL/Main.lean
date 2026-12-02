import QCertBench.HHL.Post

/-!
# HHL: the main theorem

`QCertBench.HHL.statement : Statement`: the exact-circuit core of HHL (arXiv:0811.3171v3)
App. A1–A2: the filters (A3) (`Filters.lean`), Lemma 2 with `c = π/2` (`Lipschitz.lean`), the exact
step of the proof of (A4) (`Exact.lean`), and (A7)–(A9) with the QLSP link (`Post.lean`).
-/

namespace QCertBench.HHL

/-- **HHL App. A1–A2, the exact-circuit core.** -/
theorem statement : Statement :=
  ⟨filters, lemma2, exactStep, postselect⟩

end QCertBench.HHL
