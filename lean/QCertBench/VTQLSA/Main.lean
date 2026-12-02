import QCertBench.VTQLSA.Cost

/-!
# VTQLSA: the main theorem

`statement : Statement`: the four cost lines of CGJ Theorem 30's construction, (12), GPE's, `A_k` and `t_k`, and
(14), in uses of `U` (`QCertBench.VTQLSA.Cost`).
-/

namespace QCertBench.VTQLSA

/-- **Item VTQLSA**: the cost lines of CGJ (arXiv:1804.01973v2) Theorem 30's construction. -/
theorem statement : Statement :=
  ⟨cost12, costGPE, costStages, cost14⟩

end QCertBench.VTQLSA
