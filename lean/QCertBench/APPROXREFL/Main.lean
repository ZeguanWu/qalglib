import QCertBench.APPROXREFL.Theorem6
import QCertBench.APPROXREFL.Calls
import QCertBench.APPROXREFL.Bits

/-!
# APPROXREFL: the main theorem

MNRS07 (arXiv:quant-ph/0608026v4) Theorem 6 with its proof (pp. 9–10): properties 2 and 3 of the
approximate reflection `R(P)` built from `k` copies of item QPE's phase estimation of the walk box,
item AA's phase flip and the inverse copies; its calls and its register; the choice of `s`; and
MNRS p. 9's uniqueness of `|π⟩` with `0 < Δ(P) ≤ π`.
-/

namespace QCertBench.APPROXREFL

/-- MNRS p. 9. -/
theorem uniqueFixed : UniqueFixed := fun _ _ _ _ _ h =>
  ⟨norm_statState h, mu_statState h, eigOn_one_eq h, (phaseGap_pos_le h).1,
    (phaseGap_pos_le h).2⟩

/-- MNRS Theorem 6, properties 2 and 3. -/
theorem theorem6 : Theorem6 := fun _ _ _ _ _ _ _ _ h hs _ _ hU =>
  ⟨property2 h hU, fun _ hv hvπ => property3 h hs hU hv hvπ⟩

/-- **The statement of item APPROXREFL.** -/
theorem statement : Statement :=
  ⟨uniqueFixed, estimateBits, theorem6, calls, register⟩

end QCertBench.APPROXREFL
