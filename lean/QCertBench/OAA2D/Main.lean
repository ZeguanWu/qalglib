import QCertBench.OAA2D.Basic

/-!
# OAA2D: the main theorem

`statement` proves `QCertBench.OAA2D.Statement`, BCCKS (arXiv:1312.1414v2) Lemma 3.7 and the
operator identities of its proof. Later items use `Setup`, `IsSplit` and `IsComplement` with the
lemmas of `QCertBench.OAA2D.Basic`: `inner_complement`, `norm_complement`, `zeroProj_complement`,
`existsUnique_complement`, `act_adjoint_good` and `act_adjoint_perp` (Eqs. (10)–(11) read through
`U†`), `qOp_eq`, `zeroProj_sandwich`.
-/

namespace QCertBench.OAA2D

/-- **BCCKS Lemma 3.7.** -/
theorem subspaceLemma : SubspaceLemma := by
  intro μ n U V p hS ψ Φ hψ h
  obtain ⟨hU, hV, hp, hp1, _⟩ := id hS
  exact ⟨existsUnique_complement hU, fun Ψ hΨ =>
    ⟨norm_complement hU hV hp hp1 hψ h hΨ, inner_complement hU hV hψ h hΨ,
      zeroProj_complement hS h hΨ⟩⟩

/-- **The operator `Q`.** -/
theorem qIdentity : QIdentity := by
  intro μ n U V p hS
  obtain ⟨_, hV, hp, _, hsplit⟩ := id hS
  refine ⟨fun ψ hψ => ?_, qOp_eq hS, zeroProj_sandwich hS⟩
  obtain ⟨Φ, hΦ⟩ := hsplit ψ hψ
  exact ⟨norm_zeroProj_act hV hp hψ hΦ, inner_qOp hV hp hψ hΦ⟩

/-- **The main theorem of item `OAA2D`.** -/
theorem statement : Statement :=
  ⟨subspaceLemma, qIdentity⟩

end QCertBench.OAA2D
