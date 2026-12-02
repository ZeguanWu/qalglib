import QCertBench.OAA.Basic

/-!
# OAA: the main theorem

`statement` proves `QCertBench.OAA.Statement`, BCCKS (arXiv:1312.1414v2) Lemma 3.6 and Eqs. (17)–(21)
of its proof. Later items use `Setup`, `IsSplit`, `reflR` and `iterS` with `lemma36`, `eq20`, `eq21`,
`rotation`, and the translation to item `OAA2D`'s `√p` form in `QCertBench.OAA.Bridge`.
-/

namespace QCertBench.OAA

open Matrix QCertBench.CIRCUIT

/-- **BCCKS Lemma 3.6.** -/
theorem lemma36 : Lemma36 := by
  intro μ n U V θ hS ψ Φ hψ h ℓ
  have hrot := act_zpow_planeVec (iterS_adjoint_mul hS.1) (rotation hS hψ h) ℓ θ
  have hstart : act U (tensor (ket 0) ψ) = planeVec (tensor (ket 0) (act V ψ)) Φ θ := h.2.2
  rw [hstart, hrot, planeVec]
  have hangle : θ + 2 * (ℓ : ℝ) * θ = (2 * (ℓ : ℝ) + 1) * θ := by ring
  rw [hangle]

/-- **Eqs. (17)–(19).** -/
theorem eqs17to19 : Eqs17to19 := by
  intro μ n U V θ hS ψ Φ hψ h
  exact ⟨eq17_existsUnique hS, fun Ψ hΨ => eq17_facts hS hψ h hΨ⟩

/-- **Eqs. (20)–(21), and the rotation by `2θ`.** -/
theorem eqs20to21 : Eqs20to21 := by
  intro μ n U V θ hS ψ Φ hψ h
  exact ⟨eq20 hS hψ h, eq21 hS hψ h, rotation hS hψ h⟩

/-- **The main theorem of item `OAA`.** -/
theorem statement : Statement :=
  ⟨lemma36, eqs17to19, eqs20to21⟩

end QCertBench.OAA
