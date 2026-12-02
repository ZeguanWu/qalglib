import QCertBench.QHDCONVEX.Lyapunov
import QCertBench.QHDCONVEX.Lemmas

/-!
# QHDCONVEX: Theorem 1 and the statement

**LHLW23 Theorem 1, (B.7)–(B.8)**: `⟨Ĵ²/2⟩ ≥ 0`, so
`e^{β_t}(𝔼[f] − f(x*)) = e^{β_t}⟨f − f(x*)⟩_t ≤ 𝒲(t) ≤ 𝒲(0)` (Proposition 2), and
`𝔼[f] − f(x*) ≤ 𝒲(0)e^{−β_t}`.
-/

namespace QCertBench.QHDCONVEX

open MeasureTheory

/-- **LHLW23 Theorem 1** (B.7)–(B.8), given the Ehrenfest identities. -/
theorem theorem1 : Theorem1 := by
  intro d f xstar α β γ Ψ h t ht
  have hF := expectF_sub h ht
  have hJ : 0 ≤ jSq xstar γ Ψ t :=
    integral_nonneg fun x => Finset.sum_nonneg fun j _ => by positivity
  have hW := proposition2 d f xstar α β γ Ψ h t ht
  have h1 : Real.exp (β t) * (expectF f Ψ t - f xstar) ≤ lyap f xstar β γ Ψ t := by
    rw [hF, lyap]
    linarith
  refine ⟨h1, ?_⟩
  have h2 : Real.exp (β t) * (expectF f Ψ t - f xstar) ≤ lyap f xstar β γ Ψ 0 := h1.trans hW
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **The statement of item QHDCONVEX**: LHLW23 Lemmas 1–2, (B.14c), (B.22), Proposition 2 and
Theorem 1, the last three given the Ehrenfest identities (H1)–(H3). -/
theorem statement : Statement :=
  ⟨lemma1, lemma2, lemma2Dim, lemma2c, eqB22, proposition2, theorem1⟩

end QCertBench.QHDCONVEX
