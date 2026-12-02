import QCertBench.LCUNONUNIT.Run

/-!
# LCUNONUNIT: the main theorem

`QCertBench.LCUNONUNIT.statement : Statement`: CKS Lemma 6 (`lemma6_proof`), Lemma 7's Eqs. (8)–(10)
(`eq10_proof`), the flag law (`flagLaw_proof`), and Lemma 7 with item `AAUNK`'s QSearch (`lemma7_proof`: the programs
`run_attemptProg`, Eq. (11) `goodProb_A`, the exact state `exact_attempt`, and the run `run_claims`).
-/

namespace QCertBench.LCUNONUNIT

open QCertBench.CIRCUIT QCertBench.LCUEXACT

universe u

/-- **CKS Lemma 7** with QSearch. -/
theorem lemma7_proof : Lemma7.{u} := by
  intro c hc1 hc2 K m t s α T Us hn hK hα _ hB PB U V b hPB hU hV hVk hUs hb hMb
  subst hb
  intro A χ target
  exact ⟨fun j => run_attemptProg hn PB U V j, goodProb_A hK hα hB hVk hUs,
    fun j hj => by
      rw [run_attemptProg hn]
      exact exact_attempt hK hα hB hPB hU hV hVk hUs hMb j hj,
    fun Ω _ P _ rounds hrun => run_claims hc1 hc2 hn hK hα hB hPB hU hV hVk hUs hMb hrun⟩

/-- **The statement of item `LCUNONUNIT`.** -/
theorem statement : Statement.{u} :=
  ⟨lemma6_proof, eq10_proof, flagLaw_proof, lemma7_proof⟩

end QCertBench.LCUNONUNIT
