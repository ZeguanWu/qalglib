import QCertBench.CARLEMANLIN.Cor1

/-!
# CARLEMANLIN: the main theorem

`statement : Statement`: LKK20 (arXiv:2011.03185v4) Lemma 1, Lemma 2 (4.12) and Corollary 1
(4.28)–(4.29), in the reading of `Statement.lean` (frozen 2026-11-07).
-/

namespace QCertBench.CARLEMANLIN

/-- **LKK20 Lemma 1.** -/
theorem lemma1 : Lemma1 := by
  intro n F2 F1 F0 uin u T ℓ f0 hℓ hF1 hf0 hF0 huin hF2 hR hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := P.roots F2 uin ℓ f0 hℓ hf0 huin hF2 hR
  exact ⟨h1, h2, h3, h4, h5, h6, h7, (P.decay F2 F1 F0 uin u T ℓ f0 hℓ hF1 hF0 huin hR hu).2⟩

/-- **LKK20 Lemma 2**, (4.12). -/
theorem lemma2 : Lemma2 := P.lemma2

/-- **LKK20 Corollary 1**, (4.28)–(4.29). -/
theorem corollary1 : Corollary1 := P.corollary1

/-- The statement of item `CARLEMANLIN`. -/
theorem statement : Statement := ⟨lemma1, lemma2, corollary1⟩

end QCertBench.CARLEMANLIN
