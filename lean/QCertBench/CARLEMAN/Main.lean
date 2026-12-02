import QCertBench.CARLEMAN.Lemma8

/-!
# CARLEMAN: the main theorem

`statement : Statement`: LKK20 Lemma 8, with the constant `C = 1` in `T ≤ C log(1/ε)`.
-/

namespace QCertBench.CARLEMAN

/-- **LKK20 Lemma 8.** -/
theorem lemma8 : Lemma8 := by
  refine ⟨1, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg 2).trans hR
  exact ⟨norm_F2r hR0, inner_F1neg, fun _ hu => Rnum_unit hR0 hu,
    fun _ h0 h1 => lemma8_at hR h0 h1⟩

/-- **The item's statement.** -/
theorem statement : Statement :=
  lemma8

end QCertBench.CARLEMAN
