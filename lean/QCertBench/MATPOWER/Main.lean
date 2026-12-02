import QCertBench.MATPOWER.Lemma9
import QCertBench.SMOOTHHAM.Main

/-!
# MATPOWER: the statement

`statement_of_thm53` proves `Statement` from `Thm53` (CGJ Theorem 53 = AGGW17 Theorem 40). `thm53_of_smoothham`
derives `Thm53` from item SMOOTHHAM's statement:
* its circuit `Y₂ · (V on the wires w) · Y₁` is the algorithm `free Y₁; V on w; free Y₂`, with one use of `V`;
* its bounds `2^J ≤ C(r/δ) log(1/ε)` and `b ≤ a + C(log((r/δ) log(1/ε)) + 1)` imply `Thm53`'s, which have
  `log(1/ε) + 1`;
* SMOOTHHAM's Definition 35 is the same operator as this item's Definition 51 (`ctrlSim`, the same text).

`statement` uses SMOOTHHAM's theorem, so it keeps no hypothesis.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC

/-- `Statement` from CGJ Theorem 53. -/
theorem statement_of_thm53 (h53 : Thm53) : Statement :=
  ⟨lemma50, theorem7, lemma52, corollary54_of h53, corollary55_of h53, lemma9_of h53, lemma10_of h53⟩

/-- CGJ Theorem 53 (`Thm53`) from item SMOOTHHAM's statement (AGGW17 Theorem 40 in Theorem 53's form). -/
theorem thm53_of_smoothham (h : SMOOTHHAM.Statement) : Thm53 := by
  obtain ⟨C, hC, h40⟩ := h
  refine ⟨C, hC, ?_⟩
  intro a s f coef x₀ r δ B ε hr hδ hδr hB hε hε2 hser hsum htsum
  obtain ⟨J, γ, b, w, Y₁, Y₂, hY₁, hY₂, hJ, hγ, hb, hE⟩ :=
    h40 a s f coef x₀ r δ B ε hr hδ hδr hB hε hε2 hser hsum htsum
  have hl : 0 < Real.log (1 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hrδ : 0 < r / δ := div_pos hr hδ
  refine ⟨J, γ, b, .seq (.seq (.free Y₁ hY₁) (.place .call w)) (.free Y₂ hY₂), ?_, hγ, ?_,
    le_of_eq rfl, ?_⟩
  · calc (2 : ℝ) ^ J ≤ C * (r / δ) * Real.log (1 / ε) := hJ
      _ ≤ C * (r / δ) * (Real.log (1 / ε) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 : Real.log (r / δ * Real.log (1 / ε)) ≤ Real.log (r / δ * (Real.log (1 / ε) + 1)) :=
      Real.log_le_log (mul_pos hrδ hl) (mul_le_mul_of_nonneg_left (by linarith) hrδ.le)
    have := mul_le_mul_of_nonneg_left (add_le_add_right h1 1) hC.le
    linarith
  · intro H V hH hn hV
    have h := hE H V hH hn hV
    show IsBlockEncoding B b (B * ε) (cfc f H) (Y₂ * (embed w V * Y₁))
    rwa [← Matrix.mul_assoc]

/-- `Statement` from item SMOOTHHAM's statement. -/
theorem statement_of_smoothham (h : SMOOTHHAM.Statement) : Statement :=
  statement_of_thm53 (thm53_of_smoothham h)

/-- **The theorem of item `MATPOWER`**: CGJ Lemmas 9–10 with Lemma 50, Theorem 7, Lemma 52 and Corollaries 54–55,
with CGJ Theorem 53 from item SMOOTHHAM's theorem (AGGW17 Theorem 40). -/
theorem statement : Statement :=
  statement_of_smoothham SMOOTHHAM.statement

end QCertBench.MATPOWER
