import QAlgLib.YZZUSYN.Statement
import QAlgLib.BLOCKDIL.Statement

/-!
# YZZUSYN: the error budget of (99)–(105)

(100): `δ = ε²/(C Q²)`, here with `C = 36`. Then `Q²δ = ε²/36`, `δ < c/2` (Lemma V.2's condition, using `Q ≥ 1/c`)
and `δ < 1/2` (Lemma IV.2's range) (`delta_facts`). Lemma V.2's (89) and (94) give the clean-input error
`e + √(2e)` with `e ≤ 3Q²δ = ε²/12`, which is at most `ε/2` (`amp_err`): this is "for sufficiently large `C`,
Lemma V.2 implies that the QSVT circuit … has error at most `ε/2`" (p. 8).
-/

namespace QAlgLib.YZZUSYN

noncomputable section

/-- **(100) with `C = 36`**: `δ = ε²/(36Q²)` is positive, below `1/2` and below `c/2 = 1/(2ρ)` when `ρ ≤ Q`,
and `3Q²δ = ε²/12`. -/
lemma delta_facts {ε Q ρ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hρ : 1 ≤ ρ) (hQ : ρ ≤ Q) :
    0 < ε ^ 2 / (36 * Q ^ 2) ∧ ε ^ 2 / (36 * Q ^ 2) < 1 / 2 ∧ ε ^ 2 / (36 * Q ^ 2) < ρ⁻¹ / 2 ∧
      3 * Q ^ 2 * (ε ^ 2 / (36 * Q ^ 2)) = ε ^ 2 / 12 := by
  have hQ1 : 1 ≤ Q := le_trans hρ hQ
  have hQ0 : 0 < Q := by linarith
  have hQne : Q ≠ 0 := hQ0.ne'
  have hρ0 : 0 < ρ := by linarith
  have hε2' : ε ^ 2 < 1 / 4 := by nlinarith
  have hδ0 : 0 < ε ^ 2 / (36 * Q ^ 2) := by positivity
  have hδle : ε ^ 2 / (36 * Q ^ 2) ≤ ε ^ 2 / 36 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
  refine ⟨hδ0, by linarith, ?_, by field_simp; ring⟩
  rw [show ρ⁻¹ / 2 = 1 / (2 * ρ) by field_simp, lt_div_iff₀ (by positivity)]
  calc ε ^ 2 / (36 * Q ^ 2) * (2 * ρ) ≤ ε ^ 2 / (36 * Q ^ 2) * (2 * Q) := by gcongr
    _ = ε ^ 2 / (18 * Q) := by field_simp; ring
    _ ≤ ε ^ 2 / 18 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    _ < 1 := by linarith

/-- **The clean-input error of the ideal sequence**: `e + √(2e) ≤ ε/2` when `e ≤ ε²/12` and `ε < 1/2`. -/
lemma amp_err {e ε : ℝ} (he0 : 0 ≤ e) (he : e ≤ ε ^ 2 / 12) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    e + √(2 * e) ≤ ε / 2 := by
  have h1 : √(2 * e) ≤ 5 * ε / 12 :=
    calc √(2 * e) ≤ √((5 * ε / 12) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      _ = 5 * ε / 12 := Real.sqrt_sq (by linarith)
  have h2 : e ≤ ε / 24 := by nlinarith
  linarith

/-- `k + log₂(1/δ) ≥ 0` for `0 < δ ≤ 1`. -/
lemma k_add_logb_nonneg (k : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    0 ≤ (k : ℝ) + Real.logb 2 (1 / δ) := by
  have hl : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h0]; linarith)
  exact add_nonneg (Nat.cast_nonneg k) hl

/-- The cost (64) of Lemma IV.2 is not negative. -/
lemma dilCost_nonneg (n k : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 0 ≤ BLOCKDIL.dilCost n k δ :=
  add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) (k_add_logb_nonneg k h0 h1))

end

end QAlgLib.YZZUSYN
