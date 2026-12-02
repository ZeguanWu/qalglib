import QCertBench.QSPREAL.Convert
import QCertBench.QSPCHAR.Thm5

/-!
# QSPREAL: GSLW Corollary 10, existence

GSLW (arXiv:1806.01838v1) p. 14: "The existence of such `P` follows directly from Theorem 3-5."
Theorem 5 with `Q̃ = 0` gives `P, Q` with (i)–(iii) and `ℜ[P] = P_ℜ`. Theorem 4 "⟹" gives the
requirements of Corollary 8, Theorem 3 gives `Φ'`, and `conversion_all` gives `Φ`. So this route does
not need the even case `theorem4BwdEvenP`, or any excluded case of Theorem 4.

`corollary10_of_le` is the same result with `deg P_ℜ ≤ d`, the form the proof gives.
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR

theorem hasParity_zero {R : Type*} [Semiring R] (z : ℤ) : HasParity (0 : R[X]) z := by
  rcases Int.even_or_odd z with h | h
  · exact Or.inl ⟨h, fun n _ => coeff_zero n⟩
  · exact Or.inr ⟨h, fun n _ => coeff_zero n⟩

/-- Corollary 10's existence with `deg P_ℜ ≤ d`: the requirements hold with `deg P ≤ d`. -/
theorem corollary10_of_le (d : ℕ) (hd : 1 ≤ d) (Pt : ℝ[X]) (hdeg : Pt.degree ≤ d)
    (hpar : HasParity Pt (d : ℤ)) (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |Pt.eval x| ≤ 1) :
    ∃ P : ℂ[X], IsRePart Pt P ∧ CondP d P ∧ ∃ Φ : Fin d → ℝ, Achieves Φ P := by
  have hQt : (0 : ℝ[X]).degree < d := by
    rw [degree_zero]
    exact WithBot.bot_lt_coe d
  have hvi : ∀ x ∈ Icc (-1 : ℝ) 1, Pt.eval x ^ 2 + (1 - x ^ 2) * (0 : ℝ[X]).eval x ^ 2 ≤ 1 := by
    intro x hx
    have h := hb x hx
    simp only [eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    exact sq_le_one_iff_abs_le_one _ |>.mpr h
  obtain ⟨P, Q, hPQ, hre, -⟩ := (theorem5 d Pt 0).mpr
    ⟨⟨⟨hdeg, hQt⟩, hpar, hasParity_zero _⟩, hvi⟩
  refine ⟨P, hre, (theorem4Fwd d).1 P ⟨Q, hPQ⟩, ?_⟩
  obtain ⟨Φ', hΦ'⟩ := (theorem3 d P Q).mpr hPQ
  refine ⟨convPhases Φ', fun x hx => ?_⟩
  rw [← conversion_all d hd Φ' x, hΦ' x hx]
  simp [qspMat]

theorem corollary10 : Corollary10 := by
  intro d hd Pt hdeg hpar hb
  obtain ⟨P, hre, hC, hΦ⟩ :=
    corollary10_of_le d hd Pt (by rw [← hdeg]; exact degree_le_natDegree) hpar hb
  refine ⟨P, hre, ⟨?_, hC⟩, hΦ⟩
  apply le_antisymm (natDegree_le_of_degree_le hC.1.1)
  apply le_natDegree_of_ne_zero
  intro h0
  have h1 := hre d
  rw [h0, Complex.zero_re] at h1
  have hne : Pt ≠ 0 := by
    intro hp
    rw [hp, natDegree_zero] at hdeg
    omega
  apply hne
  rw [← leadingCoeff_eq_zero, leadingCoeff, hdeg]
  exact h1

end QCertBench.QSPREAL
