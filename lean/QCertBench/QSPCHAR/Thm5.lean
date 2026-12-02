import QCertBench.QSPCHAR.Thm4
import QCertBench.QSPCHAR.Lemma6

/-!
# QSPCHAR: GSLW Theorem 5

GSLW (arXiv:1806.01838v1) Theorem 5, p. 11, by GSLW's proof: "⟹" from `(ℜz)² ≤ |z|²`;
"⟸" by Lemma 6 applied to `1 − P̃² − (1 − x²)Q̃²`, with `P := P̃ + iB`, `Q := Q̃ + iC`.
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set

theorem Sh.of_isRePart {d : ℤ} {Pt : ℝ[X]} {P : ℂ[X]} (h : Sh d P) (hre : IsRePart Pt P) :
    Sh d Pt := fun n hn => h n (fun h0 => hn (by rw [hre n, h0, Complex.zero_re]))

theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, sq]
  exact Complex.re_sq_le_normSq z

theorem theorem5 : Theorem5 := by
  intro k Pt Qt
  constructor
  · rintro ⟨P, Q, hPQ, hPt, hQt⟩
    obtain ⟨hP, hQ, hU⟩ := (props_iff_good k P Q).mp hPQ
    obtain ⟨h1, h2⟩ := (sh_iff Pt k).mp (hP.of_isRePart hPt)
    obtain ⟨h3, h4⟩ := (sh_sub_one_iff Qt k).mp (hQ.of_isRePart hQt)
    refine ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, fun x hx => ?_⟩
    have hr := real_identity hU x
    have hp : Pt.eval x ^ 2 ≤ ‖P.eval (x : ℂ)‖ ^ 2 := by
      rw [isRePart_eval hPt]
      exact re_sq_le_norm_sq _
    have hq : Qt.eval x ^ 2 ≤ ‖Q.eval (x : ℂ)‖ ^ 2 := by
      rw [isRePart_eval hQt]
      exact re_sq_le_norm_sq _
    have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    nlinarith [mul_le_mul_of_nonneg_left hq hs]
  · rintro ⟨⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, hvi⟩
    have hPt : Sh (k : ℤ) Pt := (sh_iff Pt k).mpr ⟨h1, h2⟩
    have hQt : Sh ((k : ℤ) - 1) Qt := (sh_sub_one_iff Qt k).mpr ⟨h3, h4⟩
    set A : ℝ[X] := 1 - Pt ^ 2 - (1 - X ^ 2) * Qt ^ 2 with hA
    have hAsh : Sh ((2 * k : ℕ) : ℤ) A := by
      have e1 : Sh ((2 * k : ℕ) : ℤ) (1 : ℝ[X]) :=
        sh_one.mono (by positivity) ⟨k, by push_cast; ring⟩
      have e2 : Sh ((2 * k : ℕ) : ℤ) (Pt ^ 2) := by
        rw [sq]
        exact (hPt.mul hPt).congr (by push_cast; ring)
      have e3 : Sh ((2 * k : ℕ) : ℤ) ((1 - X ^ 2) * Qt ^ 2) := by
        rw [sq Qt]
        exact (sh_one_sub_X_sq.mul (hQt.mul hQt)).congr (by push_cast; ring)
      exact (e1.sub e2).sub e3
    have hAeven : IsEvenPoly A := isEvenPoly_of_sh ⟨k, by push_cast; ring⟩ hAsh
    have hAdeg : A.degree ≤ (2 * k : ℕ) := ((sh_iff A (2 * k)).mp hAsh).1
    have hApos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ A.eval x := fun x hx => by
      have := hvi x hx
      simp only [hA, eval_sub, eval_one, eval_pow, eval_mul, eval_X]
      linarith
    obtain ⟨B, C', hBC, hBd, hCd, hBp, hCp⟩ := lemma6 k A hAeven hAdeg hApos
    have hB : Sh (k : ℤ) B := (sh_iff B k).mpr ⟨hBd, hBp⟩
    have hC : Sh ((k : ℤ) - 1) C' := (sh_sub_one_iff C' k).mpr ⟨hCd, hCp⟩
    set p := Pt.map ofRealHom
    set q := Qt.map ofRealHom
    set b := B.map ofRealHom
    set c := C'.map ofRealHom
    refine ⟨p + C I * b, q + C I * c, (props_iff_good k _ _).mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (hPt.map _).add ((hB.map _).C_mul I)
    · exact (hQt.map _).add ((hC.map _).C_mul I)
    · have hmap : A.map ofRealHom = (B ^ 2 + (1 - X ^ 2) * C' ^ 2).map ofRealHom := by rw [hBC]
      simp only [hA, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X] at hmap
      have hI : C I * C (-I) = (1 : ℂ[X]) := by
        rw [← C_mul]
        simp
      have hI2 : C I + C (-I) = (0 : ℂ[X]) := by
        rw [← C_add]
        simp
      simp only [unitExpr, conjPoly_add, conjPoly_mul, conjPoly_C, Complex.conj_I, p, q, b, c,
        conjPoly_map_ofReal]
      linear_combination (Pt.map ofRealHom * B.map ofRealHom +
          (1 - X ^ 2) * Qt.map ofRealHom * C'.map ofRealHom) * hI2 +
        (B.map ofRealHom ^ 2 + (1 - X ^ 2) * C'.map ofRealHom ^ 2) * hI - hmap
    · intro n
      simp [p, b, coeff_map]
    · intro n
      simp [q, c, coeff_map]

end QCertBench.QSPCHAR
