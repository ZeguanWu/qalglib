import QCertBench.CASQLSP.WalkGap2

/-!
# CASQLSP: the separating rays for the walk
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

lemma exp_pi_div_two_I : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
  rw [← Complex.cos_add_sin_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

/-- A unit complex number with `Im z ≤ cos Δ` is `e^{iφ}` with `φ ∈ [π/2 + Δ, π/2 + 2π − Δ]`. -/
lemma exists_angle_of_im_le {z : ℂ} (hz : ‖z‖ = 1) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ Real.pi / 2)
    (him : z.im ≤ Real.cos Δ) :
    ∃ φ ∈ Set.Icc (Real.pi / 2 + Δ) (Real.pi / 2 + 2 * Real.pi - Δ),
      z = Complex.exp (φ * Complex.I) := by
  have hz' : z = Complex.exp (Complex.arg z * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have ha1 := Complex.neg_pi_lt_arg z
  have ha2 := Complex.arg_le_pi z
  have hsin : Real.sin (Complex.arg z) = z.im := by rw [Complex.sin_arg, hz, div_one]
  have hpi := Real.pi_pos
  by_cases h1 : Real.pi / 2 + Δ ≤ Complex.arg z
  · exact ⟨Complex.arg z, ⟨h1, by linarith⟩, hz'⟩
  by_cases h2 : Complex.arg z ≤ Real.pi / 2 - Δ
  · refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    conv_lhs => rw [hz']
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · exfalso
    push Not at h1 h2
    have habs : |Real.pi / 2 - Complex.arg z| < Δ := by
      rw [abs_lt]; constructor <;> linarith
    have : Real.cos Δ < Real.sin (Complex.arg z) := by
      rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (Real.pi / 2 - Complex.arg z)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
    linarith

/-- **The rays at `π/2 ∓ Δ/2` separate `i` from the rest of the spectrum** when every other
eigenvalue has `Im z ≤ cos Δ`. -/
theorem separates_of_im_le {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℂ}
    (hW : W ∈ unitary (Matrix ι ι ℂ)) {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ Real.pi / 2)
    (h : ∀ z ∈ spectrum ℂ W, z ≠ Complex.I → z.im ≤ Real.cos Δ) :
    Separates (Real.pi / 2 - Δ / 2) (Real.pi / 2 + Δ / 2) (Δ / 2) {Complex.I} W := by
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, fun z hz => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · rw [Set.mem_singleton_iff] at hI
    refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hI, exp_pi_div_two_I]
  · have hn : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hW hz
      simpa using this
    obtain ⟨φ, hφ, he⟩ := exists_angle_of_im_le hn hΔ0 hΔ (h z hz hI)
    refine ⟨φ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, he⟩

/-- **`Im z ≤ cos Δ` for the walk**, from a gap `Δ ≤ 1` of the block around `0`. -/
theorem walk_im_le {m S : ℕ} {U : Op (m + S)} (hU : Uᴴ = U) (hUU : U * U = 1) {Δ : ℝ} (hΔ0 : 0 < Δ)
    (hΔ1 : Δ ≤ 1)
    (hgap : ∀ (μ : ℝ) (p₀ : State S), p₀ ≠ 0 → act (block U) p₀ = (μ : ℂ) • p₀ → μ ≠ 0 → Δ ≤ |μ|) :
    ∀ z ∈ spectrum ℂ (Rz m S * U), z ≠ Complex.I → z.im ≤ Real.cos Δ := by
  intro z hz hzI
  have hWu : Rz m S * U ∈ unitary (Matrix (Qubits (m + S)) (Qubits (m + S)) ℂ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hU, Rz_ct]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Rz m S), Rz_sq, Matrix.one_mul, hUU]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, Rz_sq]
  have hn : ‖z‖ = 1 := by
    have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) hWu hz
    simpa using this
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at this
    nlinarith [this]
  have hcos : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := Real.one_sub_sq_div_two_le_cos
  by_cases him : z.im = 0
  · rw [him]; nlinarith
  obtain ⟨v, hv, hev⟩ := (mem_spectrum_iff_eigen _ z).1 hz
  obtain ⟨p₀, hp₀, hep⟩ := walk_eig hU hUU hn him hv hev
  by_cases hre : z.re = 0
  · have : z.im = 1 ∨ z.im = -1 := by
      have : z.im ^ 2 = 1 := by rw [hre] at hsq; linarith
      have h3 : (z.im - 1) * (z.im + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases this with h1 | h1
    · exact absurd (Complex.ext (by rw [hre]; simp) (by rw [h1]; simp)) hzI
    · rw [h1]; nlinarith [Real.cos_le_one Δ]
  · have hg := hgap z.re p₀ hp₀ hep hre
    have hre2 : Δ ^ 2 ≤ z.re ^ 2 := by
      have := mul_le_mul hg hg hΔ0.le (abs_nonneg _)
      rw [← sq, ← sq, sq_abs] at this; exact this
    by_contra hlt
    push Not at hlt
    have hc0 : 0 ≤ 1 - Δ ^ 2 / 2 := by nlinarith
    have hlt' : 1 - Δ ^ 2 / 2 < z.im := lt_of_le_of_lt hcos hlt
    have := mul_self_lt_mul_self hc0 hlt'
    nlinarith [sq_nonneg Δ]

end

end QCertBench.CASQLSP
