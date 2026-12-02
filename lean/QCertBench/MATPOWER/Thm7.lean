import QCertBench.MATPOWER.Herm

/-!
# MATPOWER: CGJ Theorem 7 (block-Hamiltonian simulation), with the Hermitian part (R3)

`hermAlg` is an exact `(1, 1 + a, 0)`-block-encoding of the Hermitian `K = (B + B†)/2`, with `‖αK − H‖ ≤ δ`. Item
AGGWTOMO's `Lemma5` (LC16 Theorem 1 through item QUBSIM) simulates `e^{i(αt)K}` with precision `ε/2` from it, in
`O(α|t| + log(1/ε))` queries; Lemma 50 gives `‖e^{itαK} − e^{itH}‖ ≤ |t|δ ≤ ε/2`. The register
`1 + (1 + (1 + a)) + s` is counted as `(a + 3) + s`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query QCertBench.HAMSIM
  QCertBench.AGGWTOMO
open scoped Matrix.Norms.L2Operator

noncomputable section

lemma anc3 (a : ℕ) : 1 + (1 + (1 + a)) = a + 3 := by
  omega

/-- A block-encoding within `ε₁` of `E₁`, with `‖E − E₁‖ ≤ ε₂`, is one within `ε₁ + ε₂` of `E`. -/
lemma isBlockEncoding_near {n s : ℕ} {β ε₁ ε₂ : ℝ} {E E₁ : Op s} {W : Op (n + s)}
    (hW : IsBlockEncoding β n ε₁ E₁ W) (hE : ‖E - E₁‖ ≤ ε₂) :
    IsBlockEncoding β n (ε₁ + ε₂) E W := by
  obtain ⟨hu, hβ, hε, hb⟩ := hW
  refine ⟨hu, hβ, by linarith [norm_nonneg (E - E₁)], ?_⟩
  calc ‖E - (β : ℂ) • block W‖ = ‖(E - E₁) + (E₁ - (β : ℂ) • block W)‖ := by
        congr 1
        abel
    _ ≤ ‖E - E₁‖ + ‖E₁ - (β : ℂ) • block W‖ := norm_add_le _ _
    _ ≤ ε₂ + ε₁ := add_le_add hE hb
    _ = ε₁ + ε₂ := add_comm _ _

lemma smul_herm {s : ℕ} {K : Op s} (hK : K.IsHermitian) (α : ℝ) : ((α : ℂ) • K).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hK.eq]
  simp [Complex.conj_ofReal]

/-- **The algorithm of CGJ Theorem 7**: AGGWTOMO's simulation program `P`, its box implemented by
`hermAlg`, on `(a + 3) + s` qubits. -/
def thm7Alg (a s : ℕ) (P : Prog ((1 + a) + s) ((1 + (1 + (1 + a))) + s)) :
    Alg (a + s) ((a + 3) + s) :=
  .place (Alg.ofProg (hermAlg a s) P) (castW (congrArg (· + s) (anc3 a)))

lemma uses_thm7Alg (a s : ℕ) (P : Prog ((1 + a) + s) ((1 + (1 + (1 + a))) + s)) :
    (thm7Alg a s P).uses = 3 * QAlg.queries P := by
  show (Alg.ofProg (hermAlg a s) P).uses = _
  rw [Alg.uses_ofProg, uses_hermAlg]

/-- **CGJ Theorem 7**, with the Hermitian part. -/
theorem theorem7 : Theorem7 := by
  obtain ⟨C₅, hC₅, h5⟩ := AGGWTOMO.lemma5
  refine ⟨6 * C₅, by positivity, ?_⟩
  intro a s α t ε hα hε hε1
  obtain ⟨P, hq, -, -, hP⟩ := h5 (1 + a) s (α * t) (ε / 2) (by positivity) (by linarith)
  refine ⟨thm7Alg a s P, ?_, ?_⟩
  · rw [uses_thm7Alg]
    push_cast
    have hlog : Real.log (1 / (ε / 2)) = Real.log 2 + Real.log (1 / ε) := by
      rw [one_div_div, Real.log_div (by norm_num) hε.ne', one_div, Real.log_inv, sub_eq_add_neg]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hl0 : 0 ≤ Real.log (1 / ε) := by
      rw [one_div]
      exact Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, hε1.le⟩)
    have hat : |α * t| = α * |t| := by
      rw [abs_mul, abs_of_pos hα]
    rw [hlog, hat] at hq
    have hαt : 0 ≤ α * |t| := by positivity
    calc 3 * (QAlg.queries P : ℝ) ≤ 3 * (C₅ * (α * |t| + (Real.log 2 + Real.log (1 / ε)) + 1)) := by
          gcongr
      _ ≤ 6 * C₅ * (α * |t| + Real.log (1 / ε) + 1) := by
          nlinarith
  · intro H U δ hH hU hδ
    have hK := hermAlg_enc hU.1
    have h1 := hP (hpart U) ((hermAlg a s).eval U) hK (hpart_herm U)
    rw [← Alg.eval_ofProg] at h1
    have hexp : NormedSpace.exp ((Complex.I * ((α * t : ℝ) : ℂ)) • hpart U) =
        expI t ((α : ℂ) • hpart U) := by
      rw [expI, smul_smul]
      congr 2
      push_cast
      ring
    rw [hexp] at h1
    have hδ0 : 0 ≤ δ := hU.2.2.1
    have hnear : ‖expI t H - expI t ((α : ℂ) • hpart U)‖ ≤ ε / 2 := by
      rw [norm_sub_rev]
      calc ‖expI t ((α : ℂ) • hpart U) - expI t H‖ ≤ |t| * ‖(α : ℂ) • hpart U - H‖ :=
            lemma50 s H _ hH (smul_herm (hpart_herm U) α) t
        _ ≤ |t| * δ := by gcongr; exact norm_herm_sub_le hH hU
        _ ≤ ε / 2 := by nlinarith [abs_nonneg t]
    have h2 := isBlockEncoding_near h1 hnear
    rw [add_halves] at h2
    exact isBlockEncoding_castW (anc3 a) h2

end

end QCertBench.MATPOWER
