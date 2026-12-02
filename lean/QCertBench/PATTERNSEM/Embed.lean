import QCertBench.PATTERNSEM.Channel

/-!
# PATTERNSEM: Proposition 7 (`UnitaryEmbedding`, `UnitaryEmbeddingUpToPhase`)

Proof module. DKP07's and DK06's proof: if every branch map is a phase times `A_𝐬₀`, then
`A_𝐬†A_𝐬 = A_𝐬₀†A_𝐬₀` and `A_𝐬ρA_𝐬† = A_𝐬₀ρA_𝐬₀†` for every branch, so `I = Σ_𝐬 A_𝐬†A_𝐬 = 2^m A_𝐬₀†A_𝐬₀`
and `[[𝒫]](ρ) = 2^m A_𝐬₀ρA_𝐬₀†` (`isometry_of_phases`). Exact equality is the phase `1`.
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.CPTP
open scoped InnerProductSpace

noncomputable section

universe u

/-- **Kraus operators that are phases times one matrix `B`**, with `Σ A†A = I` and `r² = |S|`:
`rB` is an isometry and the Kraus map is `ρ ↦ (rB) ρ (rB)†`. -/
lemma isometry_of_phases {S X Y : Type*} [Fintype S] [Fintype X] [DecidableEq X] [Fintype Y]
    (A : S → Matrix Y X ℂ) (B : Matrix Y X ℂ) (hA : ∀ s, ∃ c : ℂ, ‖c‖ = 1 ∧ A s = c • B)
    (hsum : ∑ s, (A s)ᴴ * A s = 1) {r : ℝ} (hr : r ^ 2 = Fintype.card S) :
    IsIsometry ((r : ℂ) • B) ∧ ∀ ρ, krausMap A A ρ = ((r : ℂ) • B) * ρ * ((r : ℂ) • B)ᴴ := by
  have hcc : ∀ c : ℂ, ‖c‖ = 1 → star c * c = 1 := fun c hc => by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hcc' : ∀ c : ℂ, ‖c‖ = 1 → c * star c = 1 := fun c hc => by
    rw [mul_comm]
    exact hcc c hc
  have hrr : star (r : ℂ) * (r : ℂ) = (Fintype.card S : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hr]
    push_cast
    rfl
  have h1 : ∀ s, (A s)ᴴ * A s = Bᴴ * B := fun s => by
    obtain ⟨c, hc, h⟩ := hA s
    rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc c hc, one_smul]
  have h2 : ∀ s (ρ : Matrix X X ℂ), A s * ρ * (A s)ᴴ = B * ρ * Bᴴ := fun s ρ => by
    obtain ⟨c, hc, h⟩ := hA s
    rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hcc c hc, one_smul]
  have hsum' : (Fintype.card S : ℂ) • (Bᴴ * B) = 1 := by
    rw [← hsum, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_const, Finset.card_univ,
      Nat.cast_smul_eq_nsmul]
  refine ⟨?_, fun ρ => ?_⟩
  · rw [IsIsometry, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrr, hsum']
  · change ∑ s, A s * ρ * (A s)ᴴ = _
    rw [Finset.sum_congr rfl fun s _ => h2 s ρ, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hrr]

lemma linMat_smul {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (c : ℂ) (f : VState A →ₗ[ℂ] VState B) : linMat (c • f) = c • linMat f := by
  ext y x
  simp [linMat]

lemma card_outcomes {Q : Type*} [DecidableEq Q] (P : Pattern Q) :
    Fintype.card (Outcomes P) = 2 ^ (P.V \ P.O).card := by
  simp [Outcomes, Fintype.card_fun]

lemma sqrt_two_pow_sq (m : ℕ) : (Real.sqrt 2 ^ m) ^ 2 = (2 ^ m : ℕ) := by
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

/-- Proposition 7 from branch maps that are phases of one another. -/
lemma embedding_of_phases {Q : Type*} [DecidableEq Q] (P : Pattern Q) (hP : P.Valid)
    (s : Outcomes P) (h : ∀ s', ∃ c : ℂ, ‖c‖ = 1 ∧ branchMap P s' = c • branchMap P s) :
    IsIsometry (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) ∧
      ∀ ρ, realize P ρ =
        (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s) * ρ *
          (((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) • branchMat P s)ᴴ := by
  refine isometry_of_phases (branchMat P) (branchMat P s) (fun s' => ?_) (sum_branchMat P hP) ?_
  · obtain ⟨c, hc, hs'⟩ := h s'
    exact ⟨c, hc, by rw [branchMat, hs', linMat_smul]; rfl⟩
  · rw [card_outcomes, sqrt_two_pow_sq]

/-- **Proposition 7** (DKP07 p. 11; DK06 Lemma 1), exact strong determinism. -/
theorem unitaryEmbedding : UnitaryEmbedding.{u} := by
  intro Q _ P hP hsd s
  exact embedding_of_phases P hP s fun s' => ⟨1, by simp, by rw [one_smul, hsd s' s]⟩

/-- **Proposition 7** for strong determinism up to a global phase (BKMP07 p. 5; MC-1). -/
theorem unitaryEmbeddingUpToPhase : UnitaryEmbeddingUpToPhase.{u} := by
  intro Q _ P hP hsd s
  exact embedding_of_phases P hP s fun s' => hsd s' s

/-- Exact strong determinism is strong determinism up to a phase (the phase `1`). -/
lemma StronglyDeterministic.upToPhase {Q : Type*} [DecidableEq Q] {P : Pattern Q}
    (h : StronglyDeterministic P) : StronglyDeterministicUpToPhase P :=
  fun s s' => ⟨1, by simp, by rw [one_smul, h s s']⟩

/-- **A valid pattern that is strongly deterministic up to a phase is deterministic**: the
realized map is `ρ ↦ AρA†` with `A = 2^{m/2} A_𝐬` an isometry, so it sends `|q⟩⟨q|` to `|Aq⟩⟨Aq|`
with `‖Aq‖ = ‖q‖`. -/
theorem deterministic_of_upToPhase {Q : Type*} [DecidableEq Q] (P : Pattern Q) (hP : P.Valid)
    (h : StronglyDeterministicUpToPhase P) : Deterministic P := by
  intro q hq
  let s₀ : Outcomes P := fun _ => 0
  have hreal := (embedding_of_phases P hP s₀ fun s' => h s' s₀).2
  set r : ℂ := ((Real.sqrt 2 ^ (P.V \ P.O).card : ℝ) : ℂ) with hr
  have hinner : ∀ s, ⟪branchMap P s q, branchMap P s q⟫_ℂ =
      ⟪branchMap P s₀ q, branchMap P s₀ q⟫_ℂ := fun s => by
    obtain ⟨c, hc, hs⟩ := h s s₀
    rw [hs, LinearMap.smul_apply, inner_smul_left, inner_smul_right, ← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hsum := sum_inner_branchMap P hP q q
  rw [Finset.sum_congr rfl fun s _ => hinner s, Finset.sum_const, Finset.card_univ,
    card_outcomes, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) q, hq] at hsum
  have hrr : starRingEnd ℂ r * r = ((2 ^ (P.V \ P.O).card : ℕ) : ℂ) := by
    rw [hr, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, sqrt_two_pow_sq]
    push_cast
    rfl
  have hv : ⟪(r • branchMap P s₀) q, (r • branchMap P s₀) q⟫_ℂ = 1 := by
    rw [LinearMap.smul_apply, inner_smul_left, inner_smul_right, ← mul_assoc, hrr,
      ← nsmul_eq_mul, hsum]
    norm_num
  refine ⟨(r • branchMap P s₀) q, ?_, ?_⟩
  · have h2 : ‖(r • branchMap P s₀) q‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · rw [hreal, branchMat, ← linMat_smul, linMat_mul_ketbra]

end

end QCertBench.PATTERNSEM
