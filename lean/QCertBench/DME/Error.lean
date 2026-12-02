import QCertBench.DME.Channels
import QCertBench.QDRIFT.Tail
import QCertBench.QDRIFT.Step
import QCertBench.DIAMOND.Output
import QCertBench.ROAA.Sanity

/-!
# DME: the error of one step and of the protocol (claims `StepError`, `Theorem1`)

The route is the sketch's (KLLR17 p. 4), made uniform:
* **One step.** With `ℒ = liou ρ = i[ρ, ·]` and `R(X) = Tr(X)ρ`, `lmrStep_eq` gives
  `Φ_Δ = cos²Δ id − sin Δ cos Δ ℒ + sin²Δ R`. With a reference `Z` and `W = (𝒰_Δ ⊗ 1)(M)`,
  `(Φ_Δ − 𝒰_Δ) ⊗ 1 (M) = (cos²Δ − 1)M + (Δ − sin Δ cos Δ)(ℒ ⊗ 1)M + sin²Δ (R ⊗ 1)M
  − (W − M + Δ(ℒ ⊗ 1)M)`. The last term is the tail `∑_{n≥2}` of the Liouvillian series of `𝒰_Δ`
  (QDRIFT's `traceNorm_tail_le`, `hasSum_tensorId`), at most `∑_{n≥2}(2|Δ|)ⁿ/n! ≤ 2Δ²e^{2|Δ|}`
  (QDRIFT's `tailBound`) times `‖M‖₁`, since `‖ℒ ⊗ 1‖ ≤ 2‖ρ‖ ≤ 2` (QDRIFT, and `‖ρ‖ ≤ ‖ρ‖₁ = 1` by
  ROAA's `norm_le_traceNorm`). `R` is a channel. For `|Δ| ≤ 1` the trigonometric coefficients are at
  most `Δ²`, `2Δ²` and `Δ²`, so `‖Φ_Δ − 𝒰_Δ‖_⋄ ≤ (6 + 2e²)Δ²`; for `|Δ| > 1` both are channels and the
  norm is at most `2`.
* **`n` steps.** DIAMOND's `diamondNorm_chain_sub_le` adds the `n` step errors, and `n` steps of
  `e^{−iρt/n}` are `e^{−iρt}` (QDRIFT's `conjMap_pow`, `expI_nat_mul`), so
  `d_⋄ ≤ n · (3 + e²)(t/n)² = (3 + e²)t²/n ≤ δ` once `n ≥ (3 + e²)t²/δ`.
* **The output on `σ_AB`.** `(𝒰 ⊗ 1_B)(σ) = (e^{−iρt} ⊗ 𝟙)σ(e^{iρt} ⊗ 𝟙)`, and DIAMOND's output bound
  `traceDist_tensorId_le` gives the trace distance for every `B`.

The constant `3 + e²` is the proof's; the claims state `∃ C` (reading R4).
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.CPTP QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.DIAMOND
  QCertBench.DENSITY QCertBench.QDRIFT
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `‖ρ‖ ≤ ‖ρ‖₁ = 1` for a state. -/
theorem norm_le_one_of_isDensity {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) : ‖ρ‖ ≤ 1 := by
  have h := QCertBench.ROAA.norm_le_traceNorm ρ
  rwa [traceNorm_of_isDensity hρ] at h

omit [DecidableEq A] in
theorem liou_neg (K : Matrix A A ℂ) : liou (-K) = -liou K := by
  refine LinearMap.ext fun X => ?_
  simp only [liou_apply, LinearMap.neg_apply, Matrix.neg_mul, Matrix.mul_neg]
  module

theorem traceNorm_sub_le' {m : Type*} [Fintype m] [DecidableEq m] (X Y : Matrix m m ℂ) :
    traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg, ← traceNorm_neg Y]
  exact traceNorm_add_le _ _

/-- **The tail of `𝒰_Δ`**: `‖(𝒰_Δ ⊗ 1)M − M + Δ(ℒ ⊗ 1)M‖₁ ≤ ∑_{n≥2}(2|Δ|)ⁿ/n! ‖M‖₁`. -/
theorem traceNorm_tail_step {ρ : Matrix A A ℂ} (hH : ρ.IsHermitian) (hn : ‖ρ‖ ≤ 1) (Δ : ℝ)
    {Z : Type} [Fintype Z] [DecidableEq Z] (M : Matrix (A × Z) (A × Z) ℂ) :
    traceNorm (tensorId (conjMap (expI ρ (-Δ))) Z M - M + (Δ : ℂ) • tensorId (liou ρ) Z M) ≤
      tail (2 * |Δ|) * traceNorm M := by
  have hM := traceNorm_nonneg M
  rcases le_or_gt 0 Δ with h | h
  · have hK : (-ρ).IsHermitian := hH.neg
    have hs := hasSum_tensorId hK Δ M
    have he : expI (-ρ) Δ = expI ρ (-Δ) := by
      simp only [expI, smul_neg, ← neg_smul, Complex.ofReal_neg, mul_neg]
    rw [he] at hs
    have hb : 0 ≤ 2 * ‖-ρ‖ := by positivity
    have ht := traceNorm_tail_le (tensorId (liou (-ρ)) Z) hb
      (fun Y => traceNorm_tensorId_liou_le (-ρ) Z Y) h M _ hs
    have eq : tensorId (conjMap (expI ρ (-Δ))) Z M - M - (Δ : ℂ) • tensorId (liou (-ρ)) Z M =
        tensorId (conjMap (expI ρ (-Δ))) Z M - M + (Δ : ℂ) • tensorId (liou ρ) Z M := by
      rw [liou_neg, tensorId_neg, LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
    rw [eq] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right (tail_mono (mul_nonneg h hb) ?_) hM)
    rw [norm_neg, abs_of_nonneg h]
    nlinarith [norm_nonneg ρ]
  · have hb : 0 ≤ 2 * ‖ρ‖ := by positivity
    have hs := hasSum_tensorId hH (-Δ) M
    have ht := traceNorm_tail_le (tensorId (liou ρ) Z) hb
      (fun Y => traceNorm_tensorId_liou_le ρ Z Y) (by linarith : (0 : ℝ) ≤ -Δ) M _ hs
    have eq : tensorId (conjMap (expI ρ (-Δ))) Z M - M - ((-Δ : ℝ) : ℂ) • tensorId (liou ρ) Z M =
        tensorId (conjMap (expI ρ (-Δ))) Z M - M + (Δ : ℂ) • tensorId (liou ρ) Z M := by
      push_cast
      module
    rw [eq] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right
      (tail_mono (mul_nonneg (by linarith) hb) ?_) hM)
    rw [abs_of_neg h]
    nlinarith [norm_nonneg ρ]

/-- `|sin Δ cos Δ − Δ| ≤ 2Δ²` for `|Δ| ≤ 1`. -/
theorem abs_sin_mul_cos_sub_le {Δ : ℝ} (h : |Δ| ≤ 1) :
    |Real.sin Δ * Real.cos Δ - Δ| ≤ 2 * Δ ^ 2 := by
  have hs := Real.sin_bound h
  have hc1 : 1 - Δ ^ 2 / 2 ≤ Real.cos Δ := Real.one_sub_sq_div_two_le_cos
  have hc2 := Real.cos_le_one Δ
  have hsin := Real.abs_sin_le_one Δ
  have ha := abs_nonneg Δ
  have h2 : |Δ| ^ 2 = Δ ^ 2 := sq_abs Δ
  have h3 : |Δ| ^ 3 ≤ Δ ^ 2 := by
    calc |Δ| ^ 3 = |Δ| ^ 2 * |Δ| := by ring
      _ ≤ |Δ| ^ 2 * 1 := by gcongr
      _ = Δ ^ 2 := by rw [mul_one, h2]
  have h5 : |Δ| ^ 5 ≤ Δ ^ 2 := by
    calc |Δ| ^ 5 = |Δ| ^ 2 * |Δ| ^ 3 := by ring
      _ ≤ |Δ| ^ 2 * 1 := by gcongr; exact pow_le_one₀ ha h
      _ = Δ ^ 2 := by rw [mul_one, h2]
  have e1 : |Real.sin Δ - Δ| ≤ Δ ^ 2 := by
    have hcube : |-(Δ ^ 3 / 6)| = |Δ| ^ 3 / 6 := by
      rw [abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc |Real.sin Δ - Δ| = |(Real.sin Δ - (Δ - Δ ^ 3 / 6)) + -(Δ ^ 3 / 6)| := by ring_nf
      _ ≤ |Real.sin Δ - (Δ - Δ ^ 3 / 6)| + |-(Δ ^ 3 / 6)| := abs_add_le _ _
      _ ≤ Δ ^ 2 := by rw [hcube]; linarith
  have e2 : |Real.sin Δ * (Real.cos Δ - 1)| ≤ Δ ^ 2 / 2 := by
    rw [abs_mul]
    have hc : |Real.cos Δ - 1| ≤ Δ ^ 2 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |Real.sin Δ| * |Real.cos Δ - 1| ≤ 1 * (Δ ^ 2 / 2) :=
          mul_le_mul hsin hc (abs_nonneg _) zero_le_one
      _ = Δ ^ 2 / 2 := one_mul _
  calc |Real.sin Δ * Real.cos Δ - Δ| = |(Real.sin Δ - Δ) + Real.sin Δ * (Real.cos Δ - 1)| := by
        ring_nf
    _ ≤ |Real.sin Δ - Δ| + |Real.sin Δ * (Real.cos Δ - 1)| := abs_add_le _ _
    _ ≤ 2 * Δ ^ 2 := by nlinarith [sq_nonneg Δ]

/-- **One step in diamond norm**: `‖Φ_Δ − 𝒰_Δ‖_⋄ ≤ (6 + 2e²)Δ²`. -/
theorem diamondNorm_step_le {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) (Δ : ℝ) :
    diamondNorm (lmrStep ρ Δ - conjMap (expI ρ (-Δ))) ≤ (6 + 2 * Real.exp 2) * Δ ^ 2 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hn := norm_le_one_of_isDensity hρ
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  by_cases h : |Δ| ≤ 1
  · refine inducedTraceNorm_le (by positivity) fun M => ?_
    have hM := traceNorm_nonneg M
    set T := tensorId (liou ρ) A M with hTdef
    set R := tensorId (repl ρ) A M with hRdef
    set W := tensorId (conjMap (expI ρ (-Δ))) A M with hWdef
    have hstep : tensorId (lmrStep ρ Δ) A M = ((Real.cos Δ ^ 2 : ℝ) : ℂ) • M -
        ((Real.sin Δ * Real.cos Δ : ℝ) : ℂ) • T + ((Real.sin Δ ^ 2 : ℝ) : ℂ) • R := by
      rw [lmrStep_eq hρ.2, tensorId_add, tensorId_sub, tensorId_smul', tensorId_smul',
        tensorId_smul', tensorId_id']
      rfl
    have hdec : tensorId (lmrStep ρ Δ - conjMap (expI ρ (-Δ))) A M =
        ((Real.cos Δ ^ 2 - 1 : ℝ) : ℂ) • M + ((Δ - Real.sin Δ * Real.cos Δ : ℝ) : ℂ) • T +
          ((Real.sin Δ ^ 2 : ℝ) : ℂ) • R - (W - M + (Δ : ℂ) • T) := by
      rw [tensorId_sub, LinearMap.sub_apply, hstep]
      push_cast
      module
    rw [hdec]
    have hT : traceNorm T ≤ 2 * traceNorm M :=
      (traceNorm_tensorId_liou_le ρ A M).trans (by nlinarith [norm_nonneg ρ])
    have hR : traceNorm R ≤ traceNorm M := traceNorm_tensorId_channel_le (isChannel_repl hρ) A M
    have hW := traceNorm_tail_step hH hn Δ M
    have htail : tail (2 * |Δ|) ≤ 2 * Real.exp 2 * Δ ^ 2 := by
      have hb := ((tailBound (2 * |Δ|) (by positivity)).2)
      have hx : Real.exp (2 * |Δ|) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
      calc tail (2 * |Δ|) ≤ (2 * |Δ|) ^ 2 / 2 * Real.exp (2 * |Δ|) := hb
        _ = 2 * Δ ^ 2 * Real.exp (2 * |Δ|) := by rw [mul_pow, sq_abs]; ring
        _ ≤ 2 * Δ ^ 2 * Real.exp 2 := by gcongr
        _ = 2 * Real.exp 2 * Δ ^ 2 := by ring
    have hc : |Real.cos Δ ^ 2 - 1| ≤ Δ ^ 2 := by
      rw [show Real.cos Δ ^ 2 - 1 = -(Real.sin Δ ^ 2) by linarith [Real.sin_sq_add_cos_sq Δ],
        abs_neg, abs_of_nonneg (sq_nonneg _)]
      exact Real.sin_sq_le_sq
    have hsc : |Δ - Real.sin Δ * Real.cos Δ| ≤ 2 * Δ ^ 2 := by
      rw [abs_sub_comm]; exact abs_sin_mul_cos_sub_le h
    have hs2 : Real.sin Δ ^ 2 ≤ Δ ^ 2 := Real.sin_sq_le_sq
    have k1 : |Real.cos Δ ^ 2 - 1| * traceNorm M ≤ Δ ^ 2 * traceNorm M :=
      mul_le_mul_of_nonneg_right hc hM
    have k2 : |Δ - Real.sin Δ * Real.cos Δ| * traceNorm T ≤ 2 * Δ ^ 2 * (2 * traceNorm M) :=
      mul_le_mul hsc hT (traceNorm_nonneg _) (by positivity)
    have k3 : |Real.sin Δ ^ 2| * traceNorm R ≤ Δ ^ 2 * traceNorm M := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hs2 hR (traceNorm_nonneg _) (sq_nonneg _)
    have k4 : traceNorm (W - M + (Δ : ℂ) • T) ≤ 2 * Real.exp 2 * Δ ^ 2 * traceNorm M :=
      hW.trans (mul_le_mul_of_nonneg_right htail hM)
    calc traceNorm (((Real.cos Δ ^ 2 - 1 : ℝ) : ℂ) • M +
            ((Δ - Real.sin Δ * Real.cos Δ : ℝ) : ℂ) • T + ((Real.sin Δ ^ 2 : ℝ) : ℂ) • R -
            (W - M + (Δ : ℂ) • T))
        ≤ traceNorm (((Real.cos Δ ^ 2 - 1 : ℝ) : ℂ) • M) +
            traceNorm (((Δ - Real.sin Δ * Real.cos Δ : ℝ) : ℂ) • T) +
            traceNorm (((Real.sin Δ ^ 2 : ℝ) : ℂ) • R) + traceNorm (W - M + (Δ : ℂ) • T) := by
          refine (traceNorm_sub_le' _ _).trans ?_
          gcongr
          refine (traceNorm_add_le _ _).trans ?_
          gcongr
          exact traceNorm_add_le _ _
      _ = |Real.cos Δ ^ 2 - 1| * traceNorm M + |Δ - Real.sin Δ * Real.cos Δ| * traceNorm T +
            |Real.sin Δ ^ 2| * traceNorm R + traceNorm (W - M + (Δ : ℂ) • T) := by
          rw [traceNorm_smul, traceNorm_smul, traceNorm_smul, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (6 + 2 * Real.exp 2) * Δ ^ 2 * traceNorm M := by nlinarith
  · have hΦ := diamondNorm_channel_le_one (isChannel_lmrStep hρ Δ)
    have hU := diamondNorm_channel_le_one (isChannel_conjMap (expI_unitary hH (-Δ)))
    have h1 : 1 < Δ ^ 2 := by
      rw [← sq_abs]; nlinarith [not_le.1 h]
    calc diamondNorm (lmrStep ρ Δ - conjMap (expI ρ (-Δ)))
        = diamondNorm (lmrStep ρ Δ + -conjMap (expI ρ (-Δ))) := by rw [sub_eq_add_neg]
      _ ≤ diamondNorm (lmrStep ρ Δ) + diamondNorm (-conjMap (expI ρ (-Δ))) :=
          diamondNorm_add_le _ _
      _ = diamondNorm (lmrStep ρ Δ) + diamondNorm (conjMap (expI ρ (-Δ))) := by
          rw [diamondNorm_neg]
      _ ≤ (6 + 2 * Real.exp 2) * Δ ^ 2 := by nlinarith

theorem diamondDist_comm {X : Type} [Fintype X] [DecidableEq X]
    (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : diamondDist Φ Ψ = diamondDist Ψ Φ := by
  rw [diamondDist, diamondDist, diamondNorm_sub_comm]

/-- `(𝒰 ⊗ 1_B)(σ) = (e^{−iρt} ⊗ 𝟙)σ(e^{iρt} ⊗ 𝟙)`. -/
theorem tensorId_conjMap_expI {ρ : Matrix A A ℂ} (hH : ρ.IsHermitian) (t : ℝ) {B : Type}
    [Fintype B] [DecidableEq B] (σ : Matrix (A × B) (A × B) ℂ) :
    tensorId (conjMap (expI ρ (-t))) B σ =
      (expI ρ (-t) ⊗ₖ (1 : Matrix B B ℂ)) * σ * (expI ρ t ⊗ₖ (1 : Matrix B B ℂ)) := by
  rw [isKrausRep_iff.1 (isKrausRep_conjMap (expI ρ (-t))), tensorId_krausMap_eq,
    Fintype.sum_unique, conjTranspose_kronecker, conjTranspose_one, expI_conjTranspose hH, neg_neg]

/-- **The claim `StepError`**, with `C = 3 + e²`. -/
theorem stepError : StepError := by
  refine ⟨3 + Real.exp 2, fun A _ _ ρ hρ Δ => ?_⟩
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hd : diamondDist (lmrStep ρ Δ) (conjMap (expI ρ (-Δ))) ≤ (3 + Real.exp 2) * Δ ^ 2 := by
    have := diamondNorm_step_le hρ Δ
    rw [diamondDist]
    linarith
  refine ⟨hd, fun B _ _ σ hσ => ?_⟩
  rw [← tensorId_conjMap_expI hH Δ σ]
  calc _ ≤ diamondDist (conjMap (expI ρ (-Δ))) (lmrStep ρ Δ) := traceDist_tensorId_le _ _ B hσ
    _ = diamondDist (lmrStep ρ Δ) (conjMap (expI ρ (-Δ))) := diamondDist_comm _ _
    _ ≤ _ := hd

/-- `n` steps of `e^{−iρt/n}` are `e^{−iρt}`. -/
theorem conjMap_eq_chain (ρ : Matrix A A ℂ) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    conjMap (expI ρ (-t)) = chain fun _ : Fin n => conjMap (expI ρ (-(t / n))) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [show -t = (n : ℝ) * (-(t / n)) by field_simp, expI_nat_mul, conjMap_pow]

/-- **`n` steps**: `d_⋄(lmr, 𝒰_t) ≤ (3 + e²)t²/n`. -/
theorem diamondDist_lmr_le {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    diamondDist (lmr ρ t n) (conjMap (expI ρ (-t))) ≤ (3 + Real.exp 2) * t ^ 2 / n := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [conjMap_eq_chain ρ t hn, lmr, diamondDist]
  have hc := diamondNorm_chain_sub_le (fun _ : Fin n => lmrStep ρ (t / n))
    (fun _ : Fin n => conjMap (expI ρ (-(t / n))))
    (fun _ => diamondNorm_channel_le_one (isChannel_lmrStep hρ _))
    (fun _ => diamondNorm_channel_le_one (isChannel_conjMap (expI_unitary hH _)))
  have hsum : ∑ _i : Fin n, diamondNorm (lmrStep ρ (t / n) - conjMap (expI ρ (-(t / n)))) ≤
      n * ((6 + 2 * Real.exp 2) * (t / n) ^ 2) := by
    calc ∑ _i : Fin n, diamondNorm (lmrStep ρ (t / n) - conjMap (expI ρ (-(t / n))))
        ≤ ∑ _i : Fin n, (6 + 2 * Real.exp 2) * (t / n) ^ 2 :=
          Finset.sum_le_sum fun _ _ => diamondNorm_step_le hρ _
      _ = n * ((6 + 2 * Real.exp 2) * (t / n) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (n : ℝ) * ((6 + 2 * Real.exp 2) * (t / n) ^ 2) / 2 = (3 + Real.exp 2) * t ^ 2 / n := by
    field_simp
    ring
  calc diamondNorm ((chain fun _ : Fin n => lmrStep ρ (t / n)) -
          chain fun _ : Fin n => conjMap (expI ρ (-(t / n)))) / 2
      ≤ (n : ℝ) * ((6 + 2 * Real.exp 2) * (t / n) ^ 2) / 2 := by
        gcongr
        exact hc.trans hsum
    _ = (3 + Real.exp 2) * t ^ 2 / n := he

/-- **The claim `Theorem1`** (KLLR17 Theorem 1), with `C = 3 + e²`. -/
theorem theorem1 : Theorem1 := by
  refine ⟨3 + Real.exp 2, fun A _ _ t δ hδ n hn ρ hρ => ?_⟩
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  have hC : 0 < 3 + Real.exp 2 := by positivity
  have hd : diamondDist (lmr ρ t n) (conjMap (expI ρ (-t))) ≤ δ := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h0' : (3 + Real.exp 2) * t ^ 2 / δ ≤ 0 := by rw [Nat.cast_zero] at hn; exact hn
      have h2 : (3 + Real.exp 2) * t ^ 2 ≤ 0 := by
        have := (div_le_iff₀ hδ).1 h0'
        linarith
      have ht2 : t ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg t]) (sq_nonneg t)
      have ht : t = 0 := (pow_eq_zero_iff two_ne_zero).1 ht2
      subst ht
      have e : lmr ρ 0 0 = conjMap (expI ρ (-0)) := by
        rw [neg_zero, expI_zero, conjMap_one]
        rfl
      rw [e, diamondDist, sub_self, diamondNorm_zero, zero_div]
      exact hδ.le
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hpos
      have hb := diamondDist_lmr_le hρ t hpos.ne'
      have hn2 : (3 + Real.exp 2) * t ^ 2 ≤ n * δ := (div_le_iff₀ hδ).1 hn
      calc _ ≤ (3 + Real.exp 2) * t ^ 2 / n := hb
        _ ≤ δ := by rw [div_le_iff₀ hn']; linarith
  refine ⟨hd, fun B _ _ σ hσ => ?_⟩
  rw [← tensorId_conjMap_expI hH t σ]
  calc _ ≤ diamondDist (conjMap (expI ρ (-t))) (lmr ρ t n) := traceDist_tensorId_le _ _ B hσ
    _ = diamondDist (lmr ρ t n) (conjMap (expI ρ (-t))) := diamondDist_comm _ _
    _ ≤ δ := hd

end

end QCertBench.DME
