import QCertBench.OUTCOME.Statement
import QCertBench.HELSTROM.Discrimination
import QCertBench.TRACEDIST.Pure

/-!
# OUTCOME: the proof

Universe-polymorphic lemmas, so that later items can apply them to any index type, and the four
claims of `QCertBench.OUTCOME.Statement`:
* `sum_norm_hsInner_le`: **TQI Proposition 3.5**, by TQI's proof (3.22)–(3.23), from `HELSTROM`'s
  Lemma 3.3 (`norm_sum_smul_le`) and Hölder (`norm_hsInner_le`);
* `tvDist_le_traceDist`: **NC Theorem 9.1**, the bound, as Proposition 3.5 at `X = ρ − σ`; it needs
  no hypothesis on `ρ, σ`;
* `exists_projective_tvDist_eq`: **NC Theorem 9.1**, attainment, by `HELSTROM`'s projective
  measurement of TQI (3.17) (NC's projector onto the support of the positive part of `ρ − σ`);
* `trace_mul_sub_le`, `exists_projector_trace_eq`: **NC (9.22)**, through the two-outcome
  measurement `{P, 1 − P}`;
* `traceDist_ketbra_le`, `tvDist_ketbra_le`: the pure-state bound, from TRACEDIST's NC (9.99) and
  `√(1 − |⟨u, v⟩|²) ≤ ‖u − v‖`;
* `tvDist_sq_le`: de Wolf's Ch. 4 Exercise 3, by de Wolf's hint (Appendix C):
  `|α_i² − β_i²| = |α_i − β_i| · |α_i + β_i|` and Cauchy–Schwarz.
-/

namespace QCertBench.OUTCOME

open Matrix QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.HELSTROM
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

section General

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

omit [DecidableEq ι] in
/-- `⟨A, B − C⟩ = ⟨A, B⟩ − ⟨A, C⟩`. -/
lemma hsInner_sub_right (A B C : Matrix ι ι ℂ) : hsInner A (B - C) = hsInner A B - hsInner A C := by
  simp only [hsInner, Matrix.mul_sub, trace_sub]

omit [DecidableEq ι] in
/-- `⟨A − B, C⟩ = ⟨A, C⟩ − ⟨B, C⟩`. -/
lemma hsInner_sub_left (A B C : Matrix ι ι ℂ) : hsInner (A - B) C = hsInner A C - hsInner B C := by
  simp only [hsInner, conjTranspose_sub, Matrix.sub_mul, trace_sub]

omit [DecidableEq ι] [Fintype α] in
/-- `p(a) − q(a) = Re⟨μ(a), ρ − σ⟩`. -/
lemma outcomeProb_sub (μ : α → Matrix ι ι ℂ) (ρ σ : Matrix ι ι ℂ) (a : α) :
    outcomeProb μ ρ a - outcomeProb μ σ a = (hsInner (μ a) (ρ - σ)).re := by
  rw [outcomeProb, outcomeProb, hsInner_sub_right, Complex.sub_re]

/-- `(1 : Matrix ι ι ℂ)` has operator norm at most `1`. -/
lemma matrix_norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

/-- `conj(z / |z|) · z = |z|`, also for `z = 0`. -/
lemma star_phase_mul (z : ℂ) : star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
      pow_two, mul_div_assoc, div_self hn, mul_one]

/-- **TQI Proposition 3.5**: for a measurement `μ` and any operator `X`,
`‖v‖₁ = ∑_a |⟨μ(a), X⟩| ≤ ‖X‖₁`. TQI's proof (3.22)–(3.23): with `u(a)` of modulus at most `1` and
`u(a)⟨μ(a), X⟩ = |⟨μ(a), X⟩|`, `‖v‖₁ = ⟨∑_a conj(u(a))μ(a), X⟩`; then Hölder and Lemma 3.3 with
`∑_a μ(a) = 1`. Here `conj(u(a)) = w(a) = v(a)/|v(a)|` (`0` when `v(a) = 0`). -/
theorem sum_norm_hsInner_le {μ : α → Matrix ι ι ℂ} (hμ : IsMeasurement μ) (X : Matrix ι ι ℂ) :
    ∑ a, ‖hsInner (μ a) X‖ ≤ traceNorm X := by
  classical
  set v : α → ℂ := fun a => hsInner (μ a) X with hv
  set w : α → ℂ := fun a => v a / (‖v a‖ : ℂ) with hw
  have hkey : hsInner (∑ a, w a • μ a) X = ((∑ a, ‖v a‖ : ℝ) : ℂ) := by
    simp only [hsInner, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun a _ => star_phase_mul (v a)
  have hwn : ‖w‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
    show ‖v a / (‖v a‖ : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hsum : 0 ≤ ∑ a, ‖v a‖ := Finset.sum_nonneg fun a _ => norm_nonneg _
  calc ∑ a, ‖hsInner (μ a) X‖ = ‖hsInner (∑ a, w a • μ a) X‖ := by
        rw [hkey, Complex.norm_real, Real.norm_of_nonneg hsum]
    _ ≤ ‖∑ a, w a • μ a‖ * traceNorm X := norm_hsInner_le _ _
    _ ≤ (‖w‖ * ‖∑ a, μ a‖) * traceNorm X :=
        mul_le_mul_of_nonneg_right (norm_sum_smul_le μ hμ.1 w) (traceNorm_nonneg X)
    _ ≤ (1 * 1) * traceNorm X := by
        have h1 : ‖∑ a, μ a‖ ≤ 1 := by rw [hμ.2]; exact matrix_norm_one_le
        exact mul_le_mul_of_nonneg_right (mul_le_mul hwn h1 (norm_nonneg _) zero_le_one)
          (traceNorm_nonneg X)
    _ = traceNorm X := by ring

/-- **NC Theorem 9.1, the bound** (and the block's first sentence): for every measurement,
`D(p, q) ≤ D(ρ, σ)`. Proposition 3.5 at `X = ρ − σ`, with `|Re z| ≤ |z|`. -/
theorem tvDist_le_traceDist {μ : α → Matrix ι ι ℂ} (hμ : IsMeasurement μ) (ρ σ : Matrix ι ι ℂ) :
    tvDist (outcomeProb μ ρ) (outcomeProb μ σ) ≤ traceDist ρ σ := by
  rw [tvDist, traceDist]
  gcongr
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (sum_norm_hsInner_le hμ (ρ - σ))
  rw [outcomeProb_sub]
  exact Complex.abs_re_le_norm _

/-- For a two-outcome measurement and density operators, `p(1) − q(1) = −(p(0) − q(0))`, so
`D(p, q) = |p(0) − q(0)|`. -/
lemma tvDist_two {μ : Fin 2 → Matrix ι ι ℂ} (hμ : IsMeasurement μ) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    outcomeProb μ ρ 1 - outcomeProb μ σ 1 = -(outcomeProb μ ρ 0 - outcomeProb μ σ 0) ∧
    tvDist (outcomeProb μ ρ) (outcomeProb μ σ) = |outcomeProb μ ρ 0 - outcomeProb μ σ 0| := by
  have h1 := sum_outcomeProb hμ hρ
  have h2 := sum_outcomeProb hμ hσ
  rw [Fin.sum_univ_two] at h1 h2
  have h : outcomeProb μ ρ 1 - outcomeProb μ σ 1 = -(outcomeProb μ ρ 0 - outcomeProb μ σ 0) := by
    linarith
  refine ⟨h, ?_⟩
  rw [tvDist, Fin.sum_univ_two, h, abs_neg]
  ring

/-- **NC Theorem 9.1, attainment**: some projective measurement with two outcomes has
`D(p, q) = D(ρ, σ)`. It is `HELSTROM`'s measurement for TQI (3.17), `μ(0)` the projection onto the
positive eigenspaces of `ρ − σ` (NC's projector onto the support of `Q`), with
`⟨μ(0) − μ(1), ρ − σ⟩ = ‖ρ − σ‖₁`. -/
theorem exists_projective_tvDist_eq {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∃ μ : Fin 2 → Matrix ι ι ℂ, IsProjective μ ∧
      (outcomeProb μ ρ 0 - outcomeProb μ σ 0 = traceDist ρ σ) ∧
      tvDist (outcomeProb μ ρ) (outcomeProb μ σ) = traceDist ρ σ := by
  obtain ⟨μ, hμ, h⟩ := exists_projective_inner_eq (hρ.1.isHermitian.sub hσ.1.isHermitian)
  obtain ⟨h1, h2⟩ := tvDist_two hμ.1 hρ hσ
  have h0 : outcomeProb μ ρ 0 - outcomeProb μ σ 0 = traceDist ρ σ := by
    rw [hsInner_sub_left, Complex.sub_re, ← outcomeProb_sub μ ρ σ 0, ← outcomeProb_sub μ ρ σ 1,
      h1] at h
    rw [traceDist, ← h]
    ring
  refine ⟨μ, hμ, h0, ?_⟩
  rw [h2, h0, abs_of_nonneg]
  rw [traceDist]
  exact div_nonneg (traceNorm_nonneg _) zero_le_two

end General

section Projector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `Tr(AB)` is real for Hermitian `A, B`. -/
lemma im_trace_mul_eq_zero {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (trace (A * B)).im = 0 := by
  have h : star (trace (A * B)) = trace (A * B) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h

/-- A Hermitian `P` with `P² = P` is positive semidefinite, and so is `1 − P`. -/
lemma posSemidef_of_idem {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (h : P * P = P) :
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  have h1 : (1 - P).IsHermitian := isHermitian_one.sub hP
  have h2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, h, sub_self, sub_zero]
  have key : ∀ Q : Matrix ι ι ℂ, Q.IsHermitian → Q * Q = Q → Q.PosSemidef := fun Q hQ hQQ => by
    have := posSemidef_conjTranspose_mul_self Q
    rwa [hQ.eq, hQQ] at this
  exact ⟨key P hP h, key _ h1 h2⟩

/-- `{P, 1 − P}` is a measurement when `0 ≤ P ≤ 1`. -/
lemma isMeasurement_pair {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) :
    IsMeasurement ![P, 1 - P] := by
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a
    · simpa using hP
    · simpa using hP'
  · rw [Fin.sum_univ_two]
    simp

/-- **NC (9.22), the bound for positive `P ≤ I`**: `Tr(P(ρ − σ))` is real and at most `D(ρ, σ)`. By
NC Theorem 9.1 for the measurement `{P, I − P}`, whose `D(p, q)` is `|Tr(P(ρ − σ))|`. -/
theorem trace_mul_sub_le {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP' : (1 - P).PosSemidef) :
    (trace (P * (ρ - σ))).im = 0 ∧ (trace (P * (ρ - σ))).re ≤ traceDist ρ σ := by
  refine ⟨im_trace_mul_eq_zero hP.isHermitian (hρ.1.isHermitian.sub hσ.1.isHermitian), ?_⟩
  have hμ := isMeasurement_pair hP hP'
  have hle := tvDist_le_traceDist hμ ρ σ
  rw [(tvDist_two hμ hρ hσ).2, outcomeProb_sub] at hle
  have heq : (hsInner (![P, 1 - P] 0) (ρ - σ)).re = (trace (P * (ρ - σ))).re := by
    simp [hsInner, hP.isHermitian.eq]
  rw [heq] at hle
  exact (le_abs_self _).trans hle

/-- **NC (9.22), attainment**: some projector `P`, which is also a positive operator `P ≤ I`, has
`Tr(P(ρ − σ)) = D(ρ, σ)`: `μ(0)` of `exists_projective_tvDist_eq`. -/
theorem exists_projector_trace_eq {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.PosSemidef ∧ (1 - P).PosSemidef ∧
      trace (P * (ρ - σ)) = (traceDist ρ σ : ℂ) := by
  obtain ⟨μ, hμ, h0, -⟩ := exists_projective_tvDist_eq hρ hσ
  have hP := (hμ.1.1 0).isHermitian
  have hPP := posSemidef_of_idem hP (hμ.2 0)
  refine ⟨μ 0, hP, hμ.2 0, hPP.1, hPP.2, Complex.ext ?_ ?_⟩
  · rw [← h0, outcomeProb_sub, hsInner, hP.eq, Complex.ofReal_re]
  · rw [im_trace_mul_eq_zero hP (hρ.1.isHermitian.sub hσ.1.isHermitian), Complex.ofReal_im]

end Projector

section Pure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **NC (9.99)** (TRACEDIST): `D(uu*, vv*) = √(1 − |⟨u, v⟩|²)` for unit vectors. -/
lemma traceDist_ketbra {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDist (ketbra u) (ketbra v) = √(1 - ‖⟪u, v⟫_ℂ‖ ^ 2) := by
  have h1 := traceNorm_pureDiff hu hv zero_le_one zero_le_one
  simp only [Complex.ofReal_one, one_smul] at h1
  rw [traceDist, h1, show (1 + 1 : ℝ) ^ 2 - 4 * 1 * 1 * ‖⟪u, v⟫_ℂ‖ ^ 2 =
      2 ^ 2 * (1 - ‖⟪u, v⟫_ℂ‖ ^ 2) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- **The pure-state bound** (a local derivation): `D(uu*, vv*) ≤ ‖u − v‖` for unit vectors, since
`1 − |⟨u, v⟩|² ≤ 1 − (Re⟨u, v⟩)² ≤ 2 − 2 Re⟨u, v⟩ = ‖u − v‖²`. -/
theorem traceDist_ketbra_le {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDist (ketbra u) (ketbra v) ≤ ‖u - v‖ := by
  rw [traceDist_ketbra hu hv]
  have hrc : |(⟪u, v⟫_ℂ).re| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_re_le_norm _
  have hr2 : (⟪u, v⟫_ℂ).re ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hrc 2
  have hsq : ‖u - v‖ ^ 2 = 2 - 2 * (⟪u, v⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, hv, RCLike.re_to_complex]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (u - v)), hsq]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (1 - (⟪u, v⟫_ℂ).re)]

/-- **The block's second sentence**: for unit vectors and every measurement, `D(p, q) ≤ ‖u − v‖`. -/
theorem tvDist_ketbra_le {α : Type*} [Fintype α] {μ : α → Matrix ι ι ℂ} (hμ : IsMeasurement μ)
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    tvDist (outcomeProb μ (ketbra u)) (outcomeProb μ (ketbra v)) ≤ ‖u - v‖ :=
  (tvDist_le_traceDist hμ _ _).trans (traceDist_ketbra_le hu hv)

omit [DecidableEq ι] in
/-- **de Wolf, Ch. 4 Exercise 3** (with complex amplitudes), by de Wolf's hint (Appendix C, p. 203):
`||u_i|² − |v_i|²| = ||u_i| − |v_i|| (|u_i| + |v_i|) ≤ |u_i − v_i| (|u_i| + |v_i|)`, then
Cauchy–Schwarz twice: `∑_i |u_i − v_i| |u_i| ≤ ‖u − v‖ ‖u‖`, and the same with `v`. -/
theorem tvDist_sq_le {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    tvDist (fun i => ‖u i‖ ^ 2) (fun i => ‖v i‖ ^ 2) ≤ ‖u - v‖ := by
  have hpt : ∀ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| ≤ ‖u i - v i‖ * ‖u i‖ + ‖u i - v i‖ * ‖v i‖ := by
    intro i
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_add,
      mul_comm (‖u i‖ + ‖v i‖)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hnorm : ∀ w : EuclideanSpace ℂ ι, √(∑ i, ‖w i‖ ^ 2) = ‖w‖ := fun w =>
    (EuclideanSpace.norm_eq w).symm
  have hdiff : √(∑ i, ‖u i - v i‖ ^ 2) = ‖u - v‖ := by
    rw [← hnorm (u - v)]
    simp
  have hcs : ∀ w : EuclideanSpace ℂ ι, ∑ i, ‖u i - v i‖ * ‖w i‖ ≤ ‖u - v‖ * ‖w‖ := fun w => by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i - v i‖) (fun i => ‖w i‖)
    rwa [hdiff, hnorm] at this
  rw [tvDist]
  calc (∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2|) / 2
      ≤ (∑ i, ‖u i - v i‖ * ‖u i‖ + ∑ i, ‖u i - v i‖ * ‖v i‖) / 2 := by
        rw [← Finset.sum_add_distrib]
        gcongr with i
        exact hpt i
    _ ≤ (‖u - v‖ * ‖u‖ + ‖u - v‖ * ‖v‖) / 2 := by gcongr <;> exact hcs _
    _ = ‖u - v‖ := by rw [hu, hv]; ring

end Pure

/-! ## The claims -/

/-- **The claim `MeasuredNorm`: TQI Proposition 3.5.** -/
theorem measuredNorm_claim : MeasuredNorm := fun _ _ _ _ _ _ X hμ => sum_norm_hsInner_le hμ X

/-- **The claim `MeasurementBound`: NC Theorem 9.1.** -/
theorem measurementBound_claim : MeasurementBound := fun _ _ _ _ _ hρ hσ =>
  ⟨fun _ _ _ hμ => tvDist_le_traceDist hμ _ _,
    let ⟨μ, hμ, _, h⟩ := exists_projective_tvDist_eq hρ hσ
    ⟨μ, hμ, h⟩⟩

/-- **The claim `ProjectorFormula`: NC (9.22).** -/
theorem projectorFormula_claim : ProjectorFormula := fun _ _ _ _ _ hρ hσ =>
  ⟨fun _ hP hP' => trace_mul_sub_le hρ hσ hP hP',
    fun _ hP hPP =>
      let h := posSemidef_of_idem hP hPP
      (trace_mul_sub_le hρ hσ h.1 h.2).2,
    exists_projector_trace_eq hρ hσ⟩

/-- **The claim `PureStates`: the block's second sentence, de Wolf Ch. 4 Ex. 3.** -/
theorem pureStates_claim : PureStates := fun _ _ _ _ _ hu hv =>
  ⟨traceDist_ketbra_le hu hv, fun _ _ _ hμ => tvDist_ketbra_le hμ hu hv, tvDist_sq_le hu hv⟩

end

end QCertBench.OUTCOME
