import QCertBench.AE.Main
import QCertBench.AA.Sanity

/-!
# AE: sanity checks of the statement

* The hypotheses can hold together over the whole range the source covers: for every `a ∈ [0, 1]`
  and every `M`, with `𝒜 = R_y(2θ)` on one qubit and `χ` true on `|1⟩` (`theorem12_hyps`); for
  `0 < a < 1` with its angle (`displays_hyps`); and `t` independent runs exist for every `t`, `M`,
  `𝒜` and `χ` (`median_hyps`).
* The definitions mean what the headers say: `Q` is AA's round (`iterOp_eq`), `Λ_M(V)` and
  `(F_M⁻¹ ⊗ I)Λ_M(V)(F_M ⊗ I)` are unitary (`lambdaOp_unitary`, `estAmpOp_unitary`), and the access
  grants exactly `𝒜`, `𝒜⁻¹` and controlled-`S_χ` (`access_flags`).
* The success condition is not trivial: for `a = 1/2` and `M = 10` the outcome `0` has positive
  probability and misses the `k = 1` error bound (`success_not_trivial`).
* Source issues: "exactly `M` evaluations" fails for the circuit (AE-1, `printed_count_false`); for
  `M ≤ 2` the event `k = 1` is everything (AE-3, `small_M_event`); the label `M − y` needs reduction
  modulo `M` (AE-5, `mirror_zero`); and the identities printed in the proof of Lemma 7 fail inside the
  printed range (AE-7, `lemma7_identity_false`).
-/

namespace QCertBench.AE.Sanity

open QCertBench.CIRCUIT QCertBench.Query Matrix MeasureTheory
open scoped Kronecker

noncomputable section

/-! ## The hypotheses can hold together -/

/-- For every `a ∈ [0, 1]`: a unitary `𝒜` and a `χ` with initial success probability `a`. -/
theorem theorem12_hyps (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ (U : Op 1) (χ : Qubits 1 → Fin 2), U ∈ unitaryGroup (Qubits 1) ℂ ∧
      AA.goodProb χ (act U (ket 0)) = a := by
  obtain ⟨θ, hθ, _, _, _⟩ := AA.Sanity.angle_exists a h0 h1
  exact ⟨AA.Sanity.exU θ, AA.Sanity.exχ, AA.Sanity.exU_unitary θ,
    (AA.Sanity.goodProb_exU θ).trans hθ⟩

/-- For every `a ∈ (0, 1)`: the hypotheses of `Eigenphases` and `ProofDisplays`. -/
theorem displays_hyps (a : ℝ) (h0 : 0 < a) (h1 : a < 1) :
    ∃ (U : Op 1) (χ : Qubits 1 → Fin 2) (θ : ℝ), U ∈ unitaryGroup (Qubits 1) ℂ ∧
      0 < AA.goodProb χ (act U (ket 0)) ∧ AA.goodProb χ (act U (ket 0)) < 1 ∧
      Real.sin θ ^ 2 = AA.goodProb χ (act U (ket 0)) ∧ 0 ≤ θ ∧ θ ≤ Real.pi / 2 := by
  obtain ⟨θ, hθ, hθ0, hθ2, _⟩ := AA.Sanity.angle_exists a h0.le h1.le
  have hp : AA.goodProb AA.Sanity.exχ (act (AA.Sanity.exU θ) (ket 0)) = a :=
    (AA.Sanity.goodProb_exU θ).trans hθ
  exact ⟨_, AA.Sanity.exχ, θ, AA.Sanity.exU_unitary θ, hp ▸ h0, hp ▸ h1,
    (AA.Sanity.goodProb_exU θ).symm, hθ0, hθ2⟩

/-- The law of one run as a measure on `Fin M`. -/
def runLaw {M : ℕ} (p : Fin M → ℝ) : Measure (Fin M) :=
  ∑ y, ENNReal.ofReal (p y) • Measure.dirac y

lemma runLaw_singleton {M : ℕ} {p : Fin M → ℝ} (h : ∀ y, 0 ≤ p y) (y : Fin M) :
    (runLaw p).real {y} = p y := by
  have hset : runLaw p {y} = ENNReal.ofReal (p y) := by
    rw [runLaw, Measure.finsetSum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [measureReal_def, hset, ENNReal.toReal_ofReal (h y)]

lemma runLaw_isProb {M : ℕ} {p : Fin M → ℝ} (h : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) :
    IsProbabilityMeasure (runLaw p) := by
  constructor
  rw [runLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => h y, hs]
  simp

/-- `t` independent runs exist: the coordinates of the product of the law of one run. -/
theorem median_hyps {n : ℕ} {U : Op n} {χ : Qubits n → Fin 2}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (M : ℕ) [NeZero M] (t : ℕ) :
    ∃ (P : Measure (Fin t → Fin M)) (_ : IsProbabilityMeasure P) (Y : Fin t → (Fin t → Fin M) → Fin M),
      (∀ i, Measurable (Y i)) ∧ ProbabilityTheory.iIndepFun Y P ∧
      ∀ (i : Fin t) (y : Fin M), P.real {ω | Y i ω = y} = estAmpProb M U χ y := by
  obtain ⟨hnn, hsum, -⟩ := theorem12 n U χ hU M
  have := runLaw_isProb hnn hsum
  refine ⟨Measure.pi fun _ => runLaw (estAmpProb M U χ), inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i y => ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · have hpre : {ω : Fin t → Fin M | ω i = y} =
        (Function.eval i : (Fin t → Fin M) → Fin M) ⁻¹' ({y} : Set (Fin M)) := rfl
    rw [hpre, measureReal_def,
      (measurePreserving_eval (fun _ : Fin t => runLaw (estAmpProb M U χ)) i).measure_preimage
        (measurableSet_singleton y).nullMeasurableSet]
    exact runLaw_singleton hnn y

/-! ## The definitions -/

/-- `Q` is the operator of AA's round. -/
theorem iterOp_eq {n : ℕ} (U : Op n) (χ : Qubits n → Fin 2) :
    iterOp U χ = (AA.iterProg n).eval (AA.boxes U χ) :=
  (AA.eval_iterProg U χ).symm

/-- `𝒜` has inverse access and no controlled access; `S_χ` has controlled access and no inverse
access. -/
theorem access_flags :
    aeAccess AA.Box.A = ⟨true, false⟩ ∧ aeAccess AA.Box.chi = ⟨false, true⟩ :=
  ⟨rfl, rfl⟩

/-- `Λ_M(V)` is unitary. -/
theorem lambdaOp_unitary {M n : ℕ} {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    lambdaOp M V ∈ unitaryGroup (Fin M × Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext ⟨i, z⟩ ⟨j, w⟩
  have hP : V ^ (i : ℕ) * (V ^ (i : ℕ))ᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (pow_mem hV _)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      have h := congrFun (congrFun hP z) w
      rw [Matrix.mul_apply] at h
      simpa [lambdaOp, conjTranspose_apply, Matrix.one_apply, Prod.ext_iff] using h
    · simp [lambdaOp, conjTranspose_apply, Prod.ext_iff, hij, Ne.symm hij]
  · intro k _ hk
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [lambdaOp, Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(F_M⁻¹ ⊗ I)Λ_M(V)(F_M ⊗ I)` is unitary (BHMT: "the unitary transformation"). -/
theorem estAmpOp_unitary {M n : ℕ} {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    estAmpOp M V ∈ unitaryGroup (Fin M × Qubits n) ℂ := by
  have hF : DFT.dft M ∈ unitaryGroup (Fin M) ℂ := by
    have h := BHMTPHASE.inv_dft_mem_unitary M
    rw [DFT.inv_dft] at h
    have h2 := Unitary.star_mem h
    rwa [star_eq_conjTranspose, conjTranspose_conjTranspose] at h2
  have hone : (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ := one_mem _
  exact mul_mem (mul_mem (kronecker_mem_unitary (BHMTPHASE.inv_dft_mem_unitary M) hone)
    (lambdaOp_unitary hV)) (kronecker_mem_unitary hF hone)

/-! ## The success condition is not trivial -/

/-- For `a = 1/2` and `M = 10`, the outcome `0` has positive probability and misses the `k = 1`
error bound. -/
theorem success_not_trivial :
    ∃ (U : Op 1) (χ : Qubits 1 → Fin 2), U ∈ unitaryGroup (Qubits 1) ℂ ∧
      AA.goodProb χ (act U (ket 0)) = 1 / 2 ∧ ∃ y : Fin 10,
        errorBound 10 1 (1 / 2) < |estimate 10 y - 1 / 2| ∧ 0 < estAmpProb 10 U χ y := by
  have hπ := Real.pi_pos
  have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hU := AA.Sanity.exU_unitary (Real.pi / 4)
  have ha : AA.goodProb AA.Sanity.exχ (act (AA.Sanity.exU (Real.pi / 4)) (ket 0)) = 1 / 2 :=
    (AA.Sanity.goodProb_exU _).trans hsin
  refine ⟨_, AA.Sanity.exχ, hU, ha, 0, ?_, ?_⟩
  · have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have he : estimate 10 ((0 : Fin 10) : ℕ) = 0 := by
      simp [estimate]
    rw [he, errorBound, hsq]
    have h315 := Real.pi_lt_d2
    have : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num [abs_of_neg]
    rw [this]
    push_cast
    nlinarith
  · rw [(proofDisplays 1 _ _ hU (by rw [ha]; norm_num) (by rw [ha]; norm_num) (Real.pi / 4)
      (by rw [ha, hsin]) (by positivity) (by linarith) 10).2.2 0]
    have hq : Real.pi / 4 / Real.pi = 1 / 4 := by
      field_simp
    have hpos : 0 < BHMTPHASE.outcomeProb 10 (1 / 4) 0 := by
      rw [BHMTPHASE.outcomeProb_eq_geoM]
      have hv : (1 / 4 : ℝ) - (((0 : Fin 10) : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = 1 / 4 := by
        simp
      rw [hv]
      have hg := BHMTPHASE.norm_geoM_ge (M := 10) (by norm_num) (v := 1 / 4) (by norm_num)
        (by rw [abs_of_pos] <;> norm_num)
      have hs : Real.sin (Real.pi * (((10 : ℕ) : ℝ) * (1 / 4))) = 1 := by
        have : Real.pi * (((10 : ℕ) : ℝ) * (1 / 4)) = Real.pi / 2 + 2 * Real.pi := by
          push_cast
          ring
        rw [this, Real.sin_add_two_pi, Real.sin_pi_div_two]
      rw [hs] at hg
      have hpos : 0 < ‖BHMTPHASE.geoM 10 (1 / 4)‖ :=
        lt_of_lt_of_le (by positivity) hg
      positivity
    rw [hq]
    have h2 := BHMTPHASE.outcomeProb_nonneg (M := 10) (1 - 1 / 4) 0
    linarith

/-! ## Source issues -/

/-- **AE-1.** The circuit's number of evaluations of `χ` is `M − 1`, not `M`, for `M = 2^m`. -/
theorem printed_count_false (m n : ℕ) : (estAmpProgram m n).calls AA.Box.chi Call.ctrl ≠ 2 ^ m := by
  rw [(countsClaim m n).2.2.1]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- **AE-3.** For `M ≤ 2`, the `k = 1` event of Theorem 12 holds for every outcome and every `a`, so
Theorem 12 needs no `M > 2`. -/
theorem small_M_event {M : ℕ} (h0 : 0 < M) (h2 : M ≤ 2) (y : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |estimate M y - a| ≤ errorBound M 1 a := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 h0
  have hMle : (M : ℝ) ≤ 2 := by exact_mod_cast h2
  have hy := estimate_mem M y
  have h1 : |estimate M y - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  have h2' : 1 ≤ errorBound M 1 a := by
    rw [errorBound]
    have hπ := Real.pi_gt_three
    have hfirst : 0 ≤ 2 * Real.pi * ((1 : ℕ) : ℝ) * (Real.sqrt (a * (1 - a)) / M) := by positivity
    have hsecond : 1 ≤ ((1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2) := by
      rw [Nat.cast_one, one_pow, one_mul, one_le_div (by positivity)]
      nlinarith
    linarith
  linarith

/-- **AE-5.** The mirror of the outcome `0` is `0`: `M − 0 = M` is no outcome. -/
theorem mirror_zero (M : ℕ) [NeZero M] : (mirror (0 : Fin M) : ℕ) = 0 := by
  show (M - ((0 : Fin M) : ℕ)) % M = 0
  simp

/-- **AE-7.** The first identity printed in the proof of Lemma 7 fails inside the printed range
`0 ≤ θ_a ≤ 2π`, at `θ_a = 3π/4`, `ε = π/4`, because `√(a(1−a))` is `|sin θ_a cos θ_a|`. The lemma's
inequality still holds there, by `lemma7_gen`. -/
theorem lemma7_identity_false :
    Real.sin (3 * Real.pi / 4 + Real.pi / 4) ^ 2 - Real.sin (3 * Real.pi / 4) ^ 2 ≠
      Real.sqrt (Real.sin (3 * Real.pi / 4) ^ 2 * (1 - Real.sin (3 * Real.pi / 4) ^ 2)) *
          Real.sin (2 * (Real.pi / 4)) +
        (1 - 2 * Real.sin (3 * Real.pi / 4) ^ 2) * Real.sin (Real.pi / 4) ^ 2 := by
  have hs : Real.sin (3 * Real.pi / 4) ^ 2 = 1 / 2 := by
    have h : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : 3 * Real.pi / 4 + Real.pi / 4 = Real.pi := by ring
  have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h1, h2, Real.sin_pi, Real.sin_pi_div_two, hs]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hsq]
  norm_num

end

end QCertBench.AE.Sanity
