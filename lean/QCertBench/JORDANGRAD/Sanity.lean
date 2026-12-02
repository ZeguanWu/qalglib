import QCertBench.JORDANGRAD.Main

/-!
# JORDANGRAD: the hypotheses can hold (AGENTS.md §3 step 2.3)

* `isPhaseBox_phaseBox`, `phaseBox_mem_unitaryGroup`: a phase oracle exists for every phase, and it
  is unitary.
* `linear_hyps`: for every parameter range of `Theorem21` the hypotheses hold together, with a
  linear `f` and the box above.
* `fraction_bad_point`, `fraction_all_bad`: the `1/1000` fraction is not vacuous: one bad point is
  allowed when `1000 ≤ 2^{d n}`, while "all points bad" is not.
* `nEps_one_one`, `nMag_one_two`, `gridBits_one_one_two`: explicit bit counts, `r = ε = 1`, `M = 2`:
  `n_ε = 2`, `n_M = 3`, `n = 5`.
* `outcomeProb_nonneg`, `sum_outcomeProb`: `outcomeProb` is a probability law for a unitary box.
* `runs_exist`: `t` independent outcomes exist for every `t` and every unitary box.
* `estimate_far`: the failure event of `Theorem21` is not empty.

Added after the proof (these use it):
* `exact_readout`, `exact_readout_one`: a truly linear `f` whose gradient is a grid point is read out
  exactly, in particular for `d = 1`.
* `bad_point_fraction`, `bad_point_readout`: a function with one bad point meets Lemma 20's promise
  (not pointwise) when `1000 ≤ 2^{d n}`, so Lemma 20 applies to it.
* `linear_end_to_end`: Theorem 21 with all its hypotheses discharged, on the product of the law of a
  run, for a linear `f`.
-/

namespace QCertBench.JORDANGRAD

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix MeasureTheory

noncomputable section

variable {d n : ℕ}

/-! ## The phase oracle exists -/

/-- The phase oracle `|a⟩ ↦ e^{2πiθ(a)}|a⟩` as a diagonal matrix. -/
def phaseBox (θ : Qubits (d * n) → ℝ) : Op (d * n) :=
  Matrix.diagonal fun a => Complex.exp (2 * Real.pi * Complex.I * (θ a : ℂ))

theorem isPhaseBox_phaseBox (θ : Qubits (d * n) → ℝ) : IsPhaseBox (phaseBox θ) θ := by
  intro a
  ext x
  rw [act_ket, phaseBox]
  by_cases h : x = a
  · subst h
    simp [ket_apply]
  · simp [ket_apply, h, Matrix.diagonal_apply_ne]

theorem phaseBox_mem_unitaryGroup (θ : Qubits (d * n) → ℝ) :
    phaseBox θ ∈ unitaryGroup (Qubits (d * n)) ℂ := by
  rw [mem_unitaryGroup_iff, phaseBox, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : 2 * (Real.pi : ℂ) * Complex.I * (θ a : ℂ) +
      (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (θ a : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [this, Complex.exp_zero]

/-! ## The hypotheses of `Theorem21` hold together -/

/-- No point is bad, so "all but a fraction" holds. -/
theorem fraction_of_forall {p : Qubits (d * n) → Prop} (h : ∀ a, p a) : AllButFraction p := by
  classical
  unfold AllButFraction
  have : (Finset.univ.filter fun a => ¬ p a) = ∅ := by
    ext a
    simp [h a]
  rw [this]
  simp only [Finset.card_empty, Nat.cast_zero]
  positivity

/-- For every parameter range of `Theorem21`, the hypotheses hold with `f(z) = g·(z - y) + c` (exact
linearity) and the box of its phase. -/
theorem linear_hyps (r ε M : ℝ) (hr : 0 < r) (hε : 0 < ε) (c : ℝ) (y g : Fin d → ℝ) :
    ∃ (f : (Fin d → ℝ) → ℝ) (O : Op (d * gridBits r ε M)),
      AllButFraction (fun a : Qubits (d * gridBits r ε M) =>
        |f (y + r • gridVec a) - g ⬝ᵥ (r • gridVec a) - c| ≤ ε * r / (8 * 42 * Real.pi)) ∧
      IsPhaseBox O (fun a => (2 : ℝ) ^ nEps r ε * f (y + r • gridVec a)) ∧
      O ∈ unitaryGroup (Qubits (d * gridBits r ε M)) ℂ := by
  refine ⟨fun z => g ⬝ᵥ (z - y) + c, _, fraction_of_forall fun a => ?_, isPhaseBox_phaseBox _,
    phaseBox_mem_unitaryGroup _⟩
  have : g ⬝ᵥ (y + r • gridVec a - y) + c - g ⬝ᵥ (r • gridVec a) - c = 0 := by
    rw [add_sub_cancel_left]
    ring
  rw [this, abs_zero]
  have := Real.pi_pos
  positivity

/-- One bad point is allowed when `1000 ≤ 2^{d n}`. -/
theorem fraction_bad_point (h : 1000 ≤ 2 ^ (d * n)) (a₀ : Qubits (d * n)) :
    AllButFraction (fun a : Qubits (d * n) => a ≠ a₀) ∧ ¬ ∀ a : Qubits (d * n), a ≠ a₀ := by
  classical
  refine ⟨?_, fun h' => h' a₀ rfl⟩
  unfold AllButFraction
  have hc : ∀ s : Finset (Qubits (d * n)), (∀ a, a ∈ s ↔ a = a₀) → ((s.card : ℕ) : ℝ) = 1 :=
    fun s hs => by
      have : s = {a₀} := Finset.ext fun a => by simp [hs]
      rw [this, Finset.card_singleton, Nat.cast_one]
  refine (hc _ fun a => by simp).le.trans ?_
  have h' : (1000 : ℝ) ≤ 2 ^ (d * n) := by exact_mod_cast h
  linarith

/-- If every point is bad, "all but a fraction" fails. -/
theorem fraction_all_bad : ¬ AllButFraction (fun _ : Qubits (d * n) => False) := by
  classical
  unfold AllButFraction
  have hc : ∀ s : Finset (Qubits (d * n)), (∀ a, a ∈ s) → ((s.card : ℕ) : ℝ) = 2 ^ (d * n) :=
    fun s hs => by
      rw [Finset.eq_univ_iff_forall.2 hs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      push_cast
      rfl
  intro h
  have h1 := (hc _ fun a => by simp).symm.le.trans h
  have h2 : (0 : ℝ) < 2 ^ (d * n) := by positivity
  linarith

/-! ## Explicit bit counts -/

theorem nEps_one_one : nEps 1 1 = 2 := by
  rw [nEps, Int.ceil_eq_iff]
  have : Real.logb 2 (4 / (1 * 1)) = 2 := by
    rw [show (4 : ℝ) / (1 * 1) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    simp
  rw [this]
  norm_num

theorem nMag_one_two : nMag 1 2 = 3 := by
  rw [nMag, Int.ceil_eq_iff]
  have h1 : (2 : ℝ) < Real.logb 2 (3 * 1 * 2) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  have h2 : Real.logb 2 (3 * 1 * 2) ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
    norm_num
  constructor
  · push_cast
    linarith
  · push_cast
    exact h2

theorem gridBits_one_one_two : gridBits 1 1 2 = 5 := by
  rw [gridBits, nEps_one_one, nMag_one_two]
  rfl

/-! ## `outcomeProb` is a probability law -/

lemma interp_mem_unitaryGroup {W : Op (d * n)} (hW : W ∈ unitaryGroup (Qubits (d * n)) ℂ) (k : ℕ)
    (s : QSym Unit (fun _ => d * n) oracleAccess k) :
    interp (fun _ => W) k s ∈ unitaryGroup (Qubits k) ℂ := by
  rcases s with g | ⟨⟨⟩, s⟩
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases s with
    | fwd => exact hW
    | inv h => exact absurd h (by simp [oracleAccess])
    | ctrl h => exact absurd h (by simp [oracleAccess])
    | ctrlInv h _ => exact absurd h (by simp [oracleAccess])

lemma norm_finalState {W : Op (d * n)} (hW : W ∈ unitaryGroup (Qubits (d * n)) ℂ) :
    ‖finalState d n W‖ = 1 := by
  rw [finalState, Program.run, Program.eval, AA.norm_act_unitary
    (Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hW) _), norm_ket]

theorem outcomeProb_nonneg (W : Op (d * n)) (a : Qubits (d * n)) : 0 ≤ outcomeProb d n W a :=
  sq_nonneg _

theorem sum_outcomeProb {W : Op (d * n)} (hW : W ∈ unitaryGroup (Qubits (d * n)) ℂ) :
    ∑ a, outcomeProb d n W a = 1 :=
  (born_rule.{0} _ _ _ _ (isProjMeas_measProj _) (norm_finalState hW)).2.1

/-! ## Independent runs exist -/

/-- The law on labels with the point masses `p`. -/
def labelLaw {α : Type} [Fintype α] [MeasurableSpace α] (p : α → ℝ) : Measure α :=
  ∑ a, ENNReal.ofReal (p a) • Measure.dirac a

lemma labelLaw_singleton {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {p : α → ℝ} (h : ∀ a, 0 ≤ p a) (a : α) : (labelLaw p).real {a} = p a := by
  classical
  have hset : labelLaw p {a} = ENNReal.ofReal (p a) := by
    rw [labelLaw, Measure.finsetSum_apply, Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [measureReal_def, hset, ENNReal.toReal_ofReal (h a)]

lemma labelLaw_isProb {α : Type} [Fintype α] [MeasurableSpace α] {p : α → ℝ} (h : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) : IsProbabilityMeasure (labelLaw p) := by
  constructor
  rw [labelLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => h a, hs]
  simp

/-- `t` independent runs exist for every unitary box: the coordinates of the product of the law of
one run. -/
theorem runs_exist {W : Op (d * n)} (hW : W ∈ unitaryGroup (Qubits (d * n)) ℂ) (t : ℕ) :
    ∃ (P : Measure (Fin t → Qubits (d * n))) (_ : IsProbabilityMeasure P)
      (Y : Fin t → (Fin t → Qubits (d * n)) → Qubits (d * n)),
      (∀ j, Measurable (Y j)) ∧ ProbabilityTheory.iIndepFun Y P ∧
      ∀ (j : Fin t) (a : Qubits (d * n)), P.real {ω | Y j ω = a} = outcomeProb d n W a := by
  have := labelLaw_isProb (outcomeProb_nonneg W) (sum_outcomeProb hW)
  refine ⟨Measure.pi fun _ => labelLaw (outcomeProb d n W), inferInstance, fun j ω => ω j,
    fun j => measurable_pi_apply j, ?_, fun j a => ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · have hpre : {ω : Fin t → Qubits (d * n) | ω j = a} =
        (Function.eval j : (Fin t → Qubits (d * n)) → Qubits (d * n)) ⁻¹' {a} := rfl
    rw [hpre, measureReal_def,
      (measurePreserving_eval (fun _ : Fin t => labelLaw (outcomeProb d n W)) j).measure_preimage
        (measurableSet_singleton a).nullMeasurableSet]
    exact labelLaw_singleton (outcomeProb_nonneg W) a

/-! ## The failure event is not empty -/

lemma medianValue_one (x : Fin 1 → ℝ) : medianValue x = x 0 := by
  unfold medianValue
  split_ifs with h
  · congr 1
    exact Subsingleton.elim _ _
  · exact absurd one_pos h

/-- With `r = 1`, `M = 2` (so the rescaling is `8`) and `g = 0`, one run with outcome `0` on a
register of at least one qubit fails the success condition at `ε = 1`. -/
theorem estimate_far (i : Fin d) (hn : 1 ≤ n) :
    (1 : ℝ) < ‖jordanEstimate (d := d) (n := n) (t := 1) 1 2 (fun _ => 0) - 0‖ := by
  have hk : gridPt (0 : Qubits n) = -(1 / 2) + 1 / 2 ^ (n + 1) := by
    have h0 : toNat (0 : Qubits n) = 0 := by simp [CIRCUIT.toNat]
    rw [gridPt, h0]
    simp only [Nat.cast_zero, zero_div]
    ring
  have hreg : regOf (0 : Qubits (d * n)) i = 0 := rfl
  have hi : jordanEstimate (d := d) (n := n) (t := 1) 1 2 (fun _ => 0) i =
      8 * gridPt (0 : Qubits n) := by
    rw [jordanEstimate, medianValue_one, gridVec, hreg, outputScale, nMag_one_two]
    norm_num
  have hsmall : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle := norm_le_pi_norm (jordanEstimate (d := d) (n := n) (t := 1) 1 2 (fun _ => 0) - 0) i
  simp only [sub_zero] at hle ⊢
  rw [hi, hk, Real.norm_eq_abs, abs_of_neg (by linarith)] at hle
  linarith

/-! ## Exact readout (a truly linear `f`) -/

/-- **A truly linear `f`**: if `g` is the grid point of `a₀`, the outcome has coordinate `g_i` exactly,
for every coordinate. -/
theorem exact_readout (a₀ : Qubits (d * n)) (c : ℝ) {W : Op (d * n)}
    (hW : IsPhaseBox W fun a => (2 : ℝ) ^ n * (gridVec a₀ ⬝ᵥ gridVec a + c)) (i : Fin d) :
    eventProb (finalState d n W) (fun a => 0 < |gridVec a i - gridVec a₀ i|) = 0 := by
  rw [eventProb_finalState hW, eventProb_ideal c (gridVec a₀) i 0]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hne : b ≠ regOf a₀ i := by
    intro h
    have := (Finset.mem_filter.1 hb).2
    rw [h, gridVec, sub_self, abs_zero] at this
    exact lt_irrefl _ this
  have hφ : gridVec a₀ i + gridOffset n = (toNat (regOf a₀ i) : ℝ) / 2 ^ n := by
    rw [gridVec, gridPt_eq]
    ring
  rw [hφ, QPE.amp_eq_geo, ← sub_div, QPE.geo_exact n (toNat_lt _) (toNat_lt _),
    if_neg fun h => hne (QPE.toNat_injective h)]
  simp

/-- The case `d = 1`. -/
theorem exact_readout_one (a₀ : Qubits (1 * n)) (c : ℝ) {W : Op (1 * n)}
    (hW : IsPhaseBox W fun a => (2 : ℝ) ^ n * (gridVec a₀ ⬝ᵥ gridVec a + c)) :
    eventProb (finalState 1 n W) (fun a => 0 < |gridVec a 0 - gridVec a₀ 0|) = 0 :=
  exact_readout a₀ c hW 0

/-! ## A function with an exceptional point -/

lemma gridVec_injective : Function.Injective (gridVec (d := d) (n := n)) := by
  intro a a' h
  apply (regEquiv d n).injective
  funext i
  exact (grid n).1 (congrFun h i)

/-- `f = g·x + c` off the point of `a₀`, and `g·x + c + 1` there. -/
def bumpF (g : Fin d → ℝ) (c : ℝ) (x₀ : Fin d → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => g ⬝ᵥ x + c + if x = x₀ then 1 else 0

/-- One bad point: Lemma 20's promise holds, and it fails at that point. -/
theorem bad_point_fraction (h : 1000 ≤ 2 ^ (d * n)) (a₀ : Qubits (d * n)) (g : Fin d → ℝ) (c : ℝ) :
    AllButFraction (fun a : Qubits (d * n) =>
      |bumpF g c (gridVec a₀) (gridVec a) - g ⬝ᵥ gridVec a - c| ≤ 1 / (42 * Real.pi * 2 ^ n)) ∧
    ¬ |bumpF g c (gridVec a₀) (gridVec a₀) - g ⬝ᵥ gridVec a₀ - c| ≤
      1 / (42 * Real.pi * 2 ^ n) := by
  have hπ := Real.pi_gt_three
  constructor
  · refine AllButFraction.mono (fun a ha => ?_) (fraction_bad_point h a₀).1
    have hne : gridVec a ≠ gridVec a₀ := fun he => ha (gridVec_injective he)
    have e : bumpF g c (gridVec a₀) (gridVec a) - g ⬝ᵥ gridVec a - c = 0 := by
      simp only [bumpF, if_neg hne]
      ring
    rw [e, abs_zero]
    positivity
  · have e : bumpF g c (gridVec a₀) (gridVec a₀) - g ⬝ᵥ gridVec a₀ - c = 1 := by
      simp only [bumpF, if_true]
      ring
    rw [e, abs_one, not_le, div_lt_one (by positivity)]
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    nlinarith

/-- Lemma 20 applies to the function with one bad point. -/
theorem bad_point_readout (h : 1000 ≤ 2 ^ (d * n)) (a₀ : Qubits (d * n)) (g : Fin d → ℝ)
    (hg : ‖g‖ ≤ 1 / 3) (c : ℝ) (i : Fin d) :
    eventProb (finalState d n (phaseBox fun a : Qubits (d * n) =>
        (2 : ℝ) ^ n * bumpF g c (gridVec a₀) (gridVec a)))
      (fun a => 4 / 2 ^ n < |gridVec a i - g i|) ≤ 1 / 3 :=
  lemma20 d n c g _ _ hg (bad_point_fraction h a₀ g c).1 (isPhaseBox_phaseBox _) i

/-! ## End to end -/

/-- **Theorem 21 with its hypotheses discharged**: for every parameter range and every `y`, `c`,
`‖g‖_∞ ≤ M`, the linear `f(z) = g·(z - y) + c` and its phase box, on the product of the law of a run. -/
theorem linear_end_to_end : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (r ε M ρ : ℝ), 1 ≤ d → 0 < r → 0 < ε →
    ε < M → 0 < ρ → ∀ (c : ℝ) (y g : Fin d → ℝ), ‖g‖ ≤ M →
    ∃ (O : Op (d * gridBits r ε M)) (P : Measure (Fin (jordanReps C d ρ) →
        Qubits (d * gridBits r ε M))) (_ : IsProbabilityMeasure P)
      (Y : Fin (jordanReps C d ρ) → (Fin (jordanReps C d ρ) → Qubits (d * gridBits r ε M)) →
        Qubits (d * gridBits r ε M)),
      O ∈ unitaryGroup (Qubits (d * gridBits r ε M)) ℂ ∧
      ProbabilityTheory.iIndepFun Y P ∧
      P.real {ω | ε < ‖jordanEstimate r M (fun j => Y j ω) - g‖} ≤ ρ := by
  obtain ⟨C, hC, h⟩ := theorem21
  refine ⟨C, hC, fun d r ε M ρ hd hr hε hM hρ c y g hg => ?_⟩
  obtain ⟨hreps, -, -, -, ht⟩ := h d r ε M ρ hd hr hε hM hρ
  obtain ⟨f, O, hf, hO, hU⟩ := linear_hyps (d := d) r ε M hr hε c y g
  obtain ⟨P, hP, Y, hY, hind, hlaw⟩ := runs_exist hU (jordanReps C d ρ)
  exact ⟨O, P, hP, Y, hU, hind, (ht _ hreps).2 c y g f O hg hf hO _ P Y hY hind hlaw⟩

end

end QCertBench.JORDANGRAD
