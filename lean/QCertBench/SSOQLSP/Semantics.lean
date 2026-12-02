import QCertBench.SSOQLSP.Statement
import QCertBench.SSOTIME.Uniform
import QCertBench.RANDDEPHASE.Main
import QCertBench.FVDG.Basic

/-!
# SSOQLSP: the semantics and the cost of a program (the claim `ProgramFacts`)

* The output of a program, the average of `U|ψ₀⟩⟨ψ₀|U†` over the independent uniform times, equals
  `R_q ∘ ⋯ ∘ R_1(|ψ₀⟩⟨ψ₀|)` for item `RANDDEPHASE`'s random-time maps (block (C)). Route (glue): the law of the times is
  carried from SSOTIME's index set `{1, …, q}` to `Fin q` (Mathlib's `measurePreserving_piCongrLeft`); on `Fin (k + 1)`
  the last time splits off (`measurePreserving_piFinSuccAbove`), Fubini (`integral_prod`) integrates the first `k`
  times inside, the inner integral passes through `X ↦ E X E†` (`ContinuousLinearMap.integral_comp_comm`), and the
  outer average over the last time is SSOTIME's `τ⁻¹ ∫₀^τ` form, which is `randEvol`. Every integrand is continuous and
  bounded by `‖ρ‖` (the evolutions are unitary, item `DUHAMEL`), hence integrable.
* The output is a density operator (item `RANDDEPHASE`'s `isDensity_randEvol`).
* The cost facts are item `SSOTIME`'s lemmas on `timesLaw` (`integral_sum_timesLaw`, `ae_mem_box`,
  `sum_le_of_mem_box`), applied to time bounds made positive off `{1, …, q}`, where the law does not look.
-/

namespace QCertBench.SSOQLSP

open Matrix MeasureTheory QCertBench.CIRCUIT
open QCertBench.DENSITY (ketbra IsDensity isDensity_ketbra)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}

/-! ## Products of evolutions indexed by `Fin k` -/

/-- `e^{−it_{k−1}H_k} ⋯ e^{−it_0H_1}` for times `t : Fin k → ℝ` (`t j` is the time of step `j + 1`). -/
def evolFin (Hs : ℕ → Op N) : (k : ℕ) → (Fin k → ℝ) → Op N
  | 0, _ => 1
  | k + 1, t => DUHAMEL.evol (Hs (k + 1)) (t (Fin.last k)) * evolFin Hs k (fun j => t j.castSucc)

lemma evolFin_zero (Hs : ℕ → Op N) (t : Fin 0 → ℝ) : evolFin Hs 0 t = 1 := rfl

lemma evolFin_succ (Hs : ℕ → Op N) (k : ℕ) (t : Fin (k + 1) → ℝ) :
    evolFin Hs (k + 1) t =
      DUHAMEL.evol (Hs (k + 1)) (t (Fin.last k)) * evolFin Hs k (fun j => t j.castSucc) := rfl

theorem evolUpTo_eq_evolFin (Hs : ℕ → Op N) (u : ℕ → ℝ) :
    ∀ k, evolUpTo Hs u k = evolFin Hs k (fun j => u (j + 1))
  | 0 => rfl
  | k + 1 => by
    rw [evolUpTo, evolFin_succ, evolUpTo_eq_evolFin Hs u k]
    simp only [Fin.val_last, Fin.val_castSucc]

theorem continuous_evolFin (Hs : ℕ → Op N) : ∀ k, Continuous (evolFin Hs k)
  | 0 => continuous_const
  | k + 1 => by
    have h1 : Continuous fun t : Fin (k + 1) → ℝ => DUHAMEL.evol (Hs (k + 1)) (t (Fin.last k)) :=
      (DUHAMEL.continuous_evol _).comp (continuous_apply _)
    have h2 : Continuous fun t : Fin (k + 1) → ℝ => evolFin Hs k (fun j => t j.castSucc) :=
      (continuous_evolFin Hs k).comp (continuous_pi fun j => continuous_apply _)
    exact (h1.mul h2).congr fun t => (evolFin_succ Hs k t).symm

theorem evolFin_mem_unitary (Hs : ℕ → Op N) :
    ∀ k, (∀ j, 1 ≤ j → j ≤ k → (Hs j).IsHermitian) → ∀ t, evolFin Hs k t ∈ unitaryGroup (Qubits N) ℂ
  | 0, _, _ => one_mem _
  | k + 1, h, t => by
    rw [evolFin_succ]
    exact mul_mem (DUHAMEL.evol_mem_unitaryGroup (h (k + 1) (by omega) le_rfl) _)
      (evolFin_mem_unitary Hs k (fun j h1 h2 => h j h1 (by omega)) _)

/-- `‖U ρ U†‖ ≤ ‖ρ‖` for `‖U‖ ≤ 1`. -/
lemma norm_conj_le {U : Op N} (hU : ‖U‖ ≤ 1) (ρ : Op N) : ‖U * ρ * Uᴴ‖ ≤ ‖ρ‖ := by
  have h0 := norm_nonneg ρ
  calc ‖U * ρ * Uᴴ‖ ≤ ‖U * ρ‖ * ‖Uᴴ‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖ρ‖) * ‖Uᴴ‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖ρ‖) * 1 := by
        rw [l2_opNorm_conjTranspose]
        gcongr
    _ = ‖ρ‖ := by ring

/-- `X ↦ Xᴴ` is continuous (item `RANDDEPHASE`'s continuous linear map). -/
lemma continuous_conjTranspose_op : Continuous fun X : Op N => Xᴴ :=
  (RANDDEPHASE.conjTransposeCLM (ι := Qubits N)).continuous

/-- A continuous bounded matrix-valued function is integrable for a finite measure. -/
lemma integrable_of_continuous_bounded {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → Op N} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)

/-! ## The law of `k` independent times on `Fin k` and Fubini -/

/-- `R_k ∘ ⋯ ∘ R_1 (ρ)` with `R_j = R_{H_j, τ_j}`. -/
def iterR (Hs : ℕ → Op N) (τ : ℕ → ℝ) (ρ : Op N) : ℕ → Op N
  | 0 => ρ
  | k + 1 => RANDDEPHASE.randEvol (Hs (k + 1)) (τ (k + 1)) (iterR Hs τ ρ k)

lemma iterR_ketbra (Hs : ℕ → Op N) (τ : ℕ → ℝ) (ψ : State N) :
    ∀ k, iterR Hs τ (ketbra ψ) k =
      RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Hs j) (τ j) ρ) ψ k
  | 0 => rfl
  | k + 1 => by
    show RANDDEPHASE.randEvol (Hs (k + 1)) (τ (k + 1)) (iterR Hs τ (ketbra ψ) k) = _
    rw [iterR_ketbra Hs τ ψ k]
    rfl

/-- The law of `k` independent times, `t j` uniform on `[0, τ (j + 1)]`. -/
def lawFin (τ : ℕ → ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun j : Fin k => SSOTIME.uniformTime (τ (j + 1))

lemma isProbabilityMeasure_lawFin {τ : ℕ → ℝ} {k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → 0 < τ j) :
    IsProbabilityMeasure (lawFin τ k) := by
  have : ∀ j : Fin k, IsProbabilityMeasure (SSOTIME.uniformTime (τ (j + 1))) := fun j =>
    SSOTIME.isProbabilityMeasure_uniformTime (h _ (by omega) (by omega))
  unfold lawFin
  infer_instance

/-- **Fubini for the iterated random evolutions**: `E_t[U ρ U†] = R_k ∘ ⋯ ∘ R_1(ρ)` for `k` independent uniform
times. -/
theorem integral_conj_evolFin (Hs : ℕ → Op N) (τ : ℕ → ℝ) (ρ : Op N) :
    ∀ k, (∀ j, 1 ≤ j → j ≤ k → (Hs j).IsHermitian ∧ 0 < τ j) →
      ∫ t, evolFin Hs k t * ρ * (evolFin Hs k t)ᴴ ∂(lawFin τ k) = iterR Hs τ ρ k
  | 0, h => by
    have := isProbabilityMeasure_lawFin (τ := τ) (k := 0) fun j h1 h2 => (h j h1 h2).2
    simp only [evolFin_zero, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, integral_const,
      probReal_univ, one_smul]
    rfl
  | k + 1, h => by
    have hk : ∀ j, 1 ≤ j → j ≤ k → (Hs j).IsHermitian ∧ 0 < τ j := fun j h1 h2 => h j h1 (by omega)
    have ih := integral_conj_evolFin Hs τ ρ k hk
    obtain ⟨hH, hτ⟩ := h (k + 1) (by omega) le_rfl
    have hprob : ∀ j : Fin (k + 1), IsProbabilityMeasure (SSOTIME.uniformTime (τ (j + 1))) := fun j =>
      SSOTIME.isProbabilityMeasure_uniformTime (h _ (by omega) (by omega)).2
    have := isProbabilityMeasure_lawFin (τ := τ) (k := k) fun j h1 h2 => (hk j h1 h2).2
    have := SSOTIME.isProbabilityMeasure_uniformTime hτ
    have hmp := measurePreserving_piFinSuccAbove
      (fun j : Fin (k + 1) => SSOTIME.uniformTime (τ (j + 1))) (Fin.last k)
    have hν : (Measure.pi fun j : Fin k => SSOTIME.uniformTime (τ (((Fin.last k).succAbove j : ℕ) + 1))) =
        lawFin τ k := by
      unfold lawFin
      congr 1
      funext j
      simp only [Fin.succAbove_last, Fin.val_castSucc]
    have hlast : SSOTIME.uniformTime (τ ((Fin.last k : ℕ) + 1)) = SSOTIME.uniformTime (τ (k + 1)) := by
      simp only [Fin.val_last]
    rw [hν, hlast] at hmp
    set E : ℝ → Op N := DUHAMEL.evol (Hs (k + 1)) with hE
    set Gk : (Fin k → ℝ) → Op N := fun t => evolFin Hs k t * ρ * (evolFin Hs k t)ᴴ with hGk
    set g : ℝ × (Fin k → ℝ) → Op N := fun p => E p.1 * Gk p.2 * (E p.1)ᴴ with hg
    have hEu : ∀ s, ‖E s‖ ≤ 1 := fun s => DUHAMEL.norm_evol_le_one hH s
    have hGcont : Continuous Gk :=
      ((continuous_evolFin Hs k).mul continuous_const).mul
        (continuous_conjTranspose_op.comp (continuous_evolFin Hs k))
    have hGbound : ∀ t, ‖Gk t‖ ≤ ‖ρ‖ := fun t =>
      norm_conj_le (FVDG.l2_opNorm_le_one_of_mem
        (evolFin_mem_unitary Hs k (fun j h1 h2 => (hk j h1 h2).1) t)) ρ
    have hGint : Integrable Gk (lawFin τ k) := integrable_of_continuous_bounded hGcont hGbound
    have hEcont : Continuous E := DUHAMEL.continuous_evol _
    have hgcont : Continuous g :=
      ((hEcont.comp continuous_fst).mul (hGcont.comp continuous_snd)).mul
        (continuous_conjTranspose_op.comp (hEcont.comp continuous_fst))
    have hgbound : ∀ p, ‖g p‖ ≤ ‖ρ‖ := fun p => (norm_conj_le (hEu p.1) _).trans (hGbound p.2)
    have hgint : Integrable g ((SSOTIME.uniformTime (τ (k + 1))).prod (lawFin τ k)) :=
      integrable_of_continuous_bounded hgcont hgbound
    have hF : ∀ t : Fin (k + 1) → ℝ, evolFin Hs (k + 1) t * ρ * (evolFin Hs (k + 1) t)ᴴ =
        g (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k) t) := by
      intro t
      have hrm : (Fin.last k).removeNth t = fun j => t j.castSucc := by
        funext j
        show t ((Fin.last k).succAbove j) = t j.castSucc
        rw [Fin.succAbove_last]
      simp only [hg, hGk, hE, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        hrm, evolFin_succ, conjTranspose_mul, Matrix.mul_assoc]
    calc ∫ t, evolFin Hs (k + 1) t * ρ * (evolFin Hs (k + 1) t)ᴴ ∂(lawFin τ (k + 1))
        = ∫ t, g (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last k) t)
            ∂(Measure.pi fun j : Fin (k + 1) => SSOTIME.uniformTime (τ (j + 1))) := by
          unfold lawFin
          exact integral_congr_ae (Filter.Eventually.of_forall hF)
      _ = ∫ p, g p ∂((SSOTIME.uniformTime (τ (k + 1))).prod (lawFin τ k)) := hmp.integral_comp' g
      _ = ∫ s, ∫ t, g (s, t) ∂(lawFin τ k) ∂(SSOTIME.uniformTime (τ (k + 1))) := integral_prod g hgint
      _ = ∫ s, E s * iterR Hs τ ρ k * (E s)ᴴ ∂(SSOTIME.uniformTime (τ (k + 1))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          have hL := (ContinuousLinearMap.mulLeftRight ℝ (Op N) (E s) (E s)ᴴ).integral_comp_comm hGint
          simp only [ContinuousLinearMap.mulLeftRight_apply] at hL
          simp only [hg]
          rw [hL, ih]
      _ = (τ (k + 1))⁻¹ • ∫ s in (0 : ℝ)..τ (k + 1),
            DUHAMEL.evol (Hs (k + 1)) s * iterR Hs τ ρ k * DUHAMEL.evol (Hs (k + 1)) (-s) := by
          rw [SSOTIME.integral_uniformTime hτ]
          congr 1
          refine intervalIntegral.integral_congr fun s _ => ?_
          simp only [hE, DUHAMEL.conjTranspose_evol hH]
      _ = iterR Hs τ ρ (k + 1) := rfl

/-! ## From SSOTIME's index set `{1, …, q}` to `Fin q` -/

/-- `Fin q ≃ {1, …, q}`, `j ↦ j + 1`. -/
def finIcc (q : ℕ) : Fin q ≃ Finset.Icc 1 q where
  toFun j := ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  invFun i := ⟨i - 1, by have := Finset.mem_Icc.1 i.2; omega⟩
  left_inv j := by ext; simp
  right_inv i := by
    ext
    have := Finset.mem_Icc.1 i.2
    simp only
    omega

namespace RMProg

variable (P : RMProg N)

lemma stepTime_piCongrLeft (t : Fin P.q → ℝ) (j : Fin P.q) :
    P.stepTime (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finIcc P.q) t) (j + 1) = t j := by
  have hmem : (j : ℕ) + 1 ∈ Finset.Icc 1 P.q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  unfold stepTime
  rw [dite_eq_left hmem]
  have he : (⟨(j : ℕ) + 1, hmem⟩ : Finset.Icc 1 P.q) = finIcc P.q j := rfl
  rw [he, MeasurableEquiv.piCongrLeft_apply_apply]

lemma runUnitary_piCongrLeft (t : Fin P.q → ℝ) :
    P.runUnitary (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finIcc P.q) t) = evolFin P.ham P.q t := by
  unfold runUnitary
  rw [evolUpTo_eq_evolFin]
  congr 1
  funext j
  exact P.stepTime_piCongrLeft t j

/-- The output as an average over the law on `Fin q`. -/
theorem output_eq_lawFin (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) :
    P.output = ∫ t, evolFin P.ham P.q t * ketbra P.init * (evolFin P.ham P.q t)ᴴ ∂(lawFin P.tmax P.q) := by
  have : ∀ i : Finset.Icc 1 P.q, IsProbabilityMeasure (SSOTIME.uniformTime (P.tmax i)) := fun i =>
    SSOTIME.isProbabilityMeasure_uniformTime (hpos i i.2)
  have hmp := measurePreserving_piCongrLeft (fun i : Finset.Icc 1 P.q => SSOTIME.uniformTime (P.tmax i))
    (finIcc P.q)
  have h := hmp.integral_comp' P.runState
  unfold output law SSOTIME.timesLaw
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  unfold runState
  rw [P.runUnitary_piCongrLeft t]

/-- Time bounds made positive off `{1, …, q}` (the law only uses `{1, …, q}`). -/
def tmaxPos : ℕ → ℝ := fun j => if j ∈ Finset.Icc 1 P.q then P.tmax j else 1

lemma tmaxPos_pos (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) (j : ℕ) : 0 < P.tmaxPos j := by
  unfold tmaxPos
  split_ifs with h
  · exact hpos j h
  · exact one_pos

lemma tmaxPos_of_mem (j : Finset.Icc 1 P.q) : P.tmaxPos j = P.tmax j := by
  unfold tmaxPos
  rw [ite_eq_left j.2]

lemma law_eq_tmaxPos : P.law = SSOTIME.timesLaw P.tmaxPos P.q := by
  unfold law SSOTIME.timesLaw
  congr 1
  funext i
  rw [P.tmaxPos_of_mem i]

/-- **The expected total evolution time** is `∑_j τ_j/2`. -/
theorem expectedTime_eq (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) :
    P.expectedTime = ∑ j ∈ Finset.Icc 1 P.q, P.tmax j / 2 := by
  unfold expectedTime runTime
  rw [P.law_eq_tmaxPos, SSOTIME.integral_sum_timesLaw _ _ (P.tmaxPos_pos hpos)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [SSOTIME.meanTime_eq (P.tmaxPos_pos hpos j)]
  unfold tmaxPos
  rw [ite_eq_left hj]

/-- The expected total time is `∑_j ⟨t^j⟩`. -/
theorem expectedTime_eq_sum_meanTime (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) :
    P.expectedTime = ∑ j ∈ Finset.Icc 1 P.q, SSOTIME.meanTime (P.tmax j) := by
  rw [P.expectedTime_eq hpos]
  exact Finset.sum_congr rfl fun j hj => (SSOTIME.meanTime_eq (hpos j hj)).symm

/-- Almost every run has `t^j ∈ [0, τ_j]` for every `j`. -/
theorem ae_mem_box (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) :
    ∀ᵐ t ∂P.law, ∀ j : Finset.Icc 1 P.q, t j ∈ Set.Icc 0 (P.tmax j) := by
  rw [P.law_eq_tmaxPos]
  filter_upwards [SSOTIME.ae_mem_box P.tmaxPos P.q (P.tmaxPos_pos hpos)] with t ht j
  rw [← P.tmaxPos_of_mem j]
  exact ht j

/-- Every run in the box evolves for a total time at most twice the expected one. -/
theorem runTime_le (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) (t : Finset.Icc 1 P.q → ℝ)
    (ht : ∀ j : Finset.Icc 1 P.q, t j ∈ Set.Icc 0 (P.tmax j)) : P.runTime t ≤ 2 * P.expectedTime := by
  have ht' : ∀ j : Finset.Icc 1 P.q, t j ∈ Set.Icc 0 (P.tmaxPos j) := fun j => by
    rw [P.tmaxPos_of_mem j]
    exact ht j
  have h := SSOTIME.sum_le_of_mem_box P.tmaxPos P.q (P.tmaxPos_pos hpos) t ht'
  rw [P.expectedTime_eq_sum_meanTime hpos]
  have e : ∑ j ∈ Finset.Icc 1 P.q, SSOTIME.meanTime (P.tmaxPos j) =
      ∑ j ∈ Finset.Icc 1 P.q, SSOTIME.meanTime (P.tmax j) :=
    Finset.sum_congr rfl fun j hj => by unfold tmaxPos; rw [ite_eq_left hj]
  rw [e] at h
  exact h

/-- Almost every run evolves for a total time at most twice the expected one. -/
theorem ae_runTime_le (hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j) :
    ∀ᵐ t ∂P.law, P.runTime t ≤ 2 * P.expectedTime := by
  filter_upwards [P.ae_mem_box hpos] with t ht
  exact P.runTime_le hpos t ht

/-- **The output equals `R_q ∘ ⋯ ∘ R_1(|ψ₀⟩⟨ψ₀|)`** (block (C)). -/
theorem output_eq_state (h : ∀ j ∈ Finset.Icc 1 P.q, (P.ham j).IsHermitian ∧ 0 < P.tmax j) :
    P.output = RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (P.ham j) (P.tmax j) ρ) P.init P.q := by
  rw [P.output_eq_lawFin fun j hj => (h j hj).2,
    integral_conj_evolFin P.ham P.tmax (ketbra P.init) P.q
      fun j h1 h2 => h j (Finset.mem_Icc.2 ⟨h1, h2⟩),
    iterR_ketbra]

end RMProg

/-- The states of the method are density operators when every map preserves them. -/
theorem isDensity_state (Hs : ℕ → Op N) (τ : ℕ → ℝ) (ψ : State N) (hψ : ‖ψ‖ = 1) (q : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 q, (Hs j).IsHermitian ∧ 0 < τ j) :
    ∀ k ≤ q, IsDensity (RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Hs j) (τ j) ρ) ψ k)
  | 0, _ => isDensity_ketbra hψ
  | k + 1, hk => by
    obtain ⟨hH, hτ⟩ := h (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk⟩)
    exact RANDDEPHASE.isDensity_randEvol hH hτ (isDensity_state Hs τ ψ hψ q h k (by omega))

/-- **The claim `ProgramFacts`**. -/
theorem programFacts : ProgramFacts := by
  intro N P h hψ
  have hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j := fun j hj => (h j hj).2
  have hout := P.output_eq_state h
  refine ⟨hout, ?_, P.expectedTime_eq hpos, P.ae_mem_box hpos, P.runTime_le hpos⟩
  rw [hout]
  exact isDensity_state P.ham P.tmax P.init hψ P.q h P.q le_rfl

end

end QCertBench.SSOQLSP
