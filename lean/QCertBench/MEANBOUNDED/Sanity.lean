import QCertBench.MEANBOUNDED.Statement
import QCertBench.CIRCUIT.Main
import QCertBench.AA.Main
import QCertBench.QETU.Theorem1

/-!
# MEANBOUNDED: the hypotheses can hold together (sanity)

For every register size and every parameter in the claims' ranges:
* `code_hyps`: the identity is a synthesizer for the point distribution at `0` and a value oracle for
  the constant code `0`; with a decoding whose value at `0` lies in `[0, 1]`, the values lie in
  `[0, 1]` (Theorem 3), are `≥ 0` (Lemma 4) and have variance `0 ≤ σ²` (Theorem 5).
* `runProb_dist`, `sampleProb_dist`: for unitary boxes, the laws of a run and of the sample are
  probability distributions.
* `thm3_hyps`, `lem4_hyps`, `thm5_hyps`: probability spaces carrying outcomes with any given laws
  and the independence the claims assume (products of the laws).
* `meanBounded_nonvacuous`, `meanL2_nonvacuous`, `meanVar_nonvacuous`: all hypotheses of each
  claim at once.
-/

namespace QCertBench.MEANBOUNDED.Sanity

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-! ## The code -/

/-- The point distribution at the outcome `0`. -/
def pt {a : ℕ} : Qubits a → ℝ :=
  fun ℓ => if ℓ = 0 then 1 else 0

lemma append_zero (a g : ℕ) : Fin.append (0 : Qubits a) (0 : Qubits g) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma sum_pt (a : ℕ) : ∑ ℓ : Qubits a, pt ℓ = 1 := by
  simp [pt]

theorem synth_one (a g : ℕ) : SynthWith a g 1 pt (fun _ => ket 0) := by
  refine ⟨one_mem _, fun ℓ => ?_, sum_pt a, fun _ => norm_ket 0, ?_⟩
  · unfold pt
    split_ifs <;> norm_num
  · rw [act_one, one_apply_eq_self, Finset.sum_eq_single 0]
    · simp [pt, tensor_ket, append_zero]
    · intro ℓ _ hℓ
      simp [pt, hℓ]
    · simp

theorem valueOracle_one (a b c : ℕ) : IsValueOracle a b c 1 (fun _ => 0) := by
  refine ⟨one_mem _, fun ℓ => ?_⟩
  rw [act_one, one_apply_eq_self, tensor_ket (0 : Qubits b) (0 : Qubits c), append_zero]

/-- **The code hypotheses hold for every register size.** -/
theorem code_hyps (a g b c : ℕ) (dec : Qubits b → ℝ) (h0 : 0 ≤ dec 0) (h1 : dec 0 ≤ 1) (σ : ℝ) :
    IsSynthesizer a g 1 pt ∧ IsValueOracle a b c 1 (fun _ => 0) ∧
      (∀ ℓ : Qubits a, 0 ≤ value dec (fun _ => 0) ℓ ∧ value dec (fun _ => 0) ℓ ≤ 1) ∧
      var pt (value (a := a) dec (fun _ => 0)) ≤ σ ^ 2 := by
  refine ⟨⟨_, synth_one a g⟩, valueOracle_one a b c, fun _ => ⟨h0, h1⟩, ?_⟩
  have hv : var pt (value (a := a) dec (fun _ => 0)) = 0 := by
    have hm : mean pt (value (a := a) dec (fun _ => 0)) = dec 0 := by
      simp only [mean, value]
      rw [← Finset.sum_mul, sum_pt, one_mul]
    simp only [var, hm, value, sub_self]
    simp
  rw [hv]
  positivity

/-! ## The laws of a run and of the sample -/

lemma boxes_mem {a g b c : ℕ} {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    ∀ i, boxes a g b c P Y i ∈ unitaryGroup (Qubits (size a g b c i)) ℂ := by
  intro i
  cases i
  · exact hP
  · exact hY

lemma dist_of_program {a g b c w k : ℕ} {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ)
    (Pr : CodeProgram a g b c w) (e : Fin k ↪ Fin w) :
    (∀ y, 0 ≤ prob (measProj e) (Pr.run (boxes a g b c P Y) (ket 0)) y) ∧
      ∑ y, prob (measProj e) (Pr.run (boxes a g b c P Y) (ket 0)) y = 1 := by
  have hU := QETU.program_mem (boxes a g b c P Y) (boxes_mem hP hY) Pr
  have hn : ‖Pr.run (boxes a g b c P Y) (ket 0)‖ = 1 := by
    rw [Program.run, AA.norm_act_unitary hU, norm_ket]
  exact ⟨fun y => by unfold prob; positivity,
    (born_rule (State w) (Qubits k) (measProj e) _ (isProjMeas_measProj e) hn).2.1⟩

theorem runProb_dist {a g b c : ℕ} (f : Qubits b → ℝ) (m : ℕ) {P : Op (a + g)}
    {Y : Op (a + (b + c))} (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ)
    (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    (∀ y, 0 ≤ runProb a g b c f m P Y y) ∧ ∑ y, runProb a g b c f m P Y y = 1 :=
  dist_of_program hP hY _ _

theorem sampleProb_dist {a g b c : ℕ} {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    (∀ v, 0 ≤ sampleProb a g b c P Y v) ∧ ∑ v, sampleProb a g b c P Y v = 1 :=
  dist_of_program hP hY _ _

/-! ## Probability spaces -/

/-- A finite law as a measure. -/
def law {α : Type} [Fintype α] [MeasurableSpace α] (q : α → ℝ) : Measure α :=
  ∑ y, ENNReal.ofReal (q y) • Measure.dirac y

lemma law_apply {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : α → ℝ} (hq : ∀ y, 0 ≤ q y) (y : α) : (law q).real {y} = q y := by
  have hset : law q {y} = ENNReal.ofReal (q y) := by
    rw [law, Measure.finsetSum_apply, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  rw [measureReal_def, hset, ENNReal.toReal_ofReal (hq y)]

lemma law_isProb {α : Type} [Fintype α] [MeasurableSpace α] {q : α → ℝ} (hq : ∀ y, 0 ≤ q y)
    (hs : ∑ y, q y = 1) : IsProbabilityMeasure (law q) := by
  constructor
  rw [law, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hq y, hs]
  simp

/-- Independence is kept by a measurable map that carries `μ` to `ν`. -/
lemma iIndepFun_of_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {π : Ω → Ω'} (hπ : Measurable π) (hmap : μ.map π = ν) {ι : Type}
    {β : ι → Type} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω' → β i} (mX : ∀ i, Measurable (X i))
    (h : iIndepFun X ν) : iIndepFun (fun i ω => X i (π ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hS
  have hI : (⋂ i ∈ S, (fun ω => X i (π ω)) ⁻¹' sets i) = π ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by
    ext ω
    simp
  rw [hI, ← Measure.map_apply hπ (Finset.measurableSet_biInter S fun i hi => mX i (hS i hi)), hmap,
    h S hS]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [show (fun ω => X i (π ω)) ⁻¹' sets i = π ⁻¹' (X i ⁻¹' sets i) from rfl,
    ← Measure.map_apply hπ (mX i (hS i hi)), hmap]

lemma real_preimage_of_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {π : Ω → Ω'} (hπ : Measurable π) (hmap : μ.map π = ν)
    {s : Set Ω'} (hs : MeasurableSet s) : μ.real (π ⁻¹' s) = ν.real s := by
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hπ hs, hmap]

/-- **Theorem 3's runs**: the coordinates of a product of the law `q`. -/
theorem thm3_hyps (R m : ℕ) {q : Qubits m → ℝ} (hq : ∀ y, 0 ≤ q y) (hs : ∑ y, q y = 1) :
    ∃ (Pr : Measure (Fin R → Qubits m)) (_ : IsProbabilityMeasure Pr)
      (X : Fin R → (Fin R → Qubits m) → Qubits m),
      (∀ i, Measurable (X i)) ∧ iIndepFun X Pr ∧ ∀ i y, Pr.real {ω | X i ω = y} = q y := by
  have := law_isProb hq hs
  refine ⟨Measure.pi fun _ => law q, inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i y => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · rw [show {ω : Fin R → Qubits m | ω i = y} =
        (Function.eval i : (Fin R → Qubits m) → Qubits m) ⁻¹' ({y} : Set (Qubits m)) from rfl,
      real_preimage_of_map (measurable_pi_apply i)
        (measurePreserving_eval (fun _ : Fin R => law q) i).map_eq (measurableSet_singleton y),
      law_apply hq]

/-- **Lemma 4's runs**: for each piece `j`, the coordinates of a product of the law `q j`. -/
theorem lem4_hyps (k m : ℕ) (R : Fin (k + 1) → ℕ) {q : Fin (k + 1) → Qubits m → ℝ}
    (hq : ∀ j y, 0 ≤ q j y) (hs : ∀ j, ∑ y, q j y = 1) :
    ∃ (Pr : Measure ((j : Fin (k + 1)) → Fin (R j) → Qubits m)) (_ : IsProbabilityMeasure Pr)
      (X : (j : Fin (k + 1)) → Fin (R j) → ((j : Fin (k + 1)) → Fin (R j) → Qubits m) → Qubits m),
      (∀ j i, Measurable (X j i)) ∧ (∀ j, iIndepFun (X j) Pr) ∧
        ∀ j i y, Pr.real {ω | X j i ω = y} = q j y := by
  have := fun j => law_isProb (hq j) (hs j)
  set ν : (j : Fin (k + 1)) → Measure (Fin (R j) → Qubits m) := fun j => Measure.pi fun _ => law (q j)
  have hmap : ∀ j, (Measure.pi ν).map (Function.eval j) = ν j :=
    fun j => (measurePreserving_eval ν j).map_eq
  refine ⟨Measure.pi ν, inferInstance, fun j i ω => ω j i,
    fun j i => (measurable_pi_apply i).comp (measurable_pi_apply j), fun j => ?_, fun j i y => ?_⟩
  · exact iIndepFun_of_map (measurable_pi_apply j) (hmap j) (fun i => measurable_pi_apply i)
      (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
  · rw [show {ω : (j : Fin (k + 1)) → Fin (R j) → Qubits m | ω j i = y} =
        (Function.eval j : ((j : Fin (k + 1)) → Fin (R j) → Qubits m) → Fin (R j) → Qubits m) ⁻¹'
          ((Function.eval i : (Fin (R j) → Qubits m) → Qubits m) ⁻¹' ({y} : Set (Qubits m))) from rfl,
      real_preimage_of_map (measurable_pi_apply j) (hmap j)
        (measurable_pi_apply i (measurableSet_singleton y)),
      real_preimage_of_map (measurable_pi_apply i)
        (measurePreserving_eval (fun _ : Fin (R j) => law (q j)) i).map_eq (measurableSet_singleton y),
      law_apply (hq j)]

/-- **Theorem 5's sample and runs**: the sample with the law `q₀`, independent of a product over the
executions `e`, each a product over the pieces `j` of products of the law `q e j`. -/
theorem thm5_hyps (b k m : ℕ) (R : Fin (k + 1) → ℕ) (I : Type) [Fintype I] {q₀ : Qubits b → ℝ}
    (hq₀ : ∀ v, 0 ≤ q₀ v) (hs₀ : ∑ v, q₀ v = 1) {q : I → Fin (k + 1) → Qubits m → ℝ}
    (hq : ∀ e j y, 0 ≤ q e j y) (hs : ∀ e j, ∑ y, q e j y = 1) :
    ∃ (Pr : Measure (Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m)))
      (_ : IsProbabilityMeasure Pr) (V : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) →
        Qubits b)
      (E : I → Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) →
        (j : Fin (k + 1)) → Fin (R j) → Qubits m),
      Measurable V ∧ (∀ e, Measurable (E e)) ∧ IndepFun V (fun ω e => E e ω) Pr ∧
        iIndepFun E Pr ∧ (∀ e j, iIndepFun (fun i ω => E e ω j i) Pr) ∧
        (∀ v, Pr.real {ω | V ω = v} = q₀ v) ∧
        ∀ e j i y, Pr.real {ω | E e ω j i = y} = q e j y := by
  have := law_isProb hq₀ hs₀
  have := fun e j => law_isProb (hq e j) (hs e j)
  set ν : I → Measure ((j : Fin (k + 1)) → Fin (R j) → Qubits m) :=
    fun e => Measure.pi fun j => Measure.pi fun _ => law (q e j)
  have hsnd : ((law q₀).prod (Measure.pi ν)).map Prod.snd = Measure.pi ν := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hfst : ((law q₀).prod (Measure.pi ν)).map Prod.fst = law q₀ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hE : ∀ e, ((law q₀).prod (Measure.pi ν)).map (fun ω => ω.2 e) = ν e := fun e => by
    rw [show (fun ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) => ω.2 e) = Function.eval e ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply e) measurable_snd, hsnd,
      (measurePreserving_eval ν e).map_eq]
  have hEj : ∀ e j, ((law q₀).prod (Measure.pi ν)).map (fun ω => ω.2 e j) =
      Measure.pi fun _ : Fin (R j) => law (q e j) := fun e j => by
    rw [show (fun ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) => ω.2 e j) = Function.eval j ∘ (fun ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) => ω.2 e) from rfl,
      ← Measure.map_map (measurable_pi_apply j) ((measurable_pi_apply e).comp measurable_snd), hE,
      (measurePreserving_eval _ j).map_eq]
  refine ⟨(law q₀).prod (Measure.pi ν), inferInstance, Prod.fst, fun e ω => ω.2 e, measurable_fst,
    fun e => (measurable_pi_apply e).comp measurable_snd, ?_, ?_, fun e j => ?_, fun v => ?_,
    fun e j i y => ?_⟩
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · exact iIndepFun_of_map measurable_snd hsnd (fun e => measurable_pi_apply e)
      (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
  · exact iIndepFun_of_map ((measurable_pi_apply j).comp ((measurable_pi_apply e).comp measurable_snd))
      (hEj e j) (fun i => measurable_pi_apply i)
      (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
  · rw [show {ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) | ω.1 = v} = Prod.fst ⁻¹' ({v} : Set (Qubits b)) from rfl,
      real_preimage_of_map measurable_fst hfst (measurableSet_singleton v), law_apply hq₀]
  · rw [show {ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) | ω.2 e j i = y} =
        (fun ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) => ω.2 e j) ⁻¹'
          ((Function.eval i : (Fin (R j) → Qubits m) → Qubits m) ⁻¹' ({y} : Set (Qubits m))) from rfl,
      real_preimage_of_map (π := fun ω : Qubits b × (I → (j : Fin (k + 1)) → Fin (R j) → Qubits m) => ω.2 e j)
        ((measurable_pi_apply j).comp ((measurable_pi_apply e).comp measurable_snd)) (hEj e j) (measurable_pi_apply i (measurableSet_singleton y)),
      real_preimage_of_map (measurable_pi_apply i)
        (measurePreserving_eval (fun _ : Fin (R j) => law (q e j)) i).map_eq
        (measurableSet_singleton y), law_apply (hq e j)]

/-! ## All hypotheses of each claim at once -/

/-- **Theorem 3**: for every register size, every `C₀`, `t` and `δ`, the code and the runs. -/
theorem meanBounded_nonvacuous (a g b c : ℕ) (C₀ δ : ℝ) (t : ℕ) :
    let dec : Qubits b → ℝ := fun _ => 1 / 2
    IsSynthesizer a g 1 pt ∧ IsValueOracle a b c 1 (fun _ => 0) ∧
      (∀ ℓ : Qubits a, 0 ≤ value dec (fun _ => 0) ℓ ∧ value dec (fun _ => 0) ℓ ≤ 1) ∧
      ∃ (Pr : Measure (Fin (runs C₀ δ) → Qubits (aeBits t))) (_ : IsProbabilityMeasure Pr)
        (X : Fin (runs C₀ δ) → (Fin (runs C₀ δ) → Qubits (aeBits t)) → Qubits (aeBits t)),
        (∀ i, Measurable (X i)) ∧ iIndepFun X Pr ∧
          ∀ i y, Pr.real {ω | X i ω = y} = runProb a g b c dec (aeBits t) 1 1 y := by
  intro dec
  obtain ⟨h1, h2, h3, -⟩ := code_hyps a g b c dec (by norm_num) (by norm_num) 0
  obtain ⟨hq, hs⟩ := runProb_dist (a := a) (g := g) (c := c) dec (aeBits t) (one_mem _) (one_mem _)
  exact ⟨h1, h2, h3, thm3_hyps _ _ hq hs⟩

/-- **Lemma 4**: for every register size, every `C₀`, `D` and `ε`, the code and the runs. -/
theorem meanL2_nonvacuous (a g b c : ℕ) (C₀ D ε : ℝ) :
    let dec : Qubits b → ℝ := fun _ => 1 / 2
    IsSynthesizer a g 1 pt ∧ IsValueOracle a b c 1 (fun _ => 0) ∧
      (∀ ℓ : Qubits a, 0 ≤ value dec (fun _ => 0) ℓ) ∧
      ∃ (Pr : Measure ((j : Fin (l2k ε + 1)) → Fin (l2Runs C₀ ε j) → Qubits (aeBits (l2t D ε))))
        (_ : IsProbabilityMeasure Pr)
        (X : (j : Fin (l2k ε + 1)) → Fin (l2Runs C₀ ε j) →
          ((j : Fin (l2k ε + 1)) → Fin (l2Runs C₀ ε j) → Qubits (aeBits (l2t D ε))) →
            Qubits (aeBits (l2t D ε))),
        (∀ j i, Measurable (X j i)) ∧ (∀ j, iIndepFun (X j) Pr) ∧
          ∀ j i y, Pr.real {ω | X j i ω = y} = runProb a g b c (l2Dec dec j) (aeBits (l2t D ε)) 1 1 y := by
  intro dec
  obtain ⟨h1, h2, h3, -⟩ := code_hyps a g b c dec (by norm_num) (by norm_num) 0
  exact ⟨h1, h2, fun ℓ => (h3 ℓ).1, lem4_hyps _ _ (fun j : Fin (l2k ε + 1) => l2Runs C₀ ε j)
    (fun j => (runProb_dist (a := a) (g := g) (c := c) (l2Dec dec j) _ (one_mem _) (one_mem _)).1)
    (fun j => (runProb_dist (a := a) (g := g) (c := c) (l2Dec dec j) _ (one_mem _) (one_mem _)).2)⟩

/-- **Theorem 5**: for every register size, every `C₀`, `D`, `R′`, `σ > 0` and `ε`, the code (with
variance `0 ≤ σ²`), the sample and the runs. -/
theorem meanVar_nonvacuous (a g b c : ℕ) (C₀ D σ ε : ℝ) (R' : ℕ) :
    let dec : Qubits b → ℝ := fun _ => 1 / 2
    let ε' := ε / (32 * σ)
    IsSynthesizer a g 1 pt ∧ IsValueOracle a b c 1 (fun _ => 0) ∧
      var pt (value (a := a) dec (fun _ => 0)) ≤ σ ^ 2 ∧
      ∃ (Pr : Measure (Qubits b × (Qubits b × Bool × Fin R' → (j : Fin (l2k ε' + 1)) →
          Fin (l2Runs C₀ ε' j) → Qubits (aeBits (l2t D ε')))))
        (_ : IsProbabilityMeasure Pr) (V : _ → Qubits b)
        (E : Qubits b × Bool × Fin R' → _ → (j : Fin (l2k ε' + 1)) → Fin (l2Runs C₀ ε' j) →
          Qubits (aeBits (l2t D ε'))),
        Measurable V ∧ (∀ e, Measurable (E e)) ∧ IndepFun V (fun ω e => E e ω) Pr ∧
          iIndepFun E Pr ∧ (∀ e j, iIndepFun (fun i ω => E e ω j i) Pr) ∧
          (∀ v, Pr.real {ω | V ω = v} = sampleProb a g b c 1 1 v) ∧
          ∀ y₀ s r j i y, Pr.real {ω | E (y₀, s, r) ω j i = y} =
            runProb a g b c (l2Dec (varDec dec σ y₀ s) j) (aeBits (l2t D ε')) 1 1 y := by
  intro dec ε'
  obtain ⟨h1, h2, -, h4⟩ := code_hyps a g b c dec (by norm_num) (by norm_num) σ
  obtain ⟨hq₀, hs₀⟩ := sampleProb_dist (a := a) (g := g) (b := b) (c := c) (one_mem _) (one_mem _)
  obtain ⟨Pr, hPr, V, E, hV, hE, hi, hii, hw, hl₀, hl⟩ := thm5_hyps b (l2k ε') (aeBits (l2t D ε'))
    (fun j => l2Runs C₀ ε' j) (Qubits b × Bool × Fin R') hq₀ hs₀
    (q := fun e j => runProb a g b c (l2Dec (varDec dec σ e.1 e.2.1) j) (aeBits (l2t D ε')) 1 1)
    (fun e j => (runProb_dist (a := a) (g := g) (c := c) _ _ (one_mem _) (one_mem _)).1)
    (fun e j => (runProb_dist (a := a) (g := g) (c := c) _ _ (one_mem _) (one_mem _)).2)
  exact ⟨h1, h2, h4, Pr, hPr, V, E, hV, hE, hi, hii, hw, hl₀, fun y₀ s r j i y => hl (y₀, s, r) j i y⟩

end

end QCertBench.MEANBOUNDED.Sanity
