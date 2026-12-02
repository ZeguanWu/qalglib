import QCertBench.CIRCUIT.Main

/-!
# CIRCUIT: sanity checks (not part of the proof)

* The hypotheses of every claim in `Statement` can hold together, over the parameter ranges the
  sources cover (AGENTS.md §3 step 2.3).
* Small checks that the definitions say what the sources say.
-/

namespace QCertBench.CIRCUIT

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker ENNReal

noncomputable section

/-! ## Circuits: the hypotheses on alphabets can hold -/

/-- A one-symbol alphabet interpreted by the identity, with itself as its adjoint, satisfies the
hypotheses of `Sequential` and `Inverse`. (The elementary alphabet satisfies them too; that is
the claim `GatesUnitary`.) -/
example : ∀ (k : ℕ) (g : (fun _ : ℕ => Unit) k),
    (fun k (_ : Unit) => (1 : Op k)) k ((fun _ _ => g) k g) = ((fun k (_ : Unit) => (1 : Op k)) k g)ᴴ ∧
    (fun k (_ : Unit) => (1 : Op k)) k g ∈ unitaryGroup (Qubits k) ℂ := by
  intro k g
  exact ⟨by simp, one_mem _⟩

/-- `Controlled` has a unitary to control. -/
example (k : ℕ) : (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ := one_mem _

/-! ## Measurement: the hypotheses can hold -/

/-- `BornRule`: the one-outcome measurement `{I}` on `ℂ` and the unit vector `1`. -/
example : IsProjMeas (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) ∧ ‖(1 : ℂ)‖ = 1 := by
  refine ⟨⟨fun _ => ?_, by simp⟩, by simp⟩
  rw [isStarProjection_iff]
  exact ⟨IsIdempotentElem.one, IsSelfAdjoint.one _⟩

/-- `Postselection` and `FlagMeasurement`: for a flag of `m ≥ 1` qubits, any `0 ≤ p ≤ 1` and any
system size `k`, there are unit vectors `ψ` and `χ` with `(|a⟩⟨a| ⊗ I)χ = 0`. Here `ψ = |0⟩`
and `χ = |a'⟩|0⟩` for a flag label `a' ≠ a`. -/
example (m k : ℕ) (a : Qubits (m + 1)) :
    ∃ (ψ : State k) (χ : State (m + 1 + k)), ‖ψ‖ = 1 ∧ ‖χ‖ = 1 ∧
      measProj (Fin.castAddEmb k) a χ = 0 := by
  let a' : Qubits (m + 1) := Function.update a 0 (a 0 + 1)
  have ha' : a' ≠ a := by
    intro h
    have := congrFun h 0
    simp [a'] at this
  refine ⟨ket 0, ket (Fin.append a' 0), by simp [ket], by simp [ket], ?_⟩
  ext x
  simp only [measProj, act, ket, embed, proj]
  have hs : EuclideanSpace.single (Fin.append a' (0 : Qubits k)) (1 : ℂ) =
      WithLp.toLp 2 (Pi.single (Fin.append a' (0 : Qubits k)) 1) := by
    ext y; simp [Pi.single_apply]
  rw [hs, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  have hc : (Fin.append a' (0 : Qubits k)) ∘ Fin.castAdd k = a' := by
    funext i; simp [Fin.append_left]
  have hne : a ≠ a' := Ne.symm ha'
  simp [Matrix.single_apply, hc, hne]

/-- For `m = 0` there is no flag qubit: `|a⟩⟨a| ⊗ I` is the identity, so no unit `χ` has
`(|a⟩⟨a| ⊗ I)χ = 0`, and `Postselection` is vacuous. The sources' flags have `m ≥ 1` qubits. -/
example (k : ℕ) (a : Qubits 0) (χ : State (0 + k)) (h : measProj (Fin.castAddEmb k) a χ = 0) :
    χ = 0 := by
  have hid : embed (Fin.castAddEmb k) (proj a) = 1 := by
    ext x y
    have hw : ∀ z : Qubits (0 + k), z ∘ (Fin.castAddEmb k) = a := fun z => Subsingleton.elim _ _
    simp only [embed, proj, Matrix.of_apply, hw, Matrix.single_apply_same, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (funext fun j => h1 j fun i => Fin.elim0 i) h2
    · exact absurd (fun j _ => by rw [h2]) h1
    · rfl
  simpa [measProj, act, hid] using h

/-! ## Repeating until success: the hypotheses can hold for every `0 ≤ q ≤ 1` -/

/-- Independent runs that each succeed with probability `q`: the coordinates of an infinite
product of Bernoulli measures on `Bool`. -/
theorem bernoulli_runs (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (S : ℕ → Set (ℕ → Bool)),
      (∀ i, MeasurableSet (S i)) ∧ iIndepSet S P ∧ ∀ i, P (S i) = ENNReal.ofReal q := by
  let p : unitInterval := ⟨q, h0, h1⟩
  refine ⟨Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false p, inferInstance,
    fun i => {ω | ω i = true}, fun i => measurableSet_eq_fun (measurable_pi_apply i)
      measurable_const, ?_, fun i => ?_⟩
  · rw [iIndepSet_iff_meas_biInter fun i => measurableSet_eq_fun (measurable_pi_apply i)
      measurable_const]
    intro s
    have hs : (⋂ i ∈ s, {ω : ℕ → Bool | ω i = true}) = Set.pi (s : Set ℕ) fun _ => {true} := by
      ext ω; simp
    rw [hs, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : {ω : ℕ → Bool | ω i = true} = Set.pi ({i} : Finset ℕ) fun _ => {true} := by
      ext ω; simp
    rw [hi, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _, Finset.prod_singleton]
  · have hi : {ω : ℕ → Bool | ω i = true} = Set.pi ({i} : Finset ℕ) fun _ => {true} := by
      ext ω; simp
    show Measure.infinitePi _ {ω : ℕ → Bool | ω i = true} = _
    rw [hi, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _, Finset.prod_singleton,
      bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)]
    simp [p, ENNReal.ofReal, Real.toNNReal_of_nonneg h0, unitInterval.toNNReal]
    rfl

/-- `FlagMeasurement`: for every `0 ≤ p ≤ 1` and unit `ψ₀, ψ₁`, runs whose success has the Born
probability of flag outcome `1` exist (that probability is `p`, by the proved claim). -/
example (k : ℕ) (p : ℝ) (ψ₀ ψ₁ : State k) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hψ₀ : ‖ψ₀‖ = 1)
    (hψ₁ : ‖ψ₁‖ = 1) :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P) (S : ℕ → Set (ℕ → Bool)),
      (∀ i, MeasurableSet (S i)) ∧ iIndepSet S P ∧ ∀ i, P (S i) = ENNReal.ofReal
        (prob (measProj (Fin.castAddEmb k))
          ((Real.sqrt p : ℂ) • tensor (ket ![1]) ψ₁ + (Real.sqrt (1 - p) : ℂ) • tensor (ket ![0]) ψ₀)
          ![1]) := by
  have h := (flag_measurement_outcomes k p ψ₀ ψ₁ hp0 hp1 hψ₀ hψ₁).1
  rw [h]
  exact bernoulli_runs p hp0 hp1

/-! ## Definitions say what the sources say -/

/-- de Wolf §1.4: controlled-`U` is the block matrix `[[I, 0], [0, U]]`. With the first wire most
significant (`Register`: the label `a x` is the integer `a · 2^k + x`), the labels with control
`0` are the first `2^k` rows and columns. -/
example (k : ℕ) (U : Op k) (a b : Fin 2) (x y : Qubits k) :
    controlled U (Fin.append ![a] x) (Fin.append ![b] y) =
      if a = b then (if a = 0 then (1 : Op k) x y else U x y) else 0 := by
  rw [controlled_eq, reindex_apply, submatrix_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
  have hx : (fun i => Fin.append ![a] x (Fin.castAdd k i)) = ![a] := funext fun i => Fin.append_left _ _ _
  have hy : (fun i => Fin.append ![b] y (Fin.castAdd k i)) = ![b] := funext fun i => Fin.append_left _ _ _
  have hx' : (fun j => Fin.append ![a] x (Fin.natAdd 1 j)) = x := funext fun j => Fin.append_right _ _ _
  have hy' : (fun j => Fin.append ![b] y (Fin.natAdd 1 j)) = y := funext fun j => Fin.append_right _ _ _
  rw [hx, hy, hx', hy']
  fin_cases a <;> fin_cases b <;> simp [proj]

/-- de Wolf §4.5: `R_2 = diag(1, i)`. -/
example : (Gate.R 2).mat = op1 !![1, 0; 0, Complex.I] := by
  rw [(gate_actions).2.2.2.1 2]
  congr 2
  rw [show (2 : ℂ) * Real.pi * Complex.I / 2 ^ 2 = (Real.pi / 2 : ℂ) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- `R_1 = Z = diag(1, -1)` (de Wolf §1.4, §4.5). -/
example : (Gate.R 1).mat = op1 !![1, 0; 0, -1] := by
  have : ((2 * Real.pi / 2 ^ 1 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  simp only [Gate.R, Gate.mat, phaseMat, this, Complex.exp_pi_mul_I]

end

end QCertBench.CIRCUIT
