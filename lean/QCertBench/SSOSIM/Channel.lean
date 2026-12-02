import QCertBench.SSOSIM.Statement
import QCertBench.TAYLORGATES.Main
import QCertBench.SSOQLSP.Main
import QCertBench.RANDDEPHASE.Main
import QCertBench.DIAMOND.Main
import QCertBench.MCGATE.Main

/-!
# SSOSIM: averages, partial traces and clean work (proof module)

Local derivations used by the error claim (issue SSO-22 (b)–(c)):
* `traceNorm_integral_le`: `‖∫_a^b F‖₁ ≤ ∫_a^b ‖F‖₁` for continuous `F`, from DIAMOND's duality
  `exists_unitary_hsInner_eq` (TQI (1.182));
* `traceDist_avg_le`, `isDensity_avg`: averages over a uniform time keep trace-distance bounds and density
  operators;
* `traceNorm_trB_le`, `traceDist_trB_le`: discarding the last registers (as SSOQLSP's `traceDist_trA_le`);
* `conj_kron_of_cleanImpl`, `segChan_eq`: with clean work wires, the channel `segChan` of a segment program is
  TAYLORSIM's `segChannel` of the implemented operator;
* `traceDist_iter_le`, `isDensity_iter`: iterates of a segment channel are contractive and keep states.
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## Averages over a time interval -/

section Avg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`‖∫_a^b F‖₁ ≤ ∫_a^b ‖F‖₁`** for continuous `F` and `a ≤ b`. -/
theorem traceNorm_integral_le {F : ℝ → Matrix ι ι ℂ} (hF : Continuous F) {a b : ℝ} (hab : a ≤ b) :
    traceNorm (∫ t in a..b, F t) ≤ ∫ t in a..b, traceNorm (F t) := by
  obtain ⟨S, hS, h⟩ := DIAMOND.exists_unitary_hsInner_eq (∫ t in a..b, F t)
  have hS1 : ‖S‖ ≤ 1 := DIAMOND.norm_le_one_of_isometry hS
  have hI : IntervalIntegrable F MeasureTheory.volume a b := hF.intervalIntegrable a b
  have hg : Continuous fun t => trace (Sᴴ * F t) := (continuous_const.mul hF).matrix_trace
  have e1 : HELSTROM.hsInner S (∫ t in a..b, F t) = ∫ t in a..b, trace (Sᴴ * F t) := by
    have := RANDDEPHASE.mul_integral_mul hI Sᴴ 1
    simp only [Matrix.mul_one] at this
    rw [HELSTROM.hsInner, this]
    exact RANDDEPHASE.trace_integral (F := fun t => Sᴴ * F t) ((continuous_const.mul hF).intervalIntegrable a b)
  have e2 : traceNorm (∫ t in a..b, F t) = ∫ t in a..b, (trace (Sᴴ * F t)).re := by
    have := congrArg Complex.re h
    rw [Complex.ofReal_re, e1] at this
    rw [← this]
    exact (Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable a b)).symm
  rw [e2]
  refine intervalIntegral.integral_mono_on hab
    ((Complex.continuous_re.comp hg).intervalIntegrable a b)
    ((DIAMOND.continuous_traceNorm.comp hF).intervalIntegrable a b) fun t _ => ?_
  exact (Complex.re_le_norm _).trans (DIAMOND.norm_hsInner_le_of_norm_le_one hS1)

/-- **Averages keep trace-distance bounds**: if `D(F(t), G(t)) ≤ e` for `t ∈ [0, τ]`, then the averages over
`[0, τ]` are within `e`. -/
theorem traceDist_avg_le {F G : ℝ → Matrix ι ι ℂ} (hF : Continuous F) (hG : Continuous G) {τ e : ℝ}
    (hτ : 0 < τ) (h : ∀ t ∈ Set.Icc 0 τ, traceDist (F t) (G t) ≤ e) :
    traceDist (τ⁻¹ • ∫ t in (0 : ℝ)..τ, F t) (τ⁻¹ • ∫ t in (0 : ℝ)..τ, G t) ≤ e := by
  unfold traceDist
  rw [← smul_sub, ← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    ← Complex.coe_smul, DIAMOND.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  have h1 := traceNorm_integral_le (hF.sub hG) hτ.le
  have h2 : ∫ t in (0 : ℝ)..τ, traceNorm (F t - G t) ≤ ∫ _t in (0 : ℝ)..τ, 2 * e :=
    intervalIntegral.integral_mono_on hτ.le
      ((DIAMOND.continuous_traceNorm.comp (hF.sub hG)).intervalIntegrable _ _) intervalIntegrable_const
      fun t ht => by
        have := h t ht
        unfold traceDist at this
        linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  have h3 : τ⁻¹ * traceNorm (∫ t in (0 : ℝ)..τ, (F t - G t)) ≤ τ⁻¹ * (τ * (2 * e)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hτ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at h3
  linarith

/-- `M ↦ x* M x` as a continuous linear map. -/
def quadCLM (x : ι → ℂ) : Matrix ι ι ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => star x ⬝ᵥ (M *ᵥ x)
      map_add' := fun M N => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M => by simp [Matrix.smul_mulVec, dotProduct_smul] }

/-- The interval integral of a function with values `≥ 0` in `ℂ` on `[0, τ]` is `≥ 0`. -/
lemma integral_nonneg_complex_on {g : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (h : ∀ t ∈ Set.Icc 0 τ, 0 ≤ g t) :
    0 ≤ ∫ t in (0 : ℝ)..τ, g t := by
  have e : ∫ t in (0 : ℝ)..τ, g t = ∫ t in (0 : ℝ)..τ, (((g t).re : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hτ] at ht
    exact Complex.ext (by simp) (by simp [(Complex.nonneg_iff.1 (h t ht)).2.symm])
  rw [e, intervalIntegral.integral_ofReal]
  exact Complex.zero_le_real.2
    (intervalIntegral.integral_nonneg hτ fun t ht => (Complex.nonneg_iff.1 (h t ht)).1)

/-- **Averages of states are states**: if `F(t)` is a density operator for `t ∈ [0, τ]`, so is its average. -/
theorem isDensity_avg {F : ℝ → Matrix ι ι ℂ} (hF : Continuous F) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ t ∈ Set.Icc 0 τ, IsDensity (F t)) : IsDensity (τ⁻¹ • ∫ t in (0 : ℝ)..τ, F t) := by
  have hI : IntervalIntegrable F MeasureTheory.volume 0 τ := hF.intervalIntegrable 0 τ
  have hu : Set.uIcc 0 τ = Set.Icc 0 τ := Set.uIcc_of_le hτ.le
  refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩, ?_⟩
  · rw [IsHermitian, conjTranspose_smul, star_trivial, RANDDEPHASE.conjTranspose_integral hI]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hu] at ht
    exact (h t ht).1.1
  · have e : star x ⬝ᵥ ((τ⁻¹ • ∫ t in (0 : ℝ)..τ, F t) *ᵥ x) =
        ((τ⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..τ, quadCLM x (F t) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, (quadCLM x).intervalIntegral_comp_comm hI,
        Complex.real_smul]
      rfl
    rw [e]
    refine mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hτ.le))
      (integral_nonneg_complex_on hτ.le fun t ht => ?_)
    exact (posSemidef_iff_dotProduct_mulVec.1 (h t ht).1).2 x
  · rw [trace_smul, RANDDEPHASE.trace_integral hI]
    have e : ∫ t in (0 : ℝ)..τ, trace (F t) = ∫ _t in (0 : ℝ)..τ, (1 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hu] at ht
      exact (h t ht).2
    rw [e, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

end Avg

/-! ## Discarding the last registers -/

section PartialTrace

variable {m n : ℕ}

/-- `U ⊗ 1` is unitary when `U` is. -/
lemma kron_one_mem {W : Op m} (hW : W ∈ unitaryGroup (Qubits m) ℂ) :
    kron W (1 : Op n) ∈ unitaryGroup (Qubits (m + n)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    conjTranspose_one, Matrix.one_mul, FIDELITY.mul_conjTranspose_self_of_mem hW, kron_one_one]

/-- **`‖Tr_B X‖₁ ≤ ‖X‖₁`** (as SSOQLSP's `traceNorm_trA_le`). -/
theorem traceNorm_trB_le (X : Op (m + n)) : traceNorm (trB X) ≤ traceNorm X := by
  obtain ⟨W, hW, hWX⟩ := FVDG.exists_unitary_trace_eq (trB X)
  have h := FVDG.norm_trace_mul_le (FVDG.l2_opNorm_le_one_of_mem (kron_one_mem (n := n) hW)) X
  rw [trace_kron_one_mul, hWX, Complex.norm_real,
    Real.norm_of_nonneg (HELSTROM.traceNorm_nonneg _)] at h
  exact h

lemma trB_sub (X X' : Op (m + n)) : trB (X - X') = trB X - trB X' := by
  rw [← trBₗ_apply, ← trBₗ_apply, ← trBₗ_apply, map_sub]

/-- **Discarding the last registers does not increase the trace distance.** -/
theorem traceDist_trB_le (X Y : Op (m + n)) : traceDist (trB X) (trB Y) ≤ traceDist X Y := by
  unfold traceDist
  rw [← trB_sub]
  exact div_le_div_of_nonneg_right (traceNorm_trB_le _) zero_le_two

end PartialTrace

/-! ## Clean work wires and the segment channel -/

section Clean

variable {m w : ℕ}

/-- `|x, y⟩ ↦ J`: the entries of EXACTUNIV's isometry `J : |x⟩ ↦ |x⟩|0⟩`. -/
lemma J_append_apply (x a : Qubits m) (y : Qubits w) :
    EXACTUNIV.J m w (Fin.append x y) a = if a = x ∧ y = 0 then 1 else 0 := by
  simp only [EXACTUNIV.J, Matrix.of_apply]
  have : (Fin.append x y = Fin.append a fun _ => (0 : Fin 2)) ↔ (a = x ∧ y = 0) := by
    rw [append_inj]
    exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
  simp only [this]

/-- **`X ⊗ |0⟩⟨0| = J X J†`**. -/
lemma kron_ketbra_zero_right (X : Op m) :
    kron X (ketbra (ket (0 : Qubits w))) = EXACTUNIV.J m w * X * (EXACTUNIV.J m w)ᴴ := by
  refine op_ext_append fun x x' y y' => ?_
  rw [kron_apply, ketbra_apply, ket_apply, ket_apply, mul_apply]
  simp only [conjTranspose_apply, J_append_apply, mul_apply]
  by_cases hy : y = 0 <;> by_cases hy' : y' = 0 <;>
    simp [hy, hy', Finset.sum_ite_eq']

/-- `Tr_B (J Y J†) = Y`. -/
lemma trB_J (Y : Op m) : trB (EXACTUNIV.J m w * Y * (EXACTUNIV.J m w)ᴴ) = Y := by
  rw [← kron_ketbra_zero_right, trB_kron, (isDensity_ketbra (norm_ket _)).2, one_smul]

/-- **Conjugation by a clean implementation**: if `C` implements `V` with clean work, then
`C (X ⊗ |0⟩⟨0|) C† = (V X V†) ⊗ |0⟩⟨0|` for every `X`. -/
theorem conj_kron_of_cleanImpl {G : ℕ → Type} {I : ∀ k, G k → Op k} {C : Circuit G (m + w)} {V : Op m}
    (h : MCGATE.CleanImpl I C V) (X : Op m) :
    Circuit.eval I C * kron X (ketbra (ket (0 : Qubits w))) * (Circuit.eval I C)ᴴ =
      kron (V * X * Vᴴ) (ketbra (ket (0 : Qubits w))) := by
  rw [kron_ketbra_zero_right, kron_ketbra_zero_right]
  have hJ := (MCGATE.cleanImpl_iff_J I C V).1 h
  calc Circuit.eval I C * (EXACTUNIV.J m w * X * (EXACTUNIV.J m w)ᴴ) * (Circuit.eval I C)ᴴ
      = (Circuit.eval I C * EXACTUNIV.J m w) * X * (Circuit.eval I C * EXACTUNIV.J m w)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (EXACTUNIV.J m w * V) * X * (EXACTUNIV.J m w * V)ᴴ := by rw [hJ]
    _ = EXACTUNIV.J m w * (V * X * Vᴴ) * (EXACTUNIV.J m w)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma trB_kron_ketbra_zero (Y : Op m) : trB (kron Y (ketbra (ket (0 : Qubits w)))) = Y := by
  rw [kron_ketbra_zero_right, trB_J]

end Clean

/-- **The segment channel with clean work** (TAYLORSIM's model): if the program `C` implements `eval C₀` with
clean work wires `w'`, and `C₀` implements `V` with clean work wires `w`, then `segChan (eval C)` is TAYLORSIM's
`segChannel V`: the work wires play no role. -/
theorem segChan_eq {G G' : ℕ → Type} {I : ∀ k, G k → Op k} {I' : ∀ k, G' k → Op k} {a s w w' : ℕ}
    {C : Circuit G (((a + s) + w) + w')} {C₀ : Circuit G' ((a + s) + w)} {V : Op (a + s)}
    (h₁ : MCGATE.CleanImpl I C (Circuit.eval I' C₀)) (h₂ : MCGATE.CleanImpl I' C₀ V) (σ : Op s) :
    segChan (Circuit.eval I C) σ = TAYLORSIM.segChannel V σ := by
  unfold segChan TAYLORSIM.segChannel
  rw [conj_kron_of_cleanImpl h₁, trB_kron_ketbra_zero, conj_kron_of_cleanImpl h₂, trB_kron_ketbra_zero]

/-! ## Iterated segment channels -/

section Iter

variable {m n : ℕ}

/-- **Iterates of a segment channel are contractive** in trace distance. -/
theorem traceDist_iter_le {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) (r : ℕ)
    (σ ρ : Op n) :
    traceDist ((TAYLORSIM.segChannel A)^[r] σ) ((TAYLORSIM.segChannel A)^[r] ρ) ≤ traceDist σ ρ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine le_trans ?_ ih
    unfold traceDist
    rw [TAYLORSIM.segChannel_sub]
    exact div_le_div_of_nonneg_right (TAYLORSIM.traceNorm_segChannel_le hA _) zero_le_two

/-- **Iterates of a segment channel keep states.** -/
theorem isDensity_iter {A : Op (m + n)} (hA : A ∈ unitaryGroup (Qubits (m + n)) ℂ) (r : ℕ) {σ : Op n}
    (hσ : IsDensity σ) : IsDensity ((TAYLORSIM.segChannel A)^[r] σ) := by
  induction r with
  | zero => exact hσ
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact TAYLORSIM.isDensity_segChannel hA ih

end Iter

end

end QCertBench.SSOSIM
