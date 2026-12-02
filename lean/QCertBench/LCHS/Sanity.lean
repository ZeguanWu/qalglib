import QCertBench.LCHS.Statement
import QCertBench.TORDERED.Basic

/-!
# LCHS: sanity checks of the statement (written before the freeze)

* The Cauchy weight is a probability density: `integrable_cauchyWeight`, `integral_cauchyWeight`
  (ALL23 p. 2, after Eq. (3): "`f̂(k) ≥ 0` and `∫ f̂(k) dk = 1`").
* **A constant scalar `A = a I`** (`constScalar_*`): the hypothesis of Theorem 1 holds exactly when
  `Re a ≥ 0` (for nonempty `ι`), `L = (Re a) I`, `H = (Im a) I`, and both sides of Eq. (2) are
  matrix exponentials of scalars. Eq. (2) then says `e^{−at} = ∫ e^{−i(Im a + k Re a)t}/(π(1+k²)) dk`,
  which is Eq. (3) with `x = (Re a) t`, shifted by the phase `e^{−i(Im a)t}`.
* **`L = 0`** (`lZero_*`): for `A = iH` with `H` Hermitian, `L = 0 ⪰ 0`, every `k` gives the same
  propagator `𝒯e^{−i∫H}`, and Eq. (2) holds because the weight integrates to `1`. This is a full
  check of `Theorem1` in that case, independent of the proof.
* The hypotheses of `Lemma4`, `Lemma5` and `Shift` can hold (`lemma4_hyps`, `lemma5_hyps`,
  `shift_hyps`).
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Cauchy weight -/

theorem cauchyWeight_eq (k : ℝ) : cauchyWeight k = Real.pi⁻¹ * (1 + k ^ 2)⁻¹ := by
  rw [cauchyWeight, mul_inv]

theorem cauchyWeight_pos (k : ℝ) : 0 < cauchyWeight k := by
  rw [cauchyWeight]
  positivity

theorem integrable_cauchyWeight : Integrable cauchyWeight := by
  have h := integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  refine h.congr (Eventually.of_forall fun k => ?_)
  simp [cauchyWeight_eq]

theorem integral_cauchyWeight : ∫ k, cauchyWeight k = 1 := by
  simp_rw [cauchyWeight_eq]
  rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

/-! ### The decomposition on two examples -/

omit [Fintype ι] in
theorem lPart_smul_one (a : ℂ) : lPart (a • (1 : Matrix ι ι ℂ)) = (a.re : ℂ) • 1 := by
  rw [lPart, conjTranspose_smul, conjTranspose_one, ← add_smul, smul_smul]
  congr 1
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]
  ring

omit [Fintype ι] in
theorem hPart_smul_one (a : ℂ) : hPart (a • (1 : Matrix ι ι ℂ)) = (a.im : ℂ) • 1 := by
  rw [hPart, conjTranspose_smul, conjTranspose_one, ← sub_smul, smul_smul]
  congr 1
  have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [inv_mul_eq_iff_eq_mul₀ h2]
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lPart_I_smul {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : lPart (Complex.I • M) = 0 := by
  rw [lPart, conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_I, neg_smul,
    add_neg_cancel, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem hPart_I_smul {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : hPart (Complex.I • M) = M := by
  rw [hPart, conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_I, neg_smul,
    sub_neg_eq_add, ← two_smul ℂ (Complex.I • M), smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

/-! ### A constant scalar `A = a I` -/

omit [Fintype ι] in
theorem constScalar_posSemidef_iff [Nonempty ι] (a : ℂ) :
    (lPart (a • (1 : Matrix ι ι ℂ))).PosSemidef ↔ 0 ≤ a.re := by
  rw [lPart_smul_one, smul_one_eq_diagonal]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := h.diag_nonneg (i := i)
    simpa [Complex.zero_le_real] using this
  · intro h
    exact PosSemidef.diagonal fun _ => Complex.zero_le_real.2 h

omit [Fintype ι] in
/-- The hypotheses of `Theorem1` for `A = a I` with `Re a ≥ 0`. -/
theorem constScalar_hyps (a : ℂ) (ha : 0 ≤ a.re) (T : ℝ) :
    Continuous (fun _ : ℝ => a • (1 : Matrix ι ι ℂ)) ∧
      ∀ t ∈ Icc 0 T, (lPart (a • (1 : Matrix ι ι ℂ))).PosSemidef := by
  refine ⟨continuous_const, fun _ _ => ?_⟩
  rw [lPart_smul_one, smul_one_eq_diagonal]
  exact PosSemidef.diagonal fun _ => Complex.zero_le_real.2 ha

/-- Both sides of Eq. (2) for `A = a I`: `e^{−t a I}` on the left, `e^{−it(Im a + k Re a) I}` in the
integrand on the right. -/
theorem constScalar_sides (a : ℂ) (k t : ℝ) :
    evol (fun _ => a • (1 : Matrix ι ι ℂ)) t = NormedSpace.exp ((t : ℝ) • -(a • 1)) ∧
      hamSim (fun _ => hPart (a • (1 : Matrix ι ι ℂ))) (fun _ => lPart (a • (1 : Matrix ι ι ℂ)))
          k t =
        NormedSpace.exp ((t : ℝ) •
          -(Complex.I • ((a.im : ℂ) • (1 : Matrix ι ι ℂ) + (k : ℂ) • ((a.re : ℂ) • 1)))) := by
  constructor
  · simpa [evol] using TORDERED.constantCase (ι := ι) (-(a • (1 : Matrix ι ι ℂ))) 0 t
  · rw [hamSim, hPart_smul_one, lPart_smul_one]
    simpa using TORDERED.constantCase (ι := ι)
      (-(Complex.I • ((a.im : ℂ) • (1 : Matrix ι ι ℂ) + (k : ℂ) • ((a.re : ℂ) • 1)))) 0 t

/-! ### `L = 0`: Eq. (2) holds directly -/

omit [Fintype ι] [DecidableEq ι] in
/-- For `A = iH` with `H` Hermitian, `L = 0`, so the hypothesis of `Theorem1` holds. -/
theorem lZero_hyps {H : ℝ → Matrix ι ι ℂ} (hH : Continuous H) (hherm : ∀ s, (H s).IsHermitian)
    (T : ℝ) :
    Continuous (fun s => Complex.I • H s) ∧
      ∀ t ∈ Icc 0 T, (lPart (Complex.I • H t)).PosSemidef := by
  refine ⟨by fun_prop, fun t _ => ?_⟩
  rw [lPart_I_smul (hherm t)]
  exact PosSemidef.zero

/-- **`Theorem1`'s conclusion when `L = 0`**, proved directly: every `k` gives `𝒯e^{−i∫₀ᵗH}`, and
the weight integrates to `1`. -/
theorem lZero_theorem1 {H : ℝ → Matrix ι ι ℂ} (hherm : ∀ s, (H s).IsHermitian) (t : ℝ) :
    Integrable (fun k : ℝ => cauchyWeight k •
        hamSim (fun s => hPart (Complex.I • H s)) (fun s => lPart (Complex.I • H s)) k t) ∧
      evol (fun s => Complex.I • H s) t = ∫ k : ℝ, cauchyWeight k •
        hamSim (fun s => hPart (Complex.I • H s)) (fun s => lPart (Complex.I • H s)) k t := by
  have hk : ∀ k : ℝ, hamSim (fun s => hPart (Complex.I • H s)) (fun s => lPart (Complex.I • H s))
      k t = evol (fun s => Complex.I • H s) t := by
    intro k
    simp only [hamSim, evol, hPart_I_smul (hherm _), lPart_I_smul (hherm _), smul_zero, add_zero]
  simp_rw [hk]
  refine ⟨integrable_cauchyWeight.smul_const _, ?_⟩
  rw [integral_smul_const, integral_cauchyWeight, one_smul]

/-! ### The other hypotheses -/

omit [Fintype ι] in
theorem lemma4_hyps : (0 : Matrix ι ι ℂ).IsHermitian ∧ (1 : Matrix ι ι ℂ).PosDef :=
  ⟨isHermitian_zero, PosDef.one⟩

omit [Fintype ι] in
theorem lemma5_hyps (T : ℝ) :
    Continuous (fun _ : ℝ => (0 : Matrix ι ι ℂ)) ∧ Continuous (fun _ : ℝ => (1 : Matrix ι ι ℂ)) ∧
      (∀ t ∈ Ioc 0 T, (0 : Matrix ι ι ℂ).IsHermitian ∧ (1 : Matrix ι ι ℂ).IsHermitian) ∧
      ∀ t ∈ Ioc 0 T, ((1 : Matrix ι ι ℂ) - ((1 : ℝ) : ℂ) • 1).PosSemidef := by
  refine ⟨continuous_const, continuous_const, fun _ _ => ⟨isHermitian_zero, isHermitian_one⟩,
    fun _ _ => ?_⟩
  simpa using (PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)

omit [Fintype ι] [DecidableEq ι] in
theorem shift_hyps : Continuous (fun _ : ℝ => (0 : Matrix ι ι ℂ)) := continuous_const

end QCertBench.LCHS
