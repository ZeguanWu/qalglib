import QCertBench.QSP.Main
import QCertBench.QSPCHAR.Sanity

/-!
# QSP: sanity checks (not used by the proof)

1. **The definitions.**
   * `rot φ θ` is the matrix exponential `e^{-iθ/2 (σ_x cos φ + σ_y sin φ)}` (`rot_eq_exp`), and
     `R̂_φ(θ) = R̂†_{φ+π}(θ)` (`rot_eq_adjoint`), the fact the source's alternation rests on.
   * `plusEntry` is `(M₀₀ + M₀₁ + M₁₀ + M₁₁)/2` (`Achievable.plusEntry_eq`), and `⟨+|1|+⟩ = 1`
     (`plusEntry_one`).
   * `V̂(θ)` multiplies in the source's order (`qspSeq_two`), and with the phases `(π, π)` it gives
     `⟨+|V̂(θ)|+⟩ = cos θ + i sin θ` (`plusEntry_seq_pi`), an instance of Theorem 1.
2. **The hypotheses can hold, for every even `N > 0` and every `k`** (`hyps_hold`).
   * `IsTargetPhase` holds for `0` (`isTargetPhase_zero`) and for `sin` (`isTargetPhase_sin`).
   * (7) holds for `A = 1`, `C = 0`, `h = 0`, `ε = 0` (`approximates_one`), and it can fail
     (`not_approximates_two`).
   * `IsEigenDecomp` holds for `Ŵ = 1` (`isEigenDecomp_one`); by `Spectral` it holds for every
     unitary.
3. **The conclusion is not trivial.** At `ε = 0`, `h = 0` the theorem says that outcome `0` has
   probability at least one and the block is the identity on every unit vector (`exact_case`).
-/

namespace QCertBench.QSP

open Matrix QCertBench.CIRCUIT QCertBench.QSPCHAR
open scoped InnerProductSpace

noncomputable section

/-! ## 1. The definitions -/

/-- `σ_y`. -/
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

lemma exp_half_facts (φ : ℝ) :
    Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) = 1 ∧
    Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) * Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((φ : ℂ) * Complex.I)) ∧
    Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Complex.exp_add]
  · simp
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

lemma S_eq (φ : ℝ) :
    (Real.cos φ : ℂ) • σx + (Real.sin φ : ℂ) • σy =
      !![0, Complex.exp (-((φ : ℂ) * Complex.I)); Complex.exp ((φ : ℂ) * Complex.I), 0] := by
  have h1 : Complex.exp ((φ : ℂ) * Complex.I) = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-((φ : ℂ) * Complex.I)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, σy]
  all_goals ring

/-- `R̂_φ(θ) = e^{-iθ/2 (σ_x cos φ + σ_y sin φ)}`, the source's definition (p. 1). -/
theorem rot_eq_exp (φ θ : ℝ) :
    rot φ θ = NormedSpace.exp ((((-(θ / 2) : ℝ) : ℂ) * Complex.I) •
      ((Real.cos φ : ℂ) • σx + (Real.sin φ : ℂ) • σy)) := by
  obtain ⟨h1, h2, h3⟩ := exp_half_facts φ
  set p := Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) with hp
  set p' := Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) with hp'
  have h1' : p' * p = 1 := by rw [mul_comm]; exact h1
  set T : Matrix (Fin 2) (Fin 2) ℂ := !![p, p; p', -p'] with hT
  set T' : Matrix (Fin 2) (Fin 2) ℂ := !![p' / 2, p / 2; p' / 2, -(p / 2)] with hT'
  have hTT : T * T' = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT, hT', Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination h1
  have hinv : T⁻¹ = T' := Matrix.inv_eq_right_inv hTT
  have hT'T : T' * T = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT, hT', Matrix.mul_apply, Fin.sum_univ_two]
    all_goals first | linear_combination h1 | linear_combination h1' | ring
  have hunit : IsUnit T := ⟨⟨T, T', hTT, hT'T⟩, rfl⟩
  set a : ℝ := -(θ / 2) with ha
  have hconj : (((a : ℂ) * Complex.I) • ((Real.cos φ : ℂ) • σx + (Real.sin φ : ℂ) • σy)) =
      T * (((a : ℂ) * Complex.I) • σz) * T⁻¹ := by
    rw [S_eq, hinv, ← h2, ← h3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hT, hT', σz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hconj, Matrix.exp_conj _ _ hunit, ← phase_eq_exp, hinv]
  have hw : Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (-((a : ℂ) * Complex.I)) =
      2 * (Real.cos (θ / 2) : ℂ) := by
    have e1 : Complex.exp ((a : ℂ) * Complex.I) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e2 : Complex.exp (-((a : ℂ) * Complex.I)) = (Real.cos a : ℂ) - (Real.sin a : ℂ) * Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [e1, e2, ha, Real.cos_neg]
    ring
  have hw' : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I)) =
      -(2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    have e1 : Complex.exp ((a : ℂ) * Complex.I) = (Real.cos a : ℂ) + (Real.sin a : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e2 : Complex.exp (-((a : ℂ) * Complex.I)) = (Real.cos a : ℂ) - (Real.sin a : ℂ) * Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [e1, e2, ha, Real.sin_neg]
    push_cast
    ring
  have hph0 : phase a = !![Complex.exp ((a : ℂ) * Complex.I), 0; 0, Complex.exp (-((a : ℂ) * Complex.I))] := rfl
  generalize Complex.exp ((a : ℂ) * Complex.I) = w at hw hw' hph0 ⊢
  generalize Complex.exp (-((a : ℂ) * Complex.I)) = w' at hw hw' hph0 ⊢
  have hph : phase a = !![w, 0; 0, w'] := hph0
  rw [hph, hT, hT']
  have ht1 : (Real.cos (θ / 2) : ℂ) = (w + w') / 2 := by rw [hw]; ring
  have ht2 : (Real.sin (θ / 2) : ℂ) * Complex.I = -((w - w') / 2) := by
    rw [hw']
    linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_mul_I * 0
  have hf2 : Complex.exp (-((φ : ℂ) * Complex.I)) = p * p := h2.symm
  have hf3 : Complex.exp ((φ : ℂ) * Complex.I) = p' * p' := h3.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Fin.mk_zero, Fin.mk_one, mul_zero,
      add_zero, zero_add, hf2, hf3, ht1]
  · linear_combination (-(w + w') / 2) * h1
  · have : -Complex.I * (Real.sin (θ / 2) : ℂ) = (w - w') / 2 := by linear_combination -ht2
    rw [this]; ring
  · have : -Complex.I * (Real.sin (θ / 2) : ℂ) = (w - w') / 2 := by linear_combination -ht2
    rw [this]; ring
  · linear_combination (-(w + w') / 2) * h1'

/-- `R̂_φ(θ) = R̂†_{φ+π}(θ)` (the sentence after Eq. (5)). -/
theorem rot_eq_adjoint (φ θ : ℝ) : rot φ θ = (rot (φ + Real.pi) θ)ᴴ := by
  have e1 : Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((φ : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have e2 : Complex.exp (-(((φ + Real.pi : ℝ) : ℂ) * Complex.I)) =
      -Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [Complex.exp_neg, e1, Complex.exp_neg, inv_neg]
  have c1 : (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) =
      Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  have c2 : (starRingEnd ℂ) (Complex.exp (-((φ : ℂ) * Complex.I))) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rot, conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Fin.isValue, Fin.mk_zero, Fin.mk_one, e1, e2, Complex.star_def, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal, c1, c2]
  all_goals ring

lemma plusEntry_one : plusEntry 1 = 1 := by
  rw [plusEntry_eq]
  simp

/-- `V̂(θ) = R̂_{φ_2}(θ) R̂_{φ_1}(θ)` for `N = 2`: `φ 0` acts first. -/
theorem qspSeq_two (φ : Fin 2 → ℝ) (θ : ℝ) : qspSeq φ θ = rot (φ 1) θ * rot (φ 0) θ := by
  simp [qspSeq, List.ofFn_succ, Fin.rev]

/-- Theorem 1 at `N = 2`, `φ = (π, π)`: `A = cos θ`, `C = sin θ`. -/
theorem plusEntry_seq_pi (θ : ℝ) :
    plusEntry (qspSeq (fun _ : Fin 2 => Real.pi) θ) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul', mul_div_cancel₀ _ (two_ne_zero)]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero)]
  have e1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have e2 : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, e1]; norm_num
  rw [qspSeq_two, plusEntry_eq, hc, hs]
  simp only [rot, e1, e2, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, Fin.isValue]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination ((Real.sin (θ / 2) : ℂ)) ^ 2 * hI

/-! ## 2. The hypotheses can hold -/

theorem isTargetPhase_zero : IsTargetPhase fun _ => 0 := by
  refine ⟨fun _ => by simp, fun _ => rfl, fun _ _ => ?_⟩
  exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

theorem isTargetPhase_sin : IsTargetPhase Real.sin := by
  refine ⟨Real.sin_neg, Real.sin_periodic, fun θ _ => ?_⟩
  have h3 := Real.pi_gt_three
  exact ⟨by linarith [Real.neg_one_le_sin θ], by linarith [Real.sin_le_one θ]⟩

/-- The coefficients of `A = 1`. -/
def oneCoeff : ℕ → ℝ := fun k => if k = 0 then 1 else 0

lemma fourierA_one (N : ℕ) (θ : ℝ) : fourierA N oneCoeff θ = 1 := by
  rw [fourierA, Finset.sum_eq_single 0]
  · simp [oneCoeff]
  · intro b _ hb
    simp [oneCoeff, hb]
  · simp

lemma fourierC_zero' (N : ℕ) (θ : ℝ) : fourierC N (fun _ => 0) θ = 0 := by
  simp [fourierC]

theorem approximates_one (N : ℕ) : Approximates N oneCoeff (fun _ => 0) (fun _ => 0) 0 := by
  intro θ
  rw [fourierA_one, fourierC_zero']
  simp

/-- (7) can fail: `A = 2` is not within `1/2` of `1`. -/
theorem not_approximates_two (N : ℕ) :
    ¬ Approximates N (fun k => 2 * oneCoeff k) (fun _ => 0) (fun _ => 0) (1 / 2) := by
  intro h
  have h0 := h 0
  have e : fourierA N (fun k => 2 * oneCoeff k) 0 = 2 := by
    have : fourierA N (fun k => 2 * oneCoeff k) 0 = 2 * fourierA N oneCoeff 0 := by
      simp only [fourierA, Finset.mul_sum, mul_assoc]
    rw [this, fourierA_one]
    norm_num
  rw [e, fourierC_zero'] at h0
  norm_num at h0

theorem isEigenDecomp_one (k : ℕ) :
    IsEigenDecomp (1 : Op k) (EuclideanSpace.basisFun (Qubits k) ℂ) fun _ => 0 := by
  rw [IsEigenDecomp, ← SVD.sum_outer_self (EuclideanSpace.basisFun (Qubits k) ℂ)]
  simp

/-- All hypotheses of `Theorem2` hold at once, for every even `N > 0` and every `k`. -/
theorem hyps_hold (N k : ℕ) :
    IsTargetPhase (fun _ => 0) ∧ Approximates N oneCoeff (fun _ => 0) (fun _ => 0) 0 ∧
      (1 : Op k) ∈ unitaryGroup (Qubits k) ℂ ∧
      IsEigenDecomp (1 : Op k) (EuclideanSpace.basisFun (Qubits k) ℂ) fun _ => 0 :=
  ⟨isTargetPhase_zero, approximates_one N, one_mem _, isEigenDecomp_one k⟩

/-! ## 3. The conclusion is not trivial -/

/-- At `ε = 0`, `h = 0`: the block is the identity on every unit vector, and outcome `0` has
probability at least one. -/
theorem exact_case {N : ℕ} (hN : Even N) (hpos : 0 < N) {k : ℕ} {W : Op k}
    {u : OrthonormalBasis (Qubits k) ℂ (State k)} {θ : Qubits k → ℝ}
    (hW : W ∈ unitaryGroup (Qubits k) ℂ) (hdec : IsEigenDecomp W u θ) :
    ∃ φ : Fin N → ℝ, ∀ ψ : State k, ‖ψ‖ = 1 →
      act (plusBlock (hatV u θ φ)) ψ = ψ ∧
        1 ≤ prob (measProj (ancWire k)) (preMeasure (hatV u θ φ) ψ) ![0] := by
  obtain ⟨φ, hφ⟩ := theorem2 N hN hpos oneCoeff (fun _ => 0) 0
  refine ⟨φ, fun ψ hψ => ?_⟩
  obtain ⟨-, -, h⟩ := hφ (fun _ => 0) isTargetPhase_zero (approximates_one N)
  obtain ⟨-, -, h3⟩ := h k W u θ hW hdec
  obtain ⟨-, h4, h5⟩ := h3 ψ hψ
  have hid : vIdeal u θ (fun _ => 0) = 1 := by
    rw [vIdeal, ← SVD.sum_outer_self u]
    simp
  rw [hid] at h5
  norm_num at h4 h5
  refine ⟨?_, h4⟩
  have : act (plusBlock (hatV u θ φ) - 1) ψ = 0 := by
    simpa using h5
  have hsub : act (plusBlock (hatV u θ φ) - 1) ψ = act (plusBlock (hatV u θ φ)) ψ - ψ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (1 : Op k), act_add, act_smul, act_one]
    simp [sub_eq_add_neg]
  rw [hsub] at this
  exact sub_eq_zero.mp this

end

end QCertBench.QSP
