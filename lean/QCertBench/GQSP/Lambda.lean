import QCertBench.GQSP.Program

/-!
# GQSP: a single `λ` suffices (`SingleLambda`)

MW23 (arXiv:2308.01501v2), p. 3, after Eq. (6): "we only need to specify a single `λ` since we can
absorb the other instances into the instance of `φ` before them". A local derivation:
`R(θ, φ, λ) = R(θ, φ, 0) diag(e^{iλ}, 1)`; `diag(e^{iλ}, 1) ⊗ I` commutes with `A`; and
`diag(e^{iμ}, 1) R(θ, φ, λ) = R(θ, φ + μ, λ)`.
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {k : ℕ}

lemma rotR_split (θ φ lam : ℝ) : rotR θ φ lam = rotR θ φ 0 * dg lam := by
  simp only [rotR, dg, exp_add_mul_I lam φ, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma dg_rotR (μ θ φ lam : ℝ) : dg μ * rotR θ φ lam = rotR θ (φ + μ) lam := by
  simp only [rotR, dg, exp_add_mul_I lam φ, exp_add_mul_I lam (φ + μ), exp_add_mul_I φ μ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma dg_e00 (μ : ℝ) : dg μ * !![(1 : ℂ), 0; 0, 0] = !![(1 : ℂ), 0; 0, 0] * dg μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

lemma dg_e11 (μ : ℝ) : dg μ * !![(0 : ℂ), 0; 0, 1] = !![(0 : ℂ), 0; 0, 1] * dg μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

/-- `diag(e^{iμ}, 1) ⊗ I` commutes with `A`. -/
lemma dg_signalA (μ : ℝ) (U : Op k) :
    QSP.anc (dg μ) 1 * signalA U = signalA U * QSP.anc (dg μ) 1 := by
  rw [signalA, mul_add, add_mul, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, QSP.anc_mul, dg_e00,
    dg_e11]
  simp only [one_mul, mul_one]

/-- The product of Eq. (7) with its own `λ_j` in every rotation, one factor at a time. -/
theorem gqspOpGen_succ {d : ℕ} (U : Op k) (θ φ lam : Fin (d + 2) → ℝ) :
    gqspOpGen U θ φ lam =
      QSP.anc (rotR (θ (Fin.last _)) (φ (Fin.last _)) (lam (Fin.last _))) 1 * signalA U *
        gqspOpGen U (Fin.init θ) (Fin.init φ) (Fin.init lam) := by
  simp only [gqspOpGen, List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.succ_last, Fin.rev_succ,
    Fin.succ_castSucc, mul_assoc]
  rfl

theorem gqspOpGen_zero (U : Op k) (θ φ lam : Fin 1 → ℝ) :
    gqspOpGen U θ φ lam = QSP.anc (rotR (θ 0) (φ 0) (lam 0)) 1 := by
  simp [gqspOpGen]

/-- `diag(e^{iμ}, 1) ⊗ I` on the left of (7) adds `μ` to the last `φ`. -/
theorem dg_gqspOp (μ : ℝ) (U : Op k) :
    ∀ {d : ℕ} (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
      QSP.anc (dg μ) 1 * gqspOp U θ φ lam =
        gqspOp U θ (Function.update φ (Fin.last d) (φ (Fin.last d) + μ)) lam
  | 0, θ, φ, lam => by
    rw [gqspOp_zero, gqspOp_zero, QSP.anc_mul, dg_rotR, one_mul]
    congr 3
  | d + 1, θ, φ, lam => by
    rw [gqspOp_succ, gqspOp_succ, ← mul_assoc, ← mul_assoc, QSP.anc_mul, dg_rotR, one_mul]
    have h1 : Function.update φ (Fin.last (d + 1)) (φ (Fin.last (d + 1)) + μ) (Fin.last (d + 1)) =
        φ (Fin.last (d + 1)) + μ := Function.update_self _ _ _
    have h2 : Fin.init (Function.update φ (Fin.last (d + 1)) (φ (Fin.last (d + 1)) + μ)) =
        Fin.init φ := by
      funext j
      simp only [Fin.init]
      rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    rw [h1, h2]

lemma absorb_last {d : ℕ} (φ lam : Fin (d + 1) → ℝ) : absorb φ lam (Fin.last d) = φ (Fin.last d) := by
  simp [absorb]

lemma init_absorb {d : ℕ} (φ lam : Fin (d + 2) → ℝ) :
    Fin.init (absorb φ lam) =
      Function.update (absorb (Fin.init φ) (Fin.init lam)) (Fin.last d)
        (absorb (Fin.init φ) (Fin.init lam) (Fin.last d) + lam (Fin.last (d + 1))) := by
  funext j
  by_cases hj : j = Fin.last d
  · subst hj
    rw [Function.update_self]
    simp only [Fin.init, absorb, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, dite_false,
      add_zero, Nat.lt_succ_self, dite_true]
    congr 2
  · rw [Function.update_of_ne hj]
    have hlt : (j : ℕ) < d := Fin.val_lt_last hj
    simp only [Fin.init, absorb, Fin.val_castSucc, hlt, dite_true, Nat.lt_succ_of_lt hlt]
    rfl

lemma anc_mul_one (A A' : Matrix (Fin 2) (Fin 2) ℂ) :
    QSP.anc (A * A') (1 : Op k) = QSP.anc A 1 * QSP.anc A' 1 := by
  rw [QSP.anc_mul, mul_one]

/-- **The single `λ`.** -/
theorem singleLambda : SingleLambda := by
  intro k d U
  induction d with
  | zero =>
    intro θ φ lam
    rw [gqspOpGen_zero, gqspOp_zero]
    simp [absorb]
  | succ d ih =>
    intro θ φ lam
    rw [gqspOpGen_succ, ih, rotR_split (θ (Fin.last _)) (φ (Fin.last _)) (lam (Fin.last _)),
      anc_mul_one, gqspOp_succ U θ, absorb_last, init_absorb]
    simp only [mul_assoc]
    rw [← mul_assoc (QSP.anc (dg _) 1) (signalA U), dg_signalA, mul_assoc (signalA U), dg_gqspOp]
    rfl

end

end QCertBench.GQSP
