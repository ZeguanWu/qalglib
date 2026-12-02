import QCertBench.GQSP.Statement
import QCertBench.QSP.Block
import QCertBench.CIRCUIT.Gates

/-!
# GQSP: the polynomials of the angles and the first block column (Theorem 3, "⟹")

MW23 (arXiv:2308.01501v2) Theorem 3, the forward direction: (8) at `d = 0` and (9)–(11) for the
step. `gqspPoly d θ φ λ` is the pair `(P, Q)` built by (10)–(11); `column` says that (7) has first
block column `(P(U), Q(U))` for every `U`; `natDegree_gqspPoly` and `onCircle_gqspPoly` are
conditions 1 and 2 (the norm identity is checked on `𝕋` directly, MW23's "all operations are
unitary").
-/

namespace QCertBench.GQSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## The product, one factor at a time -/

/-- (7) for `d + 1` is `R(θ_{d+1}, φ_{d+1}, 0) A` times (7) for `d` with the first `d + 1` angles. -/
theorem gqspOp_succ {k d : ℕ} (U : Op k) (θ φ : Fin (d + 2) → ℝ) (lam : ℝ) :
    gqspOp U θ φ lam = QSP.anc (rotR (θ (Fin.last _)) (φ (Fin.last _)) 0) 1 * signalA U *
      gqspOp U (Fin.init θ) (Fin.init φ) lam := by
  simp only [gqspOp, List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.succ_last, Fin.rev_succ,
    Fin.succ_castSucc, mul_assoc]
  rfl

theorem gqspOp_zero {k : ℕ} (U : Op k) (θ φ : Fin 1 → ℝ) (lam : ℝ) :
    gqspOp U θ φ lam = QSP.anc (rotR (θ 0) (φ 0) lam) 1 := by
  simp [gqspOp]

/-! ## The polynomials (10)–(11) -/

/-- One step of (10)–(11) for the rotation matrix `R`:
`(P, Q) ↦ (R₀₀ xP + R₀₁ Q, R₁₀ xP + R₁₁ Q)`. -/
def stepPoly (R : Matrix (Fin 2) (Fin 2) ℂ) (pq : ℂ[X] × ℂ[X]) : ℂ[X] × ℂ[X] :=
  (C (R 0 0) * (X * pq.1) + C (R 0 1) * pq.2, C (R 1 0) * (X * pq.1) + C (R 1 1) * pq.2)

/-- The polynomials of the angles: (8) at `d = 0`, then (10)–(11). -/
def gqspPoly : (d : ℕ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → ℝ → ℂ[X] × ℂ[X]
  | 0, θ, φ, lam => (C (rotR (θ 0) (φ 0) lam 0 0), C (rotR (θ 0) (φ 0) lam 1 0))
  | d + 1, θ, φ, lam =>
    stepPoly (rotR (θ (Fin.last _)) (φ (Fin.last _)) 0) (gqspPoly d (Fin.init θ) (Fin.init φ) lam)

/-! ## The first block column -/

lemma tensor_add_right {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma act_aeval_C {k : ℕ} (U : Op k) (a : ℂ) (ψ : State k) : act (aeval U (C a)) ψ = a • ψ := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one, act_smul, act_one]
  rfl

lemma act_signalA_zero {k : ℕ} (U : Op k) (w : State k) :
    act (signalA U) (tensor (ket ![0]) w) = tensor (ket ![0]) (act U w) := by
  rw [signalA, act_add, ContinuousLinearMap.add_apply, QSP.act_anc_tensor, QSP.act_anc_tensor,
    act_op1_ket, act_op1_ket]
  simp [tensor_zero_left]

lemma act_signalA_one {k : ℕ} (U : Op k) (w : State k) :
    act (signalA U) (tensor (ket ![1]) w) = tensor (ket ![1]) w := by
  rw [signalA, act_add, ContinuousLinearMap.add_apply, QSP.act_anc_tensor, QSP.act_anc_tensor,
    act_op1_ket, act_op1_ket, act_one]
  simp [tensor_zero_left]

lemma act_anc_one_column {k : ℕ} (R : Matrix (Fin 2) (Fin 2) ℂ) (x y : State k) :
    act (QSP.anc R 1) (tensor (ket ![0]) x + tensor (ket ![1]) y) =
      tensor (ket ![0]) (R 0 0 • x + R 0 1 • y) + tensor (ket ![1]) (R 1 0 • x + R 1 1 • y) := by
  rw [map_add, QSP.act_anc_tensor, QSP.act_anc_tensor, act_op1_ket, act_op1_ket, act_one]
  simp only [ContinuousLinearMap.one_apply, tensor_add_left, tensor_add_right, tensor_smul_left,
    tensor_smul_right]
  abel

/-- (8): `R(θ_0, φ_0, λ)` has first block column `(R₀₀, R₁₀)`. -/
lemma column_base {k : ℕ} (U : Op k) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    FirstColumn (QSP.anc R 1) (aeval U (C (R 0 0))) (aeval U (C (R 1 0))) := by
  intro ψ
  have h := act_anc_one_column R ψ 0
  simp only [add_zero, smul_zero] at h
  have h0 : tensor (ket ![1]) (0 : State k) = 0 := by
    rw [← zero_smul ℂ (0 : State k), tensor_smul_right, zero_smul]
  rw [h0, add_zero] at h
  rw [h, act_aeval_C, act_aeval_C]

/-- (9): if `M` has first block column `(A, B)`, then `R A M` has
`(R₀₀ UA + R₀₁ B, R₁₀ UA + R₁₁ B)`. -/
lemma column_step {k : ℕ} (U : Op k) (R : Matrix (Fin 2) (Fin 2) ℂ) {M : Op (1 + k)} {A B : Op k}
    (h : FirstColumn M A B) :
    FirstColumn (QSP.anc R 1 * signalA U * M) (R 0 0 • (U * A) + R 0 1 • B)
      (R 1 0 • (U * A) + R 1 1 • B) := by
  intro ψ
  rw [act_mul, act_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, h ψ,
    map_add, act_signalA_zero, act_signalA_one, act_anc_one_column]
  simp only [act_add, act_smul, act_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]

lemma aeval_step {k : ℕ} (U : Op k) (a b : ℂ) (P Q : ℂ[X]) :
    aeval U (C a * (X * P) + C b * Q) = a • (U * aeval U P) + b • aeval U Q := by
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- **Theorem 3, "⟹", the operator identity**: (7) has first block column `(P(U), Q(U))` for the
polynomials of the angles, for every `U`. -/
theorem column {k : ℕ} (U : Op k) :
    ∀ (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
      FirstColumn (gqspOp U θ φ lam) (aeval U (gqspPoly d θ φ lam).1)
        (aeval U (gqspPoly d θ φ lam).2)
  | 0, θ, φ, lam => by
    rw [gqspOp_zero]
    exact column_base U _
  | d + 1, θ, φ, lam => by
    rw [gqspOp_succ]
    simp only [gqspPoly, stepPoly, aeval_step]
    exact column_step U _ (column U d (Fin.init θ) (Fin.init φ) lam)

/-! ## Conditions 1 and 2 -/

theorem natDegree_gqspPoly :
    ∀ (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ),
      (gqspPoly d θ φ lam).1.natDegree ≤ d ∧ (gqspPoly d θ φ lam).2.natDegree ≤ d
  | 0, θ, φ, lam => by simp [gqspPoly]
  | d + 1, θ, φ, lam => by
    obtain ⟨h1, h2⟩ := natDegree_gqspPoly d (Fin.init θ) (Fin.init φ) lam
    have hx : ∀ P : ℂ[X], P.natDegree ≤ d → (X * P).natDegree ≤ d + 1 := by
      intro P hP
      calc (X * P).natDegree ≤ X.natDegree + P.natDegree := natDegree_mul_le
        _ ≤ 1 + d := add_le_add natDegree_X_le hP
        _ = d + 1 := by ring
    have key : ∀ (a b : ℂ), (C a * (X * (gqspPoly d (Fin.init θ) (Fin.init φ) lam).1) +
        C b * (gqspPoly d (Fin.init θ) (Fin.init φ) lam).2).natDegree ≤ d + 1 := by
      intro a b
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (hx _ h1)
      · exact (natDegree_C_mul_le _ _).trans (h2.trans (Nat.le_succ d))
    exact ⟨key _ _, key _ _⟩

/-- `|ca + sb|² + |sa − cb|² = |a|² + |b|²` for real `c² + s² = 1`. -/
lemma norm_sq_rot {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (a b : ℂ) :
    ‖(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 + ‖(s : ℂ) * a - (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) * h

lemma norm_exp_mul (x : ℝ) (w : ℂ) : ‖Complex.exp ((x : ℂ) * Complex.I) * w‖ = ‖w‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem onCircle_gqspPoly :
    ∀ (d : ℕ) (θ φ : Fin (d + 1) → ℝ) (lam : ℝ), OnCircle (gqspPoly d θ φ lam).1 (gqspPoly d θ φ lam).2
  | 0, θ, φ, lam => by
    intro z _
    simp only [gqspPoly, rotR, eval_C, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    rw [norm_exp_mul, norm_exp_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  | d + 1, θ, φ, lam => by
    intro z hz
    have ih := onCircle_gqspPoly d (Fin.init θ) (Fin.init φ) lam z hz
    set P := (gqspPoly d (Fin.init θ) (Fin.init φ) lam).1
    set Q := (gqspPoly d (Fin.init θ) (Fin.init φ) lam).2
    have hP : ‖z * P.eval z‖ = ‖P.eval z‖ := by rw [norm_mul, hz, one_mul]
    simp only [gqspPoly, stepPoly, rotR, eval_add, eval_mul, eval_C, eval_X, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    have e : Complex.exp ((φ (Fin.last _) : ℂ) * Complex.I) * (Real.cos (θ (Fin.last _)) : ℂ) *
        (z * P.eval z) + Complex.exp ((φ (Fin.last _) : ℂ) * Complex.I) *
          (Real.sin (θ (Fin.last _)) : ℂ) * Q.eval z =
        Complex.exp ((φ (Fin.last _) : ℂ) * Complex.I) * ((Real.cos (θ (Fin.last _)) : ℂ) *
          (z * P.eval z) + (Real.sin (θ (Fin.last _)) : ℂ) * Q.eval z) := by ring
    have e' : (Real.sin (θ (Fin.last _)) : ℂ) * (z * P.eval z) +
        -(Real.cos (θ (Fin.last _)) : ℂ) * Q.eval z =
        (Real.sin (θ (Fin.last _)) : ℂ) * (z * P.eval z) - (Real.cos (θ (Fin.last _)) : ℂ) *
          Q.eval z := by ring
    rw [e, e', norm_exp_mul, norm_sq_rot (Real.cos_sq_add_sin_sq _), hP, ih]

end

end QCertBench.GQSP
