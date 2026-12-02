import QCertBench.HELSTROM.Basic
import QCertBench.FIDELITY.Basic

/-!
# DIAMOND: facts about the trace norm

Local derivations (rule 4) that the route uses, on TRACEDIST's `traceNorm`. TQI states the norm
properties of the Schatten norms in the list (1.167)–(1.177) without proof; here they come from the
duality (1.182) with a unitary, which SVD's polar decomposition gives, and HELSTROM's Hölder
inequality `norm_hsInner_le`.

* `norm_le_one_of_idem`, `norm_le_one_of_isometry`: spectral norms at most `1`;
* `exists_unitary_hsInner_eq`: (1.182) attained, `⟨S, A⟩ = ‖A‖₁` for a unitary `S`;
* `traceNorm_mul_mul_le`: `‖A R C*‖₁ ≤ ‖A‖ ‖C‖ ‖R‖₁`; `traceNorm_isometry_mul_mul`: the isometric
  invariance with two isometries;
* `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_neg`, `traceNorm_sum_le`: the trace norm is a
  norm on square matrices;
* `norm_trace_le_traceNorm`, `norm_apply_le_traceNorm`, `traceNorm_le_sum_norm`: comparisons with
  the trace and the entries;
* `continuous_traceNorm`, `isCompact_traceNorm_ball`: TQI's justification of the maximum (p. 167).
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.TRACEDIST QCertBench.HELSTROM QCertBench.FIDELITY QCertBench.SVD

noncomputable section

section Spectral

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- If `E*E` is idempotent (a projection), the spectral norm of `E` is at most `1`. -/
lemma norm_le_one_of_idem {E : Matrix m n ℂ} (h : Eᴴ * E * (Eᴴ * E) = Eᴴ * E) : ‖E‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self (Eᴴ * E)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, h] at h1
  have hP : ‖Eᴴ * E‖ ≤ 1 := by nlinarith [norm_nonneg (Eᴴ * E)]
  have h2 := l2_opNorm_conjTranspose_mul_self E
  nlinarith [norm_nonneg E]

omit [DecidableEq m] in
/-- An isometry has spectral norm at most `1`. -/
lemma norm_le_one_of_isometry {V : Matrix m n ℂ} (h : Vᴴ * V = 1) : ‖V‖ ≤ 1 :=
  norm_le_one_of_idem (by rw [h, Matrix.one_mul])

omit [DecidableEq m] [DecidableEq n] in
/-- `⟨B, A R C*⟩ = ⟨A* B C, R⟩`. -/
lemma hsInner_mul_mul (B : Matrix m m ℂ) (A C : Matrix m n ℂ) (R : Matrix n n ℂ) :
    hsInner B (A * R * Cᴴ) = hsInner (Aᴴ * B * C) R := by
  simp only [hsInner, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [trace_mul_comm Cᴴ]
  simp only [Matrix.mul_assoc]

/-- Hölder with a contraction: `|⟨B, A⟩| ≤ ‖A‖₁` when `‖B‖ ≤ 1`. -/
lemma norm_hsInner_le_of_norm_le_one {B A : Matrix m n ℂ} (hB : ‖B‖ ≤ 1) :
    ‖hsInner B A‖ ≤ traceNorm A :=
  (norm_hsInner_le B A).trans (mul_le_of_le_one_left (traceNorm_nonneg A) hB)

/-- **TQI (1.182), attained**: for a square `A` there is a unitary `S` with `⟨S, A⟩ = ‖A‖₁`, from
the polar decomposition `A = S √(A*A)`. -/
lemma exists_unitary_hsInner_eq (A : Matrix m m ℂ) :
    ∃ S : Matrix m m ℂ, Sᴴ * S = 1 ∧ hsInner S A = traceNorm A := by
  obtain ⟨S, hS, hA⟩ := exists_polar A
  refine ⟨S, conjTranspose_mul_self_of_mem hS, ?_⟩
  rw [hsInner]
  conv_lhs => rw [hA]
  rw [← Matrix.mul_assoc, conjTranspose_mul_self_of_mem hS, Matrix.one_mul,
    trace_sqrt_eq_traceNorm]

/-- `‖A‖₁ = Re ⟨S, A⟩` for some `S` with `‖S‖ ≤ 1`. -/
lemma exists_traceNorm_eq_re (A : Matrix m m ℂ) :
    ∃ S : Matrix m m ℂ, ‖S‖ ≤ 1 ∧ traceNorm A = (hsInner S A).re := by
  obtain ⟨S, hS, h⟩ := exists_unitary_hsInner_eq A
  exact ⟨S, norm_le_one_of_isometry hS, by rw [h, Complex.ofReal_re]⟩

/-- `‖A R C*‖₁ ≤ ‖A‖ ‖C‖ ‖R‖₁`, with spectral norms. -/
theorem traceNorm_mul_mul_le (A C : Matrix m n ℂ) (R : Matrix n n ℂ) :
    traceNorm (A * R * Cᴴ) ≤ ‖A‖ * ‖C‖ * traceNorm R := by
  obtain ⟨S, hS, h⟩ := exists_traceNorm_eq_re (A * R * Cᴴ)
  rw [h, hsInner_mul_mul]
  refine (Complex.re_le_norm _).trans ((norm_hsInner_le _ _).trans ?_)
  have h1 : ‖Aᴴ * S * C‖ ≤ ‖A‖ * ‖C‖ :=
    calc ‖Aᴴ * S * C‖ ≤ ‖Aᴴ * S‖ * ‖C‖ := l2_opNorm_mul _ _
      _ ≤ ‖Aᴴ‖ * ‖S‖ * ‖C‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ ‖A‖ * 1 * ‖C‖ := by rw [l2_opNorm_conjTranspose]; gcongr
      _ = ‖A‖ * ‖C‖ := by ring
  exact mul_le_mul_of_nonneg_right h1 (traceNorm_nonneg R)

/-- **The isometric invariance of the trace norm** (TQI (1.176), used in (3.263), (3.269)), with two
isometries: `‖A R C*‖₁ = ‖R‖₁` when `A*A = 1` and `C*C = 1`. -/
theorem traceNorm_isometry_mul_mul {A C : Matrix m n ℂ} (hA : Aᴴ * A = 1) (hC : Cᴴ * C = 1)
    (R : Matrix n n ℂ) : traceNorm (A * R * Cᴴ) = traceNorm R := by
  have nA := norm_le_one_of_isometry hA
  have nC := norm_le_one_of_isometry hC
  refine le_antisymm ?_ ?_
  · calc traceNorm (A * R * Cᴴ) ≤ ‖A‖ * ‖C‖ * traceNorm R := traceNorm_mul_mul_le A C R
      _ ≤ 1 * 1 * traceNorm R := by gcongr; exact traceNorm_nonneg _
      _ = traceNorm R := by ring
  · have hR : R = Aᴴ * (A * R * Cᴴ) * Cᴴᴴ := by
      rw [conjTranspose_conjTranspose]
      simp only [← Matrix.mul_assoc, hA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hC, Matrix.mul_one]
    calc traceNorm R = traceNorm (Aᴴ * (A * R * Cᴴ) * Cᴴᴴ) := by rw [← hR]
      _ ≤ ‖Aᴴ‖ * ‖Cᴴ‖ * traceNorm (A * R * Cᴴ) := traceNorm_mul_mul_le _ _ _
      _ ≤ 1 * 1 * traceNorm (A * R * Cᴴ) := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]
          gcongr; exact traceNorm_nonneg _
      _ = traceNorm (A * R * Cᴴ) := by ring

/-- The trace norm is subadditive on square matrices. -/
theorem traceNorm_add_le (A B : Matrix m m ℂ) : traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨S, hS, h⟩ := exists_traceNorm_eq_re (A + B)
  have e : hsInner S (A + B) = hsInner S A + hsInner S B := by
    simp only [hsInner, Matrix.mul_add, trace_add]
  rw [h, e, Complex.add_re]
  have h1 := (Complex.re_le_norm (hsInner S A)).trans (norm_hsInner_le_of_norm_le_one (A := A) hS)
  have h2 := (Complex.re_le_norm (hsInner S B)).trans (norm_hsInner_le_of_norm_le_one (A := B) hS)
  linarith

/-- `‖cA‖₁ = |c| ‖A‖₁` for complex `c`. -/
theorem traceNorm_smul (c : ℂ) (A : Matrix m m ℂ) : traceNorm (c • A) = ‖c‖ * traceNorm A := by
  have key : ∀ (d : ℂ) (B : Matrix m m ℂ), traceNorm (d • B) ≤ ‖d‖ * traceNorm B := by
    intro d B
    obtain ⟨S, hS, h⟩ := exists_traceNorm_eq_re (d • B)
    have e : hsInner S (d • B) = d * hsInner S B := by
      simp only [hsInner, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [h, e]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_hsInner_le_of_norm_le_one hS) (norm_nonneg d)
  refine le_antisymm (key c A) ?_
  by_cases hc : c = 0
  · subst hc
    simp [traceNorm_nonneg]
  · have h := key c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have h2 := mul_le_mul_of_nonneg_left h hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
    exact h2

/-- `‖0‖₁ = 0`. -/
theorem traceNorm_zero : traceNorm (0 : Matrix m m ℂ) = 0 := by
  simpa using traceNorm_smul (0 : ℂ) (0 : Matrix m m ℂ)

/-- `‖−A‖₁ = ‖A‖₁`. -/
theorem traceNorm_neg (A : Matrix m m ℂ) : traceNorm (-A) = traceNorm A := by
  rw [← neg_one_smul ℂ A, traceNorm_smul]
  simp

/-- `‖A − B‖₁ = ‖B − A‖₁`. -/
theorem traceNorm_sub_comm (A B : Matrix m m ℂ) : traceNorm (A - B) = traceNorm (B - A) := by
  rw [← neg_sub, traceNorm_neg]

/-- The trace norm of a finite sum is at most the sum of the trace norms. -/
theorem traceNorm_sum_le {α : Type*} (s : Finset α) (f : α → Matrix m m ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) :=
  Finset.le_sum_of_subadditive traceNorm traceNorm_zero.le traceNorm_add_le s f

/-- `|Tr A| ≤ ‖A‖₁`. -/
theorem norm_trace_le_traceNorm (A : Matrix m m ℂ) : ‖trace A‖ ≤ traceNorm A := by
  have h := norm_hsInner_le_of_norm_le_one (A := A)
    (norm_le_one_of_isometry (V := (1 : Matrix m m ℂ)) (by simp))
  simpa [hsInner] using h

/-- `|A(i, j)| ≤ ‖A‖₁`, by duality with `E_{i,j}`. -/
theorem norm_apply_le_traceNorm (A : Matrix m m ℂ) (i j : m) : ‖A i j‖ ≤ traceNorm A := by
  have hc : (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
    ext a b
    simp only [conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : i = b <;> by_cases h2 : j = a <;> simp [h1, h2]
  have hE : (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1 *
      ((Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1) =
      (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1 := by
    rw [hc, single_mul_single_same, mul_one, single_mul_single_same, mul_one]
  have h := norm_hsInner_le_of_norm_le_one (A := A) (norm_le_one_of_idem hE)
  have e : hsInner (Matrix.single i j 1) A = A i j := by
    rw [hsInner, hc]
    simp [trace, mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  rwa [e] at h

/-- `‖A‖₁ ≤ ∑_{i,j} |A(i, j)|`: with `⟨S, A⟩ = ‖A‖₁` for a unitary `S`, whose entries are at most `1`
in modulus. -/
theorem traceNorm_le_sum_norm (A : Matrix m m ℂ) : traceNorm A ≤ ∑ i, ∑ j, ‖A i j‖ := by
  obtain ⟨S, hS, h⟩ := exists_unitary_hsInner_eq A
  have hent : ∀ i j, ‖S i j‖ ≤ 1 := fun i j => by
    have h1 := congrFun (congrFun hS j) j
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h1
    have h2 : ∑ k, ‖S k j‖ ^ 2 = 1 := by
      have h1' : ∑ k, ((‖S k j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
        push_cast
        ring
      exact_mod_cast h1'
    have h3 : ‖S i j‖ ^ 2 ≤ 1 :=
      h2 ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖S k j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (S i j)]
  have e : traceNorm A = ‖hsInner S A‖ := by
    rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)]
  rw [e, hsInner, trace]
  calc ‖∑ j, diag (Sᴴ * A) j‖ ≤ ∑ j, ‖diag (Sᴴ * A) j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ i, ‖A i j‖ := Finset.sum_le_sum fun j _ => by
        rw [diag_apply, mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [conjTranspose_apply, norm_mul, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) (hent i j)
    _ = ∑ i, ∑ j, ‖A i j‖ := Finset.sum_comm

end Spectral

section Topology

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The trace norm is continuous: `|‖A‖₁ − ‖B‖₁| ≤ ‖A − B‖₁ ≤ ∑ |A(i,j) − B(i,j)|`. -/
theorem continuous_traceNorm : Continuous (traceNorm : Matrix m m ℂ → ℝ) := by
  refine continuous_iff_continuousAt.2 fun B => ?_
  have hg : Continuous fun A : Matrix m m ℂ => ∑ i, ∑ j, ‖A i j - B i j‖ :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_id.matrix_elem i j).sub continuous_const).norm
  have h0 : Filter.Tendsto (fun A : Matrix m m ℂ => ∑ i, ∑ j, ‖A i j - B i j‖) (nhds B)
      (nhds 0) := by
    simpa using hg.tendsto B
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun A => ?_) h0)
  rw [Real.dist_eq]
  have h1 := traceNorm_add_le (A - B) B
  have h2 := traceNorm_add_le (B - A) A
  rw [sub_add_cancel] at h1 h2
  rw [traceNorm_sub_comm B A] at h2
  have h3 := traceNorm_le_sum_norm (A - B)
  simp only [Matrix.sub_apply] at h3
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The trace-norm unit ball is compact: it is closed, and its entries are at most `1` in modulus. -/
theorem isCompact_traceNorm_ball : IsCompact {M : Matrix m m ℂ | traceNorm M ≤ 1} := by
  have hbox : IsCompact {M : Matrix m m ℂ | ∀ i j, ‖M i j‖ ≤ 1} := by
    have h : IsCompact (Set.univ.pi fun _ : m => Set.univ.pi fun _ : m => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have e : (Set.univ.pi fun _ : m => Set.univ.pi fun _ : m => Metric.closedBall (0 : ℂ) 1) =
        {M : m → m → ℂ | ∀ i j, ‖M i j‖ ≤ 1} := by
      ext M
      simp [Set.mem_pi, Metric.mem_closedBall]
    rw [e] at h
    exact h
  refine hbox.of_isClosed_subset (isClosed_le continuous_traceNorm continuous_const) fun M hM => ?_
  exact fun i j => (norm_apply_le_traceNorm M i j).trans hM

end Topology

end

end QCertBench.DIAMOND
