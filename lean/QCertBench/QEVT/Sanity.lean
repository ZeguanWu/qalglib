import QCertBench.QEVT.Statement
import QCertBench.BLOCKENC.Sanity
import QCertBench.QSVT.Main

/-!
# QEVT: sanity checks

Written with the statement, before any proof module; not used by the proof.

1. **The hypotheses of `Theorem56` can hold together**, for every `a, s, d`: `P_ℜ = x^d/2` has degree
   `d` and `|P_ℜ| ≤ 1/2` on `[−1, 1]`, and the identity is a `(1, a, 0)`-block-encoding of the
   Hermitian `I`, with `‖I‖ ≤ 1` (`hyps_all`). The brief's cases: `P_ℜ = 1/4`, `x/2`, `x²/2`
   (`hyps_const`, `hyps_half_x`, `hyps_half_sq`), with the `1 × 1` Hermitian `A = 1` encoded by the
   Hadamard gate with `α = √2` (`hadamard_hyps`), and the matrices `P_ℜ(A/α)` the conclusion is about.
2. **The printed claim without `‖A‖ ≤ α` is false** (issue QEVT-1, `printed_false`).
3. **`SVFunction`.** Its hypotheses hold for every self-adjoint `A` with `Π = Π̃ = I` (`svFunction_hyps`).
   The sign for a negative eigenvalue: for the `1 × 1` matrix `A = −1/2`, the decomposition has
   `ς = 1/2`, `ψ = |0⟩`, `ψ̃ = −|0⟩`, and the odd form of `P(x) = x/2` is `−1/4 = P(A)`
   (`neg_half_isSVD`, `neg_half_svOdd`). `P(A)` as `aeval` is Mathlib's `cfc` of `z ↦ P(z)`
   (`aeval_eq_cfc`).
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSVT (IsSVD svOdd svEven polyFun)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ## 1. The hypotheses of `Theorem56` -/

/-- `x^d/2` has degree `d` and is bounded by `1/2` on `[−1, 1]`. -/
theorem half_pow_hyps (d : ℕ) :
    (C (1 / 2 : ℝ) * X ^ d).natDegree = d ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (1 / 2 : ℝ) * X ^ d).eval x| ≤ 1 / 2 := by
  refine ⟨by rw [natDegree_C_mul_X_pow d _ (by norm_num)], fun x hx => ?_⟩
  have hx' : |x| ≤ 1 := abs_le.mpr hx
  rw [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * |x| ^ d ≤ 1 / 2 * 1 := by
        gcongr
        exact pow_le_one₀ (abs_nonneg x) hx'
    _ = 1 / 2 := mul_one _

/-- The identity is a `(1, a, 0)`-block-encoding of the Hermitian `I`, and `‖I‖ ≤ 1`. -/
theorem identity_hyps (a s : ℕ) :
    IsBlockEncoding 1 a 0 (1 : Op s) (1 : Op (a + s)) ∧ (1 : Op s).IsHermitian ∧ ‖(1 : Op s)‖ ≤ 1 := by
  refine ⟨⟨one_mem _, one_pos, le_rfl, ?_⟩, isHermitian_one, by rw [CStarRing.norm_one]⟩
  rw [block_one, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-- **The hypotheses hold together for every `a, s, d`.** -/
theorem hyps_all (a s d : ℕ) :
    ∃ (P : ℝ[X]) (α ε : ℝ) (A : Op s) (U : Op (a + s)),
      P.natDegree = d ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) ∧
      IsBlockEncoding α a ε A U ∧ A.IsHermitian ∧ ‖A‖ ≤ α :=
  ⟨_, 1, 0, 1, 1, (half_pow_hyps d).1, (half_pow_hyps d).2, identity_hyps a s⟩

/-- The constant `1/4`: degree `0`, bounded by `1/2`. -/
theorem hyps_const :
    (C (1 / 4 : ℝ)).natDegree = 0 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (1 / 4 : ℝ)).eval x| ≤ 1 / 2 := by
  refine ⟨natDegree_C _, fun x _ => ?_⟩
  rw [eval_C, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num

/-- `x/2`: odd, degree `1`. -/
theorem hyps_half_x :
    (C (1 / 2 : ℝ) * X).natDegree = 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (1 / 2 : ℝ) * X).eval x| ≤ 1 / 2 := by
  simpa using half_pow_hyps 1

/-- `x²/2`: even, degree `2`. -/
theorem hyps_half_sq :
    (C (1 / 2 : ℝ) * X ^ 2).natDegree = 2 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C (1 / 2 : ℝ) * X ^ 2).eval x| ≤ 1 / 2 :=
  half_pow_hyps 2

/-- **A `1 × 1` Hermitian `A` with a genuine encoding**: the Hadamard gate is a `(√2, 1, 0)`-block-encoding
of `A = 1` (item `BLOCKENC`), and `‖A‖ = 1 ≤ √2`. -/
theorem hadamard_hyps :
    IsBlockEncoding (s := 0) (Real.sqrt 2) 1 0 1 Gate.H.mat ∧ (1 : Op 0).IsHermitian ∧
      ‖(1 : Op 0)‖ ≤ Real.sqrt 2 := by
  refine ⟨hadamard_isBlockEncoding, isHermitian_one, ?_⟩
  rw [CStarRing.norm_one]
  exact Real.one_lt_sqrt_two.le

/-- The matrices the conclusion is about, for `A = 1`, `α = √2`: `P_ℜ(A/α)` is `1/4`, `1/(2√2)` and
`1/4` for `P_ℜ = 1/4`, `x/2`, `x²/2`. -/
theorem targets :
    aeval (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 : Op 0)) (C (1 / 4 : ℝ)) = ((1 / 4 : ℝ) : ℂ) • 1 ∧
    aeval (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 : Op 0)) (C (1 / 2 : ℝ) * X) =
      ((1 / 2 : ℝ) : ℂ) • ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • 1 ∧
    aeval (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 : Op 0)) (C (1 / 2 : ℝ) * X ^ 2) =
      ((1 / 4 : ℝ) : ℂ) • 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 :=
    inv_sqrt_two_mul_self
  refine ⟨?_, ?_, ?_⟩
  · rw [aeval_C, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  · rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_mul_assoc,
      one_mul]
  · rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      smul_mul_assoc, one_mul, sq, smul_mul_smul_comm, one_mul, h2, smul_smul]
    congr 1
    push_cast
    ring

/-! ## 2. The printed claim, without `‖A‖ ≤ α`, is false (QEVT-1) -/

/-- Theorem 56 as printed, with the circuit allowed to depend on everything and without `‖A‖ ≤ α`:
for every `(α, a, ε)`-encoding `U` of a Hermitian `A`, every `δ ≥ 0` and every `P_ℜ` of degree `d` with
`|P_ℜ| ≤ 1/2` on `[−1, 1]`, some unitary is a `(1, a + 2, 4d√(ε/α) + δ)`-encoding of `P_ℜ(A/α)`. -/
def Printed : Prop :=
  ∀ (a s : ℕ) (α ε δ : ℝ) (A : Op s) (U : Op (a + s)) (P : ℝ[X]),
    IsBlockEncoding α a ε A U → A.IsHermitian → 0 ≤ δ →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) →
    ∃ V : Op (1 + (1 + a) + s),
      IsBlockEncoding 1 (1 + (1 + a)) (4 * P.natDegree * √(ε / α) + δ) (aeval ((α : ℂ)⁻¹ • A) P) V

/-- **The printed claim is false** (issue QEVT-1): `s = a = 0`, `U = I`, `α = 1`, `ε = 100`, `A = 101`,
`P_ℜ(x) = x/2`, `δ = 0`. An encoding of `P_ℜ(A) = 50.5` with error `4 · 1 · √100 = 40` would force
`50.5 ≤ 1 + 40` (`BLOCKENC.normBound`). -/
theorem printed_false : ¬ Printed := by
  intro h
  have hU : IsBlockEncoding (s := 0) 1 0 100 (((101 : ℝ) : ℂ) • (1 : Op 0)) 1 := by
    have := isBlockEncoding_one 0 0 (α := 1) (ε := 100) one_pos (by norm_num)
    norm_num at this ⊢
    exact this
  have hP := hyps_half_x
  obtain ⟨V, hV⟩ := h 0 0 1 100 0 _ 1 _ hU (by rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal])
    le_rfl hP.2
  have hbound := normBound _ _ _ _ _ _ hV
  rw [hP.1] at hbound
  have hev : aeval (((1 : ℝ) : ℂ)⁻¹ • ((101 : ℝ) : ℂ) • (1 : Op 0)) (C (1 / 2 : ℝ) * X) =
      ((101 / 2 : ℝ) : ℂ) • (1 : Op 0) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, smul_mul_assoc,
      one_mul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [hev, norm_smul, Complex.norm_real, CStarRing.norm_one, mul_one,
    Real.norm_of_nonneg (by norm_num)] at hbound
  have hs : √((100 : ℝ) / 1) = 10 := by
    rw [div_one, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at hbound
  norm_num at hbound

/-! ## 3. `SVFunction` -/

/-- The hypotheses of `SVFunction` hold for every self-adjoint `A`, with `Π = Π̃ = I`: a decomposition
exists (item `QSVT`'s `exists_svd`). -/
theorem svFunction_hyps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →L[ℂ] E) :
    ∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD 1 1 A d dt ς ψ ψt :=
  QSVT.exists_svd 1 1 A (IsStarProjection.one _) (IsStarProjection.one _) (mul_one A) (one_mul A)

/-- `P(A)` as `aeval` is Mathlib's continuous functional calculus `cfc` of `z ↦ P(z)`, for a self-adjoint
`A` (`cfc_polynomial`). -/
theorem aeval_eq_cfc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (P : ℂ[X]) :
    aeval A P = cfc (fun z : ℂ => P.eval z) A :=
  (cfc_polynomial P A).symm

/-- On one basis state, every vector is `v_0 |0⟩`. -/
theorem state0_eq (v : State 0) : v = (v 0) • ket 0 := by
  ext x
  rw [Subsingleton.elim x 0]
  simp [ket_apply]

theorem inner_ket0 (v : State 0) : ⟪(ket 0 : State 0), v⟫_ℂ = v 0 := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The decomposition of the `1 × 1` matrix `A = −1/2` on one basis state: `ς_0 = 1/2`, `ψ_0 = |0⟩`,
`ψ̃_0 = −|0⟩`, with `Π = Π̃ = I`. -/
theorem neg_half_isSVD :
    IsSVD (E := State 0) 1 1 (act ((-(1 / 2 : ℂ)) • (1 : Op 0))) 1 1
      (fun i => if i = 0 then 1 / 2 else 0) (fun _ => ket 0) (fun _ => -ket 0) := by
  have hon : Orthonormal ℂ (fun _ : Fin 1 => (ket 0 : State 0)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j, ite_eq_left rfl, inner_self_eq_norm_sq_to_K, norm_ket]
    simp
  have hon' : Orthonormal ℂ (fun _ : Fin 1 => (-ket 0 : State 0)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j, ite_eq_left rfl, inner_neg_left, inner_neg_right, neg_neg,
      inner_self_eq_norm_sq_to_K, norm_ket]
    simp
  have hspan := state0_eq
  have htop : Submodule.span ℂ (Set.range fun _ : Fin 1 => (ket 0 : State 0)) = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [hspan v]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have htop' : Submodule.span ℂ (Set.range fun _ : Fin 1 => (-ket 0 : State 0)) = ⊤ := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [hspan v, show (v 0) • (ket 0 : State 0) = (-(v 0)) • (-ket 0) by rw [neg_smul_neg]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have hrange : LinearMap.range ((1 : State 0 →L[ℂ] State 0) : State 0 →ₗ[ℂ] State 0) = ⊤ :=
    LinearMap.range_eq_top.mpr fun v => ⟨v, rfl⟩
  refine ⟨hon, by rw [htop, hrange], hon', by rw [htop', hrange], fun i => ?_, fun i j hij => ?_,
    fun i hi => ?_, ?_⟩
  · show 0 ≤ (if i = 0 then (1 / 2 : ℝ) else 0)
    split_ifs <;> norm_num
  · by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  · simp only [min_self] at hi
    simp [show i ≠ 0 by omega]
  · rw [min_self, Finset.sum_range_one]
    ext1 v
    rw [act_smul, act_one, _root_.smul_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply,
      inner_ket0, one_apply_eq_self]
    conv_lhs => rw [hspan v]
    simp only [ite_true, smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast
    ring

/-- **The sign for a negative eigenvalue**: with that decomposition, the odd form of `P(x) = x/2` is
`−1/4`, which is `P(A)` for `A = −1/2`. -/
theorem neg_half_svOdd :
    svOdd (polyFun (C (1 / 2 : ℂ) * X)) 1 1 (fun i => if i = 0 then (1 / 2 : ℝ) else 0)
        (fun _ => (ket 0 : State 0)) (fun _ => -ket 0) =
      aeval (act ((-(1 / 2 : ℂ)) • (1 : Op 0))) (C (1 / 2 : ℂ) * X) := by
  rw [QSVT.svOdd, min_self, Finset.sum_range_one, map_mul, aeval_C, aeval_X]
  ext1 v
  rw [_root_.smul_apply, InnerProductSpace.rankOne_apply, inner_ket0, mul_apply_eq_comp, act_smul,
    act_one, _root_.smul_apply, one_apply_eq_self, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
    one_apply_eq_self]
  conv_rhs => rw [state0_eq v]
  simp only [polyFun, ite_true, eval_mul, eval_C, eval_X, smul_neg, smul_smul]
  rw [← neg_smul]
  congr 1
  push_cast
  ring

end

end QCertBench.QEVT
