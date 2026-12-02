import QCertBench.HHL.Statement
import QCertBench.CLOCK.Basic

/-!
# HHL: sanity checks

* **HHL-1: Lemma 3 as printed is false** (`lemma3Printed_false`): with `κ = 1`, `t₀ = 4π`,
  `λ = 1 = 1/κ` and `δ = 2π` (so `λ̃ = 1/2 = 1/κ'`, the grid point `k = 1`), the left side is `1/2`
  and the right side `π²/32`.
* **HI4: "`f(λ)² + g(λ)² = 1/2` for any `λ ≤ 1/κ`"** (Lemma 3's proof) is false (`half_false`):
  it is `1/4` (at `λ = 0`).
* **The devices exist.** A unit vector is the first column of a unitary (`exists_unitary_col`), so
  for every `T ≥ 2` there is a clock preparation `V` (`clockPrep_exists`) and for every `κ > 0`, `t₀`
  and `T` a family of flag rotations `R` (`flagRot_exists`). So the hypotheses of `ExactStep` can
  hold together for every `T ≥ 2`, `κ > 0`, `t₀ > 0` and every Hermitian `A` and unit `|b⟩`
  (`exactStep_hyps`).
* **The well-conditioned case occurs**: for `A = I`, `κ = 1` and any unit `|b⟩`, all hypotheses of
  `Postselect`'s last part hold (`postselect_hyps`).
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT

noncomputable section

/-- **Lemma 3 as printed** (`c = π²/2`, `κ' = 2κ`): `|f − f̃|² + |g − g̃|² ≤ c κ²δ²/t₀² |f² + g²|`,
with `f̃ = f(λ − δ/t₀)` and `g̃ = g(λ − δ/t₀)`. -/
def Lemma3Printed : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ t₀ : ℝ, 0 < t₀ → ∀ x δ : ℝ,
    (filterF κ x - filterF κ (x - δ / t₀)) ^ 2 + (filterG κ x - filterG κ (x - δ / t₀)) ^ 2 ≤
      Real.pi ^ 2 / 2 * κ ^ 2 * δ ^ 2 / t₀ ^ 2 * |filterF κ x ^ 2 + filterG κ x ^ 2|

lemma filter_one_one : filterF 1 1 = 1 / 2 ∧ filterG 1 1 = 0 := by
  constructor <;> simp [filterF, filterG]

lemma filter_one_half : filterF 1 (1 / 2) = 0 ∧ filterG 1 (1 / 2) = 1 / 2 := by
  have h1 : ¬ (1 / (1 : ℝ) ≤ 1 / 2) := by norm_num
  have h2 : 1 / (2 * (1 : ℝ)) ≤ 1 / 2 := by norm_num
  have h3 : ((1 : ℝ) / 2 - 1 / (2 * 1)) / (1 / 1 - 1 / (2 * 1)) = 0 := by norm_num
  constructor
  · rw [filterF, ite_eq_right h1, ite_eq_left h2, h3, mul_zero, Real.sin_zero, mul_zero]
  · rw [filterG, ite_eq_right h1, ite_eq_left h2, h3, mul_zero, Real.cos_zero, mul_one]

/-- **HHL-1.** Lemma 3 as printed is false. -/
theorem lemma3Printed_false : ¬ Lemma3Printed := by
  intro h
  have hπ := Real.pi_pos
  have key := h 1 one_pos (4 * Real.pi) (by positivity) 1 (2 * Real.pi)
  rw [show (1 : ℝ) - 2 * Real.pi / (4 * Real.pi) = 1 / 2 by field_simp; ring,
    filter_one_one.1, filter_one_one.2, filter_one_half.1, filter_one_half.2] at key
  have hrhs : Real.pi ^ 2 / 2 * 1 ^ 2 * (2 * Real.pi) ^ 2 / (4 * Real.pi) ^ 2 *
      |(1 / 2 : ℝ) ^ 2 + 0 ^ 2| = Real.pi ^ 2 / 32 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 = 1 / 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    field_simp
    ring
  rw [hrhs] at key
  have h4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  nlinarith

/-- **HI4.** "`f(λ)² + g(λ)² = 1/2` for any `λ ≤ 1/κ`" is false. -/
theorem half_false :
    ¬ ∀ κ : ℝ, 0 < κ → ∀ x, x ≤ 1 / κ → filterF κ x ^ 2 + filterG κ x ^ 2 = 1 / 2 := by
  intro h
  have key := h 1 one_pos 0 (by norm_num)
  have e1 : filterF 1 0 = 0 := by simp [filterF]
  have e2 : filterG 1 0 = 1 / 2 := by norm_num [filterG]
  rw [e1, e2] at key
  norm_num at key

/-- A unit vector of `ℂ^m` is column `i₀` of a unitary matrix. -/
theorem exists_unitary_col {m : ℕ} (i₀ : Fin m) (u : EuclideanSpace ℂ (Fin m)) (hu : ‖u‖ = 1) :
    ∃ U ∈ unitaryGroup (Fin m) ℂ, ∀ i, U i i₀ = u i := by
  have hon : Orthonormal ℂ (({i₀} : Set (Fin m)).domRestrict fun _ : Fin m => u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    change inner ℂ u u = _
    rw [ite_eq_left (Subtype.ext rfl), inner_self_eq_norm_sq_to_K, hu]
    norm_num
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun (Fin m) ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, fun i => ?_⟩
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hb i₀ (Set.mem_singleton i₀)]

/-- Step 1's device exists for every `T ≥ 2`. -/
theorem clockPrep_exists (T : ℕ) (hT : 2 ≤ T) : ∃ V, IsClockPrep T V := by
  obtain ⟨V, hV, hcol⟩ := exists_unitary_col ⟨0, by omega⟩ (CLOCK.clockState T)
    (CLOCK.normalized T hT)
  refine ⟨V, hV, fun τ i hi => ?_⟩
  rw [show i = ⟨0, by omega⟩ from Fin.ext hi, hcol]

lemma filter_sq_le (κ x : ℝ) (hκ : 0 < κ) : filterF κ x ^ 2 + filterG κ x ^ 2 ≤ 1 := by
  unfold filterF filterG
  split_ifs with h1 h2
  · have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
    have hle : 1 / (2 * κ * x) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ κ * x := by rwa [div_le_iff₀ hκ, mul_comm] at h1
      linarith
    have hge : 0 ≤ 1 / (2 * κ * x) := by positivity
    nlinarith
  · nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * ((x - 1 / (2 * κ)) / (1 / κ - 1 / (2 * κ))))]
  · norm_num

lemma norm_flagState (κ x : ℝ) (hκ : 0 < κ) : ‖flagState κ x‖ = 1 := by
  have h := filter_sq_le κ x hκ
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [flagState, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - filterF κ x ^ 2 - filterG κ x ^ 2)]
  ring

/-- Step 4's devices exist for every `κ > 0`, `t₀` and `T`. -/
theorem flagRot_exists (κ t₀ : ℝ) (hκ : 0 < κ) (T : ℕ) : ∃ R, IsFlagRot κ t₀ T R := by
  have h := fun k : Fin T =>
    exists_unitary_col (nothing : Flag) (flagState κ (lamTilde t₀ k)) (norm_flagState κ _ hκ)
  choose R hR hcol using h
  exact ⟨R, fun k => ⟨hR k, hcol k⟩⟩

/-- The hypotheses of `ExactStep` hold together. -/
theorem exactStep_hyps (T : ℕ) (hT : 2 ≤ T) (κ t₀ : ℝ) (hκ : 0 < κ) :
    ∃ V R, IsClockPrep T V ∧ IsFlagRot κ t₀ T R := by
  obtain ⟨V, hV⟩ := clockPrep_exists T hT
  obtain ⟨R, hR⟩ := flagRot_exists κ t₀ hκ T
  exact ⟨V, R, hV, hR⟩

lemma eigenvalues_one (n : ℕ) (j : Qubits n) :
    (Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvalues j = 1 := by
  have h := (Matrix.isHermitian_one : (1 : Op n).IsHermitian).mulVec_eigenvectorBasis j
  rw [one_mulVec] at h
  have hne : ((Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvectorBasis j) ≠ 0 :=
    ((Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvectorBasis.orthonormal.ne_zero j)
  by_contra hne1
  apply hne
  ext x
  have hx := congrFun h x
  simp only [Pi.smul_apply, Complex.real_smul] at hx
  have : (1 - ((Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvalues j : ℂ)) *
      ((Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvectorBasis j) x = 0 := by
    rw [sub_mul, one_mul, ← hx, sub_self]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd (by exact_mod_cast (sub_eq_zero.1 h0).symm) hne1
  · simpa using h0

/-- The hypotheses of `Postselect`'s last part hold for `A = I`, `κ = 1` and every unit `|b⟩`. -/
theorem postselect_hyps (n : ℕ) (b : State n) (hb : ‖b‖ = 1) :
    IsWellCond (Matrix.isHermitian_one : (1 : Op n).IsHermitian) 1 b ∧ IsUnit (1 : Op n).det ∧
      ‖b‖ = 1 ∧ ∀ j, (Matrix.isHermitian_one : (1 : Op n).IsHermitian).eigenvalues j ≤ 1 := by
  refine ⟨fun j hj => ?_, by simp, hb, fun j => (eigenvalues_one n j).le⟩
  rw [eigenvalues_one] at hj
  norm_num at hj

end

end QCertBench.HHL
