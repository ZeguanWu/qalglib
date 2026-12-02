import QCertBench.QLSFROMAPPROX.Statement
import QCertBench.LCUNONUNIT.Sanity
import QCertBench.QLSP.Sanity
import QCertBench.CAUCHY.SanityDefs

/-!
# QLSFROMAPPROX: sanity checks

Not part of the proof. They show that the hypotheses of the claims can hold together:

* **`Prop9`** (`prop9_hyps`): on every non-empty finite `ι` and for every `0 ≤ ε < 1/2`, `C = I`,
  `D = (1 + ε)I` and any basis vector `ψ`.
* **`Cor10`** (`cor10_hyps`): for every `K ≥ 1`, `m` with `K ≤ 2^m`, `t`, `s`, every Hermitian `A`, every
  `ε ≥ 0` and every `α_i > 0` with `∑_i α_i ≥ 1 − ε`: `Dom = ℝ`, `T_i = 1` (so `T_i(A) = I`, a block of `U_i = I`),
  `f = max(1, ∑_i α_i)`, `U` = item LCUEXACT's SELECT, `V` a unitary with `V|0⟩ = prepState m α`
  (LCUEXACT's `exists_prepare`), `P_B = I` and `|b⟩ = |0⟩`. Runs of QSearch exist for these boxes and every
  `c > 1` (item LCUNONUNIT's `Sanity.exists_run`). The size condition `0 < m + (t + s)` and `0 < ε < 1/2` are free
  parameters next to these.
* **`InvCase`** (`invCase_hyps`): for every `κ ≥ 1`, `A = I` has the QLSP promise and `|0⟩` is a unit vector.
-/

namespace QCertBench.QLSFROMAPPROX.Sanity

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.QLSFROMAPPROX Matrix

noncomputable section

/-- **The hypotheses of `Prop9` hold together**, for every `0 ≤ ε < 1/2` on every non-empty finite `ι`. -/
theorem prop9_hyps (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (C D : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι),
      C.IsHermitian ∧ IsUnit C ∧
      (∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C⁻¹ ψ‖ ≤ ‖ψ‖) ∧
      (∀ ψ : EuclideanSpace ℂ ι, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (C - D) ψ‖ ≤ ε * ‖ψ‖) ∧ ψ ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hCD : (1 : Matrix ι ι ℂ) - ((1 + ε : ℝ) : ℂ) • 1 = ((-ε : ℝ) : ℂ) • 1 := by
    rw [show ((-ε : ℝ) : ℂ) = 1 - ((1 + ε : ℝ) : ℂ) by push_cast; ring, sub_smul, one_smul]
  refine ⟨1, ((1 + ε : ℝ) : ℂ) • 1, EuclideanSpace.single i 1, isHermitian_one, isUnit_one,
    fun ψ => ?_, fun ψ => ?_, ?_⟩
  · rw [inv_one, map_one, one_apply_eq_self]
  · rw [hCD, map_smul, map_one, _root_.smul_apply, one_apply_eq_self,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hε]
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℂ ι => v i) h
    simp at h2

/-- `1(A) = I`. -/
lemma funOf_one {s : ℕ} {A : Op s} (hA : A.IsHermitian) : funOf hA (fun _ => (1 : ℂ)) = 1 :=
  CAUCHY.hermFun_one hA

/-- **The hypotheses of `Cor10` hold together**, for every `K ≥ 1`, `m` with `K ≤ 2^m`, `t`, `s`, every Hermitian
`A`, every `ε ≥ 0` and every `α_i > 0` with `∑_i α_i ≥ 1 − ε`. -/
theorem cor10_hyps {K m t s : ℕ} (hK : 1 ≤ K) (hKm : K ≤ 2 ^ m) {α : Fin K → ℝ} (hα : ∀ i, 0 < α i)
    {ε : ℝ} (hε : 0 ≤ ε) (hα1 : 1 - ε ≤ normOne α) (A : Op s) (hA : A.IsHermitian) :
    ∃ (Tf : Fin K → ℝ → ℂ) (f : ℝ → ℝ) (Dom : Set ℝ) (Us : Fin K → Op (t + s)) (PB : Op s)
      (U : Op (m + (t + s))) (V : Op m) (b : State s),
      spectrum ℝ A ⊆ Dom ∧ (∀ x ∈ Dom, 1 ≤ |f x|) ∧
      (∀ x ∈ Dom, ‖(f x : ℂ) - ∑ i, (α i : ℂ) * Tf i x‖ ≤ ε) ∧
      (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) ∧ (∀ i, IsBlockOf (Us i) (funOf hA (Tf i))) ∧
      PB ∈ unitaryGroup (Qubits s) ℂ ∧ U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ ∧
      V ∈ unitaryGroup (Qubits m) ℂ ∧ act V (ket 0) = prepState m α ∧ IsSelectOn U Us ∧
      act PB (ket 0) = b := by
  have ha0 : α ≠ 0 := fun h => (hα ⟨0, hK⟩).ne' (congrFun h _)
  obtain ⟨V, hV, hVk⟩ := exists_prepare hKm (fun i => (hα i).le) ha0
  have hn : normOne α = ∑ i, α i := Finset.sum_congr rfl fun i _ => abs_of_pos (hα i)
  refine ⟨fun _ _ => 1, fun _ => max 1 (normOne α), Set.univ, fun _ => 1, 1, select m (fun _ => 1), V,
    ket 0, Set.subset_univ _, fun x _ => ?_, fun x _ => ?_, fun _ => one_mem _, fun i => ?_, one_mem _,
    select_mem_unitaryGroup fun _ => one_mem _, hV, hVk, select_isSelectOn _, by rw [act_one]; rfl⟩
  · rw [abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_left _ _
  · have hsum : ∑ i, (α i : ℂ) * 1 = ((normOne α : ℝ) : ℂ) := by
      rw [hn, Complex.ofReal_sum]
      simp only [mul_one]
    rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (le_max_right _ _)), sub_le_iff_le_add, max_le_iff]
    constructor <;> linarith
  · rw [funOf_one hA]
    exact LCUNONUNIT.Sanity.isBlockOf_one

/-- **The hypotheses of `InvCase` hold together**, for every `κ ≥ 1`: `A = I` and `|b⟩ = |0⟩`. -/
theorem invCase_hyps {s : ℕ} {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ (A : Op s) (_ : A.IsHermitian) (b : State s), QLSP.IsQLSPMatrix κ A ∧ ‖b‖ = 1 :=
  ⟨1, isHermitian_one, ket 0, QLSP.isQLSPMatrix_one hκ, norm_ket _⟩

end

end QCertBench.QLSFROMAPPROX.Sanity
