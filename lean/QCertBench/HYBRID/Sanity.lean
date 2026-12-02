import QCertBench.HYBRID.Statement

/-!
# HYBRID: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The definitions are the textbook ones.**
   * `orderedProd U K` is `U K ⋯ U 1` with `U 1` acting first (`orderedProd_succ`,
     `orderedProd_three`).
   * `‖·‖` is Mathlib's L2 operator norm, and it is LL's and de Wolf's `sup_{‖ψ‖=1} ‖Aψ‖`
     (`norm_eq_sSup_sphere`), also for rectangular matrices.
   * `ancillaIn ι a₀` maps `ψ` to `ψ ⊗ |a₀⟩` (`ancillaIn_mulVec`) and is an isometry
     (`ancillaIn_isometry`, `norm_ancillaIn_mul`).
   * `ancillaErr a₀ U V` is de Wolf's `max_ψ ‖(U|ψ⟩)|a₀⟩ − V(|ψ⟩|a₀⟩)‖`
     (`ancillaErr_eq_sSup`).
2. **The subspace form contains the plain form.** If `V` maps the ancilla-`a₀` subspace into
   itself and acts there as `W` (`V J = J W`: the ancilla starts and ends exactly in `a₀`), then
   `ancillaErr a₀ U V = ‖U − W‖` (`ancillaErr_of_preserves`).
3. **The hypotheses can hold, over the source's whole range.** For every nonempty `ι`, every
   `K` and every `ε ≥ 0` there are unitaries with `‖Uᵢ − Vᵢ‖ = min ε 2 ≤ ε` for `i = 1, …, K`
   (`prop112_hyps`; the distance of two unitaries is at most `2`). The same holds for the
   ancilla error, for every ancilla type and label (`ancillaForm_hyps`).
-/

namespace QCertBench.HYBRID

open Matrix
open scoped Matrix.Norms.L2Operator

section Definitions

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem orderedProd_zero (U : ℕ → Matrix n n ℂ) : orderedProd U 0 = 1 := rfl

theorem orderedProd_succ (U : ℕ → Matrix n n ℂ) (k : ℕ) :
    orderedProd U (k + 1) = U (k + 1) * orderedProd U k := rfl

theorem orderedProd_three (U : ℕ → Matrix n n ℂ) : orderedProd U 3 = U 3 * U 2 * U 1 := by
  simp [orderedProd, Matrix.mul_assoc]

/-- The norm is the operator norm `sup_{‖ψ‖=1} ‖Aψ‖` (LL p. 20 and §1.11; de Wolf Ch. 4
Ex. 4). -/
theorem norm_eq_sSup_sphere {m : Type*} [Fintype m] (A : Matrix m n ℂ) :
    ‖A‖ = sSup ((fun ψ => ‖toEuclideanLin A ψ‖) '' Metric.sphere (0 : EuclideanSpace ℂ n) 1) := by
  rw [Matrix.l2_opNorm_def]
  exact (ContinuousLinearMap.sSup_sphere_eq_norm _).symm

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- `J ψ = ψ ⊗ |a₀⟩`: the entry at `(j, a)` is `ψ j` if `a = a₀` and `0` otherwise. -/
theorem ancillaIn_mulVec (a₀ : α) (ψ : ι → ℂ) (j : ι) (a : α) :
    (ancillaIn ι a₀ *ᵥ ψ) (j, a) = if a = a₀ then ψ j else 0 := by
  by_cases h : a = a₀
  · subst h
    simp [ancillaIn, mulVec, dotProduct]
  · simp [ancillaIn, mulVec, dotProduct, h]

/-- `J†J = I`: `J` is an isometry. -/
theorem ancillaIn_isometry (a₀ : α) :
    ((ancillaIn ι a₀ : Matrix (ι × α) ι ℂ)ᴴ * ancillaIn ι a₀ : Matrix ι ι ℂ) = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (i, a₀)]
  · simp [ancillaIn, one_apply]
  · intro p _ hp
    simp [ancillaIn, hp]
  · simp

theorem norm_ancillaIn_mul (a₀ : α) (X : Matrix ι ι ℂ) :
    ‖(ancillaIn ι a₀ * X : Matrix (ι × α) ι ℂ)‖ = ‖X‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (ancillaIn ι a₀ * X : Matrix (ι × α) ι ℂ)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaIn ι a₀)ᴴ,
    ancillaIn_isometry, Matrix.one_mul, Matrix.l2_opNorm_conjTranspose_mul_self] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h.symm

/-- `ancillaErr` is de Wolf's `max_ψ ‖(U|ψ⟩)|a₀⟩ − V(|ψ⟩|a₀⟩)‖` over unit vectors `ψ`. -/
theorem ancillaErr_eq_sSup (a₀ : α) (U : Matrix ι ι ℂ) (V : Matrix (ι × α) (ι × α) ℂ) :
    ancillaErr a₀ U V =
      sSup ((fun ψ => ‖toEuclideanLin (ancillaIn ι a₀ * U - V * ancillaIn ι a₀ :
        Matrix (ι × α) ι ℂ) ψ‖) '' Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :=
  norm_eq_sSup_sphere _

/-- If `V` keeps the ancilla in `a₀` exactly, acting on the system as `W`, the ancilla error is
the plain operator-norm distance `‖U − W‖`. -/
theorem ancillaErr_of_preserves (a₀ : α) (U W : Matrix ι ι ℂ) (V : Matrix (ι × α) (ι × α) ℂ)
    (h : (V * ancillaIn ι a₀ : Matrix (ι × α) ι ℂ) = ancillaIn ι a₀ * W) :
    ancillaErr a₀ U V = ‖U - W‖ := by
  rw [ancillaErr, h, ← Matrix.mul_sub, norm_ancillaIn_mul]

end Definitions

section Satisfiable

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

theorem smul_one_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ)
    (hc : ‖c‖ = 1) : (c • 1 : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  have h : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc]
    simp
  rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, h, Matrix.mul_one,
    one_smul]

theorem norm_one_sub_smul_one [Nonempty ι] (c : ℂ) :
    ‖(1 - c • 1 : Matrix ι ι ℂ)‖ = ‖1 - c‖ := by
  have h : (1 - c • 1 : Matrix ι ι ℂ) = diagonal fun _ => 1 - c := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_const]

/-- For `0 ≤ δ ≤ 2`, the unit phase `c = e^{iθ}` with `θ = 2 arcsin(δ/2)` has `‖1 − c‖ = δ`. -/
theorem exists_phase (δ : ℝ) (h0 : 0 ≤ δ) (h2 : δ ≤ 2) : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖1 - c‖ = δ := by
  refine ⟨Complex.exp (Complex.I * ↑(2 * Real.arcsin (δ / 2))), ?_, ?_⟩
  · rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.arcsin (δ / 2) / 2 = Real.arcsin (δ / 2) by ring,
      Real.sin_arcsin (by linarith) (by linarith),
      show 2 * (δ / 2) = δ by ring, Real.norm_of_nonneg h0]

/-- The hypotheses of `Prop112` hold for every nonempty `ι`, every `K` and every `ε ≥ 0`, with
`‖Uᵢ − Vᵢ‖ = min ε 2` (and those of `Eq168`, which are the unitarity part). -/
theorem prop112_hyps [Nonempty ι] (K : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ U V : ℕ → Matrix ι ι ℂ,
      (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup ι ℂ) ∧
      (∀ i ∈ Finset.Icc 1 K, ‖U i - V i‖ ≤ ε) ∧
      (∀ i ∈ Finset.Icc 1 K, ‖U i - V i‖ = min ε 2) := by
  obtain ⟨c, hc, hδ⟩ := exists_phase (min ε 2) (le_min hε (by norm_num)) (min_le_right _ _)
  refine ⟨fun _ => 1, fun _ => c • 1, fun _ _ => ⟨one_mem _, smul_one_mem_unitaryGroup c hc⟩,
    fun _ _ => ?_, fun _ _ => ?_⟩
  · rw [norm_one_sub_smul_one, hδ]
    exact min_le_left _ _
  · rw [norm_one_sub_smul_one, hδ]

/-- The hypotheses of `AncillaForm` hold for every nonempty `ι`, every ancilla type and label,
every `K` and every `ε ≥ 0`, with ancilla error `min ε 2` at every step. -/
theorem ancillaForm_hyps [Nonempty ι] (a₀ : α) (K : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ (U : ℕ → Matrix ι ι ℂ) (V : ℕ → Matrix (ι × α) (ι × α) ℂ),
      (∀ i ∈ Finset.Icc 1 K, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup (ι × α) ℂ) ∧
      (∀ i ∈ Finset.Icc 1 K, ancillaErr a₀ (U i) (V i) = min ε 2) := by
  obtain ⟨c, hc, hδ⟩ := exists_phase (min ε 2) (le_min hε (by norm_num)) (min_le_right _ _)
  refine ⟨fun _ => 1, fun _ => c • 1, fun _ _ => ⟨one_mem _, smul_one_mem_unitaryGroup c hc⟩,
    fun _ _ => ?_⟩
  have h : ((c • 1 : Matrix (ι × α) (ι × α) ℂ) * ancillaIn ι a₀ : Matrix (ι × α) ι ℂ) =
      ancillaIn ι a₀ * (c • 1 : Matrix ι ι ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [ancillaErr_of_preserves a₀ 1 (c • 1) _ h, norm_one_sub_smul_one, hδ]

end Satisfiable

end QCertBench.HYBRID
