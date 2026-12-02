import QCertBench.HYBRID.Basic

/-!
# HYBRID: the telescoping bound (LL Eqs. (1.67)–(1.68)) and its ancilla form

LL's telescoping series (1.67), corrected (see `ITEM.md`, source issue 1), is
`U_K ⋯ U₁ − V_K ⋯ V₁ = ∑_{i=1}^K U_K ⋯ U_{i+1} (Uᵢ − Vᵢ) V_{i−1} ⋯ V₁`.
It is proved here by induction on `K`: the step from `K` to `K + 1` is
`U_{K+1} P − V_{K+1} Q = U_{K+1} (P − Q) + (U_{K+1} − V_{K+1}) Q`, which splits off the term with
`i = K + 1`. Each term is bounded by `‖Uᵢ − Vᵢ‖`, since the outer products have norm at most `1`
(`Matrix.l2_opNorm_mul` and `norm_le_one_of_mem_unitaryGroup`). This gives (1.68).

The ancilla form uses the same telescoping with the embedding `J = ancillaIn ι a₀`:
`J U_K ⋯ U₁ − V_K ⋯ V₁ J = ∑_{i=1}^K V_K ⋯ V_{i+1} (J Uᵢ − Vᵢ J) U_{i−1} ⋯ U₁`, whose step is
`J U P − V Q J = (J U − V J) P + V (J P − Q J)`.
-/

namespace QCertBench.HYBRID

open Matrix
open scoped Matrix.Norms.L2Operator

variable (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- LL Eq. (1.68), first inequality. -/
theorem eq168 : Eq168 ι := by
  intro K U V hUV
  induction K with
  | zero => simp [orderedProd]
  | succ k ih =>
    have hk : ∀ i ∈ Finset.Icc 1 k, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup ι ℂ :=
      fun i hi => hUV i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi)
    have hU : ‖U (k + 1)‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup (hUV (k + 1) (by simp)).1
    have hQ : ‖orderedProd V k‖ ≤ 1 :=
      norm_orderedProd_le_one V k fun i hi => (hk i hi).2
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc ‖orderedProd U (k + 1) - orderedProd V (k + 1)‖
        = ‖U (k + 1) * (orderedProd U k - orderedProd V k) +
            (U (k + 1) - V (k + 1)) * orderedProd V k‖ := by
          simp only [orderedProd, Matrix.mul_sub, Matrix.sub_mul]
          congr 1
          abel
      _ ≤ ‖U (k + 1)‖ * ‖orderedProd U k - orderedProd V k‖ +
            ‖U (k + 1) - V (k + 1)‖ * ‖orderedProd V k‖ :=
          (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
      _ ≤ 1 * ∑ i ∈ Finset.Icc 1 k, ‖U i - V i‖ + ‖U (k + 1) - V (k + 1)‖ * 1 :=
          add_le_add (mul_le_mul hU (ih hk) (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
      _ = ∑ i ∈ Finset.Icc 1 k, ‖U i - V i‖ + ‖U (k + 1) - V (k + 1)‖ := by ring

/-- LL Proposition 1.12, from (1.68) and `∑_{i=1}^K ‖Uᵢ − Vᵢ‖ ≤ Kε`. -/
theorem prop112 : Prop112 ι := by
  intro K U V ε hUV hε
  calc ‖orderedProd U K - orderedProd V K‖ ≤ ∑ i ∈ Finset.Icc 1 K, ‖U i - V i‖ :=
        eq168 ι K U V hUV
    _ ≤ ∑ _i ∈ Finset.Icc 1 K, ε := Finset.sum_le_sum hε
    _ = K * ε := by simp

/-- de Wolf Ch. 9 footnote 4: errors on the ancilla-`a₀` subspace add up at most linearly. -/
theorem ancillaForm : AncillaForm ι α := by
  intro a₀ K U V hUV
  induction K with
  | zero => simp [ancillaErr, orderedProd]
  | succ k ih =>
    have hk : ∀ i ∈ Finset.Icc 1 k, U i ∈ unitaryGroup ι ℂ ∧ V i ∈ unitaryGroup (ι × α) ℂ :=
      fun i hi => hUV i (Finset.Icc_subset_Icc_right (Nat.le_succ k) hi)
    have hV : ‖V (k + 1)‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup (hUV (k + 1) (by simp)).2
    have hP : ‖orderedProd U k‖ ≤ 1 :=
      norm_orderedProd_le_one U k fun i hi => (hk i hi).1
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc ancillaErr a₀ (orderedProd U (k + 1)) (orderedProd V (k + 1))
        = ‖(ancillaIn ι a₀ * U (k + 1) - V (k + 1) * ancillaIn ι a₀) * orderedProd U k +
            V (k + 1) * (ancillaIn ι a₀ * orderedProd U k - orderedProd V k * ancillaIn ι a₀)‖ := by
          simp only [ancillaErr, orderedProd]
          congr 1
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ ≤ ‖ancillaIn ι a₀ * U (k + 1) - V (k + 1) * ancillaIn ι a₀‖ * ‖orderedProd U k‖ +
            ‖V (k + 1)‖ *
              ‖ancillaIn ι a₀ * orderedProd U k - orderedProd V k * ancillaIn ι a₀‖ :=
          (norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
      _ ≤ ancillaErr a₀ (U (k + 1)) (V (k + 1)) * 1 +
            1 * ∑ i ∈ Finset.Icc 1 k, ancillaErr a₀ (U i) (V i) :=
          add_le_add (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
            (mul_le_mul hV (ih hk) (norm_nonneg _) zero_le_one)
      _ = ∑ i ∈ Finset.Icc 1 k, ancillaErr a₀ (U i) (V i) +
            ancillaErr a₀ (U (k + 1)) (V (k + 1)) := by ring

end QCertBench.HYBRID
