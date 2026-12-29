import QAlgLib.LIUQDRIFT.Statement3
import QAlgLib.LIUQSVTSIM.Main
import QAlgLib.CTMODEL.Compose

/-!
# LIUQDRIFT, part 3: proof of the QSVT clause of Lemma 8

`Liu26` (arXiv:2610.18589v1), Lemma 8, second clause (p. 9), by the source's proof (App. D, p. 19):
each segment `e^{iτ_jA_{K_j}}` is implemented by Lemma 3 (item LIUQSVTSIM, `LIUQSVTSIM.lemma3`) with
queries to `U_{A_{K_j}}` at error `ξ/N_q ∈ (0, 1/2)`, for the time `τ_j = λ/(N_q ν_{K_j})` computed
from the public norms (so the circuit is chosen before the `A_k`); the segments run on a common
register of clean ancillas, and the composition rule of Sec. II (item CTMODEL,
`CTMODEL.composition_claim`) adds the errors, `∑_j ξ/N_q = ξ`. The query counts
`Q_j ≤ C(α_{K_j}τ_j + log(N_q/ξ))` add up to `C(𝒯 + N_q log(N_q/ξ))`, and the sample's second
inequality `𝒯 ≤ (2/p)∑_k α_k` gives the bound.

Local steps: `orderedProd` as a product of a list (the composition rule lists its factors with the
last one applied first), the evolution of Lemma 3 as the segment of part 1, and the arithmetic of the
bound.
-/

namespace QAlgLib.LIUQDRIFT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Part 1's `orderedProd` (the factor of `K 0` applied first) as the product of a list whose last
entry is applied first. -/
theorem orderedProd_eq_ofFn {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι]
    (V : ι → Matrix n n ℂ) : ∀ {N : ℕ} (K : Fin N → ι),
    orderedProd V K = (List.ofFn fun i => V (K (Fin.rev i))).prod
  | 0, K => by simp [orderedProd]
  | N + 1, K => by
    rw [orderedProd, orderedProd_eq_ofFn V (Fin.init K), List.ofFn_succ, List.prod_cons,
      Fin.rev_zero]
    congr 2
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [Fin.rev_succ]
    rfl

/-- The evolution of Lemma 3 for the time of a segment is the segment of part 1. -/
theorem evolution_time_eq_segment {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Op n) (Nq : ℕ) (k : ι) :
    LIUQSVTSIM.evolution (A k) (time A Nq k) = segment A Nq k := by
  rw [LIUQSVTSIM.evolution, segment, QDRIFT.expI, mul_comm]

/-- The segments are unitary. -/
theorem segment_mem_unitaryGroup {n : ℕ} {ι : Type*} [Fintype ι] {A : ι → Op n}
    (hH : ∀ k, (A k).IsHermitian) (Nq : ℕ) (k : ι) :
    segment A Nq k ∈ unitaryGroup (Qubits n) ℂ := by
  rw [← evolution_time_eq_segment]
  exact LIUQSVTSIM.evolution_mem_unitaryGroup (hH k) _

/-- The time of a segment is not negative. -/
theorem time_nonneg {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Op n) (Nq : ℕ) (k : ι) :
    0 ≤ time A Nq k :=
  div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- **Lemma 8, second clause** (`Liu26` p. 9; proof App. D, p. 19). -/
theorem lemma8QSVT : Lemma8QSVT := by
  obtain ⟨C3, hC3⟩ := LIUQSVTSIM.lemma3
  refine ⟨2 * max C3 0, ?_⟩
  intro n ι _ ν α a hα ε p hε hp hp1 Nq hN K ξ hξ hξ2
  have hNq1 : (1 : ℝ) ≤ Nq := Nat.one_le_cast.2 hN
  have hNq : (0 : ℝ) < Nq := by linarith
  have hδ0 : 0 < ξ / Nq := div_pos hξ hNq
  have hδ1 : ξ / Nq < 1 / 2 := lt_of_le_of_lt (div_le_self hξ.le hNq1) hξ2
  -- Lemma 3 for each segment, at error `ξ/N_q`, for the time `λ/(N_q ν_k)` given by the public norms
  have hseg := fun j : Fin Nq =>
    hC3 (a (K j)) n (α (K j)) ((∑ i, ν i) / (Nq * ν (K j))) (ξ / Nq) (hα (K j)) hδ0 hδ1
  choose m S hS using hseg
  have hm : ∀ j, m j ≤ ∑ i, m i := fun j =>
    Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ j)
  refine ⟨∑ i, m i, m, hm, S, ?_⟩
  intro A hH hA hν hε4 hA1 hK hT
  -- the time given by the norms is the time of the segment
  have htime : ∀ k, (∑ i, ν i) / (Nq * ν k) = time A Nq k := fun k => by
    simp only [time, lam, hν]
  refine ⟨?_, ?_⟩
  · -- the total number of queries
    have hlog : Real.log (1 / (ξ / Nq)) = Real.log (Nq / ξ) := by rw [one_div_div]
    have hlog0 : 0 ≤ Real.log (Nq / ξ) :=
      Real.log_nonneg ((one_le_div hξ).2 (by linarith))
    have hC0 : 0 ≤ max C3 0 := le_max_right _ _
    have hsum : (∑ j, (LIUQSVTSIM.queries (S j) : ℝ)) ≤
        max C3 0 * (weightedTime α A Nq K + Nq * Real.log (Nq / ξ)) := by
      calc (∑ j, (LIUQSVTSIM.queries (S j) : ℝ))
          ≤ ∑ j, max C3 0 * (α (K j) * time A Nq (K j) + Real.log (Nq / ξ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 := (hS j).1
            rw [htime, abs_of_nonneg (time_nonneg A Nq (K j)), hlog] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (add_nonneg (mul_nonneg (hα _).le (time_nonneg A Nq (K j))) hlog0))
        _ = max C3 0 * (weightedTime α A Nq K + Nq * Real.log (Nq / ξ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, weightedTime]
    have hNl : 0 ≤ (Nq : ℝ) * Real.log (Nq / ξ) := mul_nonneg hNq.le hlog0
    calc (∑ j, (LIUQSVTSIM.queries (S j) : ℝ))
        ≤ max C3 0 * (weightedTime α A Nq K + Nq * Real.log (Nq / ξ)) := hsum
      _ ≤ max C3 0 * (2 / p * ∑ k, α k + Nq * Real.log (Nq / ξ)) := by gcongr
      _ = 2 * max C3 0 * (1 / p * ∑ k, α k + Nq * Real.log (Nq / ξ)) -
            max C3 0 * (Nq * Real.log (Nq / ξ)) := by ring
      _ ≤ 2 * max C3 0 * (1 / p * ∑ k, α k + Nq * Real.log (Nq / ξ)) := by
            linarith [mul_nonneg hC0 hNl]
  · -- the padded product implements `V` to error `ξ`
    intro U hU
    have hImpl : ∀ j, LIUQSVTSIM.Implements
        (Circuit.eval (LIUQSVTSIM.Sym.mat (U (K j))) (S j)) (segment A Nq (K j)) (ξ / Nq) := by
      intro j
      have h := ((hS j).2.2.2.2.2 (A (K j)) (U (K j)) (hH (K j)) (hU (K j))).1
      rwa [htime, evolution_time_eq_segment] at h
    have hcomp := CTMODEL.composition_claim n Nq (∑ i, m i) (fun i => m (Fin.rev i))
      (fun i => hm (Fin.rev i))
      (fun i => Circuit.eval (LIUQSVTSIM.Sym.mat (U (K (Fin.rev i)))) (S (Fin.rev i)))
      (fun i => segment A Nq (K (Fin.rev i))) (fun _ => ξ / Nq)
      (fun i => (hImpl (Fin.rev i)).1) (fun i => segment_mem_unitaryGroup hH Nq _)
      (fun i => (hImpl (Fin.rev i)).2)
    have hsumξ : ∑ _i : Fin Nq, ξ / Nq = ξ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hsumξ] at hcomp
    rw [orderedProd_eq_ofFn, orderedProd_eq_ofFn]
    exact hcomp

end

end QAlgLib.LIUQDRIFT
