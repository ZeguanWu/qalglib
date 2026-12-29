import QAlgLib.MATCONC3.Decouple
import QAlgLib.MATCONC2.StatementB1

/-!
# MATCONC3: Fact 3 of Liu et al. Appendix B1 (decoupling)

`Liu26` (arXiv:2610.18589v1) Appendix B1, Fact 3, frozen by item MATCONC2 as `MATCONC2.Decoupling`,
cited there to de la Peña and Montgomery-Smith (arXiv:math/9309211). The proof is `dPMS94`'s proof of
Theorem 1 for `k = 2` (`Decouple.lean`), carried from the product space to the probability space of
the statement:
* the law of `X = (τ_i)` is the product of its marginals, since the `τ_i` are independent;
* `X'` has the law of `X` and is independent of `X`, so `(X, X')` has law `μ ⊗ μ`;
* each swap preserves `μ ⊗ μ` because `μ` is a product measure (`measurePreserving_swapAt`).

The constant is `C = 978`; the hypothesis `0 < t` of the frozen statement is not needed.
-/

namespace QAlgLib.MATCONC3

open MeasureTheory ProbabilityTheory

universe u₁ u₂ u₃ u₄

/-- **`Liu26` Fact 3, decoupling** (`MATCONC2.Decoupling`), with `C = 978`:
`P(‖∑_{i≠j} f_{ij}(τ_i, τ_j)‖ > t) ≤ 978 P(978 ‖∑_{i≠j} f_{ij}(τ_i, τ'_j)‖ > t)`. -/
theorem decoupling : MATCONC2.Decoupling.{u₁, u₂, u₃, u₄} := by
  refine ⟨978, by norm_num, ?_⟩
  intro Ω _ P _ ι _ _ S _ τ τ' hτ hτ' hind hid hindep E _ _ _ _ _ _ f hf t _ht
  have hX : Measurable fun ω y => τ y ω := Measurable.of_eval hτ
  have hX' : Measurable fun ω y => τ' y ω := Measurable.of_eval hτ'
  have hmapX : P.map (fun ω y => τ y ω) = Measure.pi fun i => P.map (τ i) :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i => (hτ i).aemeasurable).1 hind
  have hmap2 : P.map (fun ω => ((fun y => τ y ω), (fun y => τ' y ω))) =
      (P.map fun ω y => τ y ω).prod (P.map fun ω y => τ y ω) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hX'.aemeasurable).1 hindep
    rw [hid.map_eq] at h
    exact h
  have hsw : ∀ e : ι → Bool, MeasurePreserving (swapAt e)
      ((P.map fun ω y => τ y ω).prod (P.map fun ω y => τ y ω))
      ((P.map fun ω y => τ y ω).prod (P.map fun ω y => τ y ω)) := by
    intro e
    rw [hmapX]
    exact measurePreserving_swapAt _ e
  have hs1 : MeasurableSet {x : ι → S | t < ‖dsum f x x‖} :=
    (measurable_dsum f hf measurable_id' measurable_id').norm measurableSet_Ioi
  have hs2 : MeasurableSet {p : (ι → S) × (ι → S) | t < 978 * ‖dsum f p.1 p.2‖} :=
    ((measurable_dsum f hf measurable_fst measurable_snd).norm.const_mul 978) measurableSet_Ioi
  have hL : P.real {ω | t < ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ q.2 ω)‖} =
      (P.map fun ω y => τ y ω).real {x | t < ‖dsum f x x‖} := by
    rw [map_measureReal_apply hX hs1]
    rfl
  have hR : P.real {ω | t < 978 * ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ' q.2 ω)‖} =
      ((P.map fun ω y => τ y ω).prod (P.map fun ω y => τ y ω)).real
        {p | t < 978 * ‖dsum f p.1 p.2‖} := by
    rw [← hmap2, map_measureReal_apply (hX.prodMk hX') hs2]
    rfl
  rw [hL, hR]
  exact decouple_core _ hsw f hf t

end QAlgLib.MATCONC3
