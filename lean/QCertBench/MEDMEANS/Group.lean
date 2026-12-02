import QCertBench.MEDMEANS.Statement

/-!
# MEDMEANS: from `NK` independent samples to independent group means

If all `NK` samples `Y k j` are independent, then:
* the samples of each group are independent (`iIndepFun_row`, by restriction);
* the `K` groups, as vectors in `ℝ^N`, are independent (`iIndepFun_groups`);
* the `K` group means are independent (`iIndepFun_groupMean`).

`iIndepFun_groups` is the converse of Mathlib's `iIndepFun_uncurry'`, along the same route. The joint law of
all samples is the product of their laws (`iIndepFun_iff_map_fun_eq_infinitePi_map`). Currying it
(`Measure.infinitePi_map_piCurry`) gives the product over groups of the products within a group, and
each of these is the law of its group.
-/

namespace QCertBench.MEDMEANS

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The samples of one group are independent.** -/
theorem iIndepFun_row {K N : ℕ} {Y : Fin K → Fin N → Ω → ℝ}
    (h : iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P) (k : Fin K) : iIndepFun (Y k) P :=
  h.precomp (g := fun j => (k, j)) fun j j' hjj' => (Prod.ext_iff.mp hjj').2

/-- **The `K` groups, as vectors, are independent.** -/
theorem iIndepFun_groups [IsProbabilityMeasure P] {K N : ℕ} {Y : Fin K → Fin N → Ω → ℝ}
    (hY : ∀ k j, Measurable (Y k j)) (h : iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P) :
    iIndepFun (fun k ω j => Y k j ω) P := by
  have hs : iIndepFun (fun p : (_ : Fin K) × Fin N => Y p.1 p.2) P :=
    h.precomp (g := Equiv.sigmaEquivProd (Fin K) (Fin N)) (Equiv.injective _)
  have hmeasS : Measurable (fun ω (p : (_ : Fin K) × Fin N) => Y p.1 p.2 ω) :=
    measurable_pi_iff.mpr fun (p : (_ : Fin K) × Fin N) => hY p.1 p.2
  have hmapS := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun (p : (_ : Fin K) × Fin N) => hY p.1 p.2)).mp hs
  have hrow : ∀ k, Measure.map (fun ω j => Y k j ω) P =
      Measure.infinitePi (fun j => Measure.map (Y k j) P) :=
    fun k => (iIndepFun_iff_map_fun_eq_infinitePi_map (hY k)).mp (iIndepFun_row h k)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun k => measurable_pi_iff.mpr (hY k)]
  have hcurry : (fun ω k j => Y k j ω) =
      (MeasurableEquiv.piCurry (fun (_ : Fin K) (_ : Fin N) => ℝ)) ∘
        (fun ω (p : (_ : Fin K) × Fin N) => Y p.1 p.2 ω) := by
    funext ω
    rfl
  rw [hcurry, ← Measure.map_map (MeasurableEquiv.measurable _) hmeasS, hmapS,
    Measure.infinitePi_map_piCurry (fun k j => Measure.map (Y k j) P)]
  congr 1
  funext k
  exact (hrow k).symm

/-- **The `K` group means are independent.** -/
theorem iIndepFun_groupMean [IsProbabilityMeasure P] {K N : ℕ} {Y : Fin K → Fin N → Ω → ℝ}
    (hY : ∀ k j, Measurable (Y k j)) (h : iIndepFun (fun p : Fin K × Fin N => Y p.1 p.2) P) :
    iIndepFun (fun k => groupMean (Y k)) P :=
  (iIndepFun_groups hY h).comp (fun _ (v : Fin N → ℝ) => (N : ℝ)⁻¹ * ∑ j, v j)
    fun _ => measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)

end QCertBench.MEDMEANS
