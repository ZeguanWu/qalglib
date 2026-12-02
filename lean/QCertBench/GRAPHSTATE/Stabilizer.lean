import QCertBench.GRAPHSTATE.Graph
import QCertBench.PAULI.Theorem1

/-!
# GRAPHSTATE: the stabilizer `𝒮 = ⟨K_a⟩` in PAULI's Pauli group

The claims `CorrelationOperators`, `GraphStateStabilized` and `StabilizerGroup`.

Along a bijection `e : V ≃ Fin n`, `K_a` is PAULI's Pauli string of the transported labels and
fixes the transported `|G⟩` (the eigen-equations of `QCertBench.GRAPHSTATE.Graph`). So every `K_a`
lies in PAULI's `pauliStabilizer |G⟩`, and from PAULI's accepted theorems (route R11 of `ITEM.md`):
* the `K_a` commute (`stab_commute`: Pauli operators fixing a unit vector commute), so `𝒮` is
  abelian; `-1 ∉ 𝒮` (`stab_neg`);
* the `K_a` are independent: `σ_z` on the wire of `a` commutes with every `K_b`, `b ≠ a`, and not
  with `K_a`;
* `|𝒮| = 2^{|V|}` and `|G⟩` is the unique fixed state up to a phase (`generatorsDetermineState`,
  NC Prop. 10.5 at `k = 0`; `unique_of_nat_card`), instead of HDERVB06's Proposition 3;
* `𝒮 = pauliStabilizer |G⟩`, since `|pauliStabilizer|` is at most `2ⁿ` (`card_stab_le`).
-/

namespace QCertBench.GRAPHSTATE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG VLocal

noncomputable section

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## On CIRCUIT's register -/

section Wires

variable (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n)

/-- `K_a` on the wires `e` is VREG's relabelling of `K_a`. -/
theorem coe_corrPauli (a : V) :
    ((corrPauli G e a : UOp n) : Op n) = relabelOp e (corrOp G a) := by
  rw [corrPauli, coe_pU, corrOp, relabelOp_vPauli]

theorem corrPauli_mem (a : V) : corrPauli G e a ∈ pauliGroup n :=
  pU_mem _

theorem norm_relabel_graphState : ‖relabel e (graphState G)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, norm_graphState]

/-- `K_a |G⟩ = |G⟩` on the wires `e`. -/
theorem corrPauli_fix (a : V) :
    act ((corrPauli G e a : UOp n) : Op n) (relabel e (graphState G)) =
      relabel e (graphState G) := by
  rw [coe_corrPauli, ← relabel_vact, corrOp_graphState]

theorem corrPauli_mem_stab (a : V) :
    corrPauli G e a ∈ pauliStabilizer (relabel e (graphState G)) :=
  mem_pauliStabilizer.2 ⟨corrPauli_mem G e a, corrPauli_fix G e a⟩

theorem graphStabilizer_le_stab :
    graphStabilizer G e ≤ pauliStabilizer (relabel e (graphState G)) := by
  rw [graphStabilizer, Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  exact corrPauli_mem_stab G e a

theorem graphStabilizer_le : graphStabilizer G e ≤ pauliGroup n :=
  (graphStabilizer_le_stab G e).trans (pauliStabilizer_le _)

/-- `𝒮` is abelian. -/
theorem graphStabilizer_comm :
    ∀ U ∈ graphStabilizer G e, ∀ U' ∈ graphStabilizer G e, U * U' = U' * U :=
  fun _ hU _ hU' => stab_commute (norm_relabel_graphState G e) (graphStabilizer_le_stab G e hU)
    (graphStabilizer_le_stab G e hU')

/-- `-1 ∉ 𝒮`. -/
theorem graphStabilizer_ne_neg : ∀ U ∈ graphStabilizer G e, (U : Op n) ≠ -1 :=
  fun U hU => stab_neg (norm_relabel_graphState G e) U (graphStabilizer_le_stab G e hU)

/-- The `K_a` commute. -/
theorem corrPauli_comm (a b : V) :
    corrPauli G e a * corrPauli G e b = corrPauli G e b * corrPauli G e a :=
  stab_commute (norm_relabel_graphState G e) (corrPauli_mem_stab G e a) (corrPauli_mem_stab G e b)

/-- **The `K_a` are independent**: `σ_z` on the wire `e a` commutes with every `K_b`, `b ≠ a`,
but not with `K_a`. -/
theorem corrPauli_independent : IsIndependent (corrPauli G e) := by
  intro a hmem
  have hle : Subgroup.closure (corrPauli G e '' {b | b ≠ a}) ≤
      Subgroup.centralizer {pU (zAt (e a))} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    apply uOp_ext
    have hlab : corrLabel G b a = 0 ∨ corrLabel G b a = 3 := corrLabel_of_ne G (Ne.symm hb)
    have heven : Even (anticommCount (fun j => corrLabel G b (e.symm j)) (zAt (e a))) := by
      rw [zAt, anticommCount_single]
      simp only [Equiv.symm_apply_apply]
      rcases hlab with h | h <;> rw [h] <;> decide
    exact ((pauliString_commute_iff _ _).2 heven).symm
  have h := (Subgroup.mem_centralizer_iff.1 (hle hmem)) _ rfl
  have h' : pauliString (fun j => corrLabel G a (e.symm j)) * pauliString (zAt (e a)) =
      pauliString (zAt (e a)) * pauliString (fun j => corrLabel G a (e.symm j)) :=
    (congrArg Subtype.val h).symm
  have h2 := of_commute_z h'
  revert h2
  simp [corrLabel_self]

theorem independent_comp_symm : IsIndependent (corrPauli G e ∘ e.symm) := by
  intro j hj
  apply corrPauli_independent G e (e.symm j)
  refine Subgroup.closure_mono ?_ hj
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨e.symm i, fun h => hi (e.symm.injective h), rfl⟩

theorem closure_comp_symm :
    Subgroup.closure (Set.range (corrPauli G e ∘ e.symm)) = graphStabilizer G e := by
  rw [graphStabilizer, e.symm.surjective.range_comp]

/-- **`|𝒮| = 2^{|V|}`** (PAULI's `generatorsDetermineState`). -/
theorem card_graphStabilizer : Nat.card (graphStabilizer G e) = 2 ^ Fintype.card V := by
  have hneg : ∀ U ∈ Subgroup.closure (Set.range (corrPauli G e ∘ e.symm)), (U : Op n) ≠ -1 := by
    rw [closure_comp_symm]
    exact graphStabilizer_ne_neg G e
  have h := (generatorsDetermineState n (corrPauli G e ∘ e.symm) (fun j => corrPauli_mem G e _)
    (fun i j => corrPauli_comm G e _ _) (independent_comp_symm G e) hneg).1
  rw [closure_comp_symm] at h
  rw [h, Fintype.card_congr e, Fintype.card_fin]

/-- **Uniqueness on the wires**: a unit vector fixed by every `K_a` is `|G⟩` up to a phase
(PAULI's `unique_of_nat_card`). -/
theorem unique_relabel (φ : State n) (hφ : ‖φ‖ = 1)
    (hfix : ∀ a, act ((corrPauli G e a : UOp n) : Op n) φ = φ) :
    EqUpToPhase φ (relabel e (graphState G)) := by
  have hcard : Nat.card (graphStabilizer G e) = 2 ^ n := by
    rw [card_graphStabilizer, Fintype.card_congr e, Fintype.card_fin]
  have hle : graphStabilizer G e ≤ stabGroup φ := by
    rw [graphStabilizer, Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact hfix a
  have hψS : ∀ U ∈ graphStabilizer G e,
      act (U : Op n) (relabel e (graphState G)) = relabel e (graphState G) :=
    fun _ hU => (mem_pauliStabilizer.1 (graphStabilizer_le_stab G e hU)).2
  exact unique_of_nat_card (graphStabilizer_le G e) (graphStabilizer_ne_neg G e)
    (norm_relabel_graphState G e) hφ hψS (fun _ hU => hle hU) hcard

/-- **`𝒮` is the stabilizer**: it is all of PAULI's `pauliStabilizer |G⟩`. -/
theorem graphStabilizer_eq :
    graphStabilizer G e = pauliStabilizer (relabel e (graphState G)) := by
  refine Subgroup.eq_of_le_of_card_ge (graphStabilizer_le_stab G e) ?_
  rw [card_graphStabilizer, Fintype.card_congr e, Fintype.card_fin]
  exact card_stab_le (norm_relabel_graphState G e)

end Wires

theorem stabilizerGroup : StabilizerGroup.{u} := by
  intro V _ _ G _ n e
  exact ⟨coe_corrPauli G e, corrPauli_mem G e, corrPauli_comm G e, corrPauli_independent G e,
    corrPauli_fix G e, fun φ hφ hfix => unique_relabel G e φ hφ hfix, graphStabilizer_le G e,
    graphStabilizer_comm G e, graphStabilizer_ne_neg G e, card_graphStabilizer G e,
    graphStabilizer_eq G e⟩

/-! ## On the vertex register -/

section Vertex

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Uniqueness on the vertex register**: a common `+1` eigenvector of the `K_a` is a multiple of
`|G⟩`. -/
theorem eq_smul_graphState (φ : VState V) (hfix : ∀ a, vact (corrOp G a) φ = φ) :
    ∃ c : ℂ, φ = c • graphState G := by
  by_cases h0 : φ = 0
  · exact ⟨0, by rw [h0, zero_smul]⟩
  have hn : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  let e := Fintype.equivFin V
  have hunit : ‖relabel e (((‖φ‖ : ℂ))⁻¹ • φ)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ hn]
  have hfix' : ∀ a, act ((corrPauli G e a : UOp _) : Op _) (relabel e (((‖φ‖ : ℂ))⁻¹ • φ)) =
      relabel e (((‖φ‖ : ℂ))⁻¹ • φ) := by
    intro a
    rw [coe_corrPauli, ← relabel_vact, map_smul, hfix a]
  obtain ⟨c, -, hc⟩ := unique_relabel G e _ hunit hfix'
  have hφ' : ((‖φ‖ : ℂ))⁻¹ • φ = c • graphState G := by
    apply (relabel e).injective
    rw [hc, map_smul]
  refine ⟨(‖φ‖ : ℂ) * c, ?_⟩
  have hn' : ((‖φ‖ : ℂ)) ≠ 0 := by exact_mod_cast hn
  rw [mul_smul, ← hφ', smul_smul, mul_inv_cancel₀ hn', one_smul]

theorem eqUpToPhase_graphState (φ : VState V) (hφ : ‖φ‖ = 1)
    (hfix : ∀ a, vact (corrOp G a) φ = φ) : VEqUpToPhase φ (graphState G) := by
  obtain ⟨c, hc⟩ := eq_smul_graphState G φ hfix
  refine ⟨c, ?_, hc⟩
  have h := congrArg norm hc
  rwa [hφ, norm_smul, norm_graphState, mul_one, eq_comm] at h

theorem graphStateStabilized : GraphStateStabilized.{u} := by
  intro V _ _ G _
  exact ⟨corrOp_graphState G, eq_smul_graphState G,
    fun φ hφ hfix => eqUpToPhase_graphState G φ hφ hfix⟩

/-- **`K_a = σ_x^a ∏_{b∈N_a} σ_z^b`** (HDERVB06 Proposition 2; HEB04 Eq. (5)). -/
theorem corrOp_eq_source (a : V) :
    corrOp G a = onSite a pauliXMat * onSet (G.neighborFinset a) pauliZMat := by
  rw [corrOp, vPauli_eq, onSite_eq_siteProd, onSet_eq_siteProd, siteProd_mul]
  congr 1
  funext c
  by_cases hca : c = a
  · subst hca
    simp [corrLabel, SimpleGraph.mem_neighborFinset, pauliMat_one]
  · rw [Function.update_of_ne hca, one_mul, corrLabel_of_ne' G hca]
    by_cases hadj : G.Adj a c
    · simp [hadj, SimpleGraph.mem_neighborFinset, pauliMat_three]
    · simp [hadj, SimpleGraph.mem_neighborFinset, pauliMat_zero]

theorem corrOp_conjTranspose (a : V) : (corrOp G a)ᴴ = corrOp G a := by
  rw [corrOp, vPauli_eq, siteProd_conjTranspose]
  simp only [pauliMat_conjTranspose]

theorem corrOp_mul_self (a : V) : corrOp G a * corrOp G a = 1 := by
  rw [corrOp, vPauli_eq, siteProd_mul]
  simp only [pauliMat_mul_self]
  exact siteProd_one

/-- The `K_a` commute on the vertex register. -/
theorem corrOp_commute (a b : V) : Commute (corrOp G a) (corrOp G b) := by
  let e := Fintype.equivFin V
  show corrOp G a * corrOp G b = corrOp G b * corrOp G a
  apply relabelOp_injective e
  rw [relabelOp_mul, relabelOp_mul, ← coe_corrPauli G e a, ← coe_corrPauli G e b]
  exact congrArg Subtype.val (corrPauli_comm G e a b)

theorem correlationOperators : CorrelationOperators.{u} := by
  intro V _ _ G _
  exact ⟨corrOp_eq_source G, fun a => ⟨corrOp_conjTranspose G a, corrOp_mul_self G a⟩,
    corrOp_commute G⟩

end Vertex

end

end QCertBench.GRAPHSTATE
