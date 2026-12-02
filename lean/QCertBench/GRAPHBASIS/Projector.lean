import QCertBench.GRAPHBASIS.Basis
import QCertBench.PAULI.Stabilizer

/-!
# GRAPHBASIS: the stabilizer projector (HDERVB06 Eqs. (30), (32))

`𝒮` is GRAPHSTATE's `graphStabilizer G e` on CIRCUIT's register along `e : V ≃ Fin n`, and
`T = ∑_{σ∈𝒮} σ`. Given `‖|G⟩‖ = 1`, `K_a|G⟩ = |G⟩` (`hn`, `hs`) and `|𝒮| = 2^N` (`hcard`), all
three from GRAPHSTATE's theorem (reading choice R10), HDERVB06's "similar calculation" (reading
choice R11):

* every `σ ∈ 𝒮` fixes `|G⟩` (the generators do), so `T|G⟩ = |𝒮| |G⟩ = 2^N |G⟩`;
* for `W' ≠ ∅` and `a ∈ W'`, `T K_a = T` (right multiplication by `K_a ∈ 𝒮` permutes `𝒮`; PAULI's
  `sum_mul_mem`) and `K_a|W'⟩ = -|W'⟩`, so `T|W'⟩ = 0`;
* hence Eq. (32), and Eq. (30) because both sides agree on the basis `|W'⟩` carried along `e`.
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.DENSITY
open scoped InnerProductSpace

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n : ℕ} (e : V ≃ Fin n)

/-- `K_a` on the wires `e` is VREG's relabelled `K_a`. -/
lemma coe_corrPauli' (a : V) : ((corrPauli G e a : UOp n) : Op n) = relabelOp e (corrOp G a) := by
  rw [corrPauli, coe_pU, corrOp, relabelOp_vPauli_fin]

/-- `|ψ⟩⟨ψ| φ = ⟨ψ, φ⟩ ψ`. -/
lemma act_ketbra_eq_inner (ψ φ : State n) : act (ketbra ψ) φ = ⟪ψ, φ⟫_ℂ • ψ := by
  rw [act_ketbra]
  congr 1
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  exact Finset.sum_congr rfl fun y _ => by simp [mul_comm]

section Given

variable (hn : ‖graphState G‖ = 1) (hs : ∀ a, vact (corrOp G a) (graphState G) = graphState G)

include hs in
/-- `K_a` on the wires `e` acts on the carried basis vectors with the sign `(-1)^{W_a}`. -/
lemma act_corrPauli_relabel (W : Finset V) (a : V) :
    act ((corrPauli G e a : UOp n) : Op n) (relabel e (graphBasis G W)) =
      wSign W a • relabel e (graphBasis G W) := by
  rw [coe_corrPauli', ← relabel_vact_fin, corrOp_graphBasis hs, relabel_smul]

include hs in
/-- Every element of `𝒮` fixes `|G⟩` on the wires `e`. -/
lemma act_mem_graphStabilizer {σ : UOp n} (hσ : σ ∈ graphStabilizer G e) :
    act (σ : Op n) (relabel e (graphState G)) = relabel e (graphState G) := by
  have hle : graphStabilizer G e ≤ stabGroup (relabel e (graphState G)) := by
    refine Subgroup.closure_le _ |>.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, mem_stabGroup]
    have h := act_corrPauli_relabel e hs ∅ a
    simp only [graphBasis_empty, wSign, Finset.notMem_empty, ↓reduceIte, pow_zero, one_smul] at h
    exact h
  exact mem_stabGroup.1 (hle hσ)

variable (hcard : Nat.card (graphStabilizer G e) = 2 ^ Fintype.card V)

include hcard in
lemma finite_graphStabilizer : Finite (graphStabilizer G e) :=
  Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)

include hcard in
/-- `𝒮` is a finite set. -/
lemma graphStabilizer_finite : (graphStabilizer G e : Set (UOp n)).Finite := by
  have := finite_graphStabilizer e hcard
  exact Set.toFinite _

include hcard in
/-- The `finsum` over `𝒮` is the sum over the finite type `𝒮`. -/
lemma finsum_graphStabilizer {M : Type*} [AddCommMonoid M] (f : UOp n → M) :
    letI := finite_graphStabilizer e hcard
    letI := Fintype.ofFinite (graphStabilizer G e)
    ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), f σ = ∑ g : graphStabilizer G e, f g := by
  have := finite_graphStabilizer e hcard
  let := Fintype.ofFinite (graphStabilizer G e)
  rw [← finsum_set_coe_eq_finsum_mem]
  exact finsum_eq_sum_of_fintype _

include hs hcard in
/-- `T |G⟩ = 2^N |G⟩`. -/
lemma act_sum_graphState :
    act (∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n)) (relabel e (graphState G)) =
      (2 : ℂ) ^ Fintype.card V • relabel e (graphState G) := by
  have := finite_graphStabilizer e hcard
  let := Fintype.ofFinite (graphStabilizer G e)
  rw [finsum_graphStabilizer e hcard, act_sum_apply]
  rw [Finset.sum_congr rfl fun g _ => act_mem_graphStabilizer e hs g.2, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

include hs hcard in
/-- `T |W'⟩ = 0` for `W' ≠ ∅`. -/
lemma act_sum_graphBasis_of_ne {W : Finset V} (hW : W ≠ ∅) :
    act (∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n)) (relabel e (graphBasis G W)) =
      0 := by
  have := finite_graphStabilizer e hcard
  let := Fintype.ofFinite (graphStabilizer G e)
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hW
  have hK : corrPauli G e a ∈ graphStabilizer G e := Subgroup.subset_closure ⟨a, rfl⟩
  rw [finsum_graphStabilizer e hcard]
  set T := ∑ g : graphStabilizer G e, ((g : UOp n) : Op n)
  set v := relabel e (graphBasis G W)
  have hv : act ((corrPauli G e a : UOp n) : Op n) v = -v := by
    rw [act_corrPauli_relabel e hs, wSign]
    simp only [ha, ↓reduceIte, pow_one, neg_one_smul]
    rfl
  have h1 : act T v = -act T v := by
    calc act T v = act (T * ((corrPauli G e a : UOp n) : Op n)) v := by rw [sum_mul_mem hK]
      _ = act T (act ((corrPauli G e a : UOp n) : Op n) v) := act_mul_apply _ _ _
      _ = -act T v := by rw [hv, map_neg]
  have h2 : (2 : ℂ) • act T v = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

include hn hs hcard in
/-- **HDERVB06 Eq. (32)**: `⟨W| ∑_{σ∈𝒮} σ |W'⟩ = 2^N δ_{W∅} δ_{W'∅}`. -/
lemma inner_sum_graphBasis (W W' : Finset V) :
    ⟪relabel e (graphBasis G W),
      act (∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n)) (relabel e (graphBasis G W'))⟫_ℂ =
        (2 : ℂ) ^ Fintype.card V * (if W = ∅ then 1 else 0) * (if W' = ∅ then 1 else 0) := by
  by_cases hW' : W' = ∅
  · subst hW'
    rw [graphBasis_empty, act_sum_graphState e hs hcard, inner_smul_right,
      LinearIsometryEquiv.inner_map_map, ← graphBasis_empty, inner_graphBasis hn hs]
    simp
  · rw [act_sum_graphBasis_of_ne e hs hcard hW', inner_zero_right]
    simp [hW']

include hn hs hcard in
/-- **HDERVB06 Eq. (30) on CIRCUIT's register**: `|G⟩⟨G| = 2^{-N} ∑_{σ∈𝒮} σ`. -/
lemma ketbra_eq_sum :
    ketbra (relabel e (graphState G)) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n) := by
  set b := (graphONB hn hs).map (relabel e)
  have hb : ∀ W, b W = relabel e (graphBasis G W) := fun W => by
    rw [OrthonormalBasis.map_apply, coe_graphONB]
  apply act_ext
  intro φ
  have hlin : (act (ketbra (relabel e (graphState G))) : State n →ₗ[ℂ] State n) =
      (act (((2 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), (σ : Op n)) : State n →ₗ[ℂ] State n) := by
    refine b.toBasis.ext fun W => ?_
    rw [OrthonormalBasis.coe_toBasis, hb, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      act_ketbra_eq_inner, act_smul_apply, LinearIsometryEquiv.inner_map_map, ← graphBasis_empty,
      inner_graphBasis hn hs]
    by_cases hW : W = ∅
    · subst hW
      rw [graphBasis_empty, act_sum_graphState e hs hcard, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]
      simp
    · rw [act_sum_graphBasis_of_ne e hs hcard hW, smul_zero]
      simp [Ne.symm hW]
  exact congrArg (fun f : State n →ₗ[ℂ] State n => f φ) hlin

include hn hs hcard in
/-- **HDERVB06 Eq. (30) on the vertex register**: each `σ ∈ 𝒮` carried back along `e`. -/
lemma ketbra_eq_sum_vertex :
    ketbra (graphState G) =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ •
        ∑ᶠ σ ∈ (graphStabilizer G e : Set (UOp n)), relabelOp e.symm (σ : Op n) := by
  have := finite_graphStabilizer e hcard
  let := Fintype.ofFinite (graphStabilizer G e)
  have h := congrArg (relabelOp e.symm) (ketbra_eq_sum e hn hs hcard)
  rw [relabelOp_ketbra, relabel_symm_relabel, relabelOp_smul, finsum_graphStabilizer e hcard,
    relabelOp_sum] at h
  rw [h, finsum_graphStabilizer e hcard]

end Given

end

end QCertBench.GRAPHBASIS
