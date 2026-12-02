import QCertBench.CLUSTER.Gates
import QCertBench.GRAPHBASIS.Main

/-!
# CLUSTER: `κ ≡ 0`, the bits `κ`, phase flips and uniqueness

* `ClusterStabilizer` (RBB03 Eqs. (2), (7), (11), (12)): `σ_x^{(a)}|+⟩_C = |+⟩_C` (the empty
  graph's `K_a` is `σ_x^{(a)}`), Eq. (11) from `QCertBench.CLUSTER.Gates`, and Eq. (7)/(12) from
  `S σ_x^{(a)} S† S|+⟩ = S σ_x^{(a)}|+⟩ = S|+⟩`.
* `GraphBasisBridge`: `κ ↦ {a | κ_a = 1}` is a bijection, and the signs, the flips and the
  representatives are GRAPHBASIS's `wSign`, `σ_z^W` and `|W⟩_G`.
* `PhaseFlips` (Eqs. (13)–(14)): Eq. (13) is GRAPHBASIS's `ZCommutation` with `σ_z† = σ_z`,
  `σ_z² = 1`; Eq. (14) because `K_a σ_z^W = (-1)^{W_a} σ_z^W K_a` (GRAPHBASIS's
  `corrOp_mul_onSet`) and `(-1)^{Δκ_a} (-1)^{κ_a} = (-1)^{κ_a + Δκ_a}` (modulo 2).
* `Uniqueness` (RBB03 pp. 2–3): RBB03's argument (orthogonality of different eigenvalues, `2^{|C|}`
  classes, expansion in the basis) is HDERVB06 Proposition 3's, proved in GRAPHBASIS; through the
  bridge, GRAPHBASIS's `GraphStateBasis` and `JointEigenspaces` give each step.
-/

namespace QCertBench.CLUSTER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS
open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

universe u

/-! ## The bits `κ` and GRAPHBASIS's labels -/

section Bits

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma bit_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

lemma mem_kSet (κ : V → Fin 2) (a : V) : a ∈ kSet κ ↔ κ a = 1 := by
  simp [kSet]

lemma kSet_injective : Function.Injective (kSet : (V → Fin 2) → Finset V) := by
  intro κ κ' h
  funext a
  have h' : κ a = 1 ↔ κ' a = 1 := by rw [← mem_kSet, ← mem_kSet, h]
  rcases bit_cases (κ a) with h1 | h1 <;> rcases bit_cases (κ' a) with h2 | h2
  · rw [h1, h2]
  · have := h'.2 h2
    rw [h1] at this
    exact absurd this (by decide)
  · have := h'.1 h1
    rw [h2] at this
    exact absurd this (by decide)
  · rw [h1, h2]

lemma kSet_surjective : Function.Surjective (kSet : (V → Fin 2) → Finset V) := by
  intro W
  refine ⟨fun a => if a ∈ W then 1 else 0, ?_⟩
  ext a
  rw [mem_kSet]
  by_cases h : a ∈ W <;> simp [h]

lemma kSign_eq_wSign (κ : V → Fin 2) : kSign κ = wSign (kSet κ) := by
  funext a
  rcases bit_cases (κ a) with h | h <;> simp [kSign, wSign, mem_kSet, h]

/-- `⊗_a σ_z^{κ_a} = σ_z^W` for `W = {a | κ_a = 1}`. -/
lemma zFlip_eq_onSet (κ : V → Fin 2) : zFlip κ = onSet (kSet κ) pauliZMat := by
  rw [zFlip, onSet]
  refine siteProd_congr fun a => ?_
  rcases bit_cases (κ a) with h | h <;> simp [mem_kSet, h]

/-- `(-1)^{κ_a + Δκ_a} = (-1)^{Δκ_a} (-1)^{κ_a}`, the addition modulo 2. -/
lemma kSign_add (κ Δκ : V → Fin 2) (a : V) : kSign (κ + Δκ) a = kSign Δκ a * kSign κ a := by
  rw [kSign, kSign, kSign, Pi.add_apply]
  rcases bit_cases (κ a) with h1 | h1 <;> rcases bit_cases (Δκ a) with h2 | h2 <;>
    simp [h1, h2]

lemma kSign_injective : Function.Injective (kSign : (V → Fin 2) → V → ℂ) := by
  intro κ κ' h
  rw [kSign_eq_wSign, kSign_eq_wSign] at h
  exact kSet_injective (wSign_inj h)

/-- **Eq. (14) as an operator identity**: `⊗σ_z^{Δκ} ⊗σ_z^{κ} = ⊗σ_z^{κ+Δκ}`. -/
theorem zFlip_mul (κ Δκ : V → Fin 2) : zFlip Δκ * zFlip κ = zFlip (κ + Δκ) := by
  rw [zFlip, zFlip, zFlip, siteProd_mul]
  refine siteProd_congr fun a => ?_
  rw [Pi.add_apply]
  rcases bit_cases (κ a) with h1 | h1 <;> rcases bit_cases (Δκ a) with h2 | h2 <;>
    simp [h1, h2, pauliZMat_mul_self']

/-- `σ_z^W` preserves norms. -/
lemma norm_vact_onSet_Z (W : Finset V) (φ : VState V) :
    ‖vact (onSet W pauliZMat) φ‖ = ‖φ‖ := by
  have h := inner_onSet_Z W φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖vact (onSet W pauliZMat) φ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

lemma norm_vact_zFlip (κ : V → Fin 2) (φ : VState V) : ‖vact (zFlip κ) φ‖ = ‖φ‖ := by
  rw [zFlip_eq_onSet, norm_vact_onSet_Z]

/-- **The claim `GraphBasisBridge`.** -/
theorem bridge_claim : GraphBasisBridge.{u} :=
  ⟨fun _ _ _ => ⟨⟨kSet_injective, kSet_surjective⟩, fun κ => ⟨kSign_eq_wSign κ, zFlip_eq_onSet κ⟩⟩,
    fun _ C κ => by rw [clusterStateOf, zFlip_eq_onSet]; rfl⟩

/-- **RBB03 Eq. (13)** for any graph: `σ_z^{(a)} K_b σ_z^{(a)†} = (-1)^{δ_{a,b}} K_b`. -/
theorem Z_conj_corrOp (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    onSite a pauliZMat * corrOp G b * (onSite a pauliZMat)ᴴ =
      (-1 : ℂ) ^ (if a = b then 1 else 0) • corrOp G b := by
  have hZh : (onSite a pauliZMat)ᴴ = onSite a pauliZMat := by
    rw [← onSite_conjTranspose, pauliZMat_conjTranspose']
  have hZZ : onSite a pauliZMat * onSite a pauliZMat = 1 := by
    rw [← onSite_mul, pauliZMat_mul_self', onSite_one]
  rw [hZh]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, pow_one, neg_one_smul]
    rw [onSite_Z_anticommute G a, neg_mul, mul_assoc, hZZ, mul_one]
  · simp only [hab, ↓reduceIte, pow_zero, one_smul]
    rw [onSite_Z_commute G (Ne.symm hab), mul_assoc, hZZ, mul_one]

end Bits

/-! ## Clusters -/

variable {d : ℕ} (C : Finset (Site d))

lemma clusterStateOf_eq_graphBasis (κ : C → Fin 2) :
    clusterStateOf C κ = graphBasis (clusterGraph C) (kSet κ) := by
  rw [clusterStateOf, zFlip_eq_onSet]
  rfl

/-- `ClusterEqs` with the bits `κ` is GRAPHBASIS's eigen-equations with `W = {a | κ_a = 1}`. -/
lemma clusterEqs_iff (κ : C → Fin 2) (φ : VState C) :
    ClusterEqs C κ φ ↔ ∀ a, vact (corrOp (clusterGraph C) a) φ = wSign (kSet κ) a • φ := by
  rw [ClusterEqs, kSign_eq_wSign]

/-! ### `κ ≡ 0` (Eqs. (2), (7), (11), (12)) -/

/-- `σ_x^{(a)} |+⟩_C = |+⟩_C`. -/
lemma X_plus (a : C) :
    vact (onSite a pauliXMat) (prodState fun _ => plus) = prodState fun _ => plus := by
  have h := corrOp_graphState (⊥ : SimpleGraph C) a
  rwa [corrOp_bot, graphState_empty_graph] at h

lemma clusterEqs_zero : ClusterEqs C 0 (clusterState C) := by
  intro a
  simp only [kSign, Pi.zero_apply, Fin.val_zero, pow_zero, one_smul]
  exact corrOp_graphState _ a

/-- **The claim `ClusterStabilizer`.** -/
theorem clusterStabilizer_claim : ClusterStabilizer := fun _ C =>
  ⟨fun a => corrOp_eq_source _ a, X_plus C, entangler_conj_X C,
    fun a => by rw [entangler_conj_X]; exact (corrOp_graphState _ a).symm,
    norm_graphState _, clusterEqs_zero C⟩

/-! ### Uniqueness (pp. 2–3) -/

/-- Vectors that obey (1) with different bits are orthogonal. -/
lemma inner_eq_zero_of_ne {κ κ' : C → Fin 2} {φ ψ : VState C} (hne : κ ≠ κ')
    (hφ : ClusterEqs C κ φ) (hψ : ClusterEqs C κ' ψ) : ⟪ψ, φ⟫_ℂ = 0 :=
  (graphStateBasis _ (clusterGraph C)).1 ψ φ (kSign κ') (kSign κ) hψ hφ
    fun h => hne (kSign_injective h).symm

lemma clusterEqs_clusterStateOf (κ : C → Fin 2) : ClusterEqs C κ (clusterStateOf C κ) := by
  rw [clusterEqs_iff, clusterStateOf_eq_graphBasis]
  exact (eigenvalues _ (clusterGraph C)).2.1 (kSet κ)

lemma norm_clusterStateOf (κ : C → Fin 2) : ‖clusterStateOf C κ‖ = 1 := by
  rw [clusterStateOf_eq_graphBasis]
  exact (graphStateBasis _ (clusterGraph C)).2.2.1.1 (kSet κ)

/-- Every vector that obeys (1) with `κ` is a multiple of the representative. -/
lemma eq_smul_clusterStateOf {κ : C → Fin 2} {φ : VState C} (hφ : ClusterEqs C κ φ) :
    ∃ c : ℂ, φ = c • clusterStateOf C κ := by
  rw [clusterEqs_iff] at hφ
  rw [clusterStateOf_eq_graphBasis]
  exact (jointEigenspaces _ (clusterGraph C)).2.2.1 (kSet κ) φ hφ

/-- Two unit vectors that obey (1) with the same `κ` are the same up to a global phase. -/
lemma vEqUpToPhase_of_clusterEqs {κ : C → Fin 2} {φ ψ : VState C} (h1 : ‖φ‖ = 1)
    (h2 : ‖ψ‖ = 1) (hφ : ClusterEqs C κ φ) (hψ : ClusterEqs C κ ψ) : VEqUpToPhase φ ψ := by
  obtain ⟨c, rfl⟩ := eq_smul_clusterStateOf C hφ
  obtain ⟨c', rfl⟩ := eq_smul_clusterStateOf C hψ
  have hr := norm_clusterStateOf C κ
  rw [norm_smul, hr, mul_one] at h1 h2
  have hc'0 : c' ≠ 0 := by
    intro h
    rw [h, norm_zero] at h2
    exact zero_ne_one h2
  refine ⟨c * c'⁻¹, by rw [norm_mul, norm_inv, h1, h2, inv_one, one_mul], ?_⟩
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc'0, mul_one]

/-- The representatives form an orthonormal basis indexed by the bits. -/
lemma exists_onb : ∃ b : OrthonormalBasis (C → Fin 2) ℂ (VState C), ⇑b = clusterStateOf C := by
  let e : (C → Fin 2) ≃ Finset C := Equiv.ofBijective kSet ⟨kSet_injective, kSet_surjective⟩
  refine ⟨(graphONB' (clusterGraph C)).reindex e.symm, ?_⟩
  funext κ
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, coe_graphONB',
    clusterStateOf_eq_graphBasis]
  rfl

/-- **The claim `Uniqueness`.** -/
theorem uniqueness_claim : Uniqueness := fun _ C =>
  ⟨fun _ _ _ _ hne hφ hψ => inner_eq_zero_of_ne C hne hφ hψ,
    fun κ => ⟨clusterEqs_clusterStateOf C κ, norm_clusterStateOf C κ⟩,
    fun _ _ hφ => eq_smul_clusterStateOf C hφ,
    fun _ _ _ h1 h2 hφ hψ => vEqUpToPhase_of_clusterEqs C h1 h2 hφ hψ,
    exists_onb C,
    by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]⟩

/-! ### Phase flips (Eqs. (13)–(14)) -/

/-- **RBB03 Eq. (14)**: a vector with bits `κ`, flipped by `⊗σ_z^{Δκ}`, has bits `κ + Δκ`. -/
theorem clusterEqs_zFlip {κ : C → Fin 2} (Δκ : C → Fin 2) {φ : VState C}
    (hφ : ClusterEqs C κ φ) : ClusterEqs C (κ + Δκ) (vact (zFlip Δκ) φ) := by
  intro a
  rw [zFlip_eq_onSet, ← vact_mul_apply, corrOp_mul_onSet, vact_smul, _root_.smul_apply,
    vact_mul_apply, hφ a, map_smul, smul_smul, kSign_add, kSign_eq_wSign Δκ]

/-- **RBB03 Eq. (14) for the representatives.** -/
theorem zFlip_clusterStateOf (κ Δκ : C → Fin 2) :
    vact (zFlip Δκ) (clusterStateOf C κ) = clusterStateOf C (κ + Δκ) := by
  rw [clusterStateOf, clusterStateOf, ← vact_mul_apply, zFlip_mul]

/-- **The claim `PhaseFlips`.** -/
theorem phaseFlips_claim : PhaseFlips := fun _ C =>
  ⟨fun a b => Z_conj_corrOp _ a b, fun κ Δκ => zFlip_mul κ Δκ,
    fun _ Δκ _ hφ => clusterEqs_zFlip C Δκ hφ, zFlip_clusterStateOf C,
    fun _ Δκ φ _ h1 h2 hφ hψ =>
      vEqUpToPhase_of_clusterEqs C (by rw [norm_vact_zFlip, h1]) h2 (clusterEqs_zFlip C Δκ hφ) hψ⟩

end

end QCertBench.CLUSTER
