import QCertBench.GRAPHBASIS.Comm

/-!
# GRAPHBASIS: the eigenvalues, the orthonormal basis and the joint eigenspaces

HDERVB06 Proposition 3 and its proof (p. 16), for a graph state `|G⟩` given two facts that
GRAPHSTATE proves (HDERVB06 Proposition 2 and the "graph state vector"): `‖|G⟩‖ = 1` (`hn`) and
`K_a |G⟩ = |G⟩` for every `a` (`hs`). `Main` supplies them from GRAPHSTATE's theorem (reading
choice R10).

* Eq. (31): `K_a |W⟩ = K_a σ_z^W |G⟩ = (-1)^{W_a} σ_z^W K_a |G⟩ = (-1)^{W_a} |W⟩`.
* Common eigenvectors with different eigenvalue tuples are orthogonal (the `K_a` are Hermitian).
* `⟨W|W⟩ = ⟨G|σ_z^W σ_z^W|G⟩ = 1`; for `W ≠ W'` the sign tuples differ, so `⟨W|W'⟩ = 0`.
* `2^{|V|}` orthonormal vectors in the `2^{|V|}`-dimensional `𝓗_V` are an orthonormal basis.
* A joint eigenvector is orthogonal to every `|W'⟩` with another sign tuple, so its expansion in
  the basis has one term.
-/

namespace QCertBench.GRAPHBASIS

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
open scoped InnerProductSpace

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Signs -/

omit [Fintype V] in
/-- Two different sets have different sign tuples. -/
lemma wSign_inj : Function.Injective (wSign : Finset V → V → ℂ) := by
  intro W W' h
  ext a
  have ha := congrFun h a
  rw [wSign_eq_ite, wSign_eq_ite] at ha
  by_cases h1 : a ∈ W <;> by_cases h2 : a ∈ W' <;> simp only [h1, h2, ↓reduceIte] at ha ⊢ <;>
    norm_num at ha

omit [Fintype V] in
lemma wSign_ne_of_ne {W W' : Finset V} (h : W ≠ W') : ∃ a, wSign W a ≠ wSign W' a :=
  Function.ne_iff.1 fun h' => h (wSign_inj h')

/-! ## Orthogonality of common eigenvectors (any graph) -/

/-- **Common eigenvectors of the `K_a` with different eigenvalue tuples are orthogonal** (HDERVB06
p. 16), because the `K_a` are Hermitian. -/
lemma inner_eq_zero_of_eigen (G : SimpleGraph V) [DecidableRel G.Adj] {φ ψ : VState V}
    {s t : V → ℂ} (hφ : ∀ a, vact (corrOp G a) φ = s a • φ)
    (hψ : ∀ a, vact (corrOp G a) ψ = t a • ψ) (hst : s ≠ t) : ⟪φ, ψ⟫_ℂ = 0 := by
  by_contra h0
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    exact h0 (inner_zero_left _)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hst
  have hreal : starRingEnd ℂ (s a) = s a := by
    have h1 := inner_vact_of_hermitian (corrOp_conjTranspose G a) φ φ
    rw [hφ a, inner_smul_left, inner_smul_right] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.2 hφ0) h1
  have h2 := inner_vact_of_hermitian (corrOp_conjTranspose G a) φ ψ
  rw [hφ a, hψ a, inner_smul_left, inner_smul_right, hreal] at h2
  exact ha (mul_right_cancel₀ h0 h2)

/-! ## The graph-state basis -/

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `|∅⟩_G = |G⟩`. -/
lemma graphBasis_empty : graphBasis G ∅ = graphState G := by
  rw [graphBasis, onSet_empty, vact_one_apply]

section Given

variable (hn : ‖graphState G‖ = 1) (hs : ∀ a, vact (corrOp G a) (graphState G) = graphState G)

include hs in
/-- **HDERVB06 Eqs. (29), (31)**: `K_a |W⟩_G = (-1)^{W_a} |W⟩_G`. -/
lemma corrOp_graphBasis (W : Finset V) (a : V) :
    vact (corrOp G a) (graphBasis G W) = wSign W a • graphBasis G W := by
  rw [graphBasis, ← vact_mul_apply, corrOp_mul_onSet, vact_smul, _root_.smul_apply,
    vact_mul_apply, hs]

include hn hs in
/-- **`⟨W|W'⟩ = δ_{WW'}`** (HDERVB06 p. 16). -/
lemma inner_graphBasis (W W' : Finset V) :
    ⟪graphBasis G W, graphBasis G W'⟫_ℂ = if W = W' then 1 else 0 := by
  by_cases h : W = W'
  · subst h
    rw [graphBasis, inner_onSet_Z, inner_self_eq_norm_sq_to_K, hn]
    simp
  · simp only [h, ↓reduceIte]
    exact inner_eq_zero_of_eigen G (corrOp_graphBasis hs W) (corrOp_graphBasis hs W')
      fun h' => h (wSign_inj h')

include hn hs in
lemma orthonormal_graphBasis : Orthonormal ℂ (graphBasis G) :=
  orthonormal_iff_ite.2 (inner_graphBasis hn hs)

lemma card_finset_eq_finrank :
    Fintype.card (Finset V) = Module.finrank ℂ (VState V) := by
  rw [Fintype.card_finset, finrank_vstate]

include hn hs in
lemma span_graphBasis : ⊤ ≤ Submodule.span ℂ (Set.range (graphBasis G)) := by
  have hb := (basisOfOrthonormalOfCardEqFinrank (orthonormal_graphBasis hn hs)
    card_finset_eq_finrank).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at hb
  rw [hb]

/-- **The graph-state basis** as an orthonormal basis of `𝓗_V` indexed by the subsets of `V`. -/
def graphONB : OrthonormalBasis (Finset V) ℂ (VState V) :=
  OrthonormalBasis.mk (orthonormal_graphBasis hn hs) (span_graphBasis hn hs)

lemma coe_graphONB : ⇑(graphONB hn hs) = graphBasis G :=
  OrthonormalBasis.coe_mk _ _

include hn hs in
lemma graphBasis_ne_zero (W : Finset V) : graphBasis G W ≠ 0 :=
  (orthonormal_graphBasis hn hs).ne_zero W

include hn hs in
lemma norm_graphBasis (W : Finset V) : ‖graphBasis G W‖ = 1 :=
  (orthonormal_graphBasis hn hs).1 W

/-! ## Joint eigenspaces -/

include hn hs in
/-- A joint eigenvector with the eigenvalues `(-1)^{W_a}` is a multiple of `|W⟩_G`. -/
lemma eq_smul_graphBasis {W : Finset V} {φ : VState V}
    (hφ : ∀ a, vact (corrOp G a) φ = wSign W a • φ) :
    φ = ⟪graphBasis G W, φ⟫_ℂ • graphBasis G W := by
  conv_lhs => rw [← (graphONB hn hs).sum_repr' φ]
  rw [coe_graphONB, Finset.sum_eq_single W]
  · intro W' _ hW'
    rw [inner_eq_zero_of_eigen G (corrOp_graphBasis hs W') hφ fun h => hW' (wSign_inj h),
      zero_smul]
  · intro h
    exact absurd (Finset.mem_univ W) h

include hn hs in
/-- Every non-zero joint eigenvector has the eigenvalues `(-1)^{W_a}` of some `W`. -/
lemma exists_eq_wSign {s : V → ℂ} {φ : VState V} (hφ0 : φ ≠ 0)
    (hφ : ∀ a, vact (corrOp G a) φ = s a • φ) : ∃ W : Finset V, s = wSign W ∧
      ∃ c : ℂ, φ = c • graphBasis G W := by
  have hex : ∃ W : Finset V, ⟪graphBasis G W, φ⟫_ℂ ≠ 0 := by
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    apply hφ0
    rw [← (graphONB hn hs).sum_repr' φ, coe_graphONB]
    simp [hall]
  obtain ⟨W, hW⟩ := hex
  have hsW : s = wSign W := by
    by_contra hne
    exact hW (inner_eq_zero_of_eigen G (corrOp_graphBasis hs W) hφ fun h => hne h.symm)
  refine ⟨W, hsW, _, eq_smul_graphBasis hn hs ?_⟩
  intro a
  rw [hφ a, hsW]

include hn hs in
/-- The joint eigenspace for the eigenvalues `(-1)^{W_a}` is the line through `|W⟩_G`. -/
lemma jointEigenspace_eq (W : Finset V) :
    (⨅ a : V, Module.End.eigenspace (vact (corrOp G a) : VState V →ₗ[ℂ] VState V) (wSign W a)) =
      Submodule.span ℂ {graphBasis G W} := by
  ext φ
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hφ
    exact ⟨_, (eq_smul_graphBasis hn hs hφ).symm⟩
  · rintro ⟨c, rfl⟩ a
    rw [map_smul, corrOp_graphBasis hs, smul_comm]

include hn hs in
/-- **`JointEigenspaces`** for one graph. -/
lemma jointEigenspaces_of :
    (∀ W : Finset V,
      (⨅ a : V, Module.End.eigenspace (vact (corrOp G a) : VState V →ₗ[ℂ] VState V)
        (wSign W a)) = Submodule.span ℂ {graphBasis G W}) ∧
    (∀ W : Finset V,
      Module.finrank ℂ
        (⨅ a : V, Module.End.eigenspace (vact (corrOp G a) : VState V →ₗ[ℂ] VState V)
          (wSign W a) : Submodule ℂ (VState V)) = 1) ∧
    (∀ (W : Finset V) (φ : VState V), (∀ a : V, vact (corrOp G a) φ = wSign W a • φ) →
      ∃ c : ℂ, φ = c • graphBasis G W) ∧
    (∀ (W : Finset V) (φ : VState V), ‖φ‖ = 1 → (∀ a : V, vact (corrOp G a) φ = wSign W a • φ) →
      VEqUpToPhase φ (graphBasis G W)) ∧
    ∀ (s : V → ℂ) (φ : VState V), φ ≠ 0 → (∀ a : V, vact (corrOp G a) φ = s a • φ) →
      ∃ W : Finset V, s = wSign W ∧ ∃ c : ℂ, φ = c • graphBasis G W := by
  refine ⟨jointEigenspace_eq hn hs, fun W => ?_, fun W φ hφ => ⟨_, eq_smul_graphBasis hn hs hφ⟩,
    fun W φ h1 hφ => ?_, fun s φ h0 hφ => exists_eq_wSign hn hs h0 hφ⟩
  · rw [jointEigenspace_eq hn hs]
    exact finrank_span_singleton (graphBasis_ne_zero hn hs W)
  · refine ⟨_, ?_, eq_smul_graphBasis hn hs hφ⟩
    have h := congrArg norm (eq_smul_graphBasis hn hs hφ)
    rwa [h1, norm_smul, norm_graphBasis hn hs W, mul_one, eq_comm] at h

end Given

end

end QCertBench.GRAPHBASIS
