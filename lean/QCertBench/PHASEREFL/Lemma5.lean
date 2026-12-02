import QCertBench.PHASEREFL.Factors

/-!
# PHASEREFL: BHMT Lemma 5 and the invariant plane

BHMT (arXiv:quant-ph/0005055v1, p. 11) state Lemma 5 without proof. It is the direct computation from
Eq. (10), as for Lemma 1 (item `ROT2`): `S_χ(φ)Ψ₁ = e^{iφ}Ψ₁`, `S_χ(φ)Ψ₀ = Ψ₀`, `⟨Ψ|Ψ₁⟩ = a`,
`⟨Ψ|Ψ₀⟩ = 1 − a` (for a unit `Ψ`), and `𝒜 S₀(ϕ) 𝒜⁻¹ x = x + (e^{iϕ} − 1)⟨Ψ|x⟩Ψ` with `Ψ = Ψ₁ + Ψ₀`.
`lemma5_all` holds for every `a`, including `a ∈ {0, 1}`; the statement keeps BHMT's `0 < a < 1`.
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- BHMT Lemma 5's two identities, for every unit `ψ` (no condition on `a`). -/
theorem lemma5_all (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1)
    (φ₀ φ : ℝ) :
    phaseIter K ψ φ₀ φ (ROT2.good K ψ) =
        (expI φ * ((1 - expI φ₀) * (ROT2.succProb K ψ : ℂ) - 1)) • ROT2.good K ψ +
          (expI φ * (1 - expI φ₀) * (ROT2.succProb K ψ : ℂ)) • ROT2.bad K ψ ∧
      phaseIter K ψ φ₀ φ (ROT2.bad K ψ) =
        ((1 - expI φ₀) * (1 - (ROT2.succProb K ψ : ℂ))) • ROT2.good K ψ -
          ((1 - expI φ₀) * (ROT2.succProb K ψ : ℂ) + expI φ₀) • ROT2.bad K ψ := by
  have hg := inner_good K ψ
  have hb := inner_bad K hψ
  have hsum := ROT2.good_add_bad K ψ
  rw [phaseIter_apply, phaseIter_apply, phaseSub_of_mem φ (ROT2.good_mem K ψ),
    phaseSub_of_mem_orthogonal φ (ROT2.bad_mem K ψ), phaseState_apply, phaseState_apply,
    inner_smul_right, hg, hb]
  clear hg hb
  generalize (ROT2.succProb K ψ : ℂ) = a
  generalize ROT2.good K ψ = g at hsum ⊢
  generalize ROT2.bad K ψ = b at hsum ⊢
  subst hsum
  constructor
  · module
  · module

/-- The plane `span{Ψ₁, Ψ₀}` is invariant, for every unit `ψ`. -/
theorem invariant_all (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1)
    (φ₀ φ : ℝ) :
    ∀ v ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ},
      phaseIter K ψ φ₀ φ v ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ} := by
  intro v hv
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hv
  obtain ⟨h1, h2⟩ := lemma5_all K hψ φ₀ φ
  have hg : ROT2.good K ψ ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hb : ROT2.bad K ψ ∈ Submodule.span ℂ {ROT2.good K ψ, ROT2.bad K ψ} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [map_add, map_smul, map_smul, h1, h2]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hg)
      (Submodule.smul_mem _ _ hb)))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hg)
      (Submodule.smul_mem _ _ hb)))

end Abstract

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **BHMT Lemma 5**, on any complex inner product space. -/
theorem lemma5_proof : Lemma5 E :=
  fun K _ _ hψ _ _ φ₀ φ => lemma5_all K hψ φ₀ φ

/-- **BHMT Lemma 5**, for `Q(𝒜, χ, ϕ, φ)` on `n` qubits. -/
theorem lemma5Qubits_proof : Lemma5Qubits := by
  intro n U χ hU _ _ φ₀ φ
  rw [act_genQ hU χ φ₀ φ]
  exact lemma5_all (AA.goodSub χ) (AA.norm_act_ket_zero hU) φ₀ φ

/-- **`Invariant`** (library block `phaserefl`). -/
theorem invariant_proof : Invariant E :=
  fun K _ _ hψ _ _ φ₀ φ => invariant_all K hψ φ₀ φ

end

end QCertBench.PHASEREFL
