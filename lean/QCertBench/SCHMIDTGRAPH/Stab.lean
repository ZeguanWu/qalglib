import QCertBench.SCHMIDTGRAPH.Rank

/-!
# SCHMIDTGRAPH: the stabilizer form of `ρ^A_G` (HDERVB06 Eqs. (112), (114))

HDERVB06's proof: `|G⟩⟨G| = 2^{−N} Σ_{σ∈𝒮} σ` (Eq. (30), item GRAPHBASIS's `stabilizerProjector`), and the
partial trace over `B` of a Pauli string `σ = c σ_A ⊗ σ_B` is `2^{|B|} c σ_A` when `σ_B = 1` and `0`
otherwise ("`tr_b(σ^b_{i_b}) = 2δ_{i_b 0}`"). Every element of `𝒮` is such a string (item PAULI's
`pauliGroup`). Then `𝒮_A` is a group under the product of the restrictions, so
`(Σ_{σ∈𝒮_A} σ)² = |𝒮_A| Σ_{σ∈𝒮_A} σ` (Eq. (118)).
-/

namespace QCertBench.SCHMIDTGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY

noncomputable section

universe u

/-! ## Traces of Pauli strings -/

section Pauli

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma trace_siteProd (F : X → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteProd F).trace = ∏ x, (F x).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, siteProd_apply]
  rw [Fintype.prod_sum]

lemma trace_pauliMat (k : Fin 4) : (pauliMat k).trace = if k = 0 then 2 else 0 := by
  fin_cases k <;>
    simp [pauliMat, Matrix.trace, Fin.sum_univ_two, pauliXMat, pauliYMat, pauliZMat]

lemma trace_vPauli (t : X → Fin 4) :
    (vPauli t).trace = if ∀ x, t x = 0 then (2 : ℂ) ^ Fintype.card X else 0 := by
  rw [vPauli, trace_siteProd]
  simp only [trace_pauliMat]
  split_ifs with h
  · simp [h]
  · obtain ⟨x, hx⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])

lemma vPauli_zero : vPauli (fun _ : X => (0 : Fin 4)) = 1 := by
  rw [vPauli]
  exact siteProd_one

lemma vPauli_ne_zero (t : X → Fin 4) : vPauli t ≠ 0 := by
  intro h
  have h1 : vPauli t * vPauli t = 1 := vPauli_mul_self t
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

omit [Fintype X] [DecidableEq X] in
lemma opTensor_smul_left {Y : Type*} [Fintype Y] [DecidableEq Y] (c : ℂ) (P : VOp X) (Q : VOp Y) :
    opTensor (c • P) Q = c • opTensor P Q := by
  ext z z'
  simp only [opTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

end Pauli

/-! ## Stabilizer elements across the cut -/

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma relabelOp_symm_vPauli (A : Finset V) (t : V → Fin 4) :
    relabelOp (splitEquiv A).symm (vPauli t) =
      opTensor (vPauli fun a : {a // a ∈ A} => t a.1) (vPauli fun b : {b // b ∉ A} => t b.1) := by
  apply relabelOp_injective (splitEquiv A)
  rw [relabelOp_relabelOp_symm, vPauli, vPauli, vPauli, relabelOp_opTensor_siteProd]
  refine siteProd_congr fun c => ?_
  by_cases hc : c ∈ A
  · rw [show c = (⟨c, hc⟩ : {a // a ∈ A}).1 from rfl, splitEquiv_symm_left]
    rfl
  · rw [show c = (⟨c, hc⟩ : {b // b ∉ A}).1 from rfl, splitEquiv_symm_right]
    rfl

/-- Every stabilizer element is a scalar multiple of a vertex Pauli string (item PAULI). -/
lemma stab_pauli (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) {σ : UOp n}
    (hσ : σ ∈ graphStabilizer G e) :
    ∃ (c : ℂ) (t : V → Fin 4), c ≠ 0 ∧ relabelOp e.symm (σ : Op n) = c • vPauli t := by
  have hp : σ ∈ pauliGroup n := (Subgroup.mem_inf.1 (graphStabilizer_le_stab G e hσ)).1
  obtain ⟨k, s, hs⟩ := (mem_pauliGroup_iff σ).1 hp
  refine ⟨Complex.I ^ (k : ℕ), fun v => s (e v), pow_ne_zero _ Complex.I_ne_zero, ?_⟩
  rw [hs, relabelOp_smul, ← vPauli_fin, relabelOp_vPauli]
  rfl

/-- The operator `σ` on the split register `A ⊕ B`. -/
def splitStab (A : Finset V) {n : ℕ} (e : V ≃ Fin n) (σ : UOp n) : VOp ({a // a ∈ A} ⊕ {b // b ∉ A}) :=
  relabelOp (splitEquiv A).symm (relabelOp e.symm (σ : Op n))

/-- The restriction `σ_A = 2^{−|B|} tr_B σ`. -/
def restrictStab (A : Finset V) {n : ℕ} (e : V ≃ Fin n) (σ : UOp n) : VOp {a // a ∈ A} :=
  ((2 : ℂ) ^ Fintype.card {b // b ∉ A})⁻¹ • ptraceR (splitStab A e σ)

/-- `σ` is supported in `A`. -/
def Supported (A : Finset V) {n : ℕ} (e : V ≃ Fin n) (σ : UOp n) : Prop :=
  ∃ σA, splitStab A e σ = opTensor σA 1

lemma trace_one_vop (B : Type*) [Fintype B] [DecidableEq B] :
    (1 : VOp B).trace = (2 : ℂ) ^ Fintype.card B := by
  rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

lemma restrictStab_of_supported (A : Finset V) {n : ℕ} (e : V ≃ Fin n) {σ : UOp n} {σA : VOp {a // a ∈ A}}
    (h : splitStab A e σ = opTensor σA 1) : restrictStab A e σ = σA := by
  rw [restrictStab, h, ptraceR_opTensor, trace_one_vop, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
    one_smul]

open Classical in
lemma ptraceR_splitStab (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ} (e : V ≃ Fin n)
    {σ : UOp n} (hσ : σ ∈ graphStabilizer G e) :
    ptraceR (splitStab A e σ) =
      if Supported A e σ then (2 : ℂ) ^ Fintype.card {b // b ∉ A} • restrictStab A e σ else 0 := by
  split_ifs with hs
  · rw [restrictStab, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · obtain ⟨c, t, hc, ht⟩ := stab_pauli G e hσ
    have hform : splitStab A e σ = c • opTensor (vPauli fun a : {a // a ∈ A} => t a.1)
        (vPauli fun b : {b // b ∉ A} => t b.1) := by
      rw [splitStab, ht, relabelOp_smul, relabelOp_symm_vPauli]
    rw [hform, ptraceR_smul, ptraceR_opTensor, trace_vPauli]
    rw [ite_eq_right]
    · simp
    · intro hall
      exact absurd ⟨c • vPauli fun a : {a // a ∈ A} => t a.1, by
        rw [hform, show (vPauli fun b : {b // b ∉ A} => t b.1) = 1 by
          rw [show (fun b : {b // b ∉ A} => t b.1) = fun _ => 0 from funext hall]
          exact vPauli_zero, opTensor_smul_left]⟩ hs

lemma splitStab_injective (A : Finset V) {n : ℕ} (e : V ≃ Fin n) :
    Function.Injective (splitStab A e) := fun _ _ h =>
  Subtype.ext (relabelOp_injective _ (relabelOp_injective _ h))

/-! ## `𝒮_A` -/

lemma stabA_eq_image (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ} (e : V ≃ Fin n) :
    stabA G A e = restrictStab A e '' {σ | σ ∈ graphStabilizer G e ∧ Supported A e σ} := by
  ext σA
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨σ, ⟨hσ, σA, h⟩, restrictStab_of_supported A e h⟩
  · rintro ⟨σ, ⟨hσ, σA', h⟩, rfl⟩
    exact ⟨σ, hσ, by rw [restrictStab_of_supported A e h]; exact h⟩

lemma restrictStab_injOn (A : Finset V) {n : ℕ} (e : V ≃ Fin n) (S : Set (UOp n))
    (hS : ∀ σ ∈ S, Supported A e σ) : Set.InjOn (restrictStab A e) S := by
  intro σ hσ σ' hσ' h
  obtain ⟨σA, hA⟩ := hS σ hσ
  obtain ⟨σA', hA'⟩ := hS σ' hσ'
  rw [restrictStab_of_supported A e hA, restrictStab_of_supported A e hA'] at h
  exact splitStab_injective A e (by rw [hA, hA', h])

lemma finite_stab (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : V ≃ Fin n) :
    (graphStabilizer G e : Set (UOp n)).Finite :=
  (stabilizerProjector V G n e).1

lemma finite_stabA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ} (e : V ≃ Fin n) :
    (stabA G A e).Finite := by
  rw [stabA_eq_image]
  exact ((finite_stab G e).subset fun σ hσ => hσ.1).image _

lemma ptraceR_sum {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (f : ι → VOp (X ⊕ Y)) : ptraceR (∑ i ∈ s, f i) = ∑ i ∈ s, ptraceR (f i) := by
  ext x x'
  simp only [ptraceR, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

lemma card_split (A : Finset V) : A.card + Fintype.card {b // b ∉ A} = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have := A.card_le_univ
  omega

/-- **HDERVB06 Eq. (112).** -/
theorem stabilizerSum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ}
    (e : V ≃ Fin n) :
    rhoA G A = ((2 : ℂ) ^ A.card)⁻¹ • ∑ᶠ σ ∈ stabA G A e, σ := by
  classical
  have hfin := finite_stab G e
  set T := hfin.toFinset
  have hproj := (stabilizerProjector V G n e).2.2.2
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hproj
  -- the stabilizer sum, traced over `B`
  have h1 : rhoA G A = ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ σ ∈ T, ptraceR (splitStab A e σ) := by
    rw [rhoA, hproj, relabelOp_smul, relabelOp_sum, ptraceR_smul, ptraceR_sum]
    rfl
  have h2 : ∑ σ ∈ T, ptraceR (splitStab A e σ) =
      (2 : ℂ) ^ Fintype.card {b // b ∉ A} • ∑ σ ∈ T.filter (Supported A e), restrictStab A e σ := by
    rw [Finset.sum_filter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [ptraceR_splitStab G A e ((Set.Finite.mem_toFinset hfin).1 hσ)]
    split_ifs <;> simp
  have h3 : ∑ᶠ σ ∈ stabA G A e, σ = ∑ σ ∈ T.filter (Supported A e), restrictStab A e σ := by
    rw [stabA_eq_image, finsum_mem_image (restrictStab_injOn A e _ fun σ hσ => hσ.2),
      ← finsum_mem_coe_finset]
    congr 1
    ext σ
    simp [T]
  rw [h1, h2, h3, smul_smul, ← card_split A, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero),
    mul_one]

/-! ## `𝒮_A` is closed under products (HDERVB06 Eq. (118)) -/

lemma supported_mul {A : Finset V} {n : ℕ} {e : V ≃ Fin n} {σ τ : UOp n}
    (hσ : Supported A e σ) (hτ : Supported A e τ) :
    Supported A e (σ * τ) ∧ restrictStab A e (σ * τ) = restrictStab A e σ * restrictStab A e τ := by
  obtain ⟨σA, hA⟩ := hσ
  obtain ⟨τA, hB⟩ := hτ
  have h : splitStab A e (σ * τ) = opTensor (σA * τA) 1 := by
    rw [splitStab, Submonoid.coe_mul, relabelOp_mul, relabelOp_mul]
    rw [splitStab] at hA hB
    rw [hA, hB, opTensor_mul, one_mul]
  exact ⟨⟨_, h⟩, by rw [restrictStab_of_supported A e h, restrictStab_of_supported A e hA,
    restrictStab_of_supported A e hB]⟩

lemma supported_inv {A : Finset V} {n : ℕ} {e : V ≃ Fin n} {σ : UOp n} (hσ : Supported A e σ) :
    Supported A e σ⁻¹ ∧ restrictStab A e σ⁻¹ * restrictStab A e σ = 1 := by
  obtain ⟨σA, hA⟩ := hσ
  have hinv : ((σ⁻¹ : UOp n) : Op n) = (σ : Op n)ᴴ := by
    rw [← star_eq_conjTranspose]
    rfl
  have h : splitStab A e σ⁻¹ = opTensor σAᴴ 1 := by
    rw [splitStab, hinv, relabelOp_conjTranspose, relabelOp_conjTranspose]
    rw [splitStab] at hA
    rw [hA, opTensor_conjTranspose, conjTranspose_one]
  refine ⟨⟨_, h⟩, ?_⟩
  have h1 := (supported_mul ⟨_, h⟩ ⟨_, hA⟩).2
  rw [inv_mul_cancel] at h1
  rw [← h1, restrictStab_of_supported A e (σA := 1)]
  rw [splitStab, OneMemClass.coe_one, relabelOp_one, relabelOp_one, opTensor_one]

/-- Left multiplication by an element of `𝒮_A` permutes `𝒮_A`. -/
lemma mul_image_stabA (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ} (e : V ≃ Fin n)
    {τ : VOp {a // a ∈ A}} (hτ : τ ∈ stabA G A e) :
    (τ * ·) '' stabA G A e = stabA G A e ∧ Set.InjOn (τ * ·) (stabA G A e) := by
  rw [stabA_eq_image] at hτ ⊢
  obtain ⟨ρ, ⟨hρ, hρs⟩, rfl⟩ := hτ
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨σ, ⟨hσ, hσs⟩, rfl⟩, rfl⟩
      exact ⟨ρ * σ, ⟨mul_mem hρ hσ, (supported_mul hρs hσs).1⟩, (supported_mul hρs hσs).2⟩
    · rintro ⟨σ, ⟨hσ, hσs⟩, rfl⟩
      refine ⟨restrictStab A e (ρ⁻¹ * σ), ⟨ρ⁻¹ * σ,
        ⟨mul_mem (inv_mem hρ) hσ, (supported_mul (supported_inv hρs).1 hσs).1⟩, rfl⟩, ?_⟩
      show restrictStab A e ρ * restrictStab A e (ρ⁻¹ * σ) = restrictStab A e σ
      rw [← (supported_mul hρs (supported_mul (supported_inv hρs).1 hσs).1).2, mul_inv_cancel_left]
  · rintro _ ⟨σ, ⟨hσ, hσs⟩, rfl⟩ _ ⟨σ', ⟨hσ', hσs'⟩, rfl⟩ h
    have h' := congrArg (restrictStab A e ρ⁻¹ * ·) h
    simp only [← mul_assoc, (supported_inv hρs).2, one_mul] at h'
    exact h'

/-- **HDERVB06 Eq. (114).** -/
theorem projectorForm_apply (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {n : ℕ}
    (e : V ≃ Fin n) :
    rhoA G A * rhoA G A = ((stabA G A e).ncard / (2 : ℂ) ^ A.card) • rhoA G A := by
  classical
  have hfin := finite_stabA G A e
  set S := hfin.toFinset
  have hsum : ∀ τ ∈ S, ∑ σ ∈ S, τ * σ = ∑ σ ∈ S, σ := by
    intro τ hτ
    have hτ' := (Set.Finite.mem_toFinset hfin).1 hτ
    obtain ⟨himg, hinj⟩ := mul_image_stabA G A e hτ'
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, ← finsum_mem_eq_finite_toFinset_sum _ hfin]
    have h := finsum_mem_image (f := fun x : VOp {a // a ∈ A} => x) hinj
    rw [himg] at h
    exact h.symm
  rw [stabilizerSum_apply G A e, finsum_mem_eq_finite_toFinset_sum _ hfin, smul_mul_smul_comm,
    Finset.sum_mul_sum, Finset.sum_congr rfl hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, smul_smul, Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ring

end

end QCertBench.SCHMIDTGRAPH
