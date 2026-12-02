import QCertBench.VREG.Split
import QCertBench.DENSITY.Main

/-!
# VREG: the bridge to DENSITY for a split, partial traces, and invariance

* For bijections `e_A : A ≃ Fin m`, `e_B : B ≃ Fin n`, the split `A ⊕ B` becomes CIRCUIT's
  `m + n` qubits: `vtensor ↦ tensor`, `opTensor ↦ kron`, `ptraceR, ptraceL ↦ trB, trA`, and
  CIRCUIT's measurement of one register leaves the partial bra (`DensityBridge`).
* The partial traces on `A ⊕ B` have DENSITY's properties, transported along the bridge
  (`PartialTrace`).
* Two bijections `V ≃ Fin n` differ by a permutation of wires, which acts as one unitary
  (`Invariance`).
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

universe u v

variable {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-! ## Relabelling as a linear map -/

/-- `relabelOp e` as a linear map. -/
def relabelOpₗ {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) : VOp V →ₗ[ℂ] VOp W where
  toFun := relabelOp e
  map_add' := relabelOp_add e
  map_smul' := relabelOp_smul e

/-! ## The split as CIRCUIT's joined registers -/

section DensityBridge

variable {m n : ℕ} (eA : A ≃ Fin m) (eB : B ≃ Fin n)

/-- The bijection `A ⊕ B ≃ Fin (m + n)`, `A` on the first `m` wires. -/
abbrev joinEquiv : A ⊕ B ≃ Fin (m + n) :=
  (eA.sumCongr eB).trans finSumFinEquiv

lemma append_comp_joinEquiv (x : Qubits m) (y : Qubits n) :
    (fun c => Fin.append x y (joinEquiv eA eB c)) = Sum.elim (fun a => x (eA a)) fun b => y (eB b) := by
  funext c
  rcases c with a | b
  · simp [joinEquiv, Fin.append_left]
  · simp [joinEquiv, Fin.append_right]

lemma state_ext_append {φ ψ : State (m + n)}
    (h : ∀ (x : Qubits m) (y : Qubits n), φ (Fin.append x y) = ψ (Fin.append x y)) : φ = ψ := by
  ext z
  rw [← append_split z]
  exact h _ _

lemma relabel_joinEquiv_vtensor (u : VState A) (v : VState B) :
    relabel (joinEquiv eA eB) (vtensor u v) = tensor (relabel eA u) (relabel eB v) := by
  refine state_ext_append fun x y => ?_
  rw [relabel_apply, append_comp_joinEquiv, vtensor_apply_elim, tensor_apply]
  simp only [Fin.append_left, Fin.append_right, relabel_apply]

lemma relabelOp_joinEquiv_opTensor (P : VOp A) (Q : VOp B) :
    relabelOp (joinEquiv eA eB) (opTensor P Q) = kron (relabelOp eA P) (relabelOp eB Q) := by
  refine op_ext_append fun x x' y y' => ?_
  rw [relabelOp_apply, append_comp_joinEquiv, append_comp_joinEquiv, opTensor_apply_elim,
    kron_apply, relabelOp_apply, relabelOp_apply]

lemma trB_relabelOp_joinEquiv (ρ : VOp (A ⊕ B)) :
    trB (relabelOp (joinEquiv eA eB) ρ) = relabelOp eA (ptraceR ρ) := by
  ext x x'
  rw [trB_apply, relabelOp_apply, ptraceR, Matrix.of_apply]
  rw [show (∑ y : Qubits n, relabelOp (joinEquiv eA eB) ρ (Fin.append x y) (Fin.append x' y)) =
      ∑ y : VQubits (Fin n), relabelOp (joinEquiv eA eB) ρ (Fin.append x y) (Fin.append x' y)
      from rfl, sum_labels eB]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [relabelOp_apply, append_comp_joinEquiv, append_comp_joinEquiv]
  simp only [Equiv.symm_apply_apply]

lemma trA_relabelOp_joinEquiv (ρ : VOp (A ⊕ B)) :
    trA (relabelOp (joinEquiv eA eB) ρ) = relabelOp eB (ptraceL ρ) := by
  ext y y'
  rw [trA_apply, relabelOp_apply, ptraceL, Matrix.of_apply]
  rw [show (∑ x : Qubits m, relabelOp (joinEquiv eA eB) ρ (Fin.append x y) (Fin.append x y')) =
      ∑ x : VQubits (Fin m), relabelOp (joinEquiv eA eB) ρ (Fin.append x y) (Fin.append x y')
      from rfl, sum_labels eA]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [relabelOp_apply, append_comp_joinEquiv, append_comp_joinEquiv]
  simp only [Equiv.symm_apply_apply]

lemma measProj_natAdd_relabel (ψ : VState (A ⊕ B)) (c : Qubits n) :
    measProj (Fin.natAddEmb m) c (relabel (joinEquiv eA eB) ψ) =
      tensor (relabel eA (braR (vket fun b => c (eB b)) ψ)) (ket c) := by
  refine state_ext_append fun x y => ?_
  have hy : Fin.append x y ∘ ⇑(Fin.natAddEmb m) = y := funext fun j => by simp
  rw [measProj_apply, hy, tensor_apply, relabel_apply, relabel_apply, braR_vket, ket_apply,
    append_comp_joinEquiv]
  simp only [Fin.append_left, Fin.append_right]
  by_cases h : y = c
  · subst h
    simp
  · simp [h]

lemma measProj_castAdd_relabel (ψ : VState (A ⊕ B)) (c : Qubits m) :
    measProj (Fin.castAddEmb n) c (relabel (joinEquiv eA eB) ψ) =
      tensor (ket c) (relabel eB (braL (vket fun a => c (eA a)) ψ)) := by
  refine state_ext_append fun x y => ?_
  have hx : Fin.append x y ∘ ⇑(Fin.castAddEmb n) = x := funext fun j => by simp
  rw [measProj_apply, hx, tensor_apply, relabel_apply, relabel_apply, braL_vket, ket_apply,
    append_comp_joinEquiv]
  simp only [Fin.append_left, Fin.append_right]
  by_cases h : x = c
  · subst h
    simp
  · simp [h]

lemma measure_natAdd (ψ : VState (A ⊕ B)) (c : Qubits n) :
    measProj (Fin.natAddEmb m) c (relabel (joinEquiv eA eB) ψ) =
        tensor (relabel eA (braR (vket fun b => c (eB b)) ψ)) (ket c) ∧
      prob (measProj (Fin.natAddEmb m)) (relabel (joinEquiv eA eB) ψ) c =
        ‖braR (vket fun b => c (eB b)) ψ‖ ^ 2 ∧
      post (measProj (Fin.natAddEmb m)) (relabel (joinEquiv eA eB) ψ) c =
        tensor (relabel eA (((‖braR (vket fun b => c (eB b)) ψ‖ : ℂ))⁻¹ •
          braR (vket fun b => c (eB b)) ψ)) (ket c) := by
  have h := measProj_natAdd_relabel eA eB ψ c
  refine ⟨h, ?_, ?_⟩
  · rw [prob, h, norm_tensor, norm_ket, mul_one, LinearIsometryEquiv.norm_map]
  · rw [post, h, norm_tensor, norm_ket, mul_one, LinearIsometryEquiv.norm_map, relabel_smul,
      tensor_smul_left]

lemma measure_castAdd (ψ : VState (A ⊕ B)) (c : Qubits m) :
    measProj (Fin.castAddEmb n) c (relabel (joinEquiv eA eB) ψ) =
        tensor (ket c) (relabel eB (braL (vket fun a => c (eA a)) ψ)) ∧
      prob (measProj (Fin.castAddEmb n)) (relabel (joinEquiv eA eB) ψ) c =
        ‖braL (vket fun a => c (eA a)) ψ‖ ^ 2 ∧
      post (measProj (Fin.castAddEmb n)) (relabel (joinEquiv eA eB) ψ) c =
        tensor (ket c) (relabel eB (((‖braL (vket fun a => c (eA a)) ψ‖ : ℂ))⁻¹ •
          braL (vket fun a => c (eA a)) ψ)) := by
  have h := measProj_castAdd_relabel eA eB ψ c
  refine ⟨h, ?_, ?_⟩
  · rw [prob, h, norm_tensor, norm_ket, one_mul, LinearIsometryEquiv.norm_map]
  · rw [post, h, norm_tensor, norm_ket, one_mul, LinearIsometryEquiv.norm_map, relabel_smul,
      tensor_smul_right]

end DensityBridge

theorem densityBridge : DensityBridge.{u, v} := by
  intro A B _ _ _ _ m n eA eB
  exact ⟨relabel_joinEquiv_vtensor eA eB, relabelOp_joinEquiv_opTensor eA eB,
    trB_relabelOp_joinEquiv eA eB, trA_relabelOp_joinEquiv eA eB, measure_natAdd eA eB,
    measure_castAdd eA eB⟩

/-! ## Partial traces -/

section PartialTrace

lemma ptraceR_add (ρ σ : VOp (A ⊕ B)) : ptraceR (ρ + σ) = ptraceR ρ + ptraceR σ := by
  ext x x'
  simp [ptraceR, Finset.sum_add_distrib]

lemma ptraceR_smul (c : ℂ) (ρ : VOp (A ⊕ B)) : ptraceR (c • ρ) = c • ptraceR ρ := by
  ext x x'
  simp [ptraceR, Finset.mul_sum]

lemma ptraceL_add (ρ σ : VOp (A ⊕ B)) : ptraceL (ρ + σ) = ptraceL ρ + ptraceL σ := by
  ext y y'
  simp [ptraceL, Finset.sum_add_distrib]

lemma ptraceL_smul (c : ℂ) (ρ : VOp (A ⊕ B)) : ptraceL (c • ρ) = c • ptraceL ρ := by
  ext y y'
  simp [ptraceL, Finset.mul_sum]

lemma ptraceR_opTensor (P : VOp A) (Q : VOp B) : ptraceR (opTensor P Q) = trace Q • P := by
  ext x x'
  simp only [ptraceR, Matrix.of_apply, opTensor_apply_elim, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma ptraceL_opTensor (P : VOp A) (Q : VOp B) : ptraceL (opTensor P Q) = trace P • Q := by
  ext y y'
  simp only [ptraceL, Matrix.of_apply, opTensor_apply_elim, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

/-- The standard bijections of `A` and `B`. -/
abbrev eAstd (A : Type u) [Fintype A] : A ≃ Fin (Fintype.card A) := Fintype.equivFin A

lemma ptraceR_eq (ρ : VOp (A ⊕ B)) :
    ptraceR ρ = relabelOp (eAstd A).symm
      (trB (relabelOp (joinEquiv (eAstd A) (eAstd B)) ρ)) := by
  rw [trB_relabelOp_joinEquiv, relabelOp_symm_relabelOp]

lemma ptraceL_eq (ρ : VOp (A ⊕ B)) :
    ptraceL ρ = relabelOp (eAstd B).symm
      (trA (relabelOp (joinEquiv (eAstd A) (eAstd B)) ρ)) := by
  rw [trA_relabelOp_joinEquiv, relabelOp_symm_relabelOp]

lemma relabelOp_symm_kron {m n : ℕ} (eA : A ≃ Fin m) (eB : B ≃ Fin n) (P : Op m) (Q : Op n) :
    relabelOp (joinEquiv eA eB).symm (kron P Q) =
      opTensor (relabelOp eA.symm P) (relabelOp eB.symm Q) := by
  have h := relabelOp_joinEquiv_opTensor eA eB (relabelOp eA.symm P) (relabelOp eB.symm Q)
  rw [relabelOp_relabelOp_symm, relabelOp_relabelOp_symm] at h
  rw [← h, relabelOp_symm_relabelOp]

lemma ptraceR_unique (Φ : VOp (A ⊕ B) →ₗ[ℂ] VOp A)
    (hΦ : ∀ (P : VOp A) (Q : VOp B), Φ (opTensor P Q) = trace Q • P) (ρ : VOp (A ⊕ B)) :
    Φ ρ = ptraceR ρ := by
  set E := joinEquiv (eAstd A) (eAstd B)
  let Φ' := (relabelOpₗ (eAstd A)).comp (Φ.comp (relabelOpₗ E.symm))
  have hΦ' : ∀ (P : Op (Fintype.card A)) (Q : Op (Fintype.card B)),
      Φ' (kron P Q) = trace Q • P := fun P Q => by
    change relabelOp (eAstd A) (Φ (relabelOp E.symm (kron P Q))) = _
    rw [relabelOp_symm_kron, hΦ, relabelOp_smul, relabelOp_relabelOp_symm, trace_relabelOp]
  have h := (partialTrace (Fintype.card A) (Fintype.card B)).2.2.2.1 Φ' hΦ' (relabelOp E ρ)
  change relabelOp (eAstd A) (Φ (relabelOp E.symm (relabelOp E ρ))) = _ at h
  rw [relabelOp_symm_relabelOp] at h
  rw [ptraceR_eq, ← h, relabelOp_symm_relabelOp]

lemma ptraceL_unique (Φ : VOp (A ⊕ B) →ₗ[ℂ] VOp B)
    (hΦ : ∀ (P : VOp A) (Q : VOp B), Φ (opTensor P Q) = trace P • Q) (ρ : VOp (A ⊕ B)) :
    Φ ρ = ptraceL ρ := by
  set E := joinEquiv (eAstd A) (eAstd B)
  let Φ' := (relabelOpₗ (eAstd B)).comp (Φ.comp (relabelOpₗ E.symm))
  have hΦ' : ∀ (P : Op (Fintype.card A)) (Q : Op (Fintype.card B)),
      Φ' (kron P Q) = trace P • Q := fun P Q => by
    change relabelOp (eAstd B) (Φ (relabelOp E.symm (kron P Q))) = _
    rw [relabelOp_symm_kron, hΦ, relabelOp_smul, relabelOp_relabelOp_symm, trace_relabelOp]
  have h := (partialTrace (Fintype.card A) (Fintype.card B)).2.2.2.2.1 Φ' hΦ' (relabelOp E ρ)
  change relabelOp (eAstd B) (Φ (relabelOp E.symm (relabelOp E ρ))) = _ at h
  rw [relabelOp_symm_relabelOp] at h
  rw [ptraceL_eq, ← h, relabelOp_symm_relabelOp]

lemma isDensity_ptraceR {ρ : VOp (A ⊕ B)} (hρ : IsDensity ρ) : IsDensity (ptraceR ρ) := by
  rw [ptraceR_eq, ← isDensity_relabelOp_iff]
  exact ((isDensity_relabelOp_iff _ ρ).1 hρ).trB

lemma isDensity_ptraceL {ρ : VOp (A ⊕ B)} (hρ : IsDensity ρ) : IsDensity (ptraceL ρ) := by
  rw [ptraceL_eq, ← isDensity_relabelOp_iff]
  exact ((isDensity_relabelOp_iff _ ρ).1 hρ).trA

lemma trace_opTensor_one_mul (P : VOp A) (ρ : VOp (A ⊕ B)) :
    trace (opTensor P 1 * ρ) = trace (P * ptraceR ρ) := by
  set E := joinEquiv (eAstd A) (eAstd B)
  rw [← trace_relabelOp E, relabelOp_mul, relabelOp_joinEquiv_opTensor, relabelOp_one,
    trace_kron_one_mul, trB_relabelOp_joinEquiv, ← relabelOp_mul, trace_relabelOp]

lemma trace_one_opTensor_mul (Q : VOp B) (ρ : VOp (A ⊕ B)) :
    trace (opTensor 1 Q * ρ) = trace (Q * ptraceL ρ) := by
  set E := joinEquiv (eAstd A) (eAstd B)
  rw [← trace_relabelOp E, relabelOp_mul, relabelOp_joinEquiv_opTensor, relabelOp_one,
    trace_one_kron_mul, trA_relabelOp_joinEquiv, ← relabelOp_mul, trace_relabelOp]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℂ ι) :
    ((‖φ‖ ^ 2 : ℝ) : ℂ) = ∑ z, φ z * star (φ z) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [RCLike.star_def, Complex.mul_conj']

lemma ptraceR_ketbra_vtensor (u : VState A) (v : VState B) :
    ptraceR (ketbra (vtensor u v)) = ((‖v‖ ^ 2 : ℝ) : ℂ) • ketbra u := by
  ext x x'
  simp only [ptraceR, ketbra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vtensor_apply_elim,
    norm_sq_eq_sum, Finset.sum_mul, star_mul']
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ptraceL_ketbra_vtensor (u : VState A) (v : VState B) :
    ptraceL (ketbra (vtensor u v)) = ((‖u‖ ^ 2 : ℝ) : ℂ) • ketbra v := by
  ext y y'
  simp only [ptraceL, ketbra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, vtensor_apply_elim,
    norm_sq_eq_sum, Finset.sum_mul, star_mul']
  exact Finset.sum_congr rfl fun _ _ => by ring

end PartialTrace

theorem partialTrace_claim : QCertBench.VREG.PartialTrace.{u, v} := by
  intro A B _ _ _ _
  exact ⟨⟨ptraceR_add, ptraceR_smul⟩, ⟨ptraceL_add, ptraceL_smul⟩,
    fun P Q => ⟨ptraceR_opTensor P Q, ptraceL_opTensor P Q⟩, ptraceR_unique, ptraceL_unique,
    fun _ hρ => ⟨isDensity_ptraceR hρ, isDensity_ptraceL hρ⟩, trace_opTensor_one_mul, trace_one_opTensor_mul,
    fun u v => ⟨ptraceR_ketbra_vtensor u v, ptraceL_ketbra_vtensor u v⟩⟩

/-! ## Invariance under the choice of the bijection -/

section Invariance

variable {n : ℕ}

/-- The permutation matrix of a relabelling of the wires: `P z z' = 1` exactly when
`z' = z ∘ σ`. -/
def permOp (σ : Equiv.Perm (Fin n)) : Op n :=
  Matrix.of fun z z' => if z' = (fun a => z (σ a)) then 1 else 0

lemma act_permOp (σ : Equiv.Perm (Fin n)) (ψ : State n) : act (permOp σ) ψ = relabel σ ψ := by
  ext z
  rw [act_apply, relabel_apply]
  simp [permOp]

lemma permOp_mul_conjTranspose (σ : Equiv.Perm (Fin n)) : permOp σ * (permOp σ)ᴴ = 1 := by
  ext z z''
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun a => z (σ a))]
  · have key : ((fun a => z (σ a)) = fun a => z'' (σ a)) ↔ z = z'' := by
      constructor
      · intro h
        funext j
        simpa using congrFun h (σ.symm j)
      · rintro rfl
        rfl
    simp only [conjTranspose_apply, permOp, Matrix.of_apply, Matrix.one_apply]
    by_cases h : z = z''
    · subst h
      simp
    · simp [key, h]
  · intro w _ hw
    simp [permOp, hw]
  · simp

lemma permOp_mem_unitaryGroup (σ : Equiv.Perm (Fin n)) : permOp σ ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, permOp_mul_conjTranspose]

lemma relabelOp_eq_permOp (σ : Equiv.Perm (Fin n)) (U : Op n) :
    relabelOp σ U = permOp σ * U * (permOp σ)ᴴ := by
  ext z z''
  rw [relabelOp_apply, Matrix.mul_apply, Finset.sum_eq_single (fun a => z'' (σ a))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (fun a => z (σ a))]
    · simp [permOp, conjTranspose_apply]
    · intro w _ hw
      simp [permOp, hw]
    · simp
  · intro w _ hw
    simp [conjTranspose_apply, permOp, hw]
  · simp

theorem invariance : Invariance.{u} := by
  intro V _ _ n e e'
  refine ⟨e.symm.trans e', ?_, fun ψ => ?_, fun U => ?_, ⟨permOp (e.symm.trans e'),
    permOp_mem_unitaryGroup _, fun ψ U => ⟨(act_permOp _ ψ).symm, relabelOp_eq_permOp _ U⟩⟩,
    fun k w U => ?_, fun x => relabel_vket _ x, fun s => ?_, fun m w c ψ => ?_⟩
  · ext a
    simp
  · have he : e' = e.trans (e.symm.trans e') := by
      ext a
      simp
    conv_lhs => rw [he]
    rfl
  · have he : e' = e.trans (e.symm.trans e') := by
      ext a
      simp
    conv_lhs => rw [he]
    rfl
  · rw [← place_fin, relabelOp_place, place_fin]
  · rw [← vPauli_fin, relabelOp_vPauli, vPauli_fin]
  · rw [← vMeasProj_fin]
    exact relabel_vMeasProj _ w c ψ

end Invariance

end

end QCertBench.VREG
