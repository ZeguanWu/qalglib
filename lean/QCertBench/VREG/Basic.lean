import QCertBench.VREG.Statement
import QCertBench.CIRCUIT.Measure
import QCertBench.PAULI.Group
import QCertBench.DENSITY.Basic

/-!
# VREG: registers, relabelling and the bridge to CIRCUIT and PAULI

Lemmas about the model of `QCertBench.VREG.Model` that later items can reuse:
* `vact`, `vket`, `relabel`, `relabelOp` in coordinates;
* relabelling is a `⋆`-algebra map on operators that intertwines the actions, and is functorial;
* on `Fin n` the register is CIRCUIT's (`FinRegisters`), and relabelling along `e : V ≃ Fin n`
  sends placed operators to CIRCUIT's `embed`, vertex Pauli strings to PAULI's `pauliString`
  and `pauliGroup`, and vertex measurements to `measProj`.

It proves the claims `Register`, `FinRegisters`, `Relabel`, `RelabelFunctor` and `CircuitBridge`
of `QCertBench.VREG.Statement`.
-/

namespace QCertBench.VREG

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY
open scoped InnerProductSpace ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

universe u v w

variable {V : Type u} [Fintype V] [DecidableEq V] {W : Type v} [Fintype W] [DecidableEq W]

/-! ## The action and the basis states -/

lemma vact_eq (U : VOp V) (ψ : VState V) : vact U ψ = WithLp.toLp 2 (U *ᵥ WithLp.ofLp ψ) :=
  Matrix.toEuclideanCLM_toLp U (WithLp.ofLp ψ)

lemma vact_apply (U : VOp V) (ψ : VState V) (x : VQubits V) : vact U ψ x = ∑ y, U x y * ψ y := by
  rw [vact_eq]
  rfl

lemma vact_mul (U U' : VOp V) : vact (U * U') = vact U * vact U' :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) U U'

lemma vact_one : vact (1 : VOp V) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V))

lemma vact_add (U U' : VOp V) : vact (U + U') = vact U + vact U' :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) U U'

lemma vact_smul (c : ℂ) (U : VOp V) : vact (c • U) = c • vact U :=
  map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) c U

lemma vact_sum {ι : Type*} (s : Finset ι) (f : ι → VOp V) :
    vact (∑ i ∈ s, f i) = ∑ i ∈ s, vact (f i) :=
  map_sum (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) f s

lemma star_vact (U : VOp V) : star (vact U) = vact Uᴴ :=
  (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := VQubits V)) U).symm

lemma vact_mul_apply (U U' : VOp V) (ψ : VState V) : vact (U * U') ψ = vact U (vact U' ψ) := by
  rw [vact_mul]
  rfl

lemma vact_one_apply (ψ : VState V) : vact (1 : VOp V) ψ = ψ := by
  rw [vact_one]
  rfl

lemma vket_apply (y x : VQubits V) : vket y x = if x = y then 1 else 0 := by
  simp [vket]

lemma norm_vket (y : VQubits V) : ‖vket y‖ = 1 := by
  simp [vket]

lemma vact_vket (U : VOp V) (y : VQubits V) : vact U (vket y) = WithLp.toLp 2 fun x => U x y := by
  ext x
  rw [vact_apply, Finset.sum_eq_single y]
  · simp [vket_apply]
  · intro z _ hz
    simp [vket_apply, hz]
  · simp

lemma orthonormal_vket : Orthonormal ℂ (fun x : VQubits V => vket x) :=
  EuclideanSpace.orthonormal_single

lemma eq_sum_vket (ψ : VState V) : ψ = ∑ x, ψ x • vket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp [vket]
  · intro x _ hx
    simp [vket, Ne.symm hx]
  · simp

lemma finrank_vstate : Module.finrank ℂ (VState V) = 2 ^ Fintype.card V := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin]

theorem register : Register.{u} := fun _ _ _ =>
  ⟨orthonormal_vket, eq_sum_vket, finrank_vstate⟩

/-! ## Relabelling in coordinates -/

lemma labelEquiv_apply (e : V ≃ W) (x : VQubits V) : labelEquiv e x = fun b => x (e.symm b) :=
  rfl

lemma labelEquiv_symm_apply (e : V ≃ W) (z : VQubits W) :
    (labelEquiv e).symm z = fun a => z (e a) :=
  rfl

lemma relabel_apply (e : V ≃ W) (ψ : VState V) (z : VQubits W) :
    relabel e ψ z = ψ fun a => z (e a) :=
  rfl

lemma relabelOp_apply (e : V ≃ W) (U : VOp V) (z z' : VQubits W) :
    relabelOp e U z z' = U (fun a => z (e a)) fun a => z' (e a) :=
  rfl

lemma relabel_vket (e : V ≃ W) (x : VQubits V) :
    relabel e (vket x) = vket fun b => x (e.symm b) :=
  LinearIsometryEquiv.piLpCongrLeft_single (labelEquiv e) x 1

/-- A sum over the labels of `W` is a sum over the labels of `V`. -/
lemma sum_labels (e : V ≃ W) {M : Type*} [AddCommMonoid M] (f : VQubits W → M) :
    ∑ z, f z = ∑ x : VQubits V, f fun b => x (e.symm b) :=
  ((labelEquiv e).sum_comp f).symm

lemma relabel_vact (e : V ≃ W) (U : VOp V) (ψ : VState V) :
    relabel e (vact U ψ) = vact (relabelOp e U) (relabel e ψ) := by
  ext z
  rw [relabel_apply, vact_apply, vact_apply, sum_labels e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [relabelOp_apply, relabel_apply, Equiv.symm_apply_apply]

lemma relabelOp_eq (e : V ≃ W) (U : VOp V) :
    relabelOp e U = Matrix.reindex (labelEquiv e) (labelEquiv e) U :=
  rfl

lemma relabelOp_one (e : V ≃ W) : relabelOp e (1 : VOp V) = 1 := by
  rw [relabelOp_eq, reindex_apply, submatrix_one_equiv]

lemma relabelOp_mul (e : V ≃ W) (U U' : VOp V) :
    relabelOp e (U * U') = relabelOp e U * relabelOp e U' := by
  rw [relabelOp_eq, relabelOp_eq, relabelOp_eq, reindex_mul_reindex]

lemma relabelOp_conjTranspose (e : V ≃ W) (U : VOp V) :
    relabelOp e Uᴴ = (relabelOp e U)ᴴ := by
  rw [relabelOp_eq, relabelOp_eq, conjTranspose_reindex]

lemma relabelOp_add (e : V ≃ W) (U U' : VOp V) :
    relabelOp e (U + U') = relabelOp e U + relabelOp e U' := by
  ext z z'
  simp [relabelOp_apply]

lemma relabelOp_smul (e : V ≃ W) (c : ℂ) (U : VOp V) :
    relabelOp e (c • U) = c • relabelOp e U := by
  ext z z'
  simp [relabelOp_apply]

lemma relabelOp_sum (e : V ≃ W) {ι : Type*} (s : Finset ι) (f : ι → VOp V) :
    relabelOp e (∑ i ∈ s, f i) = ∑ i ∈ s, relabelOp e (f i) := by
  ext z z'
  simp [relabelOp_apply, Matrix.sum_apply]

lemma relabelOp_zero (e : V ≃ W) : relabelOp e (0 : VOp V) = 0 := by
  ext z z'
  simp [relabelOp_apply]

/-! ## Functoriality -/

lemma relabel_refl (ψ : VState V) : relabel (Equiv.refl V) ψ = ψ :=
  rfl

lemma relabelOp_refl (U : VOp V) : relabelOp (Equiv.refl V) U = U :=
  rfl

lemma relabel_trans {X : Type w} [Fintype X] [DecidableEq X] (e : V ≃ W) (e' : W ≃ X)
    (ψ : VState V) : relabel (e.trans e') ψ = relabel e' (relabel e ψ) :=
  rfl

lemma relabelOp_trans {X : Type w} [Fintype X] [DecidableEq X] (e : V ≃ W) (e' : W ≃ X)
    (U : VOp V) : relabelOp (e.trans e') U = relabelOp e' (relabelOp e U) :=
  rfl

lemma relabel_symm_relabel (e : V ≃ W) (ψ : VState V) : relabel e.symm (relabel e ψ) = ψ := by
  ext x
  simp only [relabel_apply, Equiv.symm_apply_apply]

lemma relabel_relabel_symm (e : V ≃ W) (ψ : VState W) : relabel e (relabel e.symm ψ) = ψ := by
  ext x
  simp only [relabel_apply, Equiv.apply_symm_apply]

lemma relabelOp_symm_relabelOp (e : V ≃ W) (U : VOp V) : relabelOp e.symm (relabelOp e U) = U := by
  ext x y
  simp only [relabelOp_apply, Equiv.symm_apply_apply]

lemma relabelOp_relabelOp_symm (e : V ≃ W) (U : VOp W) : relabelOp e (relabelOp e.symm U) = U := by
  ext x y
  simp only [relabelOp_apply, Equiv.apply_symm_apply]

lemma relabelOp_injective (e : V ≃ W) : Function.Injective (relabelOp e) := fun U U' h => by
  rw [← relabelOp_symm_relabelOp e U, h, relabelOp_symm_relabelOp]

lemma relabel_symm_eq (e : V ≃ W) : (relabel e).symm = relabel e.symm :=
  LinearIsometryEquiv.ext fun ψ => ((relabel e).symm_apply_eq).2 (relabel_relabel_symm e ψ).symm

theorem relabelFunctor : RelabelFunctor.{u, v, w} := fun _ _ _ _ _ _ _ _ _ e e' =>
  ⟨relabel_refl, relabelOp_refl, relabel_trans e e', relabelOp_trans e e', relabel_symm_relabel e,
    relabelOp_symm_relabelOp e⟩

/-! ## Relabelling the model's objects -/

lemma relabelOp_mem_unitaryGroup (e : V ≃ W) {U : VOp V} (hU : U ∈ unitaryGroup (VQubits V) ℂ) :
    relabelOp e U ∈ unitaryGroup (VQubits W) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← relabelOp_conjTranspose, ← relabelOp_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU, relabelOp_one]

lemma relabelOp_mem_unitaryGroup_iff (e : V ≃ W) (U : VOp V) :
    U ∈ unitaryGroup (VQubits V) ℂ ↔ relabelOp e U ∈ unitaryGroup (VQubits W) ℂ := by
  refine ⟨relabelOp_mem_unitaryGroup e, fun h => ?_⟩
  have := relabelOp_mem_unitaryGroup e.symm h
  rwa [relabelOp_symm_relabelOp] at this

lemma relabelOp_place (e : V ≃ W) {k : ℕ} (w : Fin k ↪ V) (U : Op k) :
    relabelOp e (place w U) = place (w.trans e.toEmbedding) U := by
  ext z z'
  simp only [relabelOp_apply, place, Matrix.of_apply]
  refine if_congr ⟨fun h c hc => ?_, fun h b hb => ?_⟩ rfl rfl
  · have := h (e.symm c) fun i hi => hc i (by simp [hi])
    simpa using this
  · exact h (e b) fun i hi => hb i (e.injective (by simpa using hi))

lemma site_trans (e : V ≃ W) (a : V) : (site a).trans e.toEmbedding = site (e a) := by
  ext i
  rfl

lemma relabelOp_onSite (e : V ≃ W) (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp e (onSite a A) = onSite (e a) A := by
  rw [onSite, relabelOp_place, site_trans]
  rfl

lemma relabelOp_siteProd (e : V ≃ W) (B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp e (siteProd B) = siteProd fun b => B (e.symm b) := by
  ext z z'
  simp only [relabelOp_apply, siteProd, Matrix.of_apply]
  exact Fintype.prod_equiv e _ _ fun a => by simp

lemma relabelOp_onSet (e : V ≃ W) (U : Finset V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp e (onSet U A) = onSet (U.map e.toEmbedding) A := by
  rw [onSet, relabelOp_siteProd, onSet]
  congr 1
  funext b
  simp [Finset.mem_map_equiv]

lemma relabelOp_vPauli (e : V ≃ W) (s : V → Fin 4) :
    relabelOp e (vPauli s) = vPauli fun b => s (e.symm b) := by
  rw [vPauli, relabelOp_siteProd]
  rfl

lemma relabel_prodState (e : V ≃ W) (φ : V → State 1) :
    relabel e (prodState φ) = prodState fun b => φ (e.symm b) := by
  ext z
  simp only [relabel_apply, prodState, PiLp.toLp_apply]
  exact Fintype.prod_equiv e _ _ fun a => by simp

lemma relabelOp_ketbra (e : V ≃ W) (ψ : VState V) :
    relabelOp e (ketbra ψ) = ketbra (relabel e ψ) := by
  ext z z'
  rfl

lemma trace_relabelOp (e : V ≃ W) (U : VOp V) : trace (relabelOp e U) = trace U := by
  simp only [Matrix.trace, Matrix.diag_apply, relabelOp_apply]
  exact (sum_labels e _).trans (Finset.sum_congr rfl fun x _ => by simp)

lemma posSemidef_relabelOp_iff (e : V ≃ W) (U : VOp V) :
    (relabelOp e U).PosSemidef ↔ U.PosSemidef := by
  rw [relabelOp_eq, reindex_apply]
  exact posSemidef_submatrix_equiv _

lemma isDensity_relabelOp_iff (e : V ≃ W) (ρ : VOp V) :
    IsDensity ρ ↔ IsDensity (relabelOp e ρ) := by
  rw [IsDensity, IsDensity, posSemidef_relabelOp_iff, trace_relabelOp]

lemma relabel_smul (e : V ≃ W) (c : ℂ) (ψ : VState V) : relabel e (c • ψ) = c • relabel e ψ :=
  map_smul (relabel e) c ψ

lemma vEqUpToPhase_relabel_iff (e : V ≃ W) (φ ψ : VState V) :
    VEqUpToPhase φ ψ ↔ VEqUpToPhase (relabel e φ) (relabel e ψ) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, relabel_smul e c ψ⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [← relabel_symm_relabel e φ, h, relabel_smul, relabel_symm_relabel]

lemma prob_relabel (e : V ≃ W) {M : Type*} (P : M → VOp V) (ψ : VState V) (c : M) :
    prob (fun c => vact (relabelOp e (P c))) (relabel e ψ) c = prob (fun c => vact (P c)) ψ c := by
  simp only [prob]
  rw [← relabel_vact, LinearIsometryEquiv.norm_map]

lemma post_relabel (e : V ≃ W) {M : Type*} (P : M → VOp V) (ψ : VState V) (c : M) :
    post (fun c => vact (relabelOp e (P c))) (relabel e ψ) c =
      relabel e (post (fun c => vact (P c)) ψ c) := by
  simp only [post]
  rw [← relabel_vact, LinearIsometryEquiv.norm_map, relabel_smul]

theorem relabel_claim : Relabel.{u, v} := by
  intro V W _ _ _ _ e
  exact ⟨relabel_apply e, relabelOp_apply e, relabel_vket e, relabel_vact e, relabelOp_one e,
    relabelOp_mul e, relabelOp_conjTranspose e, relabelOp_mem_unitaryGroup_iff e,
    fun _ w U => relabelOp_place e w U, relabelOp_onSite e, relabelOp_siteProd e,
    relabelOp_onSet e, relabelOp_vPauli e, relabel_prodState e, relabelOp_ketbra e,
    isDensity_relabelOp_iff e, vEqUpToPhase_relabel_iff e,
    fun _ P ψ c => ⟨prob_relabel e P ψ c, post_relabel e P ψ c⟩⟩

/-! ## On `Fin n` the register is CIRCUIT's -/

lemma vket_fin {n : ℕ} (x : Qubits n) : vket x = ket x :=
  rfl

lemma vact_fin {n : ℕ} (U : Op n) : vact U = act U :=
  rfl

lemma place_fin {n k : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : place w U = embed w U := by
  ext x y
  simp only [place, embed, Matrix.of_apply]
  by_cases h : ∀ b, (∀ i, w i ≠ b) → x b = y b <;> simp [h]

lemma site_fin {n : ℕ} (a : Fin n) : site a = wire a :=
  rfl

lemma onSite_fin {n : ℕ} (a : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    onSite a A = embed (wire a) (op1 A) :=
  place_fin _ _

lemma vPauli_fin {n : ℕ} (s : PauliIndex n) : vPauli s = pauliString s :=
  rfl

lemma vMeasProj_fin {n m : ℕ} (w : Fin m ↪ Fin n) (c : Qubits m) :
    vMeasProj w c = measProj w c := by
  rw [vMeasProj, place_fin]
  rfl

theorem finRegisters : FinRegisters := fun _ =>
  ⟨rfl, rfl, vket_fin, vact_fin, fun _ => place_fin, onSite_fin, vPauli_fin,
    fun _ => vMeasProj_fin⟩

/-! ## The bridge along `e : V ≃ Fin n` -/

section Bridge

variable {n : ℕ}

lemma relabel_vket_fin (e : V ≃ Fin n) (x : VQubits V) :
    relabel e (vket x) = ket fun j => x (e.symm j) :=
  relabel_vket e x

lemma relabel_vact_fin (e : V ≃ Fin n) (U : VOp V) (ψ : VState V) :
    relabel e (vact U ψ) = act (relabelOp e U) (relabel e ψ) :=
  relabel_vact e U ψ

lemma relabelOp_place_fin (e : V ≃ Fin n) {k : ℕ} (w : Fin k ↪ V) (U : Op k) :
    relabelOp e (place w U) = embed (w.trans e.toEmbedding) U := by
  rw [relabelOp_place, place_fin]

lemma relabelOp_onSite_fin (e : V ≃ Fin n) (a : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    relabelOp e (onSite a A) = embed (wire (e a)) (op1 A) := by
  rw [relabelOp_onSite, onSite_fin]

lemma relabelOp_vPauli_fin (e : V ≃ Fin n) (s : V → Fin 4) :
    relabelOp e (vPauli s) = pauliString fun j => s (e.symm j) :=
  relabelOp_vPauli e s

lemma exists_pauliGroup_relabelOp (e : V ≃ Fin n) (c : Fin 4) (s : V → Fin 4) :
    ∃ g ∈ pauliGroup n, (g : Op n) = relabelOp e (Complex.I ^ (c : ℕ) • vPauli s) := by
  rw [relabelOp_smul, relabelOp_vPauli_fin]
  refine ⟨⟨_, smul_pauliString_mem c fun j => s (e.symm j)⟩, ?_, rfl⟩
  rw [mem_pauliGroup_iff]
  exact ⟨c, _, rfl⟩

lemma vEqUpToPhase_iff_eqUpToPhase (e : V ≃ Fin n) (φ ψ : VState V) :
    VEqUpToPhase φ ψ ↔ EqUpToPhase (relabel e φ) (relabel e ψ) :=
  vEqUpToPhase_relabel_iff e φ ψ

lemma relabel_vMeasProj (e : V ≃ Fin n) {m : ℕ} (w : Fin m ↪ V) (c : Qubits m) (ψ : VState V) :
    relabel e (vMeasProj w c ψ) = measProj (w.trans e.toEmbedding) c (relabel e ψ) := by
  rw [vMeasProj, relabel_vact, relabelOp_place, place_fin]
  rfl

lemma prob_vMeasProj (e : V ≃ Fin n) {m : ℕ} (w : Fin m ↪ V) (ψ : VState V) (c : Qubits m) :
    prob (vMeasProj w) ψ c = prob (measProj (w.trans e.toEmbedding)) (relabel e ψ) c := by
  simp only [prob]
  rw [← relabel_vMeasProj, LinearIsometryEquiv.norm_map]

lemma post_vMeasProj (e : V ≃ Fin n) {m : ℕ} (w : Fin m ↪ V) (ψ : VState V) (c : Qubits m) :
    relabel e (post (vMeasProj w) ψ c) = post (measProj (w.trans e.toEmbedding)) (relabel e ψ) c := by
  simp only [post]
  rw [← relabel_vMeasProj, LinearIsometryEquiv.norm_map, relabel_smul]

lemma card_eq_of_equiv (e : V ≃ Fin n) : n = Fintype.card V := by
  rw [Fintype.card_congr e, Fintype.card_fin]

end Bridge

theorem circuitBridge : CircuitBridge.{u} := by
  intro V _ _
  refine ⟨⟨Fintype.equivFin V⟩, fun n e => ?_⟩
  exact ⟨card_eq_of_equiv e, relabel_vket_fin e, relabel_vact_fin e,
    fun _ w U => relabelOp_place_fin e w U, relabelOp_onSite_fin e,
    vEqUpToPhase_iff_eqUpToPhase e, relabelOp_vPauli_fin e, exists_pauliGroup_relabelOp e,
    fun _ w c ψ => ⟨relabel_vMeasProj e w c ψ, prob_vMeasProj e w ψ c, post_vMeasProj e w ψ c⟩⟩

end

end QCertBench.VREG
