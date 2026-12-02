import QCertBench.OPENGRAPH.Planes

/-!
# OPENGRAPH: `N_{I^c}` and `E_G N_{I^c}` (proofs, part 1)

The entries of `N_{I^c} ψ`, linearity, preservation of inner products, the case `I = ∅` (the graph
state), Pauli `X` on non-inputs fixing `N_{I^c} ψ`, and the counterexample to BKMP07's Eq. (1) on an
input. The claim `EntanglingMap` is proved here; `StabilizerEq1` in `QCertBench.OPENGRAPH.Stab`.
-/

namespace QCertBench.OPENGRAPH

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN
open scoped InnerProductSpace

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## `|+⟩` -/

theorem norm_plus' : ‖plus‖ = 1 := by
  rw [← xyPlane.2.2.1]
  exact norm_ketTP _ _ 0

/-! ## The entries of `N_{I^c} ψ` -/

lemma prod_plus_compl (I : Finset V) (x : VQubits V) :
    ∏ b : {a // a ∉ I}, plus ![x b.1] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Iᶜ.card := by
  simp only [plus_at, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Fintype.card_subtype]
  congr 1
  ext a
  simp

theorem prepPlus_apply (I : Finset V) (ψ : VState {a // a ∈ I}) (x : VQubits V) :
    prepPlus I ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Iᶜ.card * ψ (fun a => x a.1) := by
  rw [prepPlus, relabel_apply, vtensor_apply, prodState_apply]
  simp only [splitEquiv_inl, splitEquiv_inr]
  rw [prod_plus_compl, mul_comm]

/-! ## Linearity and inner products -/

theorem prepPlus_add (I : Finset V) (φ ψ : VState {a // a ∈ I}) :
    prepPlus I (φ + ψ) = prepPlus I φ + prepPlus I ψ := by
  simp only [prepPlus, vtensor_add_left, map_add]

theorem prepPlus_smul (I : Finset V) (c : ℂ) (ψ : VState {a // a ∈ I}) :
    prepPlus I (c • ψ) = c • prepPlus I ψ := by
  simp only [prepPlus, vtensor_smul_left, map_smul]

theorem inner_prepPlus (I : Finset V) (φ ψ : VState {a // a ∈ I}) :
    ⟪prepPlus I φ, prepPlus I ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [prepPlus, prepPlus, LinearIsometryEquiv.inner_map_map, inner_vtensor,
    inner_self_eq_norm_sq_to_K, norm_prodState]
  simp [norm_plus']

lemma cz_mem_unitaryGroup (a b : V) : cz a b ∈ unitaryGroup (VQubits V) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, cz, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem czProd_mem_unitaryGroup (G : SimpleGraph V) [DecidableRel G.Adj] :
    czProd G ∈ unitaryGroup (VQubits V) ℂ := by
  refine Submonoid.noncommProd_mem _ _ _ _ fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => exact cz_mem_unitaryGroup a b

lemma inner_vact_of_mem {U : VOp V} (hU : U ∈ unitaryGroup (VQubits V) ℂ) (φ ψ : VState V) :
    ⟪vact U φ, vact U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_vact,
    ← vact_mul_apply, ← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hU, vact_one_apply]

theorem entPrep_add_smul (og : OpenGraph V) [DecidableRel og.G.Adj] (c : ℂ)
    (φ ψ : VState {a // a ∈ og.I}) :
    entPrep og (c • φ + ψ) = c • entPrep og φ + entPrep og ψ := by
  simp only [entPrep, prepPlus_add, prepPlus_smul, map_add, map_smul]

theorem inner_entPrep (og : OpenGraph V) [DecidableRel og.G.Adj] (φ ψ : VState {a // a ∈ og.I}) :
    ⟪entPrep og φ, entPrep og ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  rw [entPrep, entPrep, inner_vact_of_mem (czProd_mem_unitaryGroup og.G), inner_prepPlus]

/-! ## No inputs: the graph state -/

theorem prepPlus_of_empty (I : Finset V) (h : I = ∅) (ψ : VState {a // a ∈ I})
    (x : VQubits {a // a ∈ I}) : prepPlus I ψ = ψ x • prodState fun _ => plus := by
  ext y
  rw [prepPlus_apply, PiLp.smul_apply, prodState_apply, smul_eq_mul]
  have hx : (fun a : {a // a ∈ I} => y a.1) = x := by
    funext a
    have hmem : a.1 ∈ (∅ : Finset V) := h ▸ a.2
    exact absurd hmem (Finset.notMem_empty _)
  have hc : Iᶜ.card = Fintype.card V := by
    rw [h, Finset.compl_empty, Finset.card_univ]
  rw [hx, hc]
  simp only [plus_at, Finset.prod_const, Finset.card_univ]
  ring

theorem entPrep_of_empty (og : OpenGraph V) [DecidableRel og.G.Adj] (h : og.I = ∅)
    (ψ : VState {a // a ∈ og.I}) (x : VQubits {a // a ∈ og.I}) :
    entPrep og ψ = ψ x • graphState og.G := by
  rw [entPrep, prepPlus_of_empty og.I h ψ x, map_smul, graphState]

theorem entanglingMap : EntanglingMap.{u} := by
  intro V _ _ og _
  exact ⟨fun ψ x => prepPlus_apply og.I ψ x, entPrep_add_smul og, inner_entPrep og,
    entPrep_of_empty og⟩

/-! ## Pauli `X` on non-inputs fixes `N_{I^c} ψ` -/

lemma pauliMat_zero_apply (p q : Fin 2) : pauliMat 0 p q = if q = p then 1 else 0 := by
  simp [pauliMat, Matrix.one_apply, eq_comm]

lemma pauliMat_one_apply (p q : Fin 2) : pauliMat 1 p q = if q = 1 - p then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> simp [pauliMat, pauliXMat]

/-- A vertex Pauli string with `X` on some non-inputs and `I` elsewhere fixes `N_{I^c} ψ`. -/
theorem vPauli_prepPlus (I : Finset V) {s : V → Fin 4} (hs : ∀ c, s c = 0 ∨ (s c = 1 ∧ c ∉ I))
    (ψ : VState {a // a ∈ I}) : vact (vPauli s) (prepPlus I ψ) = prepPlus I ψ := by
  ext x
  let y : VQubits V := fun c => if s c = 1 then 1 - x c else x c
  have hK : ∀ z : VQubits V, vPauli s x z = if z = y then 1 else 0 := by
    intro z
    rw [vPauli, siteProd_apply]
    have hfac : ∀ c, pauliMat (s c) (x c) (z c) = if z c = y c then 1 else 0 := by
      intro c
      rcases hs c with h0 | ⟨h1, -⟩
      · rw [h0, pauliMat_zero_apply]
        simp [y, h0]
      · rw [h1, pauliMat_one_apply]
        simp [y, h1]
    simp only [hfac]
    rw [Fintype.prod_boole]
    congr 1
    exact propext ⟨fun h => funext h, fun h c => congrFun h c⟩
  rw [vact_apply]
  simp only [hK, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [prepPlus_apply, prepPlus_apply]
  have hyx : (fun a : {a // a ∈ I} => y a.1) = fun a => x a.1 := by
    funext a
    have ha : s a.1 ≠ 1 := by
      rcases hs a.1 with h0 | ⟨-, hn⟩
      · rw [h0]
        decide
      · exact absurd a.2 hn
    simp [y, ha]
  rw [hyx]

/-! ## The printed Eq. (1) fails on an input -/

lemma czProd_of_edgeFinset_empty' (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset = ∅) :
    czProd G = 1 := by
  have key : ∀ (s t : Finset (Sym2 V)), s = t →
      s.noncommProd czEdge (czEdge_pairwise s) = t.noncommProd czEdge (czEdge_pairwise t) := by
    rintro s t rfl
    rfl
  unfold czProd
  rw [key _ _ hE, Finset.noncommProd_empty]

lemma czProd_bot' : czProd (⊥ : SimpleGraph V) = 1 :=
  czProd_of_edgeFinset_empty' ⊥ (by ext e; simp)

theorem eq1_fails_on_input :
    ¬ ∀ (og : OpenGraph (Fin 1)) [DecidableRel og.G.Adj] (i : Fin 1)
      (ψ : VState {a // a ∈ og.I}), vact (corrOp og.G i) (entPrep og ψ) = entPrep og ψ := by
  intro h
  let og : OpenGraph (Fin 1) := ⟨⊥, {0}, ∅⟩
  have h1 := @h og (inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj)) 0
    (vket fun _ => 0)
  have hD : entPrep og (vket fun _ => 0) = prepPlus og.I (vket fun _ => 0) := by
    rw [entPrep]
    show vact (czProd (⊥ : SimpleGraph (Fin 1))) _ = _
    rw [czProd_bot', vact_one_apply]
  rw [hD] at h1
  have h2 := congrArg (fun φ : VState (Fin 1) => φ (fun _ => 0)) h1
  simp only at h2
  have hL : vact (corrOp og.G 0) (prepPlus og.I (vket fun _ => 0)) (fun _ => 0) = 0 := by
    rw [vact_apply, corrOp, vPauli]
    simp only [siteProd_apply, Fin.prod_univ_one]
    rw [sum_qubits_one, Fin.sum_univ_two]
    simp [corrLabel, pauliMat, pauliXMat, prepPlus_apply, vket_apply, og]
    intro hf
    have := congrFun hf ⟨0, by simp⟩
    simp at this
  have hR : prepPlus og.I (vket fun _ => 0) (fun _ => 0) = 1 := by
    have h0 : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
    rw [prepPlus_apply, vket_apply]
    simp [og, h0]
  rw [hL, hR] at h2
  exact zero_ne_one h2

end

end QCertBench.OPENGRAPH
