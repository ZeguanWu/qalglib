import QCertBench.COMPACTIFY.Steps

/-!
# COMPACTIFY: the compactified state

After the seven steps (`Steps.lean`) the state is `c ⊗_v (dAll s)_v |G_CCS⟩` on the 12 sites, with the
measured sites isolated. Splitting the sites into the first round and the five compactified sites
(`splitE`): the measured sites carry `(dAll s)_j |+⟩ = ±|x, m_j⟩` (`measured_ket`), and on the five
remaining sites `dAll s` is the local unitary `ccsLU s` of the statement (`dAll_ccs`). This gives
`compactify : Compactify`.
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.GADGETTHM QCertBench.PAULIYZ QCertBench.ZZPATTERN QCertBench.CLUSTER

noncomputable section

set_option maxRecDepth 100000

/-! ## First round ⊕ compactified sites -/

/-- The first-round qubits of Fig. S1(a). -/
abbrev R1 : Type :=
  {a : sites₂ // a ∈ round1₂}

theorem mem_ccs_of_not_round1 : ∀ a : sites₂, a ∉ round1₂ → a.1 ∈ ccs₂ := by
  decide +kernel

theorem toSLCS_not_round1 : ∀ v : ccs₂, toSLCS v ∉ round1₂ := by
  decide +kernel

/-- **The 12 sites are the first round and the five compactified sites.** -/
def splitE : R1 ⊕ ccs₂ ≃ sites₂ where
  toFun := Sum.elim Subtype.val toSLCS
  invFun a := if h : a ∈ round1₂ then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a.1, mem_ccs_of_not_round1 a h⟩
  left_inv := by
    rintro (⟨a, h⟩ | v)
    · exact dite_eq_left h
    · exact dite_eq_right (toSLCS_not_round1 v)
  right_inv := by
    intro a
    by_cases h : a ∈ round1₂
    · simp [h]
    · simp [h]
      rfl

lemma splitE_inl (p : R1) : splitE (Sum.inl p) = p.1 :=
  rfl

lemma splitE_inr (q : ccs₂) : splitE (Sum.inr q) = toSLCS q :=
  rfl

lemma plus_eq_xKet : plus = xKet 0 := by
  ext x
  simp [plus, xKet, PAULIYZ.sgn]

/-- `|G_CCS⟩` on the 12 sites is `|+⟩` on the first round times `|G_CCS⟩` on the five sites. -/
theorem graphState_ccsLift :
    graphState ccsLift = relabel splitE (vtensor (prodState fun _ : R1 => plus) (graphState ccsGraph₂)) := by
  have hX : ∀ p p' : R1, (⊥ : SimpleGraph R1).Adj p p' ↔
      ccsLift.Adj (splitE (Sum.inl p)) (splitE (Sum.inl p')) := by
    have h : ∀ p p' : R1, ¬ ccsLift.Adj p.1 p'.1 := by decide +kernel
    exact fun p p' => ⟨fun h' => absurd h' (by simp), fun h' => absurd h' (h p p')⟩
  have hY : ∀ q q' : ccs₂, ccsGraph₂.Adj q q' ↔ ccsLift.Adj (splitE (Sum.inr q)) (splitE (Sum.inr q')) :=
    fun _ _ => Iff.rfl
  have hc : ∀ p : R1, ∀ q : ccs₂, ¬ ccsLift.Adj p.1 (toSLCS q) := by decide +kernel
  ext x
  rw [relabel_apply, vtensor_apply, graphState_split splitE ccsLift ⊥ ccsGraph₂ hX hY x,
    graphState_empty_graph]
  have h0 : crossCount splitE ccsLift x = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right fun h => hc p q h.1]
  rw [h0, pow_zero, mul_one]

theorem siteProd_split (D : sites₂ → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd D = relabelOp splitE
      (opTensor (siteProd fun p : R1 => D p.1) (siteProd fun q : ccs₂ => D (toSLCS q))) := by
  rw [relabelOp_opTensor_siteProd]
  refine siteProd_congr fun c => ?_
  rcases h : splitE.symm c with p | q
  · rw [Equiv.symm_apply_eq] at h
    subst h
    rfl
  · rw [Equiv.symm_apply_eq] at h
    subst h
    rfl

theorem compactState_eq (s : sites₂ → Fin 2) (χ : VState ccs₂) :
    compactState s χ = relabel splitE (vtensor (prodState fun p : R1 => xKet (s p.1)) χ) := by
  ext x
  rw [relabel_apply, vtensor_apply, prodState_apply]
  show (∏ j ∈ round1₂, xKet (s j) ![x j]) * χ (fun v => x (toSLCS v)) = _
  rw [← Finset.prod_coe_sort round1₂ (fun j => xKet (s j) ![x j])]
  rfl

lemma prodState_smul {V : Type*} [Fintype V] [DecidableEq V] (l : V → ℂ) (φ : V → State 1) :
    prodState (fun a => l a • φ a) = (∏ a, l a) • prodState φ := by
  ext x
  simp only [prodState_apply, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-! ## The factors on the two parts -/

lemma act_op1_mul_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (φ : State 1) :
    act (op1 (A * B)) φ = act (op1 A) (act (op1 B) φ) := by
  rw [op1_mul, act_mul]
  rfl

lemma fin2_cancel (a b : Fin 2) : a + (a + b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma fin2_cancel2 (a b c : Fin 2) : a + b + (a + b + c) = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- **The kets of the measured qubits**: `(dAll s)_j |+⟩ = ±|x, m_j⟩` for each first-round site `j`. -/
theorem measured_ket (s : sites₂ → Fin 2) (p : R1) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ act (op1 (dAll s p.1)) plus = l • xKet (s p.1) := by
  obtain ⟨j, hj⟩ := p
  have hcases : ∀ j ∈ round1₂, j = q2 2 1 ∨ j = q2 2 3 ∨ j = q2 3 1 ∨ j = q2 3 3 ∨ j = q2 4 1 ∨
      j = q2 4 3 ∨ j = q2 3 2 := by
    decide +kernel
  rw [plus_eq_xKet]
  rcases hcases j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : dAll s (q2 2 1) = zPow (s (q2 2 1)) := by unfold dAll; uev
    rw [h]
    exact ⟨1, norm_one, by rw [act_zPow_xKet_zero, one_smul]⟩
  · have h : dAll s (q2 2 3) = zPow (s (q2 2 3)) := by unfold dAll; uev
    rw [h]
    exact ⟨1, norm_one, by rw [act_zPow_xKet_zero, one_smul]⟩
  · have h : dAll s (q2 3 1) = qY (s (q2 2 1)) * zMk (eff₃ s) := by unfold dAll; uev
    rw [h, act_op1_mul_apply, act_zMk_xKet_zero]
    exact act_qY_zKet _ _
  · have h : dAll s (q2 3 3) = qY (s (q2 2 3)) * zMk (eff₄ s) := by unfold dAll; uev
    rw [h, act_op1_mul_apply, act_zMk_xKet_zero]
    exact act_qY_zKet _ _
  · have h : dAll s (q2 4 1) = zPow (s (q2 2 1)) * zPow (eff₅ s) := by unfold dAll; uev
    rw [h, zPow_mul, eff₅, fin2_cancel]
    exact ⟨1, norm_one, by rw [act_zPow_xKet_zero, one_smul]⟩
  · have h : dAll s (q2 4 3) = zPow (s (q2 2 3)) * zPow (eff₆ s) := by unfold dAll; uev
    rw [h, zPow_mul, eff₆, fin2_cancel]
    exact ⟨1, norm_one, by rw [act_zPow_xKet_zero, one_smul]⟩
  · have h : dAll s (q2 3 2) = zPow (s (q2 2 1)) * zPow (s (q2 2 3)) * zPow (eff₇ s) := by
      unfold dAll; uev
    rw [h, zPow_mul, zPow_mul, eff₇, fin2_cancel2]
    exact ⟨1, norm_one, by rw [act_zPow_xKet_zero, one_smul]⟩

/-- **On the compactified sites, the factors of the seven steps are `ccsFactor`.** -/
theorem dAll_ccs (s : sites₂ → Fin 2) (q : ccs₂) : dAll s (toSLCS q) = ccsFactor s q := by
  obtain ⟨q, hq⟩ := q
  have hcases : ∀ q ∈ ccs₂, q = sq 1 1 ∨ q = sq 1 3 ∨ q = sq 2 2 ∨ q = sq 5 1 ∨ q = sq 5 3 := by
    decide +kernel
  rcases hcases q hq with rfl | rfl | rfl | rfl | rfl
  · show dAll s (q2 1 1) = ccsFactor s (qc 1 1)
    rw [ccsFactor, ite_eq_left rfl]
    unfold dAll
    uev
    simp only [zPow_mul]
  · show dAll s (q2 1 3) = ccsFactor s (qc 1 3)
    rw [ccsFactor, ite_eq_right (by decide), ite_eq_left rfl]
    unfold dAll
    uev
    simp only [zPow_mul]
  · show dAll s (q2 2 2) = ccsFactor s (qc 2 2)
    rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
    unfold dAll
    uev
    simp only [zPow_mul]
  · show dAll s (q2 5 1) = ccsFactor s (qc 5 1)
    rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl]
    unfold dAll
    uev
  · show dAll s (q2 5 3) = ccsFactor s (qc 5 3)
    rw [ccsFactor, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    unfold dAll
    uev

/-! ## The compactification -/

theorem lift (s : sites₂ → Fin 2) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ vact (siteProd (dAll s)) (graphState ccsLift) =
      l • compactState s (vact (ccsLU s) (graphState ccsGraph₂)) := by
  choose l hl hlk using measured_ket s
  refine ⟨∏ p, l p, by rw [norm_prod]; simp [hl], ?_⟩
  rw [graphState_ccsLift, siteProd_split, ← relabel_vact, vact_opTensor_vtensor,
    vact_siteProd_prodState, funext hlk, prodState_smul, vtensor_smul_left, relabel_smul,
    compactState_eq, ccsLU, siteProd_congr (dAll_ccs s)]

lemma mul_unitary {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) :
    (A * B) * (A * B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA]

theorem ccsFactor_unitary (s : sites₂ → Fin 2) (v : ccs₂) : ccsFactor s v * (ccsFactor s v)ᴴ = 1 := by
  unfold ccsFactor
  split_ifs
  · exact zPow_unitary _
  · exact zPow_unitary _
  · exact mul_unitary (zPow_unitary _) (qY_unitary _)
  · exact mul_unitary (qY_unitary _) (zPow_unitary _)
  · exact mul_unitary (qY_unitary _) (zPow_unitary _)

/-- **The compactification** (SM §II): `P_{round 1}|G_SLCS⟩ = c |m⟩_{round 1} ⊗ L|G_CCS⟩`, `|c| = (1/√2)^7`. -/
theorem compactify : Compactify := by
  intro s
  refine ⟨ccsFactor_unitary s, ?_⟩
  obtain ⟨c, hc, h⟩ := steps s
  obtain ⟨l, hl, hlift⟩ := lift s
  exact ⟨c * l, by rw [norm_mul, hc, hl, mul_one], by rw [h, hlift, smul_smul]⟩

end

end QCertBench.COMPACTIFY
