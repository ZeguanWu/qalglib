import QCertBench.COMPACTIFY.Final
import QCertBench.CLUSTER.Gates

/-!
# COMPACTIFY: the 12-qubit and the 5-qubit patterns

* The input read in (RBB03 Scheme 1, item GADGETTHM's `readIn`) is a diagonal operator on the inputs
  applied to the graph state (`czProd_readIn`); it commutes with the first-round projectors and with
  the local unitary (both diagonal on the inputs).
* Operators that act only on the five compactified sites pass into `compactState` (`liftOp`).
* `equivalence : Equivalence`: Scheme 1 on Fig. S1(a) is `c |m⟩_{round 1} ⊗` the 5-qubit pattern on
  `L|G_CCS⟩` (`luOut`), from `compactify`.
* `realizes_transfer`: whatever the 12-qubit pattern realizes on a branch (item CLUSTER2DUNIV's
  `Realizes`), the 5-qubit pattern realizes too (`LURealizes`).
-/

namespace QCertBench.COMPACTIFY

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.LOCALCOMP QCertBench.GADGETTHM QCertBench.PAULIYZ QCertBench.ZZPATTERN QCertBench.CLUSTER
  QCertBench.CLUSTER2DUNIV

noncomputable section

set_option maxRecDepth 100000

/-! ## The input as a diagonal operator -/

section Input

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The input `ψ` on the inputs of `g`, as a diagonal operator applied to `|+⟩^V`. -/
def inDiag (g : GateCluster V n) (ψ : State n) : VOp V :=
  Matrix.diagonal fun x => ψ (fun i => x (g.inp i)) * ((Real.sqrt 2 : ℝ) : ℂ) ^ n

lemma readIn_eq (g : GateCluster V n) (ψ : State n) :
    readIn g ψ = vact (inDiag g ψ) (prodState fun _ => plus) := by
  have hn : n ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_embedding g.inp
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext x
  rw [vact_eq]
  simp only [inDiag, Matrix.mulVec_diagonal, readIn, prodState, plus, Finset.prod_const,
    Finset.card_univ]
  rw [show Fintype.card V = (Fintype.card V - n) + n by omega, pow_add, inv_pow, inv_pow, inv_pow]
  simp only [Nat.add_sub_cancel]
  field_simp

lemma czProd_readIn (G : SimpleGraph V) [DecidableRel G.Adj] (g : GateCluster V n) (ψ : State n) :
    vact (czProd G) (readIn g ψ) = vact (inDiag g ψ) (graphState G) := by
  have hc : czProd G * inDiag g ψ = inDiag g ψ * czProd G := by
    rw [czProd_eq_diag, inDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    ring
  rw [readIn_eq, graphState, ← vact_mul_apply, ← vact_mul_apply, hc]

/-- A site product that is diagonal on the inputs commutes with the input operator. -/
lemma siteProd_comm_inDiag (g : GateCluster V n) (ψ : State n) (B : V → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ i a b, a ≠ b → B (g.inp i) a b = 0) :
    siteProd B * inDiag g ψ = inDiag g ψ * siteProd B := by
  ext x y
  rw [inDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ∀ i, x (g.inp i) = y (g.inp i)
  · rw [show (fun i => x (g.inp i)) = fun i => y (g.inp i) from funext h]
    ring
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have h0 : siteProd B x y = 0 := by
      rw [siteProd_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (g.inp i)) (hB i _ _ hi)
    rw [h0, zero_mul, mul_zero]

end Input

/-! ## Operators on the compactified sites -/

/-- An operator on the five compactified sites, as an operator on the 12 sites (the identity on the
first round). -/
def liftOp (M : VOp ccs₂) : VOp sites₂ :=
  relabelOp splitE (opTensor 1 M)

lemma vact_liftOp (M : VOp ccs₂) (s : sites₂ → Fin 2) (χ : VState ccs₂) :
    vact (liftOp M) (compactState s χ) = compactState s (vact M χ) := by
  rw [liftOp, compactState_eq, compactState_eq, ← relabel_vact, vact_opTensor_vtensor, vact_one_apply]

lemma liftOp_mul (M N : VOp ccs₂) : liftOp M * liftOp N = liftOp (M * N) := by
  rw [liftOp, liftOp, liftOp, ← relabelOp_mul, opTensor_mul, Matrix.one_mul]

lemma siteProd_eq_liftOp (B : sites₂ → Matrix (Fin 2) (Fin 2) ℂ) (hB : ∀ j ∈ round1₂, B j = 1) :
    siteProd B = liftOp (siteProd fun q => B (toSLCS q)) := by
  have h1 : (siteProd fun p : R1 => B p.1) = siteProd fun _ => 1 :=
    siteProd_congr fun p => hB p.1 p.2
  rw [siteProd_split, liftOp, h1, siteProd_one]

theorem gc₂_inp : ∀ i, toSLCS (gc₂.inp i) = g₂.inp i := by
  decide +kernel

lemma inDiag_eq_liftOp (ψ : State 2) : inDiag g₂ ψ = liftOp (inDiag gc₂ ψ) := by
  ext x y
  rw [liftOp, relabelOp_apply, opTensor_apply, inDiag, inDiag, Matrix.diagonal_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  have hin : (fun i => x (g₂.inp i)) = fun i => x (splitE (Sum.inr (gc₂.inp i))) :=
    funext fun i => by rw [splitE_inr, gc₂_inp]
  by_cases hxy : x = y
  · subst hxy
    simp [hin]
  · rw [ite_eq_right hxy]
    by_cases h1 : (fun a => x (splitE (Sum.inl a))) = fun a => y (splitE (Sum.inl a))
    · rw [ite_eq_left h1, one_mul]
      have h2 : (fun b => x (splitE (Sum.inr b))) ≠ fun b => y (splitE (Sum.inr b)) := by
        intro h2
        apply hxy
        funext c
        obtain ⟨d, rfl⟩ := splitE.surjective c
        rcases d with p | q
        · exact congrFun h1 p
        · exact congrFun h2 q
      rw [ite_eq_right h2]
    · rw [ite_eq_right h1, zero_mul]

/-! ## The equivalence of the two patterns -/

theorem CM₂_split (φ : ℝ) (s : sites₂ → Fin 2) :
    measProj g₂.CM (dir₂ φ) s =
      onSite center₂ (blochProj (QCertBench.CLUSTERGATES.xyDir φ) (s center₂)) *
        measProj round1₂ (fun _ => xDir) s := by
  have hCM : ∀ a : sites₂, a ∈ g₂.CM ↔ a = center₂ ∨ a ∈ round1₂ := by decide +kernel
  have hc : center₂ ∉ round1₂ := by decide +kernel
  rw [GADGETTHM.measProj, GADGETTHM.measProj, onSite_eq_siteProd, siteProd_mul]
  refine siteProd_congr fun a => ?_
  by_cases ha : a = center₂
  · subst ha
    simp [hCM, hc, dir₂]
  · by_cases hr : a ∈ round1₂
    · simp [hCM, hr, ha, dir₂]
    · simp [hCM, hr, ha]

/-- **The two patterns agree** (SM §II). -/
theorem equivalence : Equivalence := by
  intro s
  obtain ⟨-, c, hc, h⟩ := compactify s
  refine ⟨c, hc, fun φ ψ => ?_⟩
  have hR1 : ∀ j ∈ round1₂, j ∉ g₂.CI ∧ j ≠ center₂ := by decide +kernel
  have hCI : ∀ q : ccs₂, toSLCS q ∈ g₂.CI ↔ q ∈ gc₂.CI := by decide +kernel
  have hCM : ∀ q : ccs₂, q ∈ gc₂.CM ↔ q = centerC := by decide +kernel
  have hcen : ∀ q : ccs₂, toSLCS q = center₂ ↔ q = centerC := by decide +kernel
  have hinR : ∀ i, g₂.inp i ∉ round1₂ := by decide +kernel
  have hinC : ∀ i, gc₂.inp i ≠ centerC := by decide +kernel
  -- the measurements of the inputs and the centre, on the 12 sites and on the five
  set B : sites₂ → Matrix (Fin 2) (Fin 2) ℂ := fun a =>
    (if a ∈ g₂.CI then blochProj xDir (s a) else 1) *
      Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) center₂
        (blochProj (QCertBench.CLUSTERGATES.xyDir φ) (s center₂)) a
    with hBdef
  have hPB : measProj g₂.CI (fun _ => xDir) s *
      onSite center₂ (blochProj (QCertBench.CLUSTERGATES.xyDir φ) (s center₂)) = siteProd B := by
    rw [GADGETTHM.measProj, onSite_eq_siteProd, siteProd_mul]
  have hBR : ∀ j ∈ round1₂, B j = 1 := by
    intro j hj
    obtain ⟨h1, h2⟩ := hR1 j hj
    simp [hBdef, h1, Function.update_of_ne h2]
  have hB5 : (siteProd fun q => B (toSLCS q)) =
      measProj gc₂.CI (fun _ => xDir) (restrictC s) * measProj gc₂.CM (dirC φ) (restrictC s) := by
    rw [GADGETTHM.measProj, GADGETTHM.measProj, siteProd_mul]
    refine siteProd_congr fun q => ?_
    by_cases hq : q = centerC
    · subst hq
      simp [hBdef, hCM, dirC, restrictC, (hcen centerC).2 rfl]
      rfl
    · simp [hBdef, hCI, hCM, hq, restrictC, Function.update_of_ne (mt (hcen q).1 hq)]
  -- the first-round projectors commute with the input
  have hcomm : measProj round1₂ (fun _ => xDir) s * inDiag g₂ ψ =
      inDiag g₂ ψ * measProj round1₂ (fun _ => xDir) s := by
    refine siteProd_comm_inDiag g₂ ψ _ fun i a b hab => ?_
    simp [hinR i, hab]
  -- the local unitary commutes with the input of the 5-qubit pattern
  have hLcomm : ccsLU s * inDiag gc₂ ψ = inDiag gc₂ ψ * ccsLU s := by
    refine siteProd_comm_inDiag gc₂ ψ _ fun i a b hab => ?_
    have hdiag : ∀ k : Fin 2, zPow k a b = 0 := by
      intro k
      fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [zPow, pauliZMat]
    have hi : gc₂.inp i = qc 1 1 ∨ gc₂.inp i = qc 1 3 := by
      revert i; decide +kernel
    rcases hi with hi | hi
    · rw [hi, ccsFactor, ite_eq_left rfl]
      exact hdiag _
    · rw [hi, ccsFactor, ite_eq_right (by decide), ite_eq_left rfl]
      exact hdiag _
  calc gadgetOut sites₂ g₂ (dir₂ φ) s ψ
      = vact (siteProd B * inDiag g₂ ψ) (vact (measProj round1₂ (fun _ => xDir) s)
          (clusterState sites₂)) := by
        have hm : measProj g₂.CI (fun _ => xDir) s *
            (onSite center₂ (blochProj (QCertBench.CLUSTERGATES.xyDir φ) (s center₂)) *
              measProj round1₂ (fun _ => xDir) s) * inDiag g₂ ψ =
            siteProd B * inDiag g₂ ψ * measProj round1₂ (fun _ => xDir) s := by
          rw [← hPB]
          simp only [Matrix.mul_assoc, hcomm]
        rw [gadgetOut, entangler_eq_czProd, vact_mul_apply, czProd_readIn, CM₂_split, ← vact_mul_apply,
          ← vact_mul_apply, clusterState, hm]
    _ = c • compactState s (vact (measProj gc₂.CI (fun _ => xDir) (restrictC s) *
          measProj gc₂.CM (dirC φ) (restrictC s) * inDiag gc₂ ψ)
          (vact (ccsLU s) (graphState ccsGraph₂))) := by
        rw [h, map_smul, siteProd_eq_liftOp B hBR, inDiag_eq_liftOp, liftOp_mul, vact_liftOp, hB5]
    _ = c • compactState s (luOut ccsGraph₂ gc₂ (ccsLU s) (dirC φ) (restrictC s) ψ) := by
        congr 2
        rw [luOut, ← vact_mul_apply,
          vact_mul_apply (measProj gc₂.CI (fun _ => xDir) (restrictC s) *
            measProj gc₂.CM (dirC φ) (restrictC s) * ccsLU s) (czProd ccsGraph₂) (readIn gc₂ ψ),
          czProd_readIn, ← vact_mul_apply, Matrix.mul_assoc _ (ccsLU s), hLcomm, ← Matrix.mul_assoc]

/-! ## Realization carries over -/

theorem round1_not_out : ∀ a : sites₂, a ∈ round1₂ → a ∉ g₂.CO := by
  decide +kernel

theorem ccs_out_iff : ∀ b : ccs₂, b ∈ gc₂.CO ↔ toSLCS b ∈ g₂.CO := by
  decide +kernel

theorem gc₂_out : ∀ i, toSLCS (gc₂.out i) = g₂.out i := by
  decide +kernel

lemma xKet_ne_zero (t b : Fin 2) : xKet t ![b] ≠ 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases t <;> fin_cases b <;> simp [xKet, PAULIYZ.sgn, h2]

/-- **What the 12-qubit pattern realizes on a branch, the 5-qubit pattern realizes too.** -/
theorem realizes_transfer (φ : ℝ) (s : sites₂ → Fin 2) (U : Op 2)
    (hU : Realizes sites₂ g₂ (dir₂ φ) s U) :
    LURealizes ccsGraph₂ gc₂ (ccsLU s) (dirC φ) (restrictC s) U := by
  obtain ⟨μ, hμ, hreal⟩ := hU
  obtain ⟨c, hc, heq⟩ := equivalence s
  obtain ⟨w₀, hw₀⟩ := Function.ne_iff.1 hμ
  have hc0 : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc]
    positivity
  rw [Pi.zero_apply] at hw₀
  -- a branch label on the 12 sites from one on the five: the first round as in `w₀`
  let ext : VQubits ccs₂ → VQubits sites₂ := fun y a =>
    if h : a ∈ round1₂ then w₀ ⟨a, round1_not_out a h⟩ else y ⟨a.1, mem_ccs_of_not_round1 a h⟩
  let K : ℂ := ∏ j ∈ round1₂, xKet (s j) ![ext (fun _ => 0) j]
  have hK : ∀ y, (∏ j ∈ round1₂, xKet (s j) ![ext y j]) = K := fun y =>
    Finset.prod_congr rfl fun j hj => by simp only [ext, dite_eq_left hj]
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => xKet_ne_zero _ _
  have hext : ∀ y, (fun v => ext y (toSLCS v)) = y := fun y => funext fun v => by
    simp only [ext, dite_eq_right (toSLCS_not_round1 v)]
    rfl
  have hcs : ∀ (χ : VState ccs₂) y, compactState s χ (ext y) = K * χ y := by
    intro χ y
    show (∏ j ∈ round1₂, xKet (s j) ![ext y j]) * χ (fun v => ext y (toSLCS v)) = K * χ y
    rw [hK, hext]
  have hout : ∀ y i, ext y (g₂.out i) = y (gc₂.out i) := by
    intro y i
    have hni : g₂.out i ∉ round1₂ := fun h =>
      round1_not_out _ h (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    simp only [ext, dite_eq_right hni]
    congr 1
    exact Subtype.ext (congrArg Subtype.val (gc₂_out i)).symm
  -- the factor of the 5-qubit pattern
  let inner : ({b // b ∉ gc₂.CO} → Fin 2) → ({a // a ∉ g₂.CO} → Fin 2) := fun z a =>
    if h : a.1 ∈ round1₂ then w₀ a
    else z ⟨⟨a.1.1, mem_ccs_of_not_round1 a.1 h⟩, fun hm => a.2 ((ccs_out_iff _).1 hm)⟩
  refine ⟨fun z => (c * K)⁻¹ * μ (inner z), ?_, fun ψ y => ?_⟩
  · intro h0
    have h1 := congrFun h0 fun b => w₀ ⟨toSLCS b.1, fun hm => b.2 ((ccs_out_iff b.1).2 hm)⟩
    have h2 : inner (fun b => w₀ ⟨toSLCS b.1, fun hm => b.2 ((ccs_out_iff b.1).2 hm)⟩) = w₀ := by
      funext a
      by_cases h : a.1 ∈ round1₂
      · simp only [inner, dite_eq_left h]
      · simp only [inner, dite_eq_right h]
        rfl
    simp only [h2, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hc0, hK0, hw₀, or_self] at h1
  · have h0 := congrArg (fun v : VState sites₂ => v (ext y)) (heq φ ψ)
    simp only at h0
    rw [PiLp.smul_apply, smul_eq_mul, hcs, hreal] at h0
    have h3 : inner (fun a => y a.1) = fun a => ext y a.1 := by
      funext a
      by_cases h : a.1 ∈ round1₂
      · simp only [inner, ext, dite_eq_left h]
      · simp only [inner, ext, dite_eq_right h]
    simp only [hout] at h0
    beta_reduce
    rw [h3, mul_assoc, h0]
    field_simp

end

end QCertBench.COMPACTIFY
