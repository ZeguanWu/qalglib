import QCertBench.CLUSTER2DUNIV.Flip

/-!
# CLUSTER2DUNIV: removing the redundant qubits (proof)

RBB03 Eqs. (32)–(39) (`removal`). Scheme 1's operator on `C` splits as
`P^{(C_N ∖ C_O)} P_R S^{(C_N)} E_rest`, with `P_R` the `ẑ` projectors of `R = C ∖ C_N` and `E_rest`
the edges not inside `C_N`. On `x|_R = s|_R`, `E_rest` is a constant sign times
`D_λ = ⊗_a (σ_z^{(a)})^{λ_a}` (Eqs. (36), (38); `cross_sum`), and `D_λ` passes through the `x`-`y`
plane projectors of `C_N` by flipping their outcomes (rule 2 of Eq. (39) made exact; `measProj_flip`).
What is left is the gate's own Scheme 1 on `C_N` with the relabelled outcomes, read on `C`.
-/

namespace QCertBench.CLUSTER2DUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GRAPHSTATE QCertBench.GADGETTHM

noncomputable section

variable {d : ℕ}

local notation "ρ" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma zpow_apply (c u v : Fin 2) :
    (pauliZMat ^ (c : ℕ)) u v = if u = v then (-1 : ℂ) ^ ((c * v : Fin 2) : ℕ) else 0 := by
  fin_cases c <;> fin_cases u <;> fin_cases v <;> simp [pauliZMat]

/-- **A `σ_z` byproduct on the outputs** multiplies the output entries by signs. -/
lemma act_outFlip {n : ℕ} {N : Finset (Site d)} (g : GateCluster N n) (l : N → Fin 2) (U : Op n)
    (ψ : State n) (v : Qubits n) :
    act (outFlip g l * U) ψ v =
      (∏ i, (-1 : ℂ) ^ ((l (g.out i) * v i : Fin 2) : ℕ)) * act U ψ v := by
  rw [act_mul_apply', act_apply, Finset.sum_eq_single v]
  · rw [outFlip, siteProd_apply]
    simp only [zpow_apply, ite_true]
  · intro w _ hw
    rw [outFlip, siteProd_apply]
    simp only [zpow_apply]
    rw [Fintype.prod_ite_zero, ite_eq_right fun h => hw (funext fun i => (h i).symm), zero_mul]
  · simp

/-- **`σ_z^l` passes through projectors in the `x`-`y` plane** by flipping their outcomes. -/
lemma measProj_flip {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V)
    (r : V → EuclideanSpace ℝ (Fin 3)) (hr : ∀ a ∈ T, r a 2 = 0) (s l : V → Fin 2) :
    GADGETTHM.measProj T r s * Matrix.diagonal (fun x => ∏ a, (-1 : ℂ) ^ ((l a * x a : Fin 2) : ℕ)) =
      Matrix.diagonal (fun x => ∏ a, (-1 : ℂ) ^ ((l a * x a : Fin 2) : ℕ)) *
        GADGETTHM.measProj T r (s + l) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, GADGETTHM.measProj_apply,
    GADGETTHM.measProj_apply, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ T
  · simp only [ha, ite_true, Pi.add_apply]
    exact blochProj_flip (r a) (hr a ha) (s a) (l a) (x a) (y a)
  · simp only [ha, ite_false]
    by_cases hxy : x a = y a
    · rw [hxy]
      ring
    · simp [hxy]

lemma vact_smul_apply {V : Type*} [Fintype V] [DecidableEq V] (c : ℂ) (M : VOp V) (v : VState V)
    (x : VQubits V) : vact (c • M) v x = c * vact M v x := by
  rw [VREG.vact_apply, VREG.vact_apply, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-! ## The signs -/

variable {N C : Finset (Site d)}

/-- `D_λ`: the sign `(−1)^{Σ_a λ_a x_a}`. -/
def signD (hN : N ⊆ C) (s : C → Fin 2) (x : VQubits C) : ℂ :=
  ∏ a, (-1 : ℂ) ^ ((flipAll hN s a * x a : Fin 2) : ℕ)

/-- The sign of the edges inside `R` on the outcomes `s`. -/
def restSign (C N : Finset (Site d)) (s : C → Fin 2) : ℂ :=
  ∏ p ∈ (latticePairs C).filter (fun p => p.1.1 ∉ N ∧ p.2.1 ∉ N), czSign p.1 p.2 s

/-- The `ẑ` projectors of `R` on a label: `[x|_R = s|_R]`. -/
def zInd (C N : Finset (Site d)) (s x : C → Fin 2) : ℂ :=
  ∏ a ∈ redund C N, (if x a = s a then (1 : ℂ) else 0)

lemma rest_eq (hN : N ⊆ C) (s x : C → Fin 2) :
    zInd C N s x * (∏ p ∈ (latticePairs C).filter
      (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N)), czSign p.1 p.2 x) =
        restSign C N s * (signD hN s x * zInd C N s x) := by
  by_cases hx : ∀ a ∈ redund C N, x a = s a
  · rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p.1.1 ∉ N ∧ p.2.1 ∉ N),
      Finset.filter_filter, Finset.filter_filter]
    have h1 : ∏ p ∈ (latticePairs C).filter (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N) ∧
        (p.1.1 ∉ N ∧ p.2.1 ∉ N)), czSign p.1 p.2 x = restSign C N s := by
      have hset : (latticePairs C).filter (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N) ∧
          (p.1.1 ∉ N ∧ p.2.1 ∉ N)) = (latticePairs C).filter (fun p => p.1.1 ∉ N ∧ p.2.1 ∉ N) := by
        ext p
        simp only [Finset.mem_filter, img, Finset.mem_univ, true_and]
        tauto
      rw [restSign]
      refine Finset.prod_congr hset fun p hp => ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
      rw [czSign_eq, czSign_eq, hx _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩),
        hx _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)]
    have h2 : ∏ p ∈ (latticePairs C).filter (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N) ∧
        ¬ (p.1.1 ∉ N ∧ p.2.1 ∉ N)), czSign p.1 p.2 x = signD hN s x := by
      rw [show (latticePairs C).filter (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N) ∧
          ¬ (p.1.1 ∉ N ∧ p.2.1 ∉ N)) = (latticePairs C).filter
            (fun p => (p.1.1 ∈ N ∧ p.2.1 ∉ N) ∨ (p.1.1 ∉ N ∧ p.2.1 ∈ N)) by
          ext p
          simp only [Finset.mem_filter, img, Finset.mem_univ, true_and]
          tauto,
        Finset.prod_congr rfl fun p _ => czSign_eq p.1 p.2 x, prod_neg_one_pow, signD,
        prod_neg_one_pow, cross_sum hN s x hx]
    rw [h1, h2]
    ring
  · obtain ⟨a, ha, hne⟩ : ∃ a ∈ redund C N, x a ≠ s a := by
      by_contra hcon
      push Not at hcon
      exact hx hcon
    have h0 : zInd C N s x = 0 := Finset.prod_eq_zero ha (ite_eq_right hne)
    rw [h0]
    ring

lemma measProj_zInd (s : C → Fin 2) :
    GADGETTHM.measProj (redund C N) (fun _ => zDir) s = Matrix.diagonal (zInd C N s) :=
  measProj_zDir s

/-- **RBB03 Eqs. (32)–(39).** -/
theorem removal : Removal := by
  intro d n C N hN g r s U hXY hR
  obtain ⟨μ, hμ, hU⟩ := hR
  -- the sections of `g` read on `C`
  have hCI : ∀ a : C, a ∈ (liftGate hN g).CI ↔ ∃ h : a.1 ∈ N, (⟨a.1, h⟩ : N) ∈ g.CI := by
    intro a
    simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      subst hi
      exact ⟨(g.inp i).2, i, rfl⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨i, Subtype.ext (show ((g.inp i : N) : Site d) = a.1 from congrArg Subtype.val hi)⟩
  have hCO : ∀ a : C, a ∈ (liftGate hN g).CO ↔ ∃ h : a.1 ∈ N, (⟨a.1, h⟩ : N) ∈ g.CO := by
    intro a
    simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      subst hi
      exact ⟨(g.out i).2, i, rfl⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨i, Subtype.ext (show ((g.out i : N) : Site d) = a.1 from congrArg Subtype.val hi)⟩
  have hRO : ∀ a ∈ redund C N, a ∉ (liftGate hN g).CO := fun a ha hc => by
    obtain ⟨h, -⟩ := (hCO a).1 hc
    exact (Finset.mem_filter.1 ha).2 h
  have hdisj : Disjoint (Finset.univ.filter fun a : C => ∃ h : a.1 ∈ N, (⟨a.1, h⟩ : N) ∉ g.CO)
      (redund C N) := Finset.disjoint_left.2 fun a h1 h2 => by
    obtain ⟨h, -⟩ := (Finset.mem_filter.1 h1).2
    exact (Finset.mem_filter.1 h2).2 h
  have hsplit : Finset.univ \ (liftGate hN g).CO =
      (Finset.univ.filter fun a : C => ∃ h : a.1 ∈ N, (⟨a.1, h⟩ : N) ∉ g.CO) ∪ redund C N := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, redund,
      Finset.mem_filter, hCO]
    by_cases h : a.1 ∈ N
    · simp [h]
    · simp [h]
  have hF : ∀ a ∈ redund C N, fullDir (liftGate hN g) (extendZ hN r) a = zDir := fun a ha => by
    have hn := (Finset.mem_filter.1 ha).2
    have hi : a ∉ (liftGate hN g).CI := fun hc => hn ((hCI a).1 hc).1
    simp only [fullDir, hi, ite_false, extendZ, dite_eq_right hn]
  have hFxy : ∀ a ∈ (Finset.univ.filter fun a : C => ∃ h : a.1 ∈ N, (⟨a.1, h⟩ : N) ∉ g.CO),
      fullDir (liftGate hN g) (extendZ hN r) a 2 = 0 := fun a ha => by
    obtain ⟨h, hno⟩ := (Finset.mem_filter.1 ha).2
    by_cases hi : a ∈ (liftGate hN g).CI
    · simp only [fullDir, hi, ite_true, xDir]
      simp
    · have hni : (⟨a.1, h⟩ : N) ∉ g.CI := fun hc => hi ((hCI a).2 ⟨h, hc⟩)
      simp only [fullDir, hi, ite_false, extendZ, dite_eq_left h]
      exact hXY _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hc =>
        (Finset.mem_union.1 hc).elim hni hno⟩)
  -- the operator identity
  have hD : (Matrix.diagonal fun x => ∏ a, (-1 : ℂ) ^ ((flipAll hN s a * x a : Fin 2) : ℕ)) =
      Matrix.diagonal (signD hN s) := rfl
  have hop : gOp C (liftGate hN g) (extendZ hN r) s =
      restSign C N s • (Matrix.diagonal (signD hN s) * liftOp hN (gOp N g r (shiftOut hN s)) *
        Matrix.diagonal (zInd C N s)) := by
    have hlift := liftOp_gOp hN g r (shiftOut hN s) (fullDir (liftGate hN g) (extendZ hN r))
      (s + flipAll hN s) (fun a ha => by
        by_cases hi : a ∈ g.CI
        · have : (⟨a.1, hN a.2⟩ : C) ∈ (liftGate hN g).CI := (hCI _).2 ⟨a.2, hi⟩
          simp only [fullDir, this, hi, ite_true]
        · have : (⟨a.1, hN a.2⟩ : C) ∉ (liftGate hN g).CI := fun hc => by
            obtain ⟨_, hc'⟩ := (hCI _).1 hc
            exact hi hc'
          simp only [fullDir, this, hi, ite_false, extendZ, dite_eq_left a.2])
      (fun a _ => by
        simp only [Pi.add_apply, flipAll, shiftOut, dite_eq_left a.2]
        rfl)
    rw [hlift, gOp_eq, hsplit, ← measProj_mul_disjoint _ _ hdisj,
      measProj_congr (redund C N) (r' := fun _ => zDir) (s' := s) hF (fun _ _ => rfl),
      measProj_zInd, entangler_eq, subEntangler_eq]
    set M₀ := GADGETTHM.measProj (Finset.univ.filter fun a : C => ∃ h : a.1 ∈ N,
      (⟨a.1, h⟩ : N) ∉ g.CO) (fullDir (liftGate hN g) (extendZ hN r)) s
    have hflip := measProj_flip _ _ hFxy s (flipAll hN s)
    rw [hD] at hflip
    have hE : (Matrix.diagonal fun x => ∏ p ∈ latticePairs C, czSign p.1 p.2 x) =
        (Matrix.diagonal fun x => ∏ p ∈ (latticePairs C).filter
          (fun p => p.1 ∈ img C N ∧ p.2 ∈ img C N), czSign p.1 p.2 x) *
        Matrix.diagonal fun x => ∏ p ∈ (latticePairs C).filter
          (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N)), czSign p.1 p.2 x := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      exact (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hPE : Matrix.diagonal (zInd C N s) * (Matrix.diagonal fun x => ∏ p ∈
        (latticePairs C).filter (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N)), czSign p.1 p.2 x) =
          restSign C N s • (Matrix.diagonal (signD hN s) * Matrix.diagonal (zInd C N s)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
      congr 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      exact rest_eq hN s x
    rw [hE]
    set Sd := (Matrix.diagonal fun x => ∏ p ∈ (latticePairs C).filter
      (fun p => p.1 ∈ img C N ∧ p.2 ∈ img C N), czSign p.1 p.2 x)
    set Er := (Matrix.diagonal fun x => ∏ p ∈ (latticePairs C).filter
      (fun p => ¬ (p.1 ∈ img C N ∧ p.2 ∈ img C N)), czSign p.1 p.2 x)
    have hc1 : Matrix.diagonal (zInd C N s) * (Sd * Er) = Sd * (Matrix.diagonal (zInd C N s) * Er) := by
      simp only [Sd, Er, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      ring
    have hc2 : Sd * (Matrix.diagonal (signD hN s) * Matrix.diagonal (zInd C N s)) =
        Matrix.diagonal (signD hN s) * (Sd * Matrix.diagonal (zInd C N s)) := by
      simp only [Sd, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      ring
    rw [Matrix.mul_assoc M₀, hc1, hPE, Matrix.mul_smul, Matrix.mul_smul, hc2, ← Matrix.mul_assoc M₀,
      hflip]
    simp only [Matrix.mul_assoc]
    rfl
  -- the factor on `C`
  have hO : ∀ b : {b : N // b ∉ g.CO}, inclSub hN b.1 ∉ (liftGate hN g).CO := fun b hc => by
    obtain ⟨h, hc'⟩ := (hCO _).1 hc
    exact b.2 hc'
  have hNC : N.card ≤ C.card := Finset.card_le_card hN
  have hnN := card_le_of_gate g
  refine ⟨fun xr => restSign C N s *
      (∏ a ∈ (Finset.univ \ (liftGate hN g).CO).attach, (-1 : ℂ) ^
        ((flipAll hN s a.1 * xr ⟨a.1, (Finset.mem_sdiff.1 a.2).2⟩ : Fin 2) : ℕ)) *
      (∏ a ∈ (redund C N).attach, (if xr ⟨a.1, hRO a.1 a.2⟩ = s a.1 then (1 : ℂ) else 0)) *
      ρ ^ (C.card - N.card) * μ (fun b => xr ⟨inclSub hN b.1, hO b⟩), ?_, fun ψ x => ?_⟩
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 hμ
    have hne : ∀ (a : {a : C // a ∉ (liftGate hN g).CO}) (h : a.1.1 ∈ N),
        (⟨a.1.1, h⟩ : N) ∉ g.CO := fun a h hc => a.2 ((hCO _).2 ⟨h, hc⟩)
    intro h0
    have := congrFun h0 fun a => if h : a.1.1 ∈ N then y ⟨⟨a.1.1, h⟩, hne a h⟩ else s a.1
    simp only [Pi.zero_apply] at this
    have hμy : (fun b : {b : N // b ∉ g.CO} =>
        (if h : ((inclSub hN b.1 : C) : Site d) ∈ N then y ⟨⟨(inclSub hN b.1 : C).1, h⟩,
          hne ⟨_, hO b⟩ h⟩ else s (inclSub hN b.1))) = y := funext fun b => by
      rw [dite_eq_left (show ((inclSub hN b.1 : C) : Site d) ∈ N from b.1.2)]
      rfl
    rw [hμy] at this
    have h1 : restSign C N s ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => by
      rw [czSign_eq]
      exact pow_ne_zero _ (by norm_num)
    have h2 : ∀ (k : ℕ), (-1 : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
    have h3 : (∏ a ∈ (redund C N).attach, (if (if h : (a.1 : Site d) ∈ N then
        y ⟨⟨a.1.1, h⟩, hne ⟨_, hRO a.1 a.2⟩ h⟩ else s a.1) = s a.1 then (1 : ℂ) else 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ => by
        rw [dite_eq_right (Finset.mem_filter.1 a.2).2, ite_eq_left rfl]
        exact one_ne_zero
    have h4 : ρ ^ (C.card - N.card) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by
      exact_mod_cast (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2))))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1
      (Finset.prod_ne_zero_iff.2 fun a _ => h2 _)) h3) h4) hy this
  · rw [gadgetOut_eq, hop, vact_smul_apply, VREG.vact_mul_apply, VREG.vact_mul_apply,
      GRAPHSTATE.VLocal.vact_diagonal_apply]
    have hw : ∀ y, vact (Matrix.diagonal (zInd C N s)) (readIn (liftGate hN g) ψ) y =
        (zInd C N s y * ρ ^ (C.card - N.card)) * readIn g ψ (res hN y) := by
      intro y
      rw [GRAPHSTATE.VLocal.vact_diagonal_apply, readIn_apply', readIn_apply',
        show C.card - n = (C.card - N.card) + (N.card - n) by omega, pow_add]
      have hψ : ψ (fun i => y ((liftGate hN g).inp i)) = ψ (fun i => res hN y (g.inp i)) := rfl
      rw [hψ]
      ring
    rw [vact_liftOp_prod hN _ _ (fun y => zInd C N s y * ρ ^ (C.card - N.card)) (readIn g ψ) hw
      (fun y y' hyy => by
        simp only [zInd]
        congr 1
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [hyy a (Finset.mem_filter.1 ha).2]) x,
      ← gadgetOut_eq, hU ψ (res hN x), act_outFlip]
    -- split the sign over the outputs and the rest
    have hsd : signD hN s x =
        (∏ a ∈ (Finset.univ \ (liftGate hN g).CO).attach, (-1 : ℂ) ^
          ((flipAll hN s a.1 * x a.1 : Fin 2) : ℕ)) *
        ∏ i, (-1 : ℂ) ^ ((flipBits hN s (g.out i) * x ((liftGate hN g).out i) : Fin 2) : ℕ) := by
      rw [signD, ← Finset.prod_sdiff (Finset.subset_univ (liftGate hN g).CO)]
      congr 1
      · exact (Finset.prod_attach _ (fun a => (-1 : ℂ) ^ ((flipAll hN s a * x a : Fin 2) : ℕ))).symm
      rw [show (liftGate hN g).CO = Finset.univ.map (liftGate hN g).out from rfl, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [flipAll]
      rw [dite_eq_left (show (((liftGate hN g).out i : C) : Site d) ∈ N from (g.out i).2)]
      rfl
    have hz : zInd C N s x = ∏ a ∈ (redund C N).attach, (if x a.1 = s a.1 then (1 : ℂ) else 0) := by
      rw [zInd]
      exact (Finset.prod_attach _ (fun a => if x a = s a then (1 : ℂ) else 0)).symm
    rw [hsd, hz]
    calc restSign C N s * ((∏ a ∈ (Finset.univ \ (liftGate hN g).CO).attach, (-1 : ℂ) ^
            ((flipAll hN s a.1 * x a.1 : Fin 2) : ℕ)) *
          (∏ i, (-1 : ℂ) ^ ((flipBits hN s (g.out i) * x ((liftGate hN g).out i) : Fin 2) : ℕ)) *
          ((∏ a ∈ (redund C N).attach, (if x a.1 = s a.1 then (1 : ℂ) else 0)) *
            ρ ^ (C.card - N.card) *
          ((μ fun a => res hN x a.1) * act U ψ fun i => res hN x (g.out i))))
        = (restSign C N s * (∏ a ∈ (Finset.univ \ (liftGate hN g).CO).attach, (-1 : ℂ) ^
            ((flipAll hN s a.1 * x a.1 : Fin 2) : ℕ)) *
          (∏ a ∈ (redund C N).attach, (if x a.1 = s a.1 then (1 : ℂ) else 0)) *
            ρ ^ (C.card - N.card) * (μ fun a => res hN x a.1)) *
          ((∏ i, (-1 : ℂ) ^ ((flipBits hN s (g.out i) * x ((liftGate hN g).out i) : Fin 2) : ℕ)) *
            act U ψ fun i => res hN x (g.out i)) := by ring
      _ = _ := rfl

end

end QCertBench.CLUSTER2DUNIV
