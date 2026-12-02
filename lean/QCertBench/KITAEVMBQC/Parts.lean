import QCertBench.KITAEVMBQC.Algebra
import QCertBench.ZZPATTERN.Main
import QCertBench.CLUSTER2DUNIV.Main
import QCertBench.CLUSTERLAYOUT.Cells

/-!
# KITAEVMBQC: the parts of a step on `ℤ²`

The gate simulations that Fig. S3(a) is made of, placed on their sites of `ℤ²`, each with its pattern
and outcomes read from one function on `ℤ²` (so that concatenation glues them back to that function):
* `leg_realizes`: RBB03's Euler leg (item ZZPATTERN's `EulerLeg`, Eq. (S8)) on row `r`, columns
  `c, …, c + 4` (item CLUSTERLAYOUT's `rowIso`);
* `gad_realizes`: item ZZPATTERN's `R_zz` pattern (`RzzGate`) moved four columns to the right
  (`planeIso`);
* the bookkeeping for joining them: `Realizes` along a lattice isomorphism or a set equality with
  global functions, `glue` and `seqDir` of restrictions, and listing the two outputs the other way
  round.
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.CLUSTER2DUNIV QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir chain5 chainQ gChain rRot)

noncomputable section

variable {d : ℕ}

/-! ## Gate clusters and patterns read from global functions -/

lemma gc_ext {V : Type*} {n : ℕ} {g g' : GateCluster V n} (hi : ∀ i, g.inp i = g'.inp i)
    (ho : ∀ i, g.out i = g'.out i) : g = g' := by
  obtain ⟨i, o, dd⟩ := g
  obtain ⟨i', o', dd'⟩ := g'
  have h1 : i = i' := Function.Embedding.ext hi
  have h2 : o = o' := Function.Embedding.ext ho
  subst h1 h2
  rfl

/-- A lattice isomorphism between equal sets of sites. -/
def eqIso {C C' : Finset (Site d)} (h : C = C') : LatIso C C' :=
  ⟨Equiv.subtypeEquivRight (fun a => by rw [h]), fun _ _ => Iff.rfl⟩

/-- **`Realizes` along a lattice isomorphism, with the pattern and outcomes read from functions on
`ℤ^d`.** -/
theorem realizes_transport {d' n : ℕ} {C : Finset (Site d)} {C' : Finset (Site d')} (φ : LatIso C C')
    (f : Site d → Site d') (hf : ∀ a : C, (φ.e a : Site d') = f a) {g : GateCluster C n} {U : Op n}
    (R : Site d' → EuclideanSpace ℝ (Fin 3)) (S : Site d' → Fin 2)
    (h : Realizes C g (fun a => R (f a)) (fun a => S (f a)) U) :
    Realizes C' (mapGC φ.e g) (fun b => R b) (fun b => S b) U := by
  have h' := realizes_map φ h
  have hb : ∀ b : C', f ((φ.e.symm b : C) : Site d) = b := fun b => by
    rw [← hf, Equiv.apply_symm_apply]
  have hr : ((fun a : C => R (f a)) ∘ φ.e.symm) = fun b : C' => R b := by
    funext b
    simp only [Function.comp_apply, hb]
  have hs : ((fun a : C => S (f a)) ∘ φ.e.symm) = fun b : C' => S b := by
    funext b
    simp only [Function.comp_apply, hb]
  rwa [hr, hs] at h'

/-- `Realizes` on a set of sites equal to another. -/
theorem realizes_eqSet {n : ℕ} {C C' : Finset (Site d)} (h : C = C') {g : GateCluster C n}
    {U : Op n} (R : Site d → EuclideanSpace ℝ (Fin 3)) (S : Site d → Fin 2)
    (hg : Realizes C g (fun a => R a) (fun a => S a) U) :
    Realizes C' (mapGC (eqIso h).e g) (fun b => R b) (fun b => S b) U :=
  realizes_transport (eqIso h) id (fun _ => rfl) R S hg

lemma glue_val {α : Type*} {C₁ C₂ : Finset (Site d)} (f : Site d → α) :
    glue (fun a : C₁ => f a) (fun b : C₂ => f b) = fun a : (C₁ ∪ C₂ : Finset (Site d)) => f a := by
  funext a
  unfold glue
  split_ifs <;> rfl

lemma seqDir_val {n : ℕ} {C₁ C₂ : Finset (Site d)} (g₂ : GateCluster C₂ n)
    (R : Site d → EuclideanSpace ℝ (Fin 3)) (hR : ∀ b ∈ g₂.CI, R b = xDir) :
    seqDir g₂ (fun a : C₁ => R a) (fun b : C₂ => R b) = fun a : (C₁ ∪ C₂ : Finset (Site d)) => R a := by
  funext a
  by_cases h1 : (a : Site d) ∈ C₂
  · by_cases h2 : (⟨a, h1⟩ : C₂) ∈ g₂.CI
    · simp only [seqDir, glue, dite_eq_left h1, ite_eq_left h2]
      exact (hR _ h2).symm
    · simp only [seqDir, glue, dite_eq_left h1, ite_eq_right h2]
  · simp only [seqDir, glue, dite_eq_right h1]

/-- **Listing the two outputs the other way round** multiplies the realized gate by SWAP. -/
theorem realizes_swapOut {C : Finset (Site d)} {g g' : GateCluster C 2}
    (hi : ∀ i, g'.inp i = g.inp i) (ho0 : g'.out 0 = g.out 1) (ho1 : g'.out 1 = g.out 0)
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op 2} (h : Realizes C g r s U) :
    Realizes C g' r s (swapMat * U) := by
  have hinp : g'.inp = g.inp := Function.Embedding.ext hi
  have hCI : g'.CI = g.CI := by rw [GateCluster.CI, GateCluster.CI, hinp]
  have hCO : g'.CO = g.CO := by
    ext a
    simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two, ho0,
      ho1]
    tauto
  have hCM : g'.CM = g.CM := by rw [GateCluster.CM, GateCluster.CM, hCI, hCO]
  have hco : ∀ a, a ∉ g'.CO ↔ a ∉ g.CO := fun a => by rw [hCO]
  obtain ⟨μ, hμ, hout⟩ := h
  refine ⟨fun y => μ fun a => y ⟨a.1, (hco a.1).2 a.2⟩, ?_, fun ψ x => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hμ
    exact Function.ne_iff.2 ⟨fun a => y₀ ⟨a.1, (hco a.1).1 a.2⟩, by simpa using hy₀⟩
  · have hg : gadgetOut C g' r s ψ = gadgetOut C g r s ψ := by
      rw [gadgetOut, gadgetOut, hCI, hCM]
      congr 1
      ext z
      simp only [readIn, PiLp.toLp_apply, hinp]
    have hx : swapLabel (fun i => x (g'.out i)) = fun i => x (g.out i) := by
      funext i
      fin_cases i
      · simp [swapLabel, ho1]
      · simp [swapLabel, ho0]
    rw [hg, hout, act_mul, mul_apply_eq_comp, act_swapMat_apply, hx]

/-! ## The Euler legs -/

/-- The sites of an Euler leg on row `r`, columns `c, …, c + 4`. -/
abbrev legSites (c r : ℤ) : Finset (Site 2) :=
  chain5.map ⟨rowMap (c - 1) r, rowMap_injective _ _⟩

/-- The leg's gate cluster: input `(c, r)`, output `(c + 4, r)`. -/
def legGate (c r : ℤ) : GateCluster (legSites c r) 1 :=
  mapGC (rowIso (c - 1) r chain5).e gChain

lemma rowMap_chainQ (c r : ℤ) (k : Fin 5) :
    rowMap (c - 1) r (chainQ k) = ZZPATTERN.sq (c + (k : ℕ)) r := by
  funext i
  fin_cases i
  · simp [rowMap, chainQ, pos, ZZPATTERN.sq]
    ring
  · simp [rowMap, chainQ, pos, ZZPATTERN.sq]

lemma gChain_CI : gChain.CI = {chainQ 0} := by
  ext a
  simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

lemma gChain_CM (a : chain5) (ha : a ∈ gChain.CM) : a = chainQ 1 ∨ a = chainQ 2 ∨ a = chainQ 3 := by
  obtain ⟨k, rfl⟩ := chain5_cases a
  rw [GateCluster.CM, Finset.mem_sdiff, Finset.mem_union, gChain_CI, gChain_CO,
    Finset.mem_singleton, Finset.mem_singleton] at ha
  fin_cases k
  · exact absurd (Or.inl rfl) ha.2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd (Or.inr rfl) ha.2

/-- **An Euler leg on row `r`, columns `c, …, c + 4`** (RBB03 Procedure 2; item ZZPATTERN's `EulerLeg`),
with its pattern and outcomes read from `R` and `S`: if `R` gives the three body qubits RBB03's
directions for `(ξ, η, ζ)`, the leg realizes `Z^{s_1+s_3} X^{s_2+s_4} U_rot(ξ, η, ζ)`. -/
theorem leg_realizes (c r : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2)
    (ξ η ζ : ℝ)
    (h1 : R (sq (c + 1) r) = xyDir (-ξ * psign (S (sq c r))))
    (h2 : R (sq (c + 2) r) = xyDir (-η * psign (S (sq (c + 1) r))))
    (h3 : R (sq (c + 3) r) = xyDir (-ζ * psign (S (sq c r) + S (sq (c + 2) r)))) :
    Realizes (legSites c r) (legGate c r) (fun a => R a) (fun a => S a)
      (op1 (pz (S (sq c r) + S (sq (c + 2) r)) (S (sq (c + 1) r) + S (sq (c + 3) r)) *
        eulerMat ξ η ζ)) := by
  have hq0 : rowMap (c - 1) r (chainQ 0) = sq c r := by simpa using rowMap_chainQ c r 0
  have hq1 : rowMap (c - 1) r (chainQ 1) = sq (c + 1) r := by simpa using rowMap_chainQ c r 1
  have hq2 : rowMap (c - 1) r (chainQ 2) = sq (c + 2) r := by simpa using rowMap_chainQ c r 2
  have hq3 : rowMap (c - 1) r (chainQ 3) = sq (c + 3) r := by
    simpa using rowMap_chainQ c r 3
  have hE := (ZZPATTERN.eulerLeg) ξ η ζ (fun a => S (rowMap (c - 1) r a))
  simp only [hq0, hq1, hq2, hq3] at hE
  have hE' : Realizes chain5 gChain (fun a => R (rowMap (c - 1) r a))
      (fun a => S (rowMap (c - 1) r a))
      (op1 (pz (S (sq c r) + S (sq (c + 2) r)) (S (sq (c + 1) r) + S (sq (c + 3) r)) *
        eulerMat ξ η ζ)) := by
    refine realizes_congr_r (fun a ha => ?_) hE
    rcases gChain_CM a ha with rfl | rfl | rfl
    · rw [rRot, ite_eq_left rfl, hq1, h1, hq0]
      rfl
    · rw [rRot, ite_eq_right (chainQ_injective.ne (by decide)), ite_eq_left rfl, hq2, h2, hq1]
      rfl
    · rw [rRot, ite_eq_right (chainQ_injective.ne (by decide)), ite_eq_right (chainQ_injective.ne (by decide)),
        ite_eq_left rfl, hq3, h3, hq0, hq2]
      rfl
  have h := realizes_transport (rowIso (c - 1) r chain5) (rowMap (c - 1) r) (fun _ => rfl) R S hE'
  exact h

/-! ## The `R_zz` pattern on columns `5`–`9` -/

/-- The sites of Fig. S1(a) moved four columns to the right. -/
abbrev gadSites : Finset (Site 2) :=
  sites₂.map ⟨planeMap false 4 0, planeMap_injective false 4 0⟩

/-- The `R_zz` pattern's gate cluster on `gadSites`: inputs `(5,1), (5,3)`, outputs `(9,1), (9,3)`. -/
def gadGate : GateCluster gadSites 2 :=
  mapGC (planeIso false 4 0 sites₂).e g₂

lemma planeMap_sq (c r : ℤ) : planeMap false 4 0 (sq c r) = sq (c + 4) r := by
  funext i
  fin_cases i <;> simp [planeMap, pos, ZZPATTERN.sq]

/-- **Item ZZPATTERN's `R_zz` pattern on columns `5`–`9`**, with its pattern and outcomes read from `R`
and `S`: with the centre `(6,2)` at `angle₂ θ`, the other body qubits along `x̂`, it realizes
`U'_Σ R_zz(θ) U_swap` (`RzzGate`, (S14)–(S15)). -/
theorem gad_realizes (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (θ : ℝ)
    (hc : R (planeMap false 4 0 center₂) = xyDir (angle₂ θ (fun a => S (planeMap false 4 0 a))))
    (hx : ∀ a ∈ g₂.CM, a ≠ center₂ → R (planeMap false 4 0 a) = xDir) :
    Realizes gadSites gadGate (fun a => R a) (fun a => S a)
      (byprodOut₂ (fun a => S (planeMap false 4 0 a)) * rzz θ * swapMat) := by
  have hG := (ZZPATTERN.rzzGate) θ (fun a => S (planeMap false 4 0 a))
  have hG' : Realizes sites₂ g₂ (fun a => R (planeMap false 4 0 a))
      (fun a => S (planeMap false 4 0 a))
      (byprodOut₂ (fun a => S (planeMap false 4 0 a)) * rzz θ * swapMat) := by
    refine realizes_congr_r (fun a ha => ?_) hG.2
    by_cases h : a = center₂
    · subst h
      rw [dir₂, ite_eq_left rfl]
      exact hc.symm
    · rw [dir₂, ite_eq_right h]
      exact (hx a ha h).symm
  have h := realizes_transport (planeIso false 4 0 sites₂) (planeMap false 4 0) (fun _ => rfl) R S hG'
  exact h

end

end QCertBench.KITAEVMBQC
