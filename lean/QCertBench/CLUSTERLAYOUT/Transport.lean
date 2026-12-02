import QCertBench.CLUSTERLAYOUT.Statement
import QCertBench.CLUSTER.Gates
import QCertBench.VREG.Basic

/-!
# CLUSTERLAYOUT: carrying a gate simulation along a lattice isomorphism

A gate simulation on a cluster `C ⊆ ℤ^d` is carried to a cluster `C' ⊆ ℤ^{d'}` along any bijection
`e : C ≃ C'` that preserves the lattice edges both ways (`LatIso`): translations, reflections, and a
row of `ℤ²` as an image of `ℤ`. Scheme 1's output is relabelled along `e` (item VREG's `relabel`), so
a simulation that realizes `U` on `C` realizes `U` on `C'` (`realizes_map`). This is the local
derivation that places the gadgets of items CLUSTERGATES and GADGETTHM in the layout (reading choice
R3).

Also: `Realizes` is unchanged by a nonzero scalar on `U` (global phases go into `μ`), and depends on
the pattern only on the body.
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTER2DUNIV

noncomputable section

variable {d d' : ℕ}

/-- **A lattice isomorphism** of clusters: a bijection `C ≃ C'` under which two sites are neighbouring
lattice sites exactly when their images are (the edges of the lattice, undirected). -/
structure LatIso (C : Finset (Site d)) (C' : Finset (Site d')) where
  /-- The bijection. -/
  e : C ≃ C'
  /-- It preserves the lattice edges both ways. -/
  adj : ∀ a b : C, (lattice d').Adj (e a : Site d') (e b : Site d') ↔ (lattice d).Adj (a : Site d) b

variable {C : Finset (Site d)} {C' : Finset (Site d')}

/-- A gate cluster carried along a bijection: the same logical qubits on the image sites. -/
def mapGC {n : ℕ} (e : C ≃ C') (g : GateCluster C n) : GateCluster C' n :=
  ⟨g.inp.trans e.toEmbedding, g.out.trans e.toEmbedding, fun i j h => g.disj i j (e.injective h)⟩

section Map

variable {n : ℕ} (e : C ≃ C') (g : GateCluster C n)

lemma mem_mapGC_CI (b : C') : b ∈ (mapGC e g).CI ↔ e.symm b ∈ g.CI := by
  simp only [GateCluster.CI, Finset.mem_map, Finset.mem_univ, true_and, mapGC,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩

lemma mem_mapGC_CO (b : C') : b ∈ (mapGC e g).CO ↔ e.symm b ∈ g.CO := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, mapGC,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩

lemma mem_mapGC_CM (b : C') : b ∈ (mapGC e g).CM ↔ e.symm b ∈ g.CM := by
  simp only [GateCluster.CM, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_mapGC_CI, mem_mapGC_CO]

end Map

/-- **The measurement projector relabels.** -/
lemma relabelOp_measProj (e : C ≃ C') (T : Finset C) (T' : Finset C')
    (hT : ∀ b, b ∈ T' ↔ e.symm b ∈ T) (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) :
    relabelOp e (measProj T r s) = measProj T' (r ∘ e.symm) (s ∘ e.symm) := by
  rw [GADGETTHM.measProj, GADGETTHM.measProj, relabelOp_siteProd]
  congr 1
  funext b
  simp only [hT, Function.comp_apply]

/-- **The entangler relabels** along a lattice isomorphism. -/
lemma relabelOp_entangler (φ : LatIso C C') : relabelOp φ.e (entangler C) = entangler C' := by
  rw [entangler_eq_czProd, entangler_eq_czProd, czProd_eq_diag, czProd_eq_diag, relabelOp_eq,
    reindex_apply, submatrix_diagonal_equiv]
  congr 1
  funext z
  simp only [Function.comp_apply, labelEquiv_symm_apply]
  refine Finset.prod_nbij' (Sym2.map φ.e) (Sym2.map φ.e.symm) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    induction p using Sym2.ind with
    | h a b =>
      change s(φ.e a, φ.e b) ∈ (clusterGraph C').edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp ⊢
      exact (φ.adj a b).2 hp
  · intro p hp
    induction p using Sym2.ind with
    | h a b =>
      change s(φ.e.symm a, φ.e.symm b) ∈ (clusterGraph C).edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hp ⊢
      have h := (φ.adj (φ.e.symm a) (φ.e.symm b)).1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h hp
  · intro p _
    rw [Sym2.map_map]
    simp
  · intro p _
    rw [Sym2.map_map]
    simp
  · intro p _
    induction p using Sym2.ind with
    | h a b => rfl

/-- **The prepared state relabels.** -/
lemma readIn_mapGC {n : ℕ} (e : C ≃ C') (g : GateCluster C n) (ψ : State n) :
    readIn (mapGC e g) ψ = relabel e (readIn g ψ) := by
  ext z
  rw [relabel_apply, readIn, readIn, Fintype.card_congr e]
  rfl

/-- **Scheme 1's output relabels** along a lattice isomorphism. -/
lemma gadgetOut_map {n : ℕ} (φ : LatIso C C') (g : GateCluster C n)
    (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) (ψ : State n) :
    gadgetOut C' (mapGC φ.e g) (r ∘ φ.e.symm) (s ∘ φ.e.symm) ψ =
      relabel φ.e (gadgetOut C g r s ψ) := by
  rw [gadgetOut, gadgetOut, relabel_vact, relabelOp_mul, relabelOp_mul,
    relabelOp_measProj φ.e g.CI _ (mem_mapGC_CI φ.e g), relabelOp_measProj φ.e g.CM _
      (mem_mapGC_CM φ.e g), relabelOp_entangler, readIn_mapGC]
  rfl

/-- **A gate simulation carried along a lattice isomorphism realizes the same gate.** -/
theorem realizes_map {n : ℕ} (φ : LatIso C C') {g : GateCluster C n}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op n} (h : Realizes C g r s U) :
    Realizes C' (mapGC φ.e g) (r ∘ φ.e.symm) (s ∘ φ.e.symm) U := by
  obtain ⟨μ, hμ, hout⟩ := h
  have hco : ∀ a : C, a ∉ g.CO → φ.e a ∉ (mapGC φ.e g).CO := fun a ha h =>
    ha (by simpa using (mem_mapGC_CO φ.e g _).1 h)
  have hco' : ∀ b : C', b ∉ (mapGC φ.e g).CO → φ.e.symm b ∉ g.CO := fun b hb h =>
    hb ((mem_mapGC_CO φ.e g _).2 h)
  refine ⟨fun y => μ fun a => y ⟨φ.e a.1, hco a.1 a.2⟩, ?_, fun ψ x => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hμ
    refine Function.ne_iff.2 ⟨fun b => y₀ ⟨φ.e.symm b.1, hco' b.1 b.2⟩, ?_⟩
    have hy : (fun a : {a // a ∉ g.CO} => y₀ ⟨φ.e.symm (φ.e a.1), hco' _ (hco a.1 a.2)⟩) = y₀ := by
      funext a
      simp only [Equiv.symm_apply_apply, Subtype.coe_eta]
    simpa only [hy, Pi.zero_apply] using hy₀
  · rw [gadgetOut_map, relabel_apply, hout]
    rfl

/-! ## Scalars and the pattern off the body -/

/-- **`Realizes` is unchanged by a nonzero scalar** on the gate: it goes into `μ`. -/
theorem realizes_smul {n : ℕ} {C : Finset (Site d)} {g : GateCluster C n}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op n} {c : ℂ} (hc : c ≠ 0)
    (h : Realizes C g r s U) : Realizes C g r s (c • U) := by
  obtain ⟨μ, hμ, hout⟩ := h
  refine ⟨fun y => μ y * c⁻¹, fun h0 => hμ (funext fun y => ?_), fun ψ x => ?_⟩
  · have := congrFun h0 y
    simpa [hc] using this
  · rw [hout, act_smul]
    simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp

/-- **`Realizes` depends on the pattern only on the body** (the inputs are measured along `x̂` and the
outputs are not measured). -/
theorem realizes_congr_r {n : ℕ} {C : Finset (Site d)} {g : GateCluster C n}
    {r r' : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op n}
    (hr : ∀ a ∈ g.CM, r a = r' a) (h : Realizes C g r s U) : Realizes C g r' s U := by
  have hm : measProj g.CM r s = measProj g.CM r' s := by
    rw [GADGETTHM.measProj, GADGETTHM.measProj]
    congr 1
    funext a
    split_ifs with ha
    · rw [hr a ha]
    · rfl
  obtain ⟨μ, hμ, hout⟩ := h
  exact ⟨μ, hμ, fun ψ x => by rw [← hout, gadgetOut, gadgetOut, hm]⟩

/-- Transport along a lattice isomorphism, with the outcomes given on the image. -/
theorem realizes_map' {n : ℕ} (φ : LatIso C C') {g : GateCluster C n}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s' : C' → Fin 2} {U : Op n}
    (h : Realizes C g r (s' ∘ φ.e) U) :
    Realizes C' (mapGC φ.e g) (r ∘ φ.e.symm) s' U := by
  have := realizes_map φ h
  have hs : (s' ∘ φ.e) ∘ φ.e.symm = s' := by
    funext b
    simp
  rwa [hs] at this

/-! ## Lattice isomorphisms from maps of the lattice -/

/-- The image of a cluster under an injective map of lattices that preserves the lattice edges both
ways is lattice isomorphic to it. -/
def LatIso.ofMap (f : Site d → Site d') (hinj : Function.Injective f)
    (hadj : ∀ a b, (lattice d').Adj (f a) (f b) ↔ (lattice d).Adj a b) (C : Finset (Site d)) :
    LatIso C (C.map ⟨f, hinj⟩) where
  e := Equiv.ofBijective (fun a : C => (⟨f a, Finset.mem_map_of_mem ⟨f, hinj⟩ a.2⟩ :
      C.map ⟨f, hinj⟩))
    ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun b => by
      obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  adj a b := hadj a b

@[simp] lemma LatIso.ofMap_e (f : Site d → Site d') (hinj : Function.Injective f)
    (hadj : ∀ a b, (lattice d').Adj (f a) (f b) ↔ (lattice d).Adj a b) (C : Finset (Site d))
    (a : C) : ((LatIso.ofMap f hinj hadj C).e a : Site d') = f a :=
  rfl

/-! ## The lattice in coordinates -/

@[simp] lemma pos_zero (x y : ℤ) : pos x y 0 = x := rfl

@[simp] lemma pos_one (x y : ℤ) : pos x y 1 = y := rfl

lemma site2_ext {a b : Site 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i
  fin_cases i
  exacts [h0, h1]

lemma eq_pos (a : Site 2) : a = pos (a 0) (a 1) :=
  site2_ext rfl rfl

lemma mem_gamma2 (v : Site 2) : v ∈ gamma 2 ↔ (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) := by
  simp only [gamma, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two]
  constructor
  · rintro (h | h) <;> subst h <;> simp
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact Or.inl (site2_ext (by simp [h0]) (by simp [h1]))
    · exact Or.inr (site2_ext (by simp [h0]) (by simp [h1]))

lemma mem_gamma1 (v : Site 1) : v ∈ gamma 1 ↔ v 0 = 1 := by
  simp only [gamma, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_one]
  constructor
  · rintro rfl
    simp
  · intro h
    funext i
    fin_cases i
    simp [h]

/-- **Neighbouring sites of `ℤ²`** in coordinates. -/
lemma adj2_iff (a b : Site 2) :
    (lattice 2).Adj a b ↔
      ((b 0 - a 0 = 1 ∨ b 0 - a 0 = -1) ∧ b 1 = a 1) ∨
        (b 0 = a 0 ∧ (b 1 - a 1 = 1 ∨ b 1 - a 1 = -1)) := by
  simp only [lattice, SimpleGraph.fromRel_adj, mem_gamma2, Pi.sub_apply, ne_eq]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨fun hab => ?_, by omega⟩
    subst hab
    omega

/-- **Neighbouring sites of `ℤ`** in coordinates. -/
lemma adj1_iff (a b : Site 1) : (lattice 1).Adj a b ↔ b 0 - a 0 = 1 ∨ b 0 - a 0 = -1 := by
  simp only [lattice, SimpleGraph.fromRel_adj, mem_gamma1, Pi.sub_apply, ne_eq]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨fun hab => ?_, by omega⟩
    subst hab
    omega

/-- **The row embedding** `ℤ → ℤ²`: `x ↦ (x + x₀, y)`. -/
def rowMap (x₀ y : ℤ) (a : Site 1) : Site 2 :=
  pos (a 0 + x₀) y

lemma rowMap_injective (x₀ y : ℤ) : Function.Injective (rowMap x₀ y) := by
  intro a b h
  have h0 := congrFun h 0
  simp only [rowMap, pos_zero] at h0
  funext i
  fin_cases i
  simpa using h0

lemma rowMap_adj (x₀ y : ℤ) (a b : Site 1) :
    (lattice 2).Adj (rowMap x₀ y a) (rowMap x₀ y b) ↔ (lattice 1).Adj a b := by
  rw [adj2_iff, adj1_iff]
  simp only [rowMap, pos_zero, pos_one]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, h'⟩) <;> omega
  · intro h
    left
    exact ⟨by omega, trivial⟩

/-- **The translations and the vertical reflection of `ℤ²`**: `(x, y) ↦ (x + x₀, y + y₀)` and
`(x, y) ↦ (x + x₀, y₀ − y)`. -/
def planeMap (refl : Bool) (x₀ y₀ : ℤ) (a : Site 2) : Site 2 :=
  pos (a 0 + x₀) (if refl then y₀ - a 1 else a 1 + y₀)

lemma planeMap_injective (refl : Bool) (x₀ y₀ : ℤ) : Function.Injective (planeMap refl x₀ y₀) := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [planeMap, pos_zero, pos_one] at h0 h1
  cases refl <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;> exact site2_ext (by omega) (by omega)

lemma planeMap_adj (refl : Bool) (x₀ y₀ : ℤ) (a b : Site 2) :
    (lattice 2).Adj (planeMap refl x₀ y₀ a) (planeMap refl x₀ y₀ b) ↔ (lattice 2).Adj a b := by
  rw [adj2_iff, adj2_iff]
  cases refl <;> simp only [planeMap, pos_zero, pos_one, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The row embedding as a lattice isomorphism onto the image. -/
def rowIso (x₀ y : ℤ) (C : Finset (Site 1)) :
    LatIso C (C.map ⟨rowMap x₀ y, rowMap_injective x₀ y⟩) :=
  LatIso.ofMap _ _ (rowMap_adj x₀ y) C

/-- A translation or reflection as a lattice isomorphism onto the image. -/
def planeIso (refl : Bool) (x₀ y₀ : ℤ) (C : Finset (Site 2)) :
    LatIso C (C.map ⟨planeMap refl x₀ y₀, planeMap_injective refl x₀ y₀⟩) :=
  LatIso.ofMap _ _ (planeMap_adj refl x₀ y₀) C

end

end QCertBench.CLUSTERLAYOUT
