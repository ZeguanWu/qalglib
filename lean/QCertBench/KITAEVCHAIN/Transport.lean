import QCertBench.KITAEVCHAIN.Glue
import QCertBench.CLUSTER.Gates
import QCertBench.CLUSTER2DUNIV.Concat

/-!
# KITAEVCHAIN: transport, lattice pieces and nonzero outputs (proof)

* `Transport`: along the bijection `e : C ≃ C'` that `f` induces, the prepared state, the projector and
  the entangler of `P'` are VREG's relabellings of those of `P`, so the output of `P'` is the relabelled
  output of `P` (`relabel_vact`).
* `LatticePiece`: Scheme 1's operator `P_X^{(C_I)} P^{(C_M)} S^{(C)}` is the pattern's operator, since
  item CLUSTER's `entangler C` is `czProd (clusterGraph C)` and `clusterGraph C` is the edge graph of
  the lattice edges.
* `NonzeroOutput`: an output label with `μ ≠ 0` and `(U ψ)(z) ≠ 0` exists.
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER QCertBench.GADGETTHM

noncomputable section

universe u v

/-! ## `Transport` -/

/-- **The claim `Transport`.** -/
theorem transport : Transport.{u, v} := by
  intro Q Q' _ _ n P P' f r s r' s' U hinj hC hE hinp hout hr hs ⟨μ, hμ, hR⟩
  have hmem : ∀ a : P.C, f a.1 ∈ P'.C := fun a => hC ▸ Finset.mem_image_of_mem f a.2
  let e : P.C ≃ P'.C := Equiv.ofBijective (fun a => ⟨f a.1, hmem a⟩)
    ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)), fun b => by
      have hb : b.1 ∈ P.C.image f := hC ▸ b.2
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hb
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  have he : ∀ a, (e a : Q') = f a.1 := fun _ => rfl
  have hCO : ∀ a, e a ∈ P'.CO ↔ a ∈ P.CO := by
    intro a
    rw [mem_CO, mem_CO]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, hinj (P.out j).2 a.2 ((hout j).symm.trans hj)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by rw [hout j, hj]; rfl⟩
  -- the edges of `P'` are the images of those of `P`
  have hE' : P'.E = P.E.image (Sym2.map f) := by
    ext e'
    rw [Finset.mem_image]
    constructor
    · intro he'
      have hin := Finset.mem_sym2_iff.1 (P'.edges_sub he')
      induction e' using Sym2.ind with
      | h a' b' =>
        have ha' := hin a' (Sym2.mem_mk_left a' b')
        have hb' := hin b' (Sym2.mem_mk_right a' b')
        rw [hC] at ha' hb'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
        exact ⟨s(a, b), (hE a ha b hb).1 he', rfl⟩
    · rintro ⟨e0, he0, rfl⟩
      have hin := Finset.mem_sym2_iff.1 (P.edges_sub he0)
      induction e0 using Sym2.ind with
      | h a b =>
        exact (hE a (hin a (Sym2.mem_mk_left a b)) b (hin b (Sym2.mem_mk_right a b))).2 he0
  have hmapinj : Set.InjOn (Sym2.map f) (P.E : Set (Sym2 Q)) := by
    intro e1 h1 e2 h2 h12
    have hin1 := Finset.mem_sym2_iff.1 (P.edges_sub h1)
    have hin2 := Finset.mem_sym2_iff.1 (P.edges_sub h2)
    induction e1 using Sym2.ind with
    | h a b =>
      induction e2 using Sym2.ind with
      | h c d =>
        have ha := hin1 a (Sym2.mem_mk_left a b)
        have hb := hin1 b (Sym2.mem_mk_right a b)
        have hc := hin2 c (Sym2.mem_mk_left c d)
        have hd := hin2 d (Sym2.mem_mk_right c d)
        rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h12
        rw [Sym2.eq_iff]
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hinj ha hc h1, hinj hb hd h2⟩
        · exact Or.inr ⟨hinj ha hd h1, hinj hb hc h2⟩
  -- the operator
  have hop : relabelOp e (GADGETTHM.measProj (Finset.univ \ P.CO) (fun a => r a) (fun a => s a) *
      czProd P.graph) =
        GADGETTHM.measProj (Finset.univ \ P'.CO) (fun a => r' a) (fun a => s' a) * czProd P'.graph := by
    rw [relabelOp_mul]
    congr 1
    · rw [GADGETTHM.measProj, relabelOp_siteProd, GADGETTHM.measProj]
      congr 1
      funext b
      obtain ⟨a, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply, Finset.mem_sdiff, Finset.mem_univ, true_and, hCO]
      rw [he, hr a.1 a.2, hs a.1 a.2]
    · show relabelOp e (czProd (edgeGraph P.C P.E)) = czProd (edgeGraph P'.C P'.E)
      rw [czProd_edgeGraph, czProd_edgeGraph, relabelOp_eq, Matrix.reindex_apply,
        Matrix.submatrix_diagonal_equiv]
      congr 1
      funext z
      simp only [Function.comp_apply, labelEquiv_symm_apply]
      rw [hE', Finset.prod_image hmapinj]
      refine Finset.prod_congr rfl fun e0 he0 => ?_
      have hin := Finset.mem_sym2_iff.1 (P.edges_sub he0)
      induction e0 using Sym2.ind with
      | h a b =>
        have ha := hin a (Sym2.mem_mk_left a b)
        have hb := hin b (Sym2.mem_mk_right a b)
        rw [Sym2.map_mk, qSign_mk, qSign_mk]
        by_cases hab : a = b
        · rw [dite_eq_right fun h => h.2.2 hab, dite_eq_right fun h => h.2.2 (congrArg f hab)]
        · have hfab : f a ≠ f b := fun h => hab (hinj ha hb h)
          rw [dite_eq_left ⟨ha, hb, hab⟩, dite_eq_left ⟨hmem ⟨a, ha⟩, hmem ⟨b, hb⟩, hfab⟩]
          rfl
  -- the prepared state
  have hcard : P'.C.card = P.C.card := by
    rw [hC, Finset.card_image_of_injOn hinj]
  have hin : ∀ ψ : State n, relabel e (P.readIn ψ) = P'.readIn ψ := by
    intro ψ
    ext z
    have hz : (fun i => z (e (P.inp i))) = fun i => z (P'.inp i) :=
      funext fun i => congrArg z (Subtype.ext (hinp i)).symm
    rw [relabel_apply, readIn_apply, readIn_apply, hcard]
    simp only [hz]
  -- the factor
  have hnot : ∀ a : {a : P.C // a ∉ P.CO}, e a.1 ∉ P'.CO := fun a h => a.2 ((hCO a.1).1 h)
  refine ⟨fun w => μ (fun a => w ⟨e a.1, hnot a⟩), ?_, fun ψ z => ?_⟩
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 hμ
    have hnot' : ∀ b : {b : P'.C // b ∉ P'.CO}, e.symm b.1 ∉ P.CO := fun b h =>
      b.2 (by rw [← e.apply_symm_apply b.1]; exact (hCO _).2 h)
    intro h0
    have := congrFun h0 fun b => y ⟨e.symm b.1, hnot' b⟩
    simp only [Pi.zero_apply, Equiv.symm_apply_apply] at this
    exact hy this
  · have hout' : (P'.output r' s' ψ) = relabel e (P.output r s ψ) := by
      rw [OPat.output, OPat.output, relabel_vact, hop, hin ψ]
    have hz : (fun j => z (e (P.out j))) = fun j => z (P'.out j) :=
      funext fun j => congrArg z (Subtype.ext (hout j)).symm
    rw [hout', relabel_apply, hR ψ]
    simp only [hz]

/-! ## `LatticePiece` -/

lemma czProd_congr {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : ∀ a b, G.Adj a b ↔ H.Adj a b) : czProd G = czProd H := by
  have : G = H := SimpleGraph.ext (funext₂ fun a b => propext (h a b))
  subst this
  congr

lemma clusterGraph_eq {d : ℕ} (C : Finset (Site d)) (a b : C) :
    (clusterGraph C).Adj a b ↔ (edgeGraph C (latEdges C)).Adj a b := by
  show (lattice d).Adj a.1 b.1 ↔ a ≠ b ∧ s(a.1, b.1) ∈ latEdges C
  rw [lattice, SimpleGraph.fromRel_adj]
  simp only [latEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨fun h' => hne (congrArg Subtype.val h'), a.1, b.1, ⟨⟨a.2, b.2⟩, h⟩, rfl⟩
    · exact ⟨fun h' => hne (congrArg Subtype.val h'), b.1, a.1, ⟨⟨b.2, a.2⟩, h⟩, Sym2.eq_swap⟩
  · rintro ⟨hne, p, q, ⟨-, h⟩, hpq⟩
    refine ⟨fun h' => hne (Subtype.ext h'), ?_⟩
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h

/-- **The claim `LatticePiece`.** -/
theorem latticePiece : LatticePiece := by
  intro d n C g r s U r' s' hI hM hs
  have hop : GADGETTHM.measProj g.CI (fun _ => xDir) s * GADGETTHM.measProj g.CM r s * entangler C =
      GADGETTHM.measProj (Finset.univ \ g.CO) (fun a => r' a) (fun a => s' a) *
        czProd (edgeGraph C (latEdges C)) := by
    rw [CLUSTER2DUNIV.measProj_CI_CM, entangler_eq_czProd]
    congr 1
    · refine CLUSTER2DUNIV.measProj_congr _ (fun a ha => ?_) (fun a _ => (hs a).symm)
      by_cases hc : a ∈ g.CI
      · simp only [CLUSTER2DUNIV.fullDir, hc, ite_true]
        exact (hI a hc).symm
      · have hm : a ∈ g.CM := by
          simp only [GateCluster.CM, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
            not_or]
          exact ⟨hc, (Finset.mem_sdiff.1 ha).2⟩
        simp only [CLUSTER2DUNIV.fullDir, hc, ite_false]
        exact (hM a hm).symm
    · exact czProd_congr _ _ (clusterGraph_eq C)
  have hout : ∀ ψ, gadgetOut C g r s ψ = (OPat.ofCluster C g).output r' s' ψ := by
    intro ψ
    show _ = vact (GADGETTHM.measProj (Finset.univ \ g.CO) (fun a => r' a)
      (fun a => s' a) * czProd (edgeGraph C (latEdges C))) ((OPat.ofCluster C g).readIn ψ)
    rw [gadgetOut, hop]
    congr 1
    ext x
    show ψ _ * _ ^ (Fintype.card C - n) = ψ _ * _ ^ (C.card - n)
    rw [Fintype.card_coe]
    rfl
  constructor
  · rintro ⟨μ, hμ, h⟩
    exact ⟨μ, hμ, fun ψ x => (hout ψ) ▸ h ψ x⟩
  · rintro ⟨μ, hμ, h⟩
    exact ⟨μ, hμ, fun ψ x => (hout ψ).symm ▸ h ψ x⟩

/-! ## `NonzeroOutput` -/

/-- **The claim `NonzeroOutput`.** -/
theorem nonzeroOutput : NonzeroOutput.{u} := by
  intro Q _ n P r s U hU ⟨μ, hμ, h⟩ ψ hψ h0
  have hUψ : act U ψ ≠ 0 := by
    intro h1
    apply hψ
    have hu : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
    have : act (star U * U) ψ = ψ := by rw [hu, act_one]; rfl
    rw [← this, act_mul]
    show act (star U) (act U ψ) = 0
    rw [h1, map_zero]
  obtain ⟨z, hz⟩ : ∃ z, act U ψ z ≠ 0 := by
    by_contra hc
    exact hUψ (by ext z; by_contra hz; exact hc ⟨z, hz⟩)
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hμ
  let x : VQubits P.C := fun a => if ha : ∃ j, P.out j = a then z ha.choose else
    y ⟨a, fun h => ha (by obtain ⟨j, hj⟩ := (mem_CO P a).1 h; exact ⟨j, Subtype.ext hj⟩)⟩
  have hx1 : (fun a : {a : P.C // a ∉ P.CO} => x a.1) = y := by
    funext a
    have ha : ¬ ∃ j, P.out j = a.1 := fun ⟨j, hj⟩ => a.2 ((mem_CO P a.1).2 ⟨j, congrArg Subtype.val hj⟩)
    simp only [x, dite_eq_right ha]
  have hx2 : (fun i => x (P.out i)) = z := by
    funext i
    have ha : ∃ j, P.out j = P.out i := ⟨i, rfl⟩
    simp only [x, dite_eq_left ha, P.out.injective ha.choose_spec]
  have := h ψ x
  rw [h0, hx1, hx2] at this
  exact mul_ne_zero hy hz this.symm

end

end QCertBench.KITAEVCHAIN
