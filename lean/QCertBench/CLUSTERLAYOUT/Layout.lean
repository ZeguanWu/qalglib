import QCertBench.CLUSTERLAYOUT.Compile
import QCertBench.EXACTUNIV.Univ
import QCertBench.VREG.Sites

/-!
# CLUSTERLAYOUT: the layout on the rectangle, and the statement from items CLUSTERGATES and
CLUSTER2DUNIV

* The layout of a circuit lies in `rect N L`; the other sites of the rectangle are measured along
  `ẑ` and removed (item CLUSTER2DUNIV's `Removal`), and they come first in the measurement order.
* The byproduct after the layers (CLUSTER2DUNIV's `Propagation`, from no byproduct) and the flips
  of the removal on the outputs combine into one byproduct, up to a sign.
* `statement_of`: the statement, from the frozen statements of items CLUSTERGATES and
  CLUSTER2DUNIV (not yet accepted; `Main` closes it once they are).
-/

namespace QCertBench.CLUSTERLAYOUT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PAULI QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## The size of the rectangle -/

lemma pos_injective : Function.Injective fun p : ℤ × ℤ => pos p.1 p.2 := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [pos_zero, pos_one] at h0 h1
  exact Prod.ext h0 h1

theorem rectCard : CLUSTERLAYOUT.RectCard := by
  intro N L hN
  rw [rect, Finset.card_image_of_injective _ pos_injective, Finset.card_product, Int.card_Icc,
    Int.card_Icc]
  have h1 : (8 * (L : ℤ) + 1 - 0).toNat = 8 * L + 1 := by omega
  have h2 : (2 * (N : ℤ) - 2 + 1 - 0).toNat = 2 * N - 1 := by omega
  rw [h1, h2, mul_comm]

/-! ## Byproducts -/

lemma siteProd_smul' {n : ℕ} (c : Fin n → ℂ) (B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    siteProd (fun a => c a • B a) = (∏ a, c a) • siteProd B := by
  ext x y
  simp only [siteProd, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma z_mul_xz (l x z : Fin 2) :
    pauliZMat ^ (l : ℕ) * (pauliXMat ^ (x : ℕ) * pauliZMat ^ (z : ℕ)) =
      ((-1 : ℂ) ^ ((l : ℕ) * (x : ℕ))) • (pauliXMat ^ (x : ℕ) * pauliZMat ^ ((z + l : Fin 2) : ℕ)) := by
  fin_cases l <;> fin_cases x <;> fin_cases z <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- **The output flips and a byproduct** make one byproduct, up to a sign. -/
lemma outFlip_mul_byp {d n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) (l : C → Fin 2)
    (b : Byp n) :
    outFlip g l * byp b = (∏ i, (-1 : ℂ) ^ ((l (g.out i) : ℕ) * (b.1 i : ℕ))) •
      byp (b.1, b.2 + fun i => l (g.out i)) := by
  rw [outFlip, byp, siteProd_mul, byp, ← siteProd_smul']
  congr 1
  funext i
  exact z_mul_xz _ _ _

lemma realizes_of_smul {d n : ℕ} {C : Finset (Site d)} {g : GateCluster C n}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op n} {c : ℂ} (hc : c ≠ 0)
    (h : Realizes C g r s (c • U)) : Realizes C g r s U := by
  have := realizes_smul (inv_ne_zero hc) h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-! ## A layout on the rectangle -/

section Rect

variable {N : ℕ} {X : ℤ} (G : Gad N 0 X 0)

lemma layout_sub (L : ℕ) (hX : X = 8 * (L : ℤ)) : G.C ⊆ rect N L := by
  intro a ha
  obtain ⟨h0, h1, h2, h3⟩ := G.box a ha
  rw [rect, Finset.mem_image]
  refine ⟨(a 0, a 1), ?_, (eq_pos a).symm⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

/-- The sites of the rectangle outside the layout. -/
def unused (L : ℕ) : List (rect N L) :=
  ((Finset.univ : Finset (rect N L)).filter fun a => a.1 ∉ G.C).toList

lemma mem_unused {L : ℕ} (a : rect N L) : a ∈ unused G L ↔ a.1 ∉ G.C := by
  simp [unused]

variable {L : ℕ} (hsub : G.C ⊆ rect N L)

/-- **The measurement order on the rectangle**: the unused sites, then the layout's order. -/
def fullOrd : List (rect N L) :=
  unused G L ++ G.ord.map (inclSub hsub)

/-- **The byproduct of the layout on the rectangle**: the one after the layers, from none, and the
flips of the removal on the outputs. -/
def finalB (s : rect N L → Fin 2) : Byp N :=
  ((accByp (G.steps (shiftOut hsub s)) 0).1,
    (accByp (G.steps (shiftOut hsub s)) 0).2 + fun i => flipBits hsub s (G.g.out i))

lemma lift_mem_CO (a : rect N L) :
    a ∈ (liftGate hsub G.g).CO ↔ ∃ h : a.1 ∈ G.C, (⟨a.1, h⟩ : G.C) ∈ G.g.CO := by
  simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, liftGate,
    Function.Embedding.trans_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(G.g.out i).2, i, rfl⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨i, Subtype.ext (congrArg Subtype.val hi :)⟩

lemma fullOrd_nodup : (fullOrd G hsub).Nodup := by
  refine List.nodup_append.2 ⟨Finset.nodup_toList _, G.ord_nodup.map (inclSub hsub).injective, ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hb
  exact (mem_unused G _).1 ha p.2

lemma fullOrd_mem (a : rect N L) : a ∈ fullOrd G hsub ↔ a ∉ (liftGate hsub G.g).CO := by
  rw [lift_mem_CO, fullOrd, List.mem_append, mem_unused, List.mem_map]
  by_cases h : a.1 ∈ G.C
  · constructor
    · rintro (h' | ⟨p, hp, e⟩)
      · exact absurd h h'
      · rintro ⟨h2, hCO⟩
        have : p = ⟨a.1, h2⟩ := Subtype.ext (congrArg Subtype.val e :)
        rw [← this] at hCO
        exact (G.ord_mem p).1 hp hCO
    · intro hn
      exact Or.inr ⟨⟨a.1, h⟩, (G.ord_mem _).2 fun hc => hn ⟨h, hc⟩, Subtype.ext rfl⟩
  · constructor
    · rintro (_ | ⟨p, _, e⟩)
      · rintro ⟨h2, _⟩
        exact h h2
      · exact absurd (by rw [← e]; exact p.2) h
    · intro _
      exact Or.inl h

lemma fullOrd_card : (fullOrd G hsub).length + N = (rect N L).card := by
  have hCO : (liftGate hsub G.g).CO.card = N := by
    simp [GateCluster.CO]
  have hset : (fullOrd G hsub).toFinset = (liftGate hsub G.g).COᶜ := by
    ext a
    simp [fullOrd_mem G hsub a]
  have hle := Finset.card_le_univ (liftGate hsub G.g).CO
  rw [← List.toFinset_card_of_nodup (fullOrd_nodup G hsub), hset, Finset.card_compl, hCO]
  rw [Fintype.card_coe] at hle ⊢
  omega

lemma fullOrd_adaptive (s s' : rect N L → Fin 2) (a : rect N L)
    (h : ∀ p, Earlier (fullOrd G hsub) p a → s p = s' p) :
    extendZ hsub (G.dir 0 (shiftOut hsub s)) a = extendZ hsub (G.dir 0 (shiftOut hsub s')) a := by
  unfold extendZ
  split_ifs with ha
  · apply G.adaptive
    intro p hp
    have hU : ∀ u ∈ unused G L, s u = s' u := fun u hu =>
      h u (earlier_append_cross hu (fun hu' => (mem_unused G a).1 hu' ha))
    have hp' := earlier_map (inclSub hsub).injective hp
    rw [show inclSub hsub ⟨a.1, ha⟩ = a from Subtype.ext rfl] at hp'
    have he : Earlier (fullOrd G hsub) (inclSub hsub p) a :=
      earlier_append_right (fun hu => (mem_unused G _).1 hu p.2)
        (fun hu => (mem_unused G a).1 hu ha) hp'
    unfold shiftOut flipBits
    rw [h _ he, Finset.sum_congr rfl fun b hb => hU b ((mem_unused G b).2 (Finset.mem_filter.1 hb).2.1)]
  · rfl

lemma fullOrd_dir (s : rect N L → Fin 2) (a : rect N L) (ha : a ∉ (liftGate hsub G.g).CO) :
    ‖extendZ hsub (G.dir 0 (shiftOut hsub s)) a‖ = 1 ∧
      (extendZ hsub (G.dir 0 (shiftOut hsub s)) a = CLUSTER2DUNIV.zDir ∨
        extendZ hsub (G.dir 0 (shiftOut hsub s)) a 2 = 0) := by
  unfold extendZ
  split_ifs with h
  · obtain ⟨h1, h2⟩ := G.dir_xy 0 (shiftOut hsub s) ⟨a.1, h⟩ fun hc =>
      ha ((lift_mem_CO G hsub a).2 ⟨h, hc⟩)
    exact ⟨h1, Or.inr h2⟩
  · exact ⟨norm_zDir', Or.inl rfl⟩

/-- **The layout on the rectangle realizes the byproduct times the layers' gate.** -/
lemma realizes_rect (hRem : Removal) (hProp : Propagation) (V : Op N) (c : ℂ) (hc : c ≠ 0)
    (hsyms : symsOp G.syms = c • V) (s : rect N L → Fin 2) :
    Realizes (rect N L) (liftGate hsub G.g) (extendZ hsub (G.dir 0 (shiftOut hsub s))) s
      (byp (finalB G hsub s) * V) := by
  have hCM : ∀ a ∈ G.g.CM, G.dir 0 (shiftOut hsub s) a 2 = 0 := fun a ha =>
    (G.dir_xy 0 _ a fun hc => (Finset.mem_sdiff.1 ha).2 (Finset.mem_union_right _ hc)).2
  have hR := hRem 2 N (rect N L) G.C hsub G.g _ s _ hCM (G.realizes 0 (shiftOut hsub s))
  obtain ⟨c₁, hn₁, hc₁⟩ := hProp.2.1 N (G.steps (shiftOut hsub s)) 0
  rw [byp_zero, mul_one, G.steps_fst, hsyms] at hc₁
  have hε : (∏ i, (-1 : ℂ) ^ ((flipBits hsub s (G.g.out i) : ℕ) *
      ((accByp (G.steps (shiftOut hsub s)) 0).1 i : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hc₁0 : c₁ ≠ 0 := fun h0 => by simp [h0] at hn₁
  rw [hc₁] at hR
  simp only [mul_smul_comm, smul_smul] at hR
  rw [← Matrix.mul_assoc, outFlip_mul_byp, smul_mul_assoc, smul_smul] at hR
  exact realizes_of_smul (mul_ne_zero (mul_ne_zero hc₁0 hc) hε) hR

end Rect

/-! ## The statement -/

theorem simulation_of (H : Hyps) (hRem : Removal) (hProp : Propagation) :
    CLUSTERLAYOUT.Simulation := by
  intro N hN K
  obtain ⟨M, A, c, hc, hlen, hop⟩ := layers_of_circuit hN K
  have hsub := layout_sub (layout H M A 0) (A.length + 1) (zero_add _)
  refine ⟨A.length + 1, hlen, liftGate hsub (layout H M A 0).g, fullOrd _ hsub,
    fun s => extendZ hsub ((layout H M A 0).dir 0 (shiftOut hsub s)), finalB _ hsub,
    ⟨fun i => ?_, fun i => ?_, fullOrd_nodup _ hsub, fullOrd_mem _ hsub,
      fun s s' a h => fullOrd_adaptive _ hsub s s' a h, fun s a ha => fullOrd_dir _ hsub s a ha⟩,
    fullOrd_card _ hsub, fun s => realizes_rect _ hsub hRem hProp _ c hc
      ((layout_syms H M A 0).trans hop) s⟩
  · show (((layout H M A 0).g.inp i : (layout H M A 0).C) : Site 2) = _
    rw [(layout H M A 0).inp_pos, zero_add]
  · show (((layout H M A 0).g.out i : (layout H M A 0).C) : Site 2) = _
    rw [(layout H M A 0).out_pos, zero_add, zero_add]

theorem universality_of (hSim : CLUSTERLAYOUT.Simulation) : CLUSTERLAYOUT.Universality := by
  intro n hn U hU
  obtain ⟨K, hK⟩ := EXACTUNIV.universality n hn U hU
  obtain ⟨L, -, g, ord, r, b, hspec, -, hreal⟩ := hSim (n + (n - 2)) (by omega) K
  refine ⟨L, g, ord, r, b, hspec, fun s => ?_⟩
  obtain ⟨μ, hμ, h⟩ := hreal s
  refine ⟨μ, hμ, fun ψ x => ?_⟩
  rw [h, act_mul]
  exact congrArg (fun v => μ (fun a => x a.1) * act (byp (b s)) v (fun i => x (g.out i))) (hK ψ)

/-- **The statement of item CLUSTERLAYOUT, from the frozen statements of items CLUSTERGATES and
CLUSTER2DUNIV** (the gadgets, and the concatenation, removal and propagation rules). -/
theorem statement_of (hCG : CLUSTERGATES.Statement) (hCU : CLUSTER2DUNIV.Statement) :
    CLUSTERLAYOUT.Statement := by
  have H : Hyps := ⟨hCU.2.1, hCU.2.2.1, hCG.2.1, hCG.1⟩
  have hSim := simulation_of H hCU.2.2.2.1 hCU.2.2.2.2.2.1
  exact ⟨hSim, rectCard, universality_of hSim⟩

end

end QCertBench.CLUSTERLAYOUT
