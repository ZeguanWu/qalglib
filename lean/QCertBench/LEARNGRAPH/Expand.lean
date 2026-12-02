import QCertBench.LEARNGRAPH.Boolean

/-!
# LEARNGRAPH: the non-Boolean case (`Bel12` §3.3, "Non-Boolean Case")

Proof module. Variable `j` of an `m`-ary input becomes the `k` bits `bv j i = finProdFinEquiv (j, i)`.

* `blk S` is `S' = ∪_{j ∈ S} B_j`, and `blkPre S j i` is `S' ∪ {y_1, …, y_i}` for the first `i` bits of
  `B_j` in the order of `Fin k`.
* `expand G`: every arc `e = (S, j)` of `G` becomes the path `S', S' ∪ {y_1}, …, S' ∪ B_j` of `k` arcs
  (`arcFn e i`, from `blkPre S j i` loading `bv j i`), each of weight `w_e`; `proj` recovers `e`
  from each arc of the path.
* `liftFlow p = p ∘ proj`: the flow `p_e` on every arc of the path.
* The flow out of a vertex `T` of `G'` minus the flow into it telescopes along each path
  (`inflow_sub_outflow`), so conservation in `G'` comes from conservation in `G`.
* `theorem3Expand_claim`, `theorem3Encoded_claim`, `bitsSuffice_claim`.
-/

namespace QCertBench.LEARNGRAPH

open Finset

noncomputable section

namespace Expand

variable {n k : ℕ}

/-- Bit `i` of variable `j`. -/
def bv (j : Fin n) (i : Fin k) : Fin (n * k) :=
  finProdFinEquiv (j, i)

/-- The variable of a bit. -/
def var (v : Fin (n * k)) : Fin n :=
  (finProdFinEquiv.symm v).1

/-- The position of a bit within its variable. -/
def pos (v : Fin (n * k)) : Fin k :=
  (finProdFinEquiv.symm v).2

@[simp] lemma var_bv (j : Fin n) (i : Fin k) : var (bv j i) = j := by
  simp [var, bv]

@[simp] lemma pos_bv (j : Fin n) (i : Fin k) : pos (bv j i) = i := by
  simp [pos, bv]

lemma bv_var_pos (v : Fin (n * k)) : bv (var v) (pos v) = v := by
  show finProdFinEquiv ((finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2) = v
  rw [Prod.mk.eta]
  exact Equiv.apply_symm_apply _ _

lemma bv_inj {j j' : Fin n} {i i' : Fin k} : bv j i = bv j' i' ↔ j = j' ∧ i = i' := by
  constructor
  · intro h
    have h1 := congrArg var h
    have h2 := congrArg pos h
    simp only [var_bv, pos_bv] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma encodeInput_bv {m : ℕ} (enc : Fin m → Fin k → Fin 2) (x : Fin n → Fin m) (j : Fin n)
    (i : Fin k) : encodeInput enc x (bv j i) = enc (x j) i := by
  simp [encodeInput, bv]

/-- `S' = ∪_{j ∈ S} B_j`. -/
def blk (S : Finset (Fin n)) : Finset (Fin (n * k)) :=
  univ.filter fun v => var v ∈ S

/-- `S' ∪ {y_1, …, y_i}`: the first `i` bits of `B_j` added to `S'`. -/
def blkPre (S : Finset (Fin n)) (j : Fin n) (i : ℕ) : Finset (Fin (n * k)) :=
  univ.filter fun v => var v ∈ S ∨ (var v = j ∧ (pos v).val < i)

lemma mem_blk (S : Finset (Fin n)) (v : Fin (n * k)) : v ∈ blk S ↔ var v ∈ S := by
  simp [blk]

lemma mem_blkPre (S : Finset (Fin n)) (j : Fin n) (i : ℕ) (v : Fin (n * k)) :
    v ∈ blkPre S j i ↔ var v ∈ S ∨ (var v = j ∧ (pos v).val < i) := by
  simp [blkPre]

lemma blkPre_zero (S : Finset (Fin n)) (j : Fin n) : blkPre (k := k) S j 0 = blk S := by
  ext v
  simp [mem_blkPre, mem_blk]

lemma blkPre_k (S : Finset (Fin n)) (j : Fin n) : blkPre (k := k) S j k = blk (insert j S) := by
  ext v
  simp only [mem_blkPre, mem_blk, mem_insert]
  have := (pos v).isLt
  tauto

lemma insert_blkPre (S : Finset (Fin n)) (j : Fin n) (i : Fin k) :
    insert (bv j i) (blkPre S j i.val) = blkPre S j (i.val + 1) := by
  ext v
  rw [mem_insert, mem_blkPre, mem_blkPre]
  constructor
  · rintro (rfl | h | h)
    · right
      simp
    · left
      exact h
    · right
      exact ⟨h.1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · right
      left
      exact h
    · by_cases hi : (pos v).val = i.val
      · left
        rw [← bv_var_pos v, h1, Fin.ext hi]
      · right
        right
        exact ⟨h1, by omega⟩

lemma bv_not_mem_blkPre {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) (i : Fin k) :
    bv j i ∉ blkPre S j i.val := by
  rw [mem_blkPre]
  simp [hj]

/-- The variables whose `k` bits are all in `T`. -/
def fullBlocks (T : Finset (Fin (n * k))) : Finset (Fin n) :=
  univ.filter fun j => ∀ i : Fin k, bv j i ∈ T

lemma fullBlocks_blkPre (S : Finset (Fin n)) (j : Fin n) (i : Fin k) :
    fullBlocks (k := k) (blkPre S j i.val) = S := by
  ext j'
  simp only [fullBlocks, mem_filter, mem_univ, true_and, mem_blkPre, var_bv, pos_bv]
  constructor
  · intro h
    rcases h i with h | h
    · exact h
    · exact absurd h.2 (lt_irrefl _)
  · intro h _
    left
    exact h

lemma fullBlocks_blk (hk : 0 < k) (S : Finset (Fin n)) : fullBlocks (k := k) (blk S) = S := by
  ext j'
  simp only [fullBlocks, mem_filter, mem_univ, true_and, mem_blk, var_bv]
  exact ⟨fun h => h ⟨0, hk⟩, fun h _ => h⟩

lemma blk_inj (hk : 0 < k) {S S' : Finset (Fin n)} (h : blk (k := k) S = blk S') : S = S' := by
  rw [← fullBlocks_blk hk S, h, fullBlocks_blk hk S']

lemma blk_empty : blk (k := k) (∅ : Finset (Fin n)) = ∅ := by
  ext v
  simp [mem_blk]

lemma blkPre_eq_empty (hk : 0 < k) (S : Finset (Fin n)) (j : Fin n) (i : ℕ) :
    blkPre (k := k) S j i = ∅ ↔ S = ∅ ∧ i = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hS
      obtain ⟨j', hj'⟩ := Finset.nonempty_iff_ne_empty.2 hS
      have : bv j' ⟨0, hk⟩ ∈ blkPre S j i := by
        rw [mem_blkPre]
        left
        simpa using hj'
      rw [h] at this
      simp at this
    · by_contra hi
      have : bv j ⟨0, hk⟩ ∈ blkPre S j i := by
        rw [mem_blkPre]
        right
        simp only [var_bv, pos_bv, true_and]
        omega
      rw [h] at this
      simp at this
  · rintro ⟨rfl, rfl⟩
    ext v
    simp [mem_blkPre]

/-- Arc `i` of the path that replaces the arc `e = (S, j)`: from `S' ∪ {y_1, …, y_i}`, loading
`y_{i+1}`. -/
def arcFn (e : Finset (Fin n) × Fin n) (i : Fin k) : Finset (Fin (n * k)) × Fin (n * k) :=
  (blkPre e.1 e.2 i.val, bv e.2 i)

/-- The arc of `G` that an arc of `G'` comes from. -/
def proj (a : Finset (Fin (n * k)) × Fin (n * k)) : Finset (Fin n) × Fin n :=
  (fullBlocks a.1, var a.2)

lemma proj_arcFn {e : Finset (Fin n) × Fin n} (_he : e.2 ∉ e.1) (i : Fin k) : proj (arcFn e i) = e := by
  simp [proj, arcFn, fullBlocks_blkPre _ _ i]

lemma head_arcFn (e : Finset (Fin n) × Fin n) (i : Fin k) :
    LearningGraph.head (arcFn e i) = blkPre e.1 e.2 (i.val + 1) :=
  insert_blkPre e.1 e.2 i

variable {m : ℕ}

/-- **The learning graph `G'`** of the non-Boolean case. -/
def expand (G : LearningGraph n) : LearningGraph (n * k) where
  arcs := (G.arcs ×ˢ (univ : Finset (Fin k))).image fun ei => arcFn ei.1 ei.2
  weight := fun a => G.weight (proj a)
  loads_new := by
    intro a ha
    simp only [mem_image, mem_product, mem_univ, and_true] at ha
    obtain ⟨⟨e, i⟩, he, rfl⟩ := ha
    exact bv_not_mem_blkPre (G.loads_new e he) i
  weight_pos := by
    intro a ha
    simp only [mem_image, mem_product, mem_univ, and_true] at ha
    obtain ⟨⟨e, i⟩, he, rfl⟩ := ha
    rw [proj_arcFn (G.loads_new e he)]
    exact G.weight_pos e he

variable (G : LearningGraph n)

lemma sum_expand {M : Type*} [AddCommMonoid M] (g : Finset (Fin (n * k)) × Fin (n * k) → M) :
    ∑ a ∈ (expand (k := k) G).arcs, g a = ∑ e ∈ G.arcs, ∑ i : Fin k, g (arcFn e i) := by
  unfold expand
  dsimp only
  rw [Finset.sum_image, Finset.sum_product]
  rintro ⟨e, i⟩ hei ⟨e', i'⟩ hei' h
  simp only [coe_product, Set.mem_prod, mem_coe] at hei hei'
  have h1 := congrArg proj h
  simp only [proj_arcFn (G.loads_new e hei.1), proj_arcFn (G.loads_new e' hei'.1)] at h1
  have h2 := congrArg Prod.snd h
  simp only [arcFn, bv_inj] at h2
  rw [h1, h2.2]

/-- The flow `p_e` on every arc of the path of `e`. -/
def liftFlow (p : Finset (Fin n) × Fin n → ℝ) : Finset (Fin (n * k)) × Fin (n * k) → ℝ :=
  fun a => p (proj a)

lemma negComplexity_expand : (expand (k := k) G).negComplexity = k * G.negComplexity := by
  unfold LearningGraph.negComplexity
  rw [sum_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [expand, proj_arcFn (G.loads_new e he), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma flowCost_expand (p : Finset (Fin n) × Fin n → ℝ) :
    (expand (k := k) G).flowCost (liftFlow p) = k * G.flowCost p := by
  unfold LearningGraph.flowCost
  rw [sum_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [expand, liftFlow, proj_arcFn (G.loads_new e he), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

lemma outflow_expand_empty (hk : 0 < k) (p : Finset (Fin n) × Fin n → ℝ) :
    (expand (k := k) G).outflow (liftFlow p) ∅ = G.outflow p ∅ := by
  unfold LearningGraph.outflow
  rw [Finset.sum_filter, Finset.sum_filter, sum_expand]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [liftFlow, proj_arcFn (G.loads_new e he)]
  simp only [arcFn, blkPre_eq_empty hk]
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

lemma inflow_eq_sum (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    G.inflow p S = ∑ e ∈ G.arcs, if LearningGraph.head e = S then p e else 0 := by
  unfold LearningGraph.inflow
  rw [Finset.sum_filter]

lemma outflow_eq_sum (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) :
    G.outflow p S = ∑ e ∈ G.arcs, if e.1 = S then p e else 0 := by
  unfold LearningGraph.outflow
  rw [Finset.sum_filter]

lemma inflow_expand (p : Finset (Fin n) × Fin n → ℝ) (T : Finset (Fin (n * k))) :
    (expand (k := k) G).inflow (liftFlow p) T =
      ∑ e ∈ G.arcs, ∑ i : Fin k, if blkPre e.1 e.2 (i.val + 1) = T then p e else 0 := by
  rw [inflow_eq_sum, sum_expand]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun i _ => ?_
  simp only [head_arcFn, liftFlow, proj_arcFn (G.loads_new e he)]

lemma outflow_expand (p : Finset (Fin n) × Fin n → ℝ) (T : Finset (Fin (n * k))) :
    (expand (k := k) G).outflow (liftFlow p) T =
      ∑ e ∈ G.arcs, ∑ i : Fin k, if blkPre e.1 e.2 i.val = T then p e else 0 := by
  rw [outflow_eq_sum, sum_expand]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun i _ => ?_
  simp only [liftFlow, proj_arcFn (G.loads_new e he)]
  rfl

/-- The flow into `T` minus the flow out of `T` telescopes along each path. -/
lemma inflow_sub_outflow (hk : 0 < k) (p : Finset (Fin n) × Fin n → ℝ)
    (T : Finset (Fin (n * k))) :
    (expand (k := k) G).inflow (liftFlow p) T - (expand (k := k) G).outflow (liftFlow p) T =
      if blk (fullBlocks T) = T then G.inflow p (fullBlocks T) - G.outflow p (fullBlocks T)
      else 0 := by
  rw [inflow_expand, outflow_expand, ← Finset.sum_sub_distrib]
  have hstep : ∀ e ∈ G.arcs,
      (∑ i : Fin k, if blkPre (k := k) e.1 e.2 (i.val + 1) = T then p e else 0) -
        (∑ i : Fin k, if blkPre (k := k) e.1 e.2 i.val = T then p e else 0) =
      (if blk (k := k) (LearningGraph.head e) = T then p e else 0) -
        (if blk (k := k) e.1 = T then p e else 0) := by
    intro e _
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun i : ℕ => if blkPre (k := k) e.1 e.2 i = T then p e else 0) k
    rw [← Fin.sum_univ_eq_sum_range] at this
    rw [this, blkPre_k, blkPre_zero]
    rfl
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, inflow_eq_sum, outflow_eq_sum]
  by_cases h : blk (k := k) (fullBlocks T) = T
  · have hblk : ∀ S : Finset (Fin n), blk (k := k) S = T ↔ S = fullBlocks T := by
      intro S
      constructor
      · intro h'
        rw [← h', fullBlocks_blk hk]
      · rintro rfl
        exact h
    rw [ite_eq_left h]
    simp only [hblk]
  · have hblk : ∀ S : Finset (Fin n), ¬ blk (k := k) S = T := by
      intro S h'
      apply h
      rw [← h', fullBlocks_blk hk]
    rw [ite_eq_right h]
    simp [hblk]

/-- An accepting vertex of `G` gives an accepting vertex of `G'`. -/
lemma accepting_blk (enc : Fin m → Fin k → Fin 2) (hinj : Function.Injective enc)
    {D : Finset (Fin n → Fin m)} {f : (Fin n → Fin m) → Fin 2} {f' : (Fin (n * k) → Fin 2) → Fin 2}
    (hf' : ∀ x ∈ D, f' (encodeInput enc x) = f x) {S : Finset (Fin n)} {x : Fin n → Fin m}
    (h : Accepting f D S x) :
    Accepting f' (D.image (encodeInput enc)) (blk S) (encodeInput enc x) := by
  have hc := Boolean.isCertificate_of_accepting h
  apply Boolean.accepting_of_isCertificate
  intro y' hy' hag
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  rw [hf' y hy]
  apply hc y hy
  intro j hj
  apply hinj
  funext i
  have := hag (bv j i) ((mem_blk _ _).2 (by simpa using hj))
  rwa [encodeInput_bv, encodeInput_bv] at this

/-- A flow of `G` for `x` gives a flow of `G'` for `enc(x)`. -/
lemma isFlow_expand (hk : 0 < k) (enc : Fin m → Fin k → Fin 2) (hinj : Function.Injective enc)
    {D : Finset (Fin n → Fin m)} {f : (Fin n → Fin m) → Fin 2} {f' : (Fin (n * k) → Fin 2) → Fin 2}
    (hf' : ∀ x ∈ D, f' (encodeInput enc x) = f x) {x : Fin n → Fin m}
    {p : Finset (Fin n) × Fin n → ℝ} (hp : G.IsFlow f D x p) :
    (expand (k := k) G).IsFlow f' (D.image (encodeInput enc)) (encodeInput enc x) (liftFlow p) := by
  refine ⟨by rw [outflow_expand_empty G hk, hp.1], ?_⟩
  intro T hT hna
  rw [← sub_eq_zero, inflow_sub_outflow G hk]
  split_ifs with h
  · have hS : fullBlocks T ≠ ∅ := by
      intro h0
      rw [h0, blk_empty] at h
      exact hT h.symm
    have hnS : ¬ Accepting f D (fullBlocks T) x := by
      intro hacc
      exact hna (h ▸ accepting_blk enc hinj hf' hacc)
    rw [hp.2 _ hS hnS, sub_self]
  · rfl

/-- `G'` is correct. -/
lemma isCorrect_expand (hk : 0 < k) (enc : Fin m → Fin k → Fin 2) (hinj : Function.Injective enc)
    {D : Finset (Fin n → Fin m)} {f : (Fin n → Fin m) → Fin 2} {f' : (Fin (n * k) → Fin 2) → Fin 2}
    (hf' : ∀ x ∈ D, f' (encodeInput enc x) = f x) (hG : G.IsCorrect f D) :
    (expand (k := k) G).IsCorrect f' (D.image (encodeInput enc)) := by
  intro x' hx' hfx'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
  rw [hf' x hx] at hfx'
  obtain ⟨S, hS, hacc⟩ := hG x hx hfx'
  refine ⟨blk S, ?_, accepting_blk enc hinj hf' hacc⟩
  simp only [LearningGraph.vertices, mem_insert, mem_union, mem_image] at hS ⊢
  rcases hS with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · left
    exact blk_empty
  · right
    left
    refine ⟨arcFn e ⟨0, hk⟩, ?_, ?_⟩
    · simp only [expand, mem_image, mem_product, mem_univ, and_true]
      exact ⟨(e, ⟨0, hk⟩), he, rfl⟩
    · simp [arcFn, blkPre_zero]
  · right
    right
    refine ⟨arcFn e ⟨k - 1, by omega⟩, ?_, ?_⟩
    · simp only [expand, mem_image, mem_product, mem_univ, and_true]
      exact ⟨(e, ⟨k - 1, by omega⟩), he, rfl⟩
    · rw [head_arcFn]
      simp only
      rw [show k - 1 + 1 = k by omega, blkPre_k]
      rfl

/-- An injective representation of `m ≥ 2` values needs at least one bit. -/
lemma k_pos {m k : ℕ} (hm : 2 ≤ m) {enc : Fin m → Fin k → Fin 2} (hinj : Function.Injective enc) :
    0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have h01 := hinj (Subsingleton.elim (enc ⟨0, by omega⟩) (enc ⟨1, by omega⟩))
    simp [Fin.ext_iff] at h01
  · exact h

end Expand

open Expand in
/-- **`Bel12` Theorem 3, non-Boolean case**: the learning graph `G' = expand G`. -/
theorem theorem3Expand_claim : Theorem3Expand := by
  intro m n hm D f G hcorr hflows k enc hinj f' hf'
  have hk := k_pos hm hinj
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hflows' : (expand (k := k) G).HasFlows f' (D.image (encodeInput enc)) := by
    intro x' hx' hfx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    rw [hf' x hx] at hfx'
    obtain ⟨p, hp⟩ := hflows x hx hfx'
    exact ⟨liftFlow p, isFlow_expand G hk enc hinj hf' hp⟩
  have hpos : (expand (k := k) G).posComplexity f' (D.image (encodeInput enc)) ≤
      k * G.posComplexity f D := by
    unfold LearningGraph.posComplexity
    refine Real.iSup_le (fun y => ?_)
      (mul_nonneg hkpos.le (LearningGraph.posComplexity_nonneg f D))
    obtain ⟨x', hx', hfx'⟩ := y
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have hfx : f x = 1 := by rw [← hf' x hx]; exact hfx'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (LearningGraph.posComplexityAt_le_posComplexity hx hfx) hkpos.le)
    rw [← div_le_iff₀' hkpos]
    refine LearningGraph.le_posComplexityAt (hflows x hx hfx) fun p hp => ?_
    rw [div_le_iff₀' hkpos, ← flowCost_expand]
    exact LearningGraph.posComplexityAt_le (isFlow_expand G hk enc hinj hf' hp)
  refine ⟨expand G, isCorrect_expand G hk enc hinj hf' hcorr, hflows', negComplexity_expand G,
    fun x _ _ p hp => ⟨liftFlow p, isFlow_expand G hk enc hinj hf' hp, flowCost_expand G p⟩,
    hpos, ?_⟩
  unfold LearningGraph.complexity
  rw [negComplexity_expand]
  calc Real.sqrt (k * G.negComplexity * (expand (k := k) G).posComplexity f'
          (D.image (encodeInput enc)))
      ≤ Real.sqrt (k * G.negComplexity * (k * G.posComplexity f D)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpos
          (mul_nonneg hkpos.le G.negComplexity_nonneg))
    _ = k * Real.sqrt (G.negComplexity * G.posComplexity f D) := by
        rw [show (k : ℝ) * G.negComplexity * (k * G.posComplexity f D) =
            (k : ℝ) ^ 2 * (G.negComplexity * G.posComplexity f D) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hkpos.le]

/-- **`Bel12` Theorem 3, non-Boolean case**: the Boolean construction applied to `G'`. -/
theorem theorem3Encoded_claim : Theorem3Encoded := by
  intro m n hm D f G hcorr hflows k enc hinj f' hf'
  obtain ⟨G', hc', hfl', hneg', -, hpos', hcx'⟩ :=
    theorem3Expand_claim m n hm D f G hcorr hflows k enc hinj f' hf'
  obtain ⟨ι, I, i1, i2, i3, i4, P, hreal, heval, -, -, h0, h1, hgm⟩ :=
    theorem3Boolean_claim (n * k) (D.image (encodeInput enc)) f' G' hc' hfl'
  exact ⟨ι, I, i1, i2, i3, i4, P, hreal, heval,
    fun x hx => (heval _ (Finset.mem_image_of_mem _ hx)).trans (hf' x hx),
    h0.trans hneg'.le, h1.trans hpos', hgm.trans hcx'⟩

/-- **`Bel12` §3.3**: `⌈log₂ m⌉` bits represent `[m]`: `Fin m ↪ Fin (2^k) ≃ (Fin k → Fin 2)`. -/
theorem bitsSuffice_claim : BitsSuffice := by
  intro m
  refine ⟨fun a => finFunctionFinEquiv.symm (Fin.castLE (Nat.le_pow_clog (by norm_num) m) a), ?_⟩
  intro a b h
  exact Fin.castLE_injective _ (finFunctionFinEquiv.symm.injective h)

end

end QCertBench.LEARNGRAPH
