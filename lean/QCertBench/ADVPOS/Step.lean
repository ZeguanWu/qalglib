import QCertBench.ADVPOS.Lemma1

/-!
# ADVPOS: one query changes the progress measure little

The per-query bound `S_{k-1} - S_k ≤ √l_max`, by the source's proof of Theorem 6 (`Amb02`, p. 10), for
any `blockQuery`.

Write `ov ψ φ i` for the part of `⟨ψ|φ⟩` at position `i`, the source's `(ρ_{k-1,i})_{xy}` up to
amplitudes, and `weight ψ i` for the weight of `ψ` at position `i`, its `(ρ_{k-1,i})_{xx}`.

1. If `x_i = y_i`, the query acts on both states at position `i` by one unitary, so `ov` at `i` does not
   change (`ov_query_eq`).
2. If `x_i ≠ y_i`, then Cauchy–Schwarz and AM–GM give
   `2 a_x a_y |ov| ≤ c a_x² weight_x + d a_y² weight_y` for `c = √l_max / l_{x,i}`,
   `d = √l_max / l_{y,i}`, since `c d ≥ 1` (`pair_bound`). This is the local repair of the source's step
   (`ITEM.md`, issue ADVPOS-3): the sum over `y` of `c` is at most `√l_max`.
3. Summing over the pairs and the positions gives `√l_max`, because the weights of a unit vector sum
   to `1` over the positions, and `∑_X α_x² + ∑_Y α_y² ≤ 1`.
-/

namespace QCertBench.ADVPOS

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

/-! ## Counting -/

/-- Two numbers with `c d ≥ 1` split a product: AM–GM with weights. -/
lemma two_mul_le_of_one_le_mul {c d : ℝ} (hc : 0 < c) (hcd : 1 ≤ c * d) (u v : ℝ) :
    2 * (u * v) ≤ c * u ^ 2 + d * v ^ 2 := by
  have h : c * (c * u ^ 2 + d * v ^ 2 - 2 * (u * v)) = (c * u - v) ^ 2 + (c * d - 1) * v ^ 2 := by
    ring
  have h' : 0 ≤ c * (c * u ^ 2 + d * v ^ 2 - 2 * (u * v)) := by
    rw [h]
    have := mul_nonneg (sub_nonneg.2 hcd) (sq_nonneg v)
    have := sq_nonneg (c * u - v)
    linarith
  have := nonneg_of_mul_nonneg_right h' hc
  linarith

/-- A sum over `S` of `s / n (g p) · F (g p)` where at most `n b` elements of `S` lie over `b`. -/
lemma sum_fiber_le {κ β : Type*} [DecidableEq β] (S : Finset κ) (g : κ → β) (T : Finset β)
    (hg : ∀ p ∈ S, g p ∈ T) (n : β → ℕ) (hn : ∀ b ∈ T, #{p ∈ S | g p = b} ≤ n b) {s : ℝ}
    (hs : 0 ≤ s) (F : β → ℝ) (hF : ∀ b, 0 ≤ F b) :
    ∑ p ∈ S, s / n (g p) * F (g p) ≤ s * ∑ b ∈ T, F b := by
  rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hconst : ∑ p ∈ S with g p = b, s / n (g p) * F (g p) =
      ∑ p ∈ S with g p = b, s / n b * F b := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (#{p ∈ S | g p = b} : ℝ) ≤ n b := by exact_mod_cast hn b hb
  have hkey : (#{p ∈ S | g p = b} : ℝ) * (s / n b) ≤ s := by
    by_cases h0 : (n b : ℝ) = 0
    · rw [h0, div_zero, mul_zero]
      exact hs
    · have hpos : (0 : ℝ) < n b := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0)
      calc (#{p ∈ S | g p = b} : ℝ) * (s / n b) ≤ n b * (s / n b) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hs hpos.le)
        _ = s := by field_simp
  calc (#{p ∈ S | g p = b} : ℝ) * (s / n b * F b) = (#{p ∈ S | g p = b} : ℝ) * (s / n b) * F b := by
        ring
    _ ≤ s * F b := mul_le_mul_of_nonneg_right hkey (hF b)

/-! ## The parts of an inner product at one position -/

section Slices

variable {P A Z : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z]

/-- The vector `a ↦ ψ(i, a, z)`. -/
def slice (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) (z : Z) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 fun a => ψ (i, a, z)

/-- The part of `⟨ψ|φ⟩` at position `i`. -/
def ov (ψ φ : EuclideanSpace ℂ (P × A × Z)) (i : P) : ℂ :=
  ∑ z, ⟪slice ψ i z, slice φ i z⟫_ℂ

/-- The weight of `ψ` at position `i`. -/
def weight (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) : ℝ :=
  ∑ z, ‖slice ψ i z‖ ^ 2

omit [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq Z] in
lemma weight_nonneg (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) : 0 ≤ weight ψ i :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq P] [DecidableEq A] [DecidableEq Z] in
lemma inner_eq_sum_ov (ψ φ : EuclideanSpace ℂ (P × A × Z)) :
    ⟪ψ, φ⟫_ℂ = ∑ i, ov ψ φ i := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, ov, slice]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq P] [DecidableEq A] [DecidableEq Z] in
lemma sum_weight (ψ : EuclideanSpace ℂ (P × A × Z)) : ∑ i, weight ψ i = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, weight, EuclideanSpace.norm_sq_eq, slice]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

/-- A block query acts on each slice by the operator of `x_i`. -/
lemma slice_blockQuery {L : Type*} (V : L → Matrix A A ℂ) (x : P → L)
    (ψ : EuclideanSpace ℂ (P × A × Z)) (i : P) (z : Z) :
    slice (opAct (blockQuery Z V x) ψ) i z = opAct (V (x i)) (slice ψ i z) := by
  ext a
  simp only [slice, opAct_apply, Fintype.sum_prod_type, blockQuery, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hj]
  · simp

/-- **`Amb02`, p. 10**: if `x_i = y_i` then the query does not change the part at `i`. -/
lemma ov_query_eq {L : Type*} {V : L → Matrix A A ℂ} (hV : ∀ c, V c ∈ Matrix.unitaryGroup A ℂ)
    {x y : P → L} {i : P} (h : x i = y i) (ψ φ : EuclideanSpace ℂ (P × A × Z)) :
    ov (opAct (blockQuery Z V x) ψ) (opAct (blockQuery Z V y) φ) i = ov ψ φ i := by
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [slice_blockQuery, slice_blockQuery, ← h, inner_opAct (hV _)]

omit [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq Z] in
/-- **`Amb02`, p. 10**, the bound "any density matrix is semipositive definite" gives, with weights. -/
lemma pair_bound {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hcd : 1 ≤ c * d)
    (ψ φ : EuclideanSpace ℂ (P × A × Z)) (i : P) :
    2 * (a * b * ‖ov ψ φ i‖) ≤ c * (a ^ 2 * weight ψ i) + d * (b ^ 2 * weight φ i) := by
  have h1 : ‖ov ψ φ i‖ ≤ ∑ z, ‖slice ψ i z‖ * ‖slice φ i z‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => norm_inner_le_norm _ _)
  have h2 : 2 * (a * b * ∑ z, ‖slice ψ i z‖ * ‖slice φ i z‖) ≤
      c * (a ^ 2 * weight ψ i) + d * (b ^ 2 * weight φ i) := by
    simp only [weight, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have := two_mul_le_of_one_le_mul hc hcd (a * ‖slice ψ i z‖) (b * ‖slice φ i z‖)
    nlinarith
  have h3 : a * b * ‖ov ψ φ i‖ ≤ a * b * ∑ z, ‖slice ψ i z‖ * ‖slice φ i z‖ :=
    mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)
  linarith

end Slices

/-! ## The sum over the pairs -/

section Pairs

variable {P A L Z : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z] [DecidableEq L]

/-- The pairs of `R` that differ at position `i`. -/
def diffPairs (R : Finset ((P → L) × (P → L))) (i : P) : Finset ((P → L) × (P → L)) :=
  {p ∈ R | p.1 i ≠ p.2 i}

omit [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] in
/-- **`Amb02`, p. 10**, the sum over the pairs that differ at `i`, for the part of `ρ` at `i`. -/
lemma sum_diffPairs_le {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} (hR : R ⊆ X ×ˢ Y)
    {a : (P → L) → ℝ}
    (o : (P → L) → (P → L) → ℝ) (w : (P → L) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (ho : ∀ {c d : ℝ}, 0 < c → 1 ≤ c * d → ∀ x y : P → L,
      2 * (a x * a y * o x y) ≤ c * (a x ^ 2 * w x) + d * (a y ^ 2 * w y)) (i : P) :
    ∑ p ∈ diffPairs R i, a p.1 * a p.2 * o p.1 p.2 ≤
      √(lmax X Y R) / 2 * (∑ x ∈ X, a x ^ 2 * w x + ∑ y ∈ Y, a y ^ 2 * w y) := by
  set s := √(lmax X Y R) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  -- Each pair is split with the weights `√l_max / l_{x,i}` and `√l_max / l_{y,i}`.
  have hpair : ∀ p ∈ diffPairs R i, 2 * (a p.1 * a p.2 * o p.1 p.2) ≤
      s / (lx Y R p.1 i) * (a p.1 ^ 2 * w p.1) + s / (ly X R p.2 i) * (a p.2 ^ 2 * w p.2) := by
    intro p hp
    obtain ⟨hpR, hne⟩ := Finset.mem_filter.1 hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hR hpR)
    have hlx : 0 < lx Y R p.1 i :=
      Finset.card_pos.2 ⟨p.2, Finset.mem_filter.2 ⟨hy, by simpa using hpR, hne⟩⟩
    have hly : 0 < ly X R p.2 i :=
      Finset.card_pos.2 ⟨p.1, Finset.mem_filter.2 ⟨hx, by simpa using hpR, hne⟩⟩
    have hle : lx Y R p.1 i * ly X R p.2 i ≤ lmax X Y R := by
      refine Finset.le_sup (f := fun q : ((P → L) × (P → L)) × P =>
        lx Y R q.1.1 q.2 * ly X R q.1.2 q.2) (b := (p, i)) ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpR, Finset.mem_univ _⟩, hne⟩
    have hlx' : (0 : ℝ) < lx Y R p.1 i := by exact_mod_cast hlx
    have hly' : (0 : ℝ) < ly X R p.2 i := by exact_mod_cast hly
    have hle' : (lx Y R p.1 i : ℝ) * ly X R p.2 i ≤ lmax X Y R := by exact_mod_cast hle
    have hLpos : (0 : ℝ) < lmax X Y R := lt_of_lt_of_le (mul_pos hlx' hly') hle'
    have hspos : 0 < s := Real.sqrt_pos.2 hLpos
    have hss : s * s = lmax X Y R := Real.mul_self_sqrt hLpos.le
    refine ho (div_pos hspos hlx') ?_ p.1 p.2
    rw [div_mul_div_comm, hss, one_le_div (mul_pos hlx' hly')]
    exact hle'
  have hleft := sum_fiber_le (diffPairs R i) Prod.fst X
    (fun p hp => (Finset.mem_product.1 (hR (Finset.mem_filter.1 hp).1)).1)
    (fun x => lx Y R x i) (fun x _ => by
      refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) ?_
      · simp only [Finset.mem_coe, diffPairs, Finset.mem_filter] at hp ⊢
        obtain ⟨⟨hpR, hne⟩, rfl⟩ := hp
        exact ⟨(Finset.mem_product.1 (hR hpR)).2, by simpa using hpR, hne⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) hpq) hs0
    (fun x => a x ^ 2 * w x) (fun x => mul_nonneg (sq_nonneg _) (hw x))
  have hright := sum_fiber_le (diffPairs R i) Prod.snd Y
    (fun p hp => (Finset.mem_product.1 (hR (Finset.mem_filter.1 hp).1)).2)
    (fun y => ly X R y i) (fun y _ => by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
      · simp only [Finset.mem_coe, diffPairs, Finset.mem_filter] at hp ⊢
        obtain ⟨⟨hpR, hne⟩, rfl⟩ := hp
        exact ⟨(Finset.mem_product.1 (hR hpR)).1, by simpa using hpR, hne⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext hpq (hp.2.trans hq.2.symm)) hs0
    (fun y => a y ^ 2 * w y) (fun y => mul_nonneg (sq_nonneg _) (hw y))
  have hsum : 2 * ∑ p ∈ diffPairs R i, a p.1 * a p.2 * o p.1 p.2 ≤
      ∑ p ∈ diffPairs R i, (s / (lx Y R p.1 i) * (a p.1 ^ 2 * w p.1) +
        s / (ly X R p.2 i) * (a p.2 ^ 2 * w p.2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib] at hsum
  nlinarith

/-- **The per-query bound for vectors.** `ψ x` is the state on input `x` before a block query. -/
lemma sum_query_diff_le {V : L → Matrix A A ℂ} (hV : ∀ c, V c ∈ Matrix.unitaryGroup A ℂ)
    {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} (hR : R ⊆ X ×ˢ Y)
    {a : (P → L) → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hX : ∑ x ∈ X, a x ^ 2 ≤ 1 / 2) (hY : ∑ y ∈ Y, a y ^ 2 ≤ 1 / 2)
    (ψ : (P → L) → EuclideanSpace ℂ (P × A × Z)) (hψ : ∀ x, ‖ψ x‖ = 1)
    (hO : ∀ x, ‖opAct (blockQuery Z V x) (ψ x)‖ = 1) :
    ∑ p ∈ R, a p.1 * a p.2 *
      ‖⟪ψ p.1, ψ p.2⟫_ℂ - ⟪opAct (blockQuery Z V p.1) (ψ p.1),
        opAct (blockQuery Z V p.2) (ψ p.2)⟫_ℂ‖ ≤ √(lmax X Y R) := by
  set s := √(lmax X Y R) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set ψ' : (P → L) → EuclideanSpace ℂ (P × A × Z) := fun x => opAct (blockQuery Z V x) (ψ x) with hψ'
  -- A pair contributes at position `i` only if it differs there.
  have hpoint : ∀ p ∈ R, a p.1 * a p.2 * ‖⟪ψ p.1, ψ p.2⟫_ℂ - ⟪ψ' p.1, ψ' p.2⟫_ℂ‖ ≤
      ∑ i, if p.1 i ≠ p.2 i then a p.1 * a p.2 * ‖ov (ψ p.1) (ψ p.2) i‖ +
        a p.1 * a p.2 * ‖ov (ψ' p.1) (ψ' p.2) i‖ else 0 := by
    intro p _
    rw [inner_eq_sum_ov, inner_eq_sum_ov, ← Finset.sum_sub_distrib]
    calc a p.1 * a p.2 * ‖∑ i, (ov (ψ p.1) (ψ p.2) i - ov (ψ' p.1) (ψ' p.2) i)‖
        ≤ a p.1 * a p.2 * ∑ i, ‖ov (ψ p.1) (ψ p.2) i - ov (ψ' p.1) (ψ' p.2) i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (ha _) (ha _))
      _ = ∑ i, a p.1 * a p.2 * ‖ov (ψ p.1) (ψ p.2) i - ov (ψ' p.1) (ψ' p.2) i‖ :=
          Finset.mul_sum _ _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : p.1 i = p.2 i
          · rw [hψ', ov_query_eq hV h]
            simp [h]
          · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (ha _) (ha _))
  -- The sum at one position, for any family of vectors.
  have hpos : ∀ (χ : (P → L) → EuclideanSpace ℂ (P × A × Z)) (i : P),
      ∑ p ∈ diffPairs R i, a p.1 * a p.2 * ‖ov (χ p.1) (χ p.2) i‖ ≤
        s / 2 * (∑ x ∈ X, a x ^ 2 * weight (χ x) i + ∑ y ∈ Y, a y ^ 2 * weight (χ y) i) := by
    intro χ i
    exact sum_diffPairs_le hR (fun x y => ‖ov (χ x) (χ y) i‖)
      (fun x => weight (χ x) i) (fun x => weight_nonneg _ _)
      (fun hc hcd x y => pair_bound (ha x) (ha y) hc hcd (χ x) (χ y) i) i
  -- The weights of unit vectors sum to `1` over the positions.
  have htotal : ∀ χ : (P → L) → EuclideanSpace ℂ (P × A × Z), (∀ x, ‖χ x‖ = 1) →
      ∑ i, (∑ x ∈ X, a x ^ 2 * weight (χ x) i + ∑ y ∈ Y, a y ^ 2 * weight (χ y) i) ≤ 1 := by
    intro χ hχ
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Y)]
    simp only [← Finset.mul_sum, sum_weight, hχ, one_pow, mul_one]
    linarith
  calc ∑ p ∈ R, a p.1 * a p.2 * ‖⟪ψ p.1, ψ p.2⟫_ℂ - ⟪ψ' p.1, ψ' p.2⟫_ℂ‖
      ≤ ∑ p ∈ R, ∑ i, if p.1 i ≠ p.2 i then a p.1 * a p.2 * ‖ov (ψ p.1) (ψ p.2) i‖ +
          a p.1 * a p.2 * ‖ov (ψ' p.1) (ψ' p.2) i‖ else 0 := Finset.sum_le_sum hpoint
    _ = ∑ i, (∑ p ∈ diffPairs R i, a p.1 * a p.2 * ‖ov (ψ p.1) (ψ p.2) i‖ +
          ∑ p ∈ diffPairs R i, a p.1 * a p.2 * ‖ov (ψ' p.1) (ψ' p.2) i‖) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diffPairs, ← Finset.sum_add_distrib, Finset.sum_filter]
    _ ≤ ∑ i, (s / 2 * (∑ x ∈ X, a x ^ 2 * weight (ψ x) i + ∑ y ∈ Y, a y ^ 2 * weight (ψ y) i) +
          s / 2 * (∑ x ∈ X, a x ^ 2 * weight (ψ' x) i + ∑ y ∈ Y, a y ^ 2 * weight (ψ' y) i)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hpos ψ i) (hpos ψ' i)
    _ = s / 2 * ∑ i, (∑ x ∈ X, a x ^ 2 * weight (ψ x) i + ∑ y ∈ Y, a y ^ 2 * weight (ψ y) i) +
        s / 2 * ∑ i, (∑ x ∈ X, a x ^ 2 * weight (ψ' x) i + ∑ y ∈ Y, a y ^ 2 * weight (ψ' y) i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ s / 2 * 1 + s / 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (htotal ψ hψ) (by positivity))
          (mul_le_mul_of_nonneg_left (htotal ψ' hO) (by positivity))
    _ = s := by ring

end Pairs

/-! ## The amplitudes -/

section Amp

variable {I : Type*} [DecidableEq I]

lemma amp_nonneg (X Y : Finset I) (x : I) : 0 ≤ amp X Y x := by
  rw [amp]
  split_ifs <;> positivity

lemma amp_left {X Y : Finset I} {x : I} (hx : x ∈ X) : amp X Y x = (√(2 * #X))⁻¹ := by
  simp [amp, hx]

lemma amp_right {X Y : Finset I} (hd : Disjoint X Y) {y : I} (hy : y ∈ Y) :
    amp X Y y = (√(2 * #Y))⁻¹ := by
  simp [amp, hy, Finset.disjoint_right.1 hd hy]

/-- `n · (√(2n))⁻² ≤ ½`. -/
lemma card_mul_inv_sqrt_sq_le (n : ℕ) : (n : ℝ) * ((√(2 * n))⁻¹) ^ 2 ≤ 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  by_cases h : (n : ℝ) = 0
  · simp [h]
  · field_simp
    exact le_rfl

lemma sum_amp_left (X Y : Finset I) : ∑ x ∈ X, amp X Y x ^ 2 ≤ 1 / 2 := by
  rw [Finset.sum_congr rfl fun x hx => by rw [amp_left hx], Finset.sum_const, nsmul_eq_mul]
  exact card_mul_inv_sqrt_sq_le _

lemma sum_amp_right {X Y : Finset I} (hd : Disjoint X Y) : ∑ y ∈ Y, amp X Y y ^ 2 ≤ 1 / 2 := by
  rw [Finset.sum_congr rfl fun y hy => by rw [amp_right hd hy], Finset.sum_const, nsmul_eq_mul]
  exact card_mul_inv_sqrt_sq_le _

end Amp

/-! ## One query -/

section Step

variable {P A L Z : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z] [DecidableEq L]

/-- **`Amb02` proof of Theorem 6, item 2**, for any block query with unitary blocks. -/
theorem progress_step_block {V : L → Matrix A A ℂ} (hV : ∀ c, V c ∈ Matrix.unitaryGroup A ℂ)
    (hO : ∀ x : P → L, blockQuery Z V x ∈ Matrix.unitaryGroup (P × A × Z) ℂ)
    {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} (hd : Disjoint X Y) (hR : R ⊆ X ×ˢ Y)
    (B : Algorithm (P × A × Z)) {k : ℕ} (hk : k < B.queries) :
    progress B (blockQuery Z V) X Y R k - progress B (blockQuery Z V) X Y R (k + 1) ≤
      √(lmax X Y R) := by
  set ψ : (P → L) → EuclideanSpace ℂ (P × A × Z) := fun x => B.stateAfter (blockQuery Z V x) k
  have hkey := sum_query_diff_le (Z := Z) hV hR (a := amp X Y) (amp_nonneg X Y) (sum_amp_left X Y)
    (sum_amp_right hd) ψ (fun x => B.norm_stateAfter (hO x) k)
    (fun x => by rw [norm_opAct (hO x)]; exact B.norm_stateAfter (hO x) k)
  refine le_trans ?_ hkey
  rw [progress, progress, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨U, hU⟩ := B.stateAfter_succ hk
  have hnext : ∀ x, B.stateAfter (blockQuery Z V x) (k + 1) =
      opAct (U : Matrix _ _ ℂ) (opAct (blockQuery Z V x) (ψ x)) := fun x => hU _
  rw [norm_rho, norm_rho, hnext, hnext, inner_opAct U.2, abs_of_nonneg (amp_nonneg X Y _),
    abs_of_nonneg (amp_nonneg X Y _), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (amp_nonneg X Y _) (amp_nonneg X Y _))
  exact norm_sub_norm_le _ _

end Step

end

end QCertBench.ADVPOS
