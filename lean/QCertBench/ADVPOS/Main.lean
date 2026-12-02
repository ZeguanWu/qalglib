import QCertBench.ADVPOS.Step

/-!
# ADVPOS: main theorem

`QCertBench.ADVPOS.statement` proves the item's frozen statement: `Amb02` Lemma 1, the two items of the
proofs of Theorems 2 and 6, and the theorems. The end of the argument is the source's:
`½(1 - 2√(ε(1-ε)))√(mm') ≤ S₀ - S_T ≤ T √(ll')` (or `T √l_max`).
-/

namespace QCertBench.ADVPOS

open Matrix Finset QCertBench.HELSTROM
open scoped InnerProductSpace

noncomputable section

/-! ## `l_max` -/

/-- **`Amb02`, p. 9**: `l_max ≤ l l'`. -/
theorem lmax_le_mul {P L : Type*} [Fintype P] [DecidableEq P] [DecidableEq L]
    {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} {l l' : ℕ}
    (hR : R ⊆ X ×ˢ Y) (hl : LocalBounds X Y R l l') : lmax X Y R ≤ l * l' := by
  refine Finset.sup_le fun p hp => ?_
  obtain ⟨hmem, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨hpR, -⟩ := Finset.mem_product.1 hmem
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hR hpR)
  exact Nat.mul_le_mul (hl.1 _ hx _) (hl.2 _ hy _)

/-! ## The start of the progress measure -/

section Start

variable {W I : Type*} [Fintype W] [DecidableEq W] [DecidableEq I]

omit [DecidableEq I] in
/-- Before any query, all inner products are `1`. -/
lemma norm_rho_zero (A : Algorithm W) (Q : I → Matrix W W ℂ) (a : I → ℝ) (x y : I) :
    ‖rho A Q a 0 x y‖ = |a x| * |a y| := by
  have hunit : ‖opAct (A.first : Matrix W W ℂ) (EuclideanSpace.single A.zero (1 : ℂ))‖ = 1 := by
    rw [norm_opAct A.first.2]
    simp
  rw [norm_rho, A.stateAfter_zero, A.stateAfter_zero, inner_self_eq_norm_sq_to_K, hunit]
  simp

/-- `(ρ₀)_{xy} = 1/(2√(|X||Y|))` by the source's superposition (`ITEM.md`, issue ADVPOS-1). -/
lemma amp_mul_amp {X Y : Finset I} (hd : Disjoint X Y) {x y : I} (hx : x ∈ X) (hy : y ∈ Y) :
    |amp X Y x| * |amp X Y y| = (2 * √(#X * #Y))⁻¹ := by
  rw [abs_of_nonneg (amp_nonneg X Y x), abs_of_nonneg (amp_nonneg X Y y), amp_left hx,
    amp_right hd hy, ← mul_inv, ← Real.sqrt_mul (by positivity),
    show (2 * (#X : ℝ)) * (2 * #Y) = 2 ^ 2 * (#X * #Y) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- **The start of the progress measure**: `S₀ = |R| / (2√(|X||Y|))`. -/
theorem progress_zero (A : Algorithm W) (Q : I → Matrix W W ℂ) {X Y : Finset I}
    {R : Finset (I × I)} (hd : Disjoint X Y) (hR : R ⊆ X ×ˢ Y) :
    progress A Q X Y R 0 = #R / (2 * √(#X * #Y)) := by
  have h : ∀ p ∈ R, ‖rho A Q (amp X Y) 0 p.1 p.2‖ = (2 * √(#X * #Y))⁻¹ := by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hR hp)
    rw [norm_rho_zero, amp_mul_amp hd hx hy]
  rw [progress, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

end Start

theorem progressStart_claim : ProgressStart := by
  intro W I _ _ _ A Q X Y R hd hR
  exact progress_zero A Q hd hR

/-! ## The size of the relation -/

section Card

variable {I : Type*} [DecidableEq I] {X Y : Finset I} {R : Finset (I × I)} {m m' : ℕ}

lemma card_mul_le_left (hR : R ⊆ X ×ˢ Y) (h : ∀ x ∈ X, m ≤ #{y ∈ Y | (x, y) ∈ R}) :
    #X * m ≤ #R := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X)
    (fun p hp => (Finset.mem_product.1 (hR hp)).1)]
  calc #X * m = ∑ _x ∈ X, m := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun x hx => (h x hx).trans
      (Finset.card_le_card_of_injOn (fun y => (x, y))
        (fun y hy => by
          have := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨this, rfl⟩))
        (fun y _ z _ hyz => (Prod.mk.inj hyz).2))

lemma card_mul_le_right (hR : R ⊆ X ×ˢ Y) (h : ∀ y ∈ Y, m' ≤ #{x ∈ X | (x, y) ∈ R}) :
    #Y * m' ≤ #R := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
    (fun p hp => (Finset.mem_product.1 (hR hp)).2)]
  calc #Y * m' = ∑ _y ∈ Y, m' := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun y hy => (h y hy).trans
      (Finset.card_le_card_of_injOn (fun x => (x, y))
        (fun x hx => by
          have := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨this, rfl⟩))
        (fun x _ z _ hxz => (Prod.mk.inj hxz).1))

/-- **`Amb02`, p. 7**: `|R| ≥ max(|X|m, |Y|m') ≥ √(|X||Y|mm')`. -/
lemma sqrt_mul_sqrt_le_card (hR : R ⊆ X ×ˢ Y) (h₁ : ∀ x ∈ X, m ≤ #{y ∈ Y | (x, y) ∈ R})
    (h₂ : ∀ y ∈ Y, m' ≤ #{x ∈ X | (x, y) ∈ R}) :
    √(#X * #Y) * √(m * m') ≤ #R := by
  have hl : ((#X : ℝ) * m) ≤ #R := by exact_mod_cast card_mul_le_left hR h₁
  have hr : ((#Y : ℝ) * m') ≤ #R := by exact_mod_cast card_mul_le_right hR h₂
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc (#X : ℝ) * #Y * (m * m') = (#X * m) * (#Y * m') := by ring
    _ ≤ #R * #R := mul_le_mul hl hr (by positivity) (by positivity)
    _ = (#R : ℝ) ^ 2 := by ring

end Card

/-! ## The constant -/

lemma two_mul_sqrt_lt_one {ε : ℝ} (hε : ε < 1 / 2) : 2 * √(ε * (1 - ε)) < 1 := by
  have h : √(ε * (1 - ε)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_pos_of_pos (sub_pos.2 hε)]
  linarith

lemma advConstant_pos {ε : ℝ} (hε : ε < 1 / 2) : 0 < advConstant ε := by
  have := two_mul_sqrt_lt_one hε
  rw [advConstant]
  linarith

/-! ## Item 1 of the proof -/

section Drop

variable {P L W α : Type*} [Fintype P] [DecidableEq L] [Fintype W] [DecidableEq W]
  [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- `f` differs on `X × Y`, so `X` and `Y` are disjoint. -/
lemma IsAdversaryRelation.disjoint {f : (P → L) → α} {X Y : Finset (P → L)}
    {R : Finset ((P → L) × (P → L))} {m m' : ℕ} (h : IsAdversaryRelation f X Y R m m') :
    Disjoint X Y :=
  Finset.disjoint_left.2 fun x hx hy => h.2.2.1 x hx x hy rfl

/-- **`Amb02` proof of Theorem 2, item 1, as its proof supports it.** -/
theorem progress_drop {f : (P → L) → α} {D : Set (P → L)} {X Y : Finset (P → L)}
    {R : Finset ((P → L) × (P → L))} {m m' : ℕ} {A : Algorithm W} {Q : (P → L) → Matrix W W ℂ}
    {μ : α → Matrix W W ℂ} {ε : ℝ} (h : IsAdversaryRelation f X Y R m m')
    (hX : (X : Set (P → L)) ⊆ D) (hY : (Y : Set (P → L)) ⊆ D)
    (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsMeasurement μ) (hε : ε < 1 / 2)
    (hA : ComputesOn A Q μ f D ε) :
    advConstant ε * √(m * m') ≤ progress A Q X Y R 0 - progress A Q X Y R A.queries := by
  have hd := h.disjoint
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩, hf, hR, h₁, h₂⟩ := h
  set s := 2 * √(ε * (1 - ε)) with hs
  have hs1 : 0 ≤ 1 - s := by
    have := two_mul_sqrt_lt_one hε
    linarith
  set r := √((#X : ℝ) * #Y) with hr
  have hrpos : 0 < r := by
    have h1 : (0 : ℝ) < #X := by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀⟩
    have h2 : (0 : ℝ) < #Y := by exact_mod_cast Finset.card_pos.2 ⟨y₀, hy₀⟩
    exact Real.sqrt_pos.2 (mul_pos h1 h2)
  -- Each pair drops by at least `(1 - s) / (2r)`, by Lemma 1.
  have hpair : ∀ p ∈ R, (2 * r)⁻¹ * (1 - s) ≤
      ‖rho A Q (amp X Y) 0 p.1 p.2‖ - ‖rho A Q (amp X Y) A.queries p.1 p.2‖ := by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hR hp)
    have hzero : ‖rho A Q (amp X Y) 0 p.1 p.2‖ = (2 * r)⁻¹ := by
      rw [norm_rho_zero, amp_mul_amp hd hx hy]
    have hend := rho_final_le (amp X Y) hQ hμ hε hA (hX hx) (hY hy) (hf _ hx _ hy)
    rw [amp_mul_amp hd hx hy] at hend
    rw [hzero, mul_sub, mul_one]
    have : (2 * r)⁻¹ * s = s * (2 * r)⁻¹ := mul_comm _ _
    linarith
  have hsum : (#R : ℝ) * ((2 * r)⁻¹ * (1 - s)) ≤
      progress A Q X Y R 0 - progress A Q X Y R A.queries := by
    rw [progress, progress, ← Finset.sum_sub_distrib]
    calc (#R : ℝ) * ((2 * r)⁻¹ * (1 - s)) = ∑ _p ∈ R, (2 * r)⁻¹ * (1 - s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hpair
  refine le_trans ?_ hsum
  have hcard := sqrt_mul_sqrt_le_card hR h₁ h₂
  have hle : √((m : ℝ) * m') ≤ #R / r := by
    rw [le_div_iff₀ hrpos]
    linarith
  calc advConstant ε * √((m : ℝ) * m') ≤ (1 - s) / 2 * (#R / r) :=
        mul_le_mul_of_nonneg_left hle (advConstant_pos hε).le
    _ = (#R : ℝ) * ((2 * r)⁻¹ * (1 - s)) := by
        have hr0 : r ≠ 0 := hrpos.ne'
        field_simp

end Drop

theorem progressDrop_claim : ProgressDrop := by
  intro P L W α _ _ _ _ _ _ f D X Y R m m' A Q μ ε h hX hY hQ hμ _ hε hA
  exact progress_drop h hX hY hQ hμ hε hA

/-! ## Item 2 of the proofs, for the three query forms -/

section Steps

variable {P A Z : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]
  [Fintype Z] [DecidableEq Z]

/-- `S_{k-1} - S_k ≤ √l_max` for the XOR query. -/
theorem progress_step_xor [AddGroup A] {X Y : Finset (P → A)} {R : Finset ((P → A) × (P → A))}
    (hd : Disjoint X Y) (hR : R ⊆ X ×ˢ Y) (B : Algorithm (P × A × Z)) {k : ℕ}
    (hk : k < B.queries) :
    progress B (xorQuery Z) X Y R k - progress B (xorQuery Z) X Y R (k + 1) ≤ √(lmax X Y R) := by
  rw [xorQuery_eq_blockQuery]
  refine progress_step_block xorBlock_mem_unitaryGroup (fun x => ?_) hd hR B hk
  rw [← xorQuery_eq_blockQuery]
  exact xorQuery_mem_unitaryGroup Z x

omit [Fintype A] [DecidableEq A] in
/-- `S_{k-1} - S_k ≤ √l_max` for the phase query. -/
theorem progress_step_phase {X Y : Finset (P → Fin 2)} {R : Finset ((P → Fin 2) × (P → Fin 2))}
    (hd : Disjoint X Y) (hR : R ⊆ X ×ˢ Y) (B : Algorithm (P × Fin 2 × Z)) {k : ℕ}
    (hk : k < B.queries) :
    progress B (phaseQuery Z) X Y R k - progress B (phaseQuery Z) X Y R (k + 1) ≤
      √(lmax X Y R) := by
  rw [phaseQuery_eq_blockQuery]
  refine progress_step_block phaseBlock_mem_unitaryGroup (fun x => ?_) hd hR B hk
  rw [← phaseQuery_eq_blockQuery]
  exact phaseQuery_mem_unitaryGroup Z x

end Steps

/-- `√l_max ≤ √(l l')`. -/
lemma sqrt_lmax_le {P L : Type*} [Fintype P] [DecidableEq P] [DecidableEq L]
    {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} {l l' : ℕ}
    (hR : R ⊆ X ×ˢ Y) (hl : LocalBounds X Y R l l') :
    √(lmax X Y R) ≤ √((l : ℝ) * l') :=
  Real.sqrt_le_sqrt (by exact_mod_cast lmax_le_mul hR hl)

theorem progressStep_claim : ProgressStep := by
  intro P Z _ _ _ _ X Y R l l' A k hd hR hl hk
  exact ⟨(progress_step_phase hd hR A hk).trans (sqrt_lmax_le hR hl),
    (progress_step_xor hd hR A hk).trans (sqrt_lmax_le hR hl)⟩

theorem progressStepMax_claim : ProgressStepMax := by
  intro P Z _ _ _ _ k₀ X Y R A k hd hR hk
  exact progress_step_xor hd hR A hk

theorem lmaxLe_claim : LmaxLe := by
  intro P L _ _ _ X Y R l l' hR hl
  exact lmax_le_mul hR hl

/-! ## The theorems -/

/-- The telescoping sum of the per-query bounds. -/
lemma telescope (S : ℕ → ℝ) (T : ℕ) (b : ℝ) (h : ∀ k < T, S k - S (k + 1) ≤ b) :
    S 0 - S T ≤ T * b := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 := ih fun k hk => h k (hk.trans (Nat.lt_succ_self T))
    have h2 := h T (Nat.lt_succ_self T)
    push_cast
    linarith

/-- From `C √x ≤ T √B` to the source's form `C √(x / B) ≤ T`. -/
lemma mul_sqrt_div_le {C x B : ℝ} {T : ℕ} (hB : 0 ≤ B) (h : C * √x ≤ T * √B) :
    C * √(x / B) ≤ T := by
  rcases hB.eq_or_lt with rfl | hB
  · simp
  · rw [Real.sqrt_div' x hB.le, ← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.2 hB)]
    exact h

/-- **The end of the proof**: the drop over the whole run against the drop per query. -/
theorem bound_of_step {P L W α : Type*} [Fintype P] [DecidableEq L] [Fintype W] [DecidableEq W]
    [Fintype α] [DecidableEq α] {f : (P → L) → α} {D : Set (P → L)} {X Y : Finset (P → L)}
    {R : Finset ((P → L) × (P → L))} {m m' : ℕ} {A : Algorithm W} {Q : (P → L) → Matrix W W ℂ}
    {μ : α → Matrix W W ℂ} {ε B : ℝ} (h : IsAdversaryRelation f X Y R m m')
    (hX : (X : Set (P → L)) ⊆ D) (hY : (Y : Set (P → L)) ⊆ D)
    (hQ : ∀ x, Q x ∈ Matrix.unitaryGroup W ℂ) (hμ : IsMeasurement μ) (hε : ε < 1 / 2)
    (hA : ComputesOn A Q μ f D ε) (hB : 0 ≤ B)
    (hstep : ∀ k < A.queries, progress A Q X Y R k - progress A Q X Y R (k + 1) ≤ √B) :
    advConstant ε * √(m * m' / B) ≤ A.queries :=
  mul_sqrt_div_le hB
    ((progress_drop h hX hY hQ hμ hε hA).trans (telescope _ _ _ hstep))

theorem theorem2_claim : Theorem2 := by
  intro ε _ hε
  refine ⟨advConstant ε, advConstant_pos hε, rfl, ?_⟩
  intro P Z α _ _ _ _ _ _ f D X Y R m m' l l' h hl hX hY A μ hμ hA
  have hd := h.disjoint
  have hR : R ⊆ X ×ˢ Y := h.2.2.2.1
  rcases hA with hA | hA
  · exact bound_of_step h hX hY (phaseQuery_mem_unitaryGroup Z) hμ hε hA (by positivity)
      fun k hk => (progress_step_phase hd hR A hk).trans (sqrt_lmax_le hR hl)
  · exact bound_of_step h hX hY (xorQuery_mem_unitaryGroup Z) hμ hε hA (by positivity)
      fun k hk => (progress_step_xor hd hR A hk).trans (sqrt_lmax_le hR hl)

theorem theorem6_claim : Theorem6 := by
  intro ε _ hε
  refine ⟨advConstant ε, advConstant_pos hε, rfl, ?_⟩
  intro P Z α _ _ _ _ _ _ k₀ f D X Y R m m' h hX hY A μ hμ hA
  exact bound_of_step h hX hY (xorQuery_mem_unitaryGroup Z) hμ hε hA (by positivity)
    fun k hk => progress_step_xor h.disjoint h.2.2.2.1 A hk

/-- **Item `ADVPOS`.** -/
theorem statement : Statement :=
  ⟨finalOverlap_claim, lemma1_claim, progressStart_claim, progressDrop_claim, progressStep_claim,
    progressStepMax_claim, lmaxLe_claim, theorem2_claim, theorem6_claim⟩

end

end QCertBench.ADVPOS
