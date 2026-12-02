import QCertBench.LOCC.Statement

/-!
# LOCC: majorization (NC pp. 573–574) and Proposition 12.11

* `Σ_{j=1}^k x↓_j` is the largest sum of `x` over `k` indices (`sum_le_topSum`, `exists_subset_topSum`); hence it does
  not change when `x` is permuted (`topSum_comp`), and it is a sum of the first `k` entries for a decreasing `x`.
* **Exercise 12.18** (the set of `x ≺ y` is convex), as a local derivation (R8): a sum of `x` over `k` indices is linear
  in `x` (`convex_majorized`).
* **Proposition 12.11**, "if": every `P y ≺ y`, then convexity (NC's proof).
* **Proposition 12.11**, "only if": NC's induction on the dimension. For decreasing `x ≺ y`, choose `j` with
  `y_j ≤ x_1 ≤ y_{j−1}` and `t` with `x_1 = t y_1 + (1 − t) y_j`; then `z = t y + (1 − t) T y` (`T` the transposition of
  the first and `j`-th entries) begins with `x_1`, and **Exercise 12.19** (R8), `x′ ≺ z′` for the vectors without
  their first entries, lets the induction run (`mem_permHull_of_majorized`).

Convex combinations of permutations of `y` are handled as Mathlib's convex hull `permHull y`.
-/

namespace QCertBench.LOCC

open Matrix Finset

section Basics

variable {d : ℕ}

/-- The prefix `{j : j < k}` of `Fin d`. -/
def pre (d k : ℕ) : Finset (Fin d) := univ.filter fun j : Fin d => j.val < k

lemma card_pre {k : ℕ} (hk : k ≤ d) : (pre d k).card = k := by
  have h : (pre d k).map Fin.valEmbedding = Finset.range k := by
    ext i
    simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      exact ⟨⟨i, by omega⟩, hi, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Finset.card_range]

/-- The permutation sorting `x` decreasingly: `x↓ = x ∘ descPerm x`. -/
noncomputable def descPerm (x : Fin d → ℝ) : Equiv.Perm (Fin d) := Fin.revPerm.trans (Tuple.sort x)

lemma sortDesc_apply (x : Fin d → ℝ) (j : Fin d) : sortDesc x j = x (descPerm x j) := rfl

lemma sortDesc_antitone (x : Fin d → ℝ) : Antitone (sortDesc x) := fun _ _ hij =>
  Tuple.monotone_sort x (Fin.rev_le_rev.2 hij)

/-- If `|A| = |B|` and every `f a` is at most every `g b`, then `Σ_A f ≤ Σ_B g`. -/
lemma sum_le_sum_of_card_eq {A B : Finset (Fin d)} {f g : Fin d → ℝ} (hcard : A.card = B.card)
    (h : ∀ a ∈ A, ∀ b ∈ B, f a ≤ g b) : ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · have hA : A = ∅ := by rw [← Finset.card_eq_zero, hcard, hB, Finset.card_empty]
    simp [hA, hB]
  · obtain ⟨b₀, hb₀, hmin⟩ := B.exists_min_image g hB
    calc ∑ a ∈ A, f a ≤ A.card • g b₀ := Finset.sum_le_card_nsmul _ _ _ fun a ha => h a ha b₀ hb₀
      _ = B.card • g b₀ := by rw [hcard]
      _ ≤ ∑ b ∈ B, g b := Finset.card_nsmul_le_sum _ _ _ fun b hb => hmin b hb

/-- For a decreasing `w`, a sum over `k` indices is at most the sum over the first `k`. -/
lemma sum_le_sum_pre {w : Fin d → ℝ} (hw : Antitone w) (S : Finset (Fin d)) :
    ∑ i ∈ S, w i ≤ ∑ i ∈ pre d S.card, w i := by
  set T := pre d S.card with hT
  have hTc : T.card = S.card := card_pre (by simpa using S.card_le_univ)
  rw [← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S),
    ← Finset.sum_sdiff (Finset.inter_subset_right : S ∩ T ⊆ T)]
  refine add_le_add (sum_le_sum_of_card_eq ?_ fun a ha b hb => ?_) le_rfl
  · have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    omega
  · rw [Finset.mem_sdiff, Finset.mem_inter] at ha hb
    have ha1 : S.card ≤ a.val := by
      by_contra hlt
      push Not at hlt
      exact ha.2 ⟨ha.1, by simp [hT, pre, hlt]⟩
    have hb1 : b.val < S.card := by simpa [hT, pre] using hb.1
    exact hw (Fin.le_def.2 (by omega))

/-- **`Σ_{j=1}^k x↓_j` bounds every sum of `x` over `k` indices.** -/
lemma sum_le_topSum (x : Fin d → ℝ) (S : Finset (Fin d)) : ∑ i ∈ S, x i ≤ topSum x S.card := by
  have h1 : ∑ i ∈ S, x i = ∑ j ∈ S.map (descPerm x).symm.toEmbedding, sortDesc x j := by
    rw [Finset.sum_map]
    simp [sortDesc_apply]
  have h2 := sum_le_sum_pre (sortDesc_antitone x) (S.map (descPerm x).symm.toEmbedding)
  rw [Finset.card_map] at h2
  rw [h1]
  exact h2

lemma topSum_eq_sum_map (x : Fin d → ℝ) (k : ℕ) :
    topSum x k = ∑ i ∈ (pre d k).map (descPerm x).toEmbedding, x i := by
  rw [Finset.sum_map]
  rfl

/-- **`Σ_{j=1}^k x↓_j` is a sum of `x` over `k` indices.** -/
lemma exists_subset_topSum (x : Fin d → ℝ) {k : ℕ} (hk : k ≤ d) :
    ∃ S : Finset (Fin d), S.card = k ∧ ∑ i ∈ S, x i = topSum x k :=
  ⟨_, by rw [Finset.card_map, card_pre hk], (topSum_eq_sum_map x k).symm⟩

/-- `Σ_{j=1}^k x↓_j` does not change when `x` is permuted. -/
lemma topSum_comp (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) {k : ℕ} (hk : k ≤ d) :
    topSum (x ∘ σ) k = topSum x k := by
  apply le_antisymm
  · obtain ⟨S, hS, hsum⟩ := exists_subset_topSum (x ∘ σ) hk
    rw [← hsum]
    have h := sum_le_topSum x (S.map σ.toEmbedding)
    rw [Finset.card_map, hS, Finset.sum_map] at h
    simpa using h
  · obtain ⟨S, hS, hsum⟩ := exists_subset_topSum x hk
    rw [← hsum]
    have h := sum_le_topSum (x ∘ σ) (S.map σ.symm.toEmbedding)
    rw [Finset.card_map, hS, Finset.sum_map] at h
    simpa using h

lemma topSum_card (x : Fin d → ℝ) : topSum x d = ∑ i, x i := by
  obtain ⟨S, hS, hsum⟩ := exists_subset_topSum x le_rfl
  have : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hS])
  rw [← hsum, this]

/-- For a decreasing `x`, `Σ_{j=1}^k x↓_j` is the sum of the first `k` entries. -/
lemma topSum_of_antitone {x : Fin d → ℝ} (hx : Antitone x) {k : ℕ} (hk : k ≤ d) :
    topSum x k = ∑ i ∈ pre d k, x i := by
  apply le_antisymm
  · obtain ⟨S, hS, hsum⟩ := exists_subset_topSum x hk
    rw [← hsum]
    have h := sum_le_sum_pre hx S
    rwa [hS] at h
  · have h := sum_le_topSum x (pre d k)
    rwa [card_pre hk] at h

lemma majorized_comp_comp {x y : Fin d → ℝ} (h : Majorized x y) (σ τ : Equiv.Perm (Fin d)) :
    Majorized (x ∘ σ) (y ∘ τ) :=
  ⟨fun k hk1 hk => by rw [topSum_comp x σ hk, topSum_comp y τ hk]; exact h.1 k hk1 hk,
    by rw [topSum_comp x σ le_rfl, topSum_comp y τ le_rfl]; exact h.2⟩

lemma majorized_comp (y : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) : Majorized (y ∘ σ) y :=
  ⟨fun _ _ hk => (topSum_comp y σ hk).le, topSum_comp y σ le_rfl⟩

/-- **Exercise 12.18**: the set of `x` with `x ≺ y` is convex. -/
lemma convex_majorized (y : Fin d → ℝ) : Convex ℝ {x | Majorized x y} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have h₁ : Majorized x₁ y := hx₁
  have h₂ : Majorized x₂ y := hx₂
  show Majorized (a • x₁ + b • x₂) y
  refine ⟨fun k hk1 hk => ?_, ?_⟩
  · obtain ⟨S, hS, hsum⟩ := exists_subset_topSum (a • x₁ + b • x₂) hk
    rw [← hsum]
    have e : ∑ i ∈ S, (a • x₁ + b • x₂) i = a * ∑ i ∈ S, x₁ i + b * ∑ i ∈ S, x₂ i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    have i₁ : ∑ i ∈ S, x₁ i ≤ topSum y k := (hS ▸ sum_le_topSum x₁ S).trans (h₁.1 k hk1 hk)
    have i₂ : ∑ i ∈ S, x₂ i ≤ topSum y k := (hS ▸ sum_le_topSum x₂ S).trans (h₂.1 k hk1 hk)
    have j₁ := mul_le_mul_of_nonneg_left i₁ ha
    have j₂ := mul_le_mul_of_nonneg_left i₂ hb
    have hT : a * topSum y k + b * topSum y k = topSum y k := by rw [← add_mul, hab, one_mul]
    linarith
  · have e₁ := h₁.2
    have e₂ := h₂.2
    rw [topSum_card, topSum_card] at e₁ e₂ ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, e₁, e₂]
    rw [← add_mul, hab, one_mul]

/-- The convex hull of the permutations of `y`: the `Σ_j p_j P_j y`. -/
def permHull (y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) => y ∘ σ)

lemma majorized_of_mem_permHull {x y : Fin d → ℝ} (h : x ∈ permHull y) : Majorized x y :=
  convexHull_min (by rintro _ ⟨σ, rfl⟩; exact majorized_comp y σ) (convex_majorized y) h

lemma mem_permHull_of_sum {k : ℕ} {p : Fin k → ℝ} {σ : Fin k → Equiv.Perm (Fin d)} (y : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) :
    ∑ j, p j • ((σ j).permMatrix ℝ *ᵥ y) ∈ permHull y :=
  (convex_convexHull ℝ _).sum_mem (fun j _ => hp j) h1 fun j _ =>
    subset_convexHull ℝ _ ⟨σ j, by simp [permMatrix_mulVec]⟩

lemma exists_sum_of_mem_permHull {x y : Fin d → ℝ} (h : x ∈ permHull y) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin d)),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ x = ∑ j, p j • ((σ j).permMatrix ℝ *ᵥ y) := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hx⟩ := mem_convexHull_iff_exists_fintype.1 h
  have hz' : ∀ i, ∃ σ : Equiv.Perm (Fin d), y ∘ σ = z i := fun i => hz i
  choose σ hσ using hz'
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, w ∘ e.symm, σ ∘ e.symm, fun j => hw0 _, ?_, ?_⟩
  · rw [← hw1]
    exact Equiv.sum_comp e.symm w
  · calc x = ∑ i, w i • z i := hx.symm
      _ = ∑ j, w (e.symm j) • z (e.symm j) := (Equiv.sum_comp e.symm (fun i => w i • z i)).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by
          simp only [Function.comp_apply, permMatrix_mulVec, hσ]

/-! ## Permutations, prefixes and first entries -/

lemma comp_mem_permHull {v y : Fin d → ℝ} (hv : v ∈ permHull y) (τ : Equiv.Perm (Fin d)) :
    v ∘ τ ∈ permHull y := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hv
  refine mem_convexHull_of_exists_fintype w (fun i => z i ∘ τ) hw0 hw1 (fun i => ?_) ?_
  · obtain ⟨σ, hσ⟩ := hz i
    exact ⟨σ * τ, by rw [← hσ]; rfl⟩
  · funext a
    simp [Finset.sum_apply]

lemma permHull_subset {z y : Fin d → ℝ} (hz : z ∈ permHull y) : permHull z ⊆ permHull y :=
  convexHull_min (by rintro _ ⟨σ, rfl⟩; exact comp_mem_permHull hz σ) (convex_convexHull ℝ _)

lemma cons_mem_permHull (a : ℝ) {v z : Fin d → ℝ} (hv : v ∈ permHull z) :
    (Fin.cons a v : Fin (d + 1) → ℝ) ∈ permHull (Fin.cons a z : Fin (d + 1) → ℝ) := by
  obtain ⟨ι, _, w, u, hw0, hw1, hu, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hv
  refine mem_convexHull_of_exists_fintype w (fun i => (Fin.cons a (u i) : Fin (d + 1) → ℝ)) hw0 hw1
    (fun i => ?_) ?_
  · obtain ⟨σ, hσ⟩ := hu i
    refine ⟨Equiv.Perm.decomposeFin.symm (0, σ), ?_⟩
    rw [← hσ]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Finset.sum_apply, ← Finset.sum_mul, hw1]
    · simp [Finset.sum_apply]

lemma sum_pre_succ (f : Fin (d + 1) → ℝ) (k : ℕ) :
    ∑ i ∈ pre (d + 1) (k + 1), f i = f 0 + ∑ i ∈ pre d k, f i.succ := by
  simp [pre, Finset.sum_filter, Fin.sum_univ_succ]

end Basics

/-! ## Proposition 12.11, "only if" (NC's induction) -/

/-- **NC Proposition 12.11, "only if"**: `x ≺ y` implies that `x` is a convex combination of permutations of `y`. -/
theorem mem_permHull_of_majorized : ∀ {d : ℕ} {x y : Fin d → ℝ}, Majorized x y → x ∈ permHull y := by
  intro d
  induction d with
  | zero =>
    intro x y _
    have : x = y := Subsingleton.elim _ _
    subst this
    exact subset_convexHull ℝ _ ⟨1, rfl⟩
  | succ d ih =>
    intro x y hxy
    -- without loss of generality `x = x↓` and `y = y↓`
    suffices key : ∀ x y : Fin (d + 1) → ℝ, Antitone x → Antitone y → Majorized x y → x ∈ permHull y by
      have hs : Majorized (sortDesc x) (sortDesc y) := majorized_comp_comp hxy (descPerm x) (descPerm y)
      have h1 := key _ _ (sortDesc_antitone x) (sortDesc_antitone y) hs
      have hx : x = sortDesc x ∘ (descPerm x).symm := by
        funext i
        simp [sortDesc_apply]
      have hy : sortDesc y ∈ permHull y := subset_convexHull ℝ _ ⟨descPerm y, rfl⟩
      rw [hx]
      exact permHull_subset hy (comp_mem_permHull h1 _)
    intro x y hx hy hxy
    set a := x 0 with ha
    have hsum : ∑ i, x i = ∑ i, y i := by rw [← topSum_card, ← topSum_card]; exact hxy.2
    have hpre : ∀ k, k ≤ d + 1 → ∑ i ∈ pre (d + 1) k, x i ≤ ∑ i ∈ pre (d + 1) k, y i := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [pre]
      · have h := hxy.1 k hk1 hk
        rwa [topSum_of_antitone hx hk, topSum_of_antitone hy hk] at h
    have hay0 : a ≤ y 0 := by
      have h := hpre 1 (by omega)
      rw [sum_pre_succ x 0, sum_pre_succ y 0] at h
      simpa [pre] using h
    -- `j` with `y_j ≤ x_1 ≤ y_{j−1}` and `t` with `x_1 = t y_1 + (1 − t) y_j`
    obtain ⟨j, t, ht0, ht1, hjle, hjlt, hat⟩ : ∃ (j : Fin (d + 1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ y j ≤ a ∧
        (∀ i : Fin (d + 1), i < j → a ≤ y i) ∧ a = t * y 0 + (1 - t) * y j := by
      by_cases h0 : y 0 ≤ a
      · exact ⟨0, 1, zero_le_one, le_rfl, h0, fun i hi => absurd hi (Fin.not_lt_zero i), by linarith⟩
      · push Not at h0
        have hlast : y (Fin.last d) ≤ a := by
          by_contra hc
          push Not at hc
          have : ∑ i, x i < ∑ i, y i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            lt_of_le_of_lt (hx (Fin.zero_le i)) (lt_of_lt_of_le hc (hy (Fin.le_last i)))
          linarith
        set S := Finset.univ.filter fun i : Fin (d + 1) => y i ≤ a with hS
        have hSne : S.Nonempty := ⟨Fin.last d, by simp [hS, hlast]⟩
        have hjS : y (S.min' hSne) ≤ a := (Finset.mem_filter.1 (S.min'_mem hSne)).2
        have hjmin : ∀ i, i < S.min' hSne → a ≤ y i := fun i hi => by
          by_contra hc
          push Not at hc
          exact absurd (S.min'_le i (by simp [hS, hc.le])) (not_le.2 hi)
        have hne : y 0 - y (S.min' hSne) ≠ 0 := by linarith
        refine ⟨S.min' hSne, (a - y (S.min' hSne)) / (y 0 - y (S.min' hSne)),
          div_nonneg (by linarith) (by linarith), ?_, hjS, hjmin, ?_⟩
        · rw [div_le_one (by linarith)]
          linarith
        · field_simp
          ring
    -- `z = t y + (1 − t) T y`
    set z : Fin (d + 1) → ℝ := t • y + (1 - t) • (y ∘ Equiv.swap 0 j) with hzdef
    have hy1 : y ∈ permHull y :=
      subset_convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (d + 1)) => y ∘ σ) ⟨1, rfl⟩
    have hy2 : y ∘ Equiv.swap 0 j ∈ permHull y :=
      subset_convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (d + 1)) => y ∘ σ) ⟨Equiv.swap 0 j, rfl⟩
    have hz : z ∈ permHull y := convex_convexHull ℝ _ hy1 hy2 ht0 (by linarith) (by ring)
    have hz0 : z 0 = a := by
      simp only [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.swap_apply_left]
      linarith
    have hzo : ∀ i, i ≠ 0 → i ≠ j → z i = y i := fun i h0 hj => by
      simp only [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne h0 hj]
      ring
    have hzS : ∀ S : Finset (Fin (d + 1)), 0 ∈ S → j ∈ S → ∑ i ∈ S, z i = ∑ i ∈ S, y i := by
      intro S h0 hj
      have hsw : ∑ i ∈ S, y (Equiv.swap 0 j i) = ∑ i ∈ S, y i := by
        refine Equiv.Perm.sum_comp (Equiv.swap 0 j) S y fun i hi => ?_
        have := Equiv.swap_apply_ne_self_iff.1 hi
        rcases this.2 with rfl | rfl
        · exact h0
        · exact hj
      simp only [hzdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsw]
      ring
    -- **Exercise 12.19**: `x′ ≺ z′`
    have hx' : Antitone (Fin.tail x) := fun i i' h => hx (Fin.succ_le_succ_iff.2 h)
    have hmaj : Majorized (Fin.tail x) (Fin.tail z) := by
      refine ⟨fun k hk1 hk => ?_, ?_⟩
      · rw [topSum_of_antitone hx' hk]
        refine le_trans ?_ (by simpa [card_pre hk] using sum_le_topSum (Fin.tail z) (pre d k))
        by_cases hkj : k < j.val
        · refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i.val < k := (Finset.mem_filter.1 hi).2
          have hlt : i.succ < j := by rw [Fin.lt_def, Fin.val_succ]; omega
          have hnej : i.succ ≠ j := ne_of_lt hlt
          simp only [Fin.tail]
          rw [hzo _ (Fin.succ_ne_zero i) hnej]
          calc x i.succ ≤ x 0 := hx (Fin.zero_le _)
            _ ≤ y i.succ := hjlt _ hlt
        · push Not at hkj
          have h1 := sum_pre_succ x k
          have h2 := sum_pre_succ z k
          have h3 := hzS (pre (d + 1) (k + 1)) (by simp [pre]) (by simp [pre]; omega)
          have h4 := hpre (k + 1) (by omega)
          simp only [Fin.tail]
          linarith
      · rw [topSum_card, topSum_card]
        have h1 := Fin.sum_univ_succ x
        have h2 := Fin.sum_univ_succ z
        have h3 := hzS Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)
        simp only [Fin.tail]
        linarith
    have hcons := cons_mem_permHull a (ih hmaj)
    have hxe : (Fin.cons a (Fin.tail x) : Fin (d + 1) → ℝ) = x := Fin.cons_self_tail x
    have hze : (Fin.cons a (Fin.tail z) : Fin (d + 1) → ℝ) = z := by
      rw [← hz0]
      exact Fin.cons_self_tail z
    rw [hxe, hze] at hcons
    exact permHull_subset hz hcons

/-- **NC Proposition 12.11.** -/
theorem proposition11 : Proposition11 := fun _ x y =>
  ⟨fun h => exists_sum_of_mem_permHull (mem_permHull_of_majorized h), fun ⟨_, _, _, hp, h1, hx⟩ => by
    rw [hx]
    exact majorized_of_mem_permHull (mem_permHull_of_sum y hp h1)⟩

end QCertBench.LOCC
