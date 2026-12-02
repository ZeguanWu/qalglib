import QCertBench.KITAEVPE.Statement

/-!
# KITAEVPE: distances on the circle, the localization and the reconciliation

* `circDist` (QPE's distance to the nearest integer) is a distance on the circle `ℝ/ℤ`: invariant
  under integer shifts and negation, with the triangle inequality, equal to `|x|` for `|x| ≤ 1/2`.
* `cos 2πx = cos 2π circDist(x)`.
* `locate_spec`: the grid rule of `locate` finds `β` within `δ` on the circle when the estimates of
  `cos 2πβ` and `sin 2πβ` are within `2η`, `8η ≤ cos πδ − cos 2πδ` and `1/G ≤ δ < 1/2` (Kit, before
  Lemma 9: "this information is enough to find `φ`").
* `reconcile_spec`: claim `Reconcile` (Kit, before Lemma 10), by the halving step `pickHalf_spec`.
-/

namespace QCertBench.KITAEVPE

open QCertBench.QPE

noncomputable section

/-! ## The distance on the circle -/

lemma circDist_nonneg (x : ℝ) : 0 ≤ circDist x :=
  abs_nonneg _

lemma circDist_le_half (x : ℝ) : circDist x ≤ 1 / 2 :=
  abs_sub_round x

lemma circDist_le_abs_sub (x : ℝ) (n : ℤ) : circDist x ≤ |x - n| :=
  round_le x n

lemma circDist_le_abs (x : ℝ) : circDist x ≤ |x| := by
  have h := circDist_le_abs_sub x 0
  simpa using h

lemma circDist_add_int (x : ℝ) (n : ℤ) : circDist (x + n) = circDist x := by
  unfold circDist
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma circDist_sub_int (x : ℝ) (n : ℤ) : circDist (x - n) = circDist x := by
  have h := circDist_add_int x (-n)
  push_cast at h
  rw [← sub_eq_add_neg] at h
  exact h

lemma circDist_neg (x : ℝ) : circDist (-x) = circDist x := by
  apply le_antisymm
  · have h := circDist_le_abs_sub (-x) (-round x)
    rw [show -x - ((-round x : ℤ) : ℝ) = -(x - round x) by push_cast; ring, abs_neg] at h
    exact h
  · have h := circDist_le_abs_sub x (-round (-x))
    rw [show x - ((-round (-x) : ℤ) : ℝ) = -(-x - round (-x)) by push_cast; ring, abs_neg] at h
    exact h

lemma circDist_add_le (x y : ℝ) : circDist (x + y) ≤ circDist x + circDist y := by
  have h := circDist_le_abs_sub (x + y) (round x + round y)
  calc circDist (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := h
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _
    _ = circDist x + circDist y := rfl

lemma circDist_sub_le (x y z : ℝ) : circDist (x - z) ≤ circDist (x - y) + circDist (y - z) := by
  have h := circDist_add_le (x - y) (y - z)
  rwa [show x - y + (y - z) = x - z by ring] at h

lemma circDist_comm (x y : ℝ) : circDist (x - y) = circDist (y - x) := by
  rw [← circDist_neg, neg_sub]

lemma circDist_eq_abs {x : ℝ} (hx : |x| ≤ 1 / 2) : circDist x = |x| := by
  apply le_antisymm (circDist_le_abs x)
  by_cases h0 : round x = 0
  · unfold circDist
    rw [h0]
    simp
  · unfold circDist
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have : (1 : ℤ) ≤ |round x| := Int.one_le_abs h0
      exact_mod_cast this
    have h2 : |(round x : ℝ)| ≤ |x| + |x - round x| := by
      calc |(round x : ℝ)| = |x - (x - round x)| := by ring_nf
        _ ≤ |x| + |x - round x| := abs_sub _ _
    linarith

lemma circDist_half : circDist (1 / 2) = 1 / 2 := by
  rw [circDist_eq_abs (by norm_num [abs_of_pos])]
  norm_num

/-- A shift by a half turn: `circDist(x + 1/2) ≥ 1/2 − circDist x`. -/
lemma half_sub_le_circDist_add_half (x : ℝ) : 1 / 2 - circDist x ≤ circDist (x + 1 / 2) := by
  have h := circDist_add_le (x + 1 / 2) (-x)
  rw [show x + 1 / 2 + -x = 1 / 2 by ring, circDist_half, circDist_neg] at h
  linarith

/-- `cos 2πx` depends only on the distance of `x` to the nearest integer. -/
lemma cos_two_pi_circDist (x : ℝ) : Real.cos (2 * Real.pi * circDist x) = Real.cos (2 * Real.pi * x) := by
  unfold circDist
  rw [show 2 * Real.pi * |x - round x| = |2 * Real.pi * (x - round x)| by
    rw [abs_mul, abs_of_pos Real.two_pi_pos], Real.cos_abs,
    show 2 * Real.pi * (x - round x) = 2 * Real.pi * x - (round x : ℤ) * (2 * Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi]

/-! ## The localization -/

/-- The score of `t/G` at the true values `cos 2πβ`, `sin 2πβ` is `cos 2π(β − t/G)`. -/
lemma score_true (G : ℕ) (β : ℝ) (t : ℕ) :
    score G (Real.cos (2 * Real.pi * β)) (Real.sin (2 * Real.pi * β)) t =
      Real.cos (2 * Real.pi * (β - t / G)) := by
  unfold score
  rw [show 2 * Real.pi * (β - t / G) = 2 * Real.pi * β - 2 * Real.pi * t / G by ring, Real.cos_sub]

/-- The score moves by less than `4η` when each estimate moves by less than `2η`. -/
lemma abs_score_sub_lt (G : ℕ) (c d c' d' η : ℝ) (t : ℕ) (hc : |c - c'| < 2 * η)
    (hd : |d - d'| < 2 * η) : |score G c d t - score G c' d' t| < 4 * η := by
  unfold score
  set a := 2 * Real.pi * (t : ℝ) / (G : ℝ)
  have e : c * Real.cos a + d * Real.sin a - (c' * Real.cos a + d' * Real.sin a) =
      (c - c') * Real.cos a + (d - d') * Real.sin a := by ring
  rw [e]
  have h1 : |(c - c') * Real.cos a| ≤ |c - c'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one a)
  have h2 : |(d - d') * Real.sin a| ≤ |d - d'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one a)
  calc |(c - c') * Real.cos a + (d - d') * Real.sin a|
      ≤ |(c - c') * Real.cos a| + |(d - d') * Real.sin a| := abs_add_le _ _
    _ < 4 * η := by linarith

/-- The nearest grid point: some `t < G` has `circDist(β − t/G) ≤ 1/(2G)`. -/
lemma exists_near_grid (G : ℕ) (hG : 0 < G) (β : ℝ) :
    ∃ t < G, circDist (β - t / G) ≤ 1 / (2 * G) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set n : ℤ := round ((G : ℝ) * β)
  have hGi : (0 : ℤ) < G := by exact_mod_cast hG
  refine ⟨(n % (G : ℤ)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos n hGi
    have h2 := Int.emod_nonneg n hGi.ne'
    omega
  · have h2 := Int.emod_nonneg n hGi.ne'
    have hcast : (((n % (G : ℤ)).toNat : ℕ) : ℝ) = ((n % (G : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h2]
    have hdiv := Int.emod_add_mul_ediv n (G : ℤ)
    have hshift : β - (((n % (G : ℤ)).toNat : ℕ) : ℝ) / G =
        (β - (n : ℝ) / G) + ((n / (G : ℤ) : ℤ) : ℝ) := by
      rw [hcast]
      have : ((n % (G : ℤ) : ℤ) : ℝ) = (n : ℝ) - (G : ℝ) * ((n / (G : ℤ) : ℤ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hdiv
        push_cast at this
        linarith
      rw [this]
      field_simp
      ring
    rw [hshift, circDist_add_int]
    calc circDist (β - (n : ℝ) / G) ≤ |β - (n : ℝ) / G| := circDist_le_abs _
      _ = |(G : ℝ) * β - n| / G := by
        rw [show β - (n : ℝ) / G = ((G : ℝ) * β - n) / G by field_simp, abs_div,
          abs_of_pos hG']
      _ ≤ (1 / 2) / G := by
        apply div_le_div_of_nonneg_right _ hG'.le
        exact abs_sub_round _
      _ = 1 / (2 * G) := by ring

/-- `locate` returns a grid point whose score is at least every other grid point's. -/
lemma locate_mem_ge (G : ℕ) (hG : 0 < G) (c d : ℝ) :
    locate G c d < G ∧ ∀ t < G, score G c d t ≤ score G c d (locate G c d) := by
  unfold locate
  cases h : (List.range G).argmax (score G c d) with
  | none =>
    rw [List.argmax_eq_none, List.range_eq_nil] at h
    omega
  | some m =>
    have hm := List.argmax_mem h
    rw [List.mem_range] at hm
    refine ⟨by simpa using hm, fun t ht => ?_⟩
    simp only [Option.getD_some]
    exact List.le_of_mem_argmax (List.mem_range.2 ht) h

/-- **The grid localization** (Kit, before Lemma 9). If `1/G ≤ δ < 1/2`, `8η ≤ cos πδ − cos 2πδ`, and
the estimates `c`, `d` are within `2η` of `cos 2πβ`, `sin 2πβ`, then `locate G c d / G` is within `δ`
of `β` on the circle. -/
lemma locate_spec (G : ℕ) (hG : 0 < G) (δ η β c d : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    (hGδ : 1 / (G : ℝ) ≤ δ) (hη : 8 * η ≤ Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ))
    (hc : |c - Real.cos (2 * Real.pi * β)| < 2 * η) (hd : |d - Real.sin (2 * Real.pi * β)| < 2 * η) :
    circDist ((locate G c d : ℝ) / G - β) ≤ δ := by
  obtain ⟨hlt, hge⟩ := locate_mem_ge G hG c d
  obtain ⟨t₀, ht₀, hnear⟩ := exists_near_grid G hG β
  set t := locate G c d
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  -- the true score of `t₀` is at least `cos πδ`
  have hT0 : Real.cos (Real.pi * δ) ≤ Real.cos (2 * Real.pi * (β - t₀ / G)) := by
    rw [← cos_two_pi_circDist]
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (circDist_nonneg _)
    · nlinarith [Real.pi_pos]
    · have : circDist (β - t₀ / G) ≤ δ / 2 := by
        calc circDist (β - t₀ / G) ≤ 1 / (2 * G) := hnear
          _ = (1 / G) / 2 := by ring
          _ ≤ δ / 2 := by linarith
      nlinarith [Real.pi_pos]
  -- the scores at the estimates
  have h0 := abs_score_sub_lt G c d _ _ η t₀ hc hd
  have h1 := abs_score_sub_lt G c d _ _ η t hc hd
  rw [score_true] at h0 h1
  have hst := hge t₀ ht₀
  have hTt : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (β - t / G)) := by
    have := abs_lt.1 h0
    have := abs_lt.1 h1
    linarith
  by_contra hfar
  rw [not_le, circDist_comm] at hfar
  rw [← cos_two_pi_circDist (β - t / G)] at hTt
  have hle := circDist_le_half (β - t / G)
  have : Real.cos (2 * Real.pi * circDist (β - t / G)) < Real.cos (2 * Real.pi * δ) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · positivity
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith

/-! ## The reconciliation -/

/-- One halving step (KPE-2): if `α` is within `d ≤ 1/8` of `2φ` and `σ` within `1/8` of `φ` on the
circle, `pickHalf α σ` is within `d/2` of `φ`. -/
lemma pickHalf_spec (α σ φ d : ℝ) (hd : d ≤ 1 / 8) (hα : circDist (α - 2 * φ) ≤ d)
    (hσ : circDist (σ - φ) ≤ 1 / 8) : circDist (pickHalf α σ - φ) ≤ d / 2 := by
  set n := round (α - 2 * φ)
  set e := α - 2 * φ - n
  have he : |e| ≤ d := hα
  have he2 : |e / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_two]
    have := circDist_le_half (α - 2 * φ)
    have : |e| ≤ 1 / 2 := this
    linarith
  -- the good half `g` (within `d/2` of `φ`) and the bad half `g ± 1/2`
  have key : ∀ g b : ℝ, circDist (g - φ) ≤ d / 2 → circDist (b - φ) = circDist (g - φ + 1 / 2) →
      circDist (g - σ) < circDist (b - σ) := by
    intro g b hg hb
    have hg' : circDist (g - σ) ≤ d / 2 + 1 / 8 := by
      have := circDist_sub_le g φ σ
      rw [circDist_comm φ σ] at this
      linarith
    have hb' : 1 / 2 - d / 2 ≤ circDist (b - φ) := by
      rw [hb]
      have := half_sub_le_circDist_add_half (g - φ)
      linarith
    have hb'' : circDist (b - φ) ≤ circDist (b - σ) + circDist (σ - φ) := circDist_sub_le b σ φ
    linarith
  rcases Int.even_or_odd' n with ⟨m, hm | hm⟩
  · -- `n = 2m`: `α/2` is the good half
    have hg : circDist (α / 2 - φ) ≤ d / 2 := by
      have : α / 2 - φ = e / 2 + m := by
        simp only [e]
        rw [hm]
        push_cast
        ring
      rw [this, circDist_add_int, circDist_eq_abs he2, abs_div, abs_two]
      linarith
    have hb : circDist ((α + 1) / 2 - φ) = circDist (α / 2 - φ + 1 / 2) := by ring_nf
    have hlt := key _ _ hg hb
    unfold pickHalf
    rw [ite_eq_left hlt.le]
    exact hg
  · -- `n = 2m + 1`: `(α + 1)/2` is the good half
    have hg : circDist ((α + 1) / 2 - φ) ≤ d / 2 := by
      have : (α + 1) / 2 - φ = e / 2 + ((m + 1 : ℤ) : ℝ) := by
        simp only [e]
        rw [hm]
        push_cast
        ring
      rw [this, circDist_add_int, circDist_eq_abs he2, abs_div, abs_two]
      linarith
    have hb : circDist (α / 2 - φ) = circDist ((α + 1) / 2 - φ + 1 / 2) := by
      rw [show (α + 1) / 2 - φ + 1 / 2 = α / 2 - φ + (1 : ℤ) by push_cast; ring, circDist_add_int]
    have hlt := key _ _ hg hb
    unfold pickHalf
    rw [ite_eq_right (not_le.2 hlt)]
    exact hg

/-- The reconciliation from the top index `m`: `σ_m`, then `pickHalf` with `σ_{m-1}, …, σ_0`. -/
def reconcileFrom (m : ℕ) (σ : ℕ → ℝ) : ℝ :=
  (List.range m).foldr (fun j α => pickHalf α (σ j)) (σ m)

lemma reconcileFrom_succ (m : ℕ) (σ : ℕ → ℝ) :
    reconcileFrom (m + 1) σ = pickHalf (reconcileFrom m (fun j => σ (j + 1))) (σ 0) := by
  unfold reconcileFrom
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

lemma reconcileFrom_spec : ∀ (m : ℕ) (σ : ℕ → ℝ) (φ : ℝ),
    (∀ j ≤ m, circDist (σ j - 2 ^ j * φ) ≤ 1 / 8) →
    circDist (reconcileFrom m σ - φ) ≤ 1 / 8 / 2 ^ m
  | 0, σ, φ, h => by
    have := h 0 le_rfl
    simpa [reconcileFrom] using this
  | m + 1, σ, φ, h => by
    rw [reconcileFrom_succ]
    have ih := reconcileFrom_spec m (fun j => σ (j + 1)) (2 * φ) fun j hj => by
      have := h (j + 1) (by omega)
      rw [pow_succ, mul_assoc] at this
      exact this
    have hd : (1 : ℝ) / 8 / 2 ^ m ≤ 1 / 8 := by
      apply div_le_self (by norm_num)
      exact one_le_pow₀ (by norm_num)
    have h0 := h 0 (by omega)
    rw [pow_zero, one_mul] at h0
    have := pickHalf_spec _ (σ 0) φ _ hd ih h0
    rw [pow_succ]
    calc circDist (pickHalf (reconcileFrom m fun j => σ (j + 1)) (σ 0) - φ)
        ≤ 1 / 8 / 2 ^ m / 2 := this
      _ = 1 / 8 / (2 ^ m * 2) := by ring

/-- **Claim `Reconcile`.** -/
theorem reconcile_spec : Reconcile := by
  intro l σ φ hl h
  have hr : reconcile l σ = reconcileFrom (l - 1) σ := rfl
  rw [hr]
  have := reconcileFrom_spec (l - 1) σ φ fun j hj => h j (by omega)
  calc circDist (reconcileFrom (l - 1) σ - φ) ≤ 1 / 8 / 2 ^ (l - 1) := this
    _ = 1 / 2 ^ (l + 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [Nat.add_sub_cancel, show m + 1 + 2 = m + 3 by ring, pow_add]
      norm_num
      ring

end

end QCertBench.KITAEVPE
