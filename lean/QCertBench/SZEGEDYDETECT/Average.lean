import QCertBench.SZEGEDYDETECT.Gap

/-!
# SZEGEDYDETECT: Lemma 3

The route (R15 in `ITEM.md`): instead of expanding `u'` in eigenvectors of `ν` (Sze04 pp. 14–15),
solve `(ν − I)y = u'` on the span of the unmarked walk vectors.
* `exists_solve`: `d − X̂²d = c` has a solution (`I − X̂²` is injective by the contraction).
* `nu_sub_y`: with `t₀ = X̂d`, `s₀ = c − X̂t₀` and `y = −½(L_A s₀ + L_B t₀)`, `νy − y = L_A c = u'`.
* `norm_sq_y`: `‖y‖² = ¼ d ⬝ c ≤ (c ⬝ c)/(4δε)`.
* `sum_amp_le`: so `∑_{K=1}^N ν^K u' = ν^{N+1}y − νy`, and `∑_{K=1}^N amp_K ≤ 2N‖u'‖² + 2‖u'‖²/√(δε)`.
* `lemma3`: with `N = ⌊1000/√(δε)⌋ ≥ 999/√(δε)`, the average is at most `2.5`, and Markov's inequality
  gives the fraction `1/6`, as in Sze04.
-/

namespace QCertBench.SZEGEDYDETECT

open scoped InnerProductSpace
open Matrix

noncomputable section

universe u

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma dot_self_eq (v : X → ℝ) : v ⬝ᵥ v = ∑ x, v x ^ 2 := by
  simp [dotProduct, sq]

lemma dot_Pm {P : Matrix X X ℝ} {G : Finset X} (hsym : Pᵀ = P) (v w : X → ℝ) :
    v ⬝ᵥ (Pm P G *ᵥ w) = (Pm P G *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Pm_transpose hsym]

lemma dot_identity (c e b : X → ℝ) (h : e ⬝ᵥ (c + e) = b ⬝ᵥ b) :
    (c - e) ⬝ᵥ (c - e) + b ⬝ᵥ b + 2 * ((c - e) ⬝ᵥ e) = (c + e) ⬝ᵥ c := by
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  simp only [dotProduct_comm e c] at h ⊢
  linarith

section Solve

variable [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X}

/-- **`I − X̂²` is onto**: `d − X̂²d = c` has a solution. -/
theorem exists_solve (h : DetectHyps P δ ε) (hG : ε * Fintype.card X ≤ G.card) (c : X → ℝ) :
    ∃ d : X → ℝ, d - Pm P G *ᵥ (Pm P G *ᵥ d) = c := by
  let T : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
    LinearMap.id - (Matrix.toLin' (Pm P G)) ∘ₗ (Matrix.toLin' (Pm P G))
  have hT : ∀ d, T d = d - Pm P G *ᵥ (Pm P G *ᵥ d) := fun d => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun d hd => ?_
    rw [hT, sub_eq_zero] at hd
    have h1 : d ⬝ᵥ d = (Pm P G *ᵥ d) ⬝ᵥ (Pm P G *ᵥ d) := by
      calc d ⬝ᵥ d = d ⬝ᵥ (Pm P G *ᵥ (Pm P G *ᵥ d)) := by rw [← hd]
        _ = _ := dot_Pm h.symmetric d _
    have hc := Pm_contract h hG d
    rw [← dot_self_eq, ← dot_self_eq, ← h1] at hc
    have hpos : 0 < δ * ε := mul_pos h.δ_pos h.ε_pos
    have hnn : 0 ≤ d ⬝ᵥ d := by rw [dot_self_eq]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
    have h0 : d ⬝ᵥ d = 0 := by nlinarith
    rw [dot_self_eq] at h0
    funext x
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (d x))).1 h0 x
      (Finset.mem_univ x)
    simpa using this
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.1 hinj) c
  exact ⟨d, hd⟩

/-- `ν^k` is an isometry. -/
lemma norm_nu_pow (hP : P ∈ rowStochastic ℝ X) (k : ℕ) (x : EuclideanSpace ℂ (X × X)) :
    ‖(nu P G ^ k) x‖ = ‖x‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    exact (Sanity.norm_nu hP G _).trans ih

variable (h : DetectHyps P δ ε) (hG : ε * Fintype.card X ≤ G.card)
include h hG

/-- **The solution of `(ν − I)y = u'`** and its norm. -/
theorem exists_y :
    ∃ y : EuclideanSpace ℂ (X × X), nu P G y - y = startVecOff P G ∧
      ‖y‖ ^ 2 ≤ ‖startVecOff P G‖ ^ 2 / (4 * (δ * ε)) := by
  have hP := h.stochastic
  have hsym := h.symmetric
  set c := cvec X G with hcdef
  obtain ⟨d, hd⟩ := exists_solve h hG c
  set b : X → ℝ := Pm P G *ᵥ d with hb
  set e : X → ℝ := Pm P G *ᵥ b with he
  set s₀ : X → ℝ := c - e with hs₀
  have hcv : ∀ i ∈ G, c i = 0 := fun i hi => cvec_vanish i hi
  have hbv : ∀ i ∈ G, b i = 0 := fun i hi => Pm_mulVec_of_mem d hi
  have hev : ∀ i ∈ G, e i = 0 := fun i hi => Pm_mulVec_of_mem b hi
  have hsv : ∀ i ∈ G, s₀ i = 0 := fun i hi => by simp [hs₀, hcv i hi, hev i hi]
  -- `X̂ s₀ = b − 2 X̂e`
  have hPc : Pm P G *ᵥ c = b - Pm P G *ᵥ e := by
    rw [← hd, Matrix.mulVec_sub]
  have hPs : Pm P G *ᵥ s₀ = b - (2 : ℝ) • (Pm P G *ᵥ e) := by
    rw [hs₀, Matrix.mulVec_sub, hPc]
    module
  refine ⟨(-1 / 2 : ℂ) • (LA P G s₀ + LB P G b), ?_, ?_⟩
  · have hA := nu_LA hP hsym (G := G) s₀
    have hB := nu_LB hP hsym (G := G) b
    rw [hPs, LB_sub, LB_smul] at hA
    rw [← he] at hB
    have hLs : LA P G s₀ = LA P G c - LA P G e := by rw [hs₀, LA_sub]
    rw [map_smul, map_add, hA, hB, startVecOff_eq_LA hP, hLs]
    push_cast
    module
  · have hn2 : ‖LA P G s₀ + LB P G b‖ ^ 2 = d ⬝ᵥ c := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
        inner_LA_LA hP hsv, inner_LB_LB hP hbv, inner_LA_LB hP hsym hsv,
        ← inner_conj_symm (LB P G b), inner_LA_LB hP hsym hsv, Complex.conj_ofReal]
      have hdc : d = c + e := by rw [← hd]; abel
      have hid : e ⬝ᵥ (c + e) = b ⬝ᵥ b := by rw [← hdc]; exact (dot_Pm hsym b d).symm
      have := dot_identity c e b hid
      rw [← hdc] at this
      simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]
      linarith
    have hnorm : ‖(-1 / 2 : ℂ) • (LA P G s₀ + LB P G b)‖ ^ 2 = d ⬝ᵥ c / 4 := by
      rw [norm_smul, mul_pow, hn2]
      norm_num
      ring
    rw [hnorm, startVecOff_eq_LA hP, ← hcdef]
    have hCC : ‖LA P G c‖ ^ 2 = c ⬝ᵥ c := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_LA_LA hP hcv]
      simp
    rw [hCC]
    -- `δε ⬝ (d ⬝ c) ≤ c ⬝ c`
    have hpos : 0 < δ * ε := mul_pos h.δ_pos h.ε_pos
    have hdc : d = c + e := by rw [← hd]; abel
    have hed : e ⬝ᵥ d = b ⬝ᵥ b := (dot_Pm hsym b d).symm
    have hr : d ⬝ᵥ c = d ⬝ᵥ d - b ⬝ᵥ b := by
      rw [← hd, dotProduct_sub, dotProduct_comm d e, hed]
    have hcon := Pm_contract h hG d
    rw [← dot_self_eq, ← dot_self_eq, ← hb] at hcon
    have hcs : (d ⬝ᵥ c) ^ 2 ≤ (d ⬝ᵥ d) * (c ⬝ᵥ c) := by
      rw [dot_self_eq, dot_self_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d c
    have hdd : 0 ≤ d ⬝ᵥ d := by rw [dot_self_eq]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
    have hC : 0 ≤ c ⬝ᵥ c := by rw [dot_self_eq]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
    have hlow : δ * ε * (d ⬝ᵥ d) ≤ d ⬝ᵥ c := by rw [hr]; linarith
    have hr0 : 0 ≤ d ⬝ᵥ c := le_trans (mul_nonneg hpos.le hdd) hlow
    have key : δ * ε * (d ⬝ᵥ c) * (d ⬝ᵥ c) ≤ c ⬝ᵥ c * (d ⬝ᵥ c) := by
      have k1 : δ * ε * (d ⬝ᵥ c) ^ 2 ≤ δ * ε * ((d ⬝ᵥ d) * (c ⬝ᵥ c)) :=
        mul_le_mul_of_nonneg_left hcs hpos.le
      have k2 : δ * ε * (d ⬝ᵥ d) * (c ⬝ᵥ c) ≤ d ⬝ᵥ c * (c ⬝ᵥ c) :=
        mul_le_mul_of_nonneg_right hlow hC
      nlinarith
    have hfin : δ * ε * (d ⬝ᵥ c) ≤ c ⬝ᵥ c := by
      rcases hr0.lt_or_eq with hlt | heq
      · exact le_of_mul_le_mul_right key hlt
      · rw [← heq, mul_zero]; exact hC
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

end Solve

/-- `∑_{K ∈ [1, N]} g K = ∑_{k < N} g (k + 1)`. -/
lemma sum_Icc_eq_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ K ∈ Finset.Icc 1 N, g K = ∑ k ∈ Finset.range N, g (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

section Sum

variable [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X}
variable (h : DetectHyps P δ ε) (hG : ε * Fintype.card X ≤ G.card)
include h hG

/-- **The sum of `amp_K`**: `∑_{K=1}^N amp_K ≤ 2N‖u'‖² + 4‖u'‖‖y‖ ≤ 2N + 2/√(δε)`. -/
theorem sum_amp_le (N : ℕ) :
    ∑ K ∈ Finset.Icc 1 N, amp P G K ≤ 2 * N + 2 / Real.sqrt (δ * ε) := by
  have hP := h.stochastic
  obtain ⟨y, hy, hyn⟩ := exists_y h hG
  set u' := startVecOff P G with hu'
  have hpos : 0 < δ * ε := mul_pos h.δ_pos h.ε_pos
  have hs : 0 < Real.sqrt (δ * ε) := Real.sqrt_pos.2 hpos
  have hC1 : ‖u'‖ ^ 2 ≤ 1 := by
    rw [hu', norm_sq_startVecOff hP]
    have : 0 ≤ (G.card : ℝ) / Fintype.card X := by positivity
    linarith
  -- each term
  have hterm : ∀ K, amp P G K = 2 * ‖u'‖ ^ 2 + 2 * RCLike.re ⟪u', (nu P G ^ K) u'⟫_ℂ := by
    intro K
    rw [amp, norm_add_sq (𝕜 := ℂ), norm_nu_pow hP]
    ring
  -- the telescoped sum
  have htel : ∑ K ∈ Finset.Icc 1 N, (nu P G ^ K) u' = (nu P G ^ (N + 1)) y - nu P G y := by
    rw [sum_Icc_eq_range]
    have : ∀ k, (nu P G ^ (k + 1)) u' = (nu P G ^ (k + 2)) y - (nu P G ^ (k + 1)) y := by
      intro k
      rw [← hy, map_sub]
      congr 1
    simp_rw [this]
    rw [Finset.sum_range_sub (fun k => (nu P G ^ (k + 1)) y) N, pow_one]
  have hnorm_tel : ‖∑ K ∈ Finset.Icc 1 N, (nu P G ^ K) u'‖ ≤ 2 * ‖y‖ := by
    rw [htel]
    calc _ ≤ ‖(nu P G ^ (N + 1)) y‖ + ‖nu P G y‖ := norm_sub_le _ _
      _ = 2 * ‖y‖ := by rw [norm_nu_pow hP, Sanity.norm_nu hP]; ring
  have hsum : ∑ K ∈ Finset.Icc 1 N, amp P G K =
      2 * N * ‖u'‖ ^ 2 + 2 * RCLike.re ⟪u', ∑ K ∈ Finset.Icc 1 N, (nu P G ^ K) u'⟫_ℂ := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, inner_sum, map_sum,
      ← Finset.mul_sum, nsmul_eq_mul]
    push_cast
    ring
  have hre : RCLike.re ⟪u', ∑ K ∈ Finset.Icc 1 N, (nu P G ^ K) u'⟫_ℂ ≤ ‖u'‖ * (2 * ‖y‖) :=
    (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hnorm_tel (norm_nonneg _)))
  -- `‖y‖ ≤ ‖u'‖/(2√(δε))`
  have hy2 : ‖y‖ ≤ ‖u'‖ / (2 * Real.sqrt (δ * ε)) := by
    have h1 : ‖y‖ ^ 2 ≤ (‖u'‖ / (2 * Real.sqrt (δ * ε))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hpos.le]
      convert hyn using 2
      ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hfin : 2 * RCLike.re ⟪u', ∑ K ∈ Finset.Icc 1 N, (nu P G ^ K) u'⟫_ℂ ≤
      2 / Real.sqrt (δ * ε) := by
    have h2 : ‖u'‖ * (2 * ‖y‖) ≤ ‖u'‖ ^ 2 / Real.sqrt (δ * ε) := by
      calc ‖u'‖ * (2 * ‖y‖) ≤ ‖u'‖ * (2 * (‖u'‖ / (2 * Real.sqrt (δ * ε)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = ‖u'‖ ^ 2 / Real.sqrt (δ * ε) := by field_simp
    have h3 : ‖u'‖ ^ 2 / Real.sqrt (δ * ε) ≤ 1 / Real.sqrt (δ * ε) :=
      div_le_div_of_nonneg_right hC1 hs.le
    have : 2 / Real.sqrt (δ * ε) = 2 * (1 / Real.sqrt (δ * ε)) := by ring
    rw [this]
    linarith
  rw [hsum]
  have : 2 * (N : ℝ) * ‖u'‖ ^ 2 ≤ 2 * N := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  linarith

end Sum

/-- Facts on `N = ⌊1000/√(δε)⌋` for `0 < δε ≤ 1`. -/
lemma kMax_facts {δ ε : ℝ} (hpos : 0 < δ * ε) (hle : δ * ε ≤ 1) :
    1 ≤ kMax δ ε ∧ (kMax δ ε : ℝ) ≤ 1000 / Real.sqrt (δ * ε) ∧
      999 ≤ (kMax δ ε : ℝ) * Real.sqrt (δ * ε) := by
  have hs : 0 < Real.sqrt (δ * ε) := Real.sqrt_pos.2 hpos
  have hs1 : Real.sqrt (δ * ε) ≤ 1 := Real.sqrt_le_one.2 hle
  have hx : 1000 ≤ 1000 / Real.sqrt (δ * ε) := by
    rw [le_div_iff₀ hs]; nlinarith
  refine ⟨?_, Nat.floor_le (by positivity), ?_⟩
  · exact Nat.le_floor (by norm_num; linarith)
  · have h1 := Nat.lt_floor_add_one (1000 / Real.sqrt (δ * ε))
    have h2 : 1000 / Real.sqrt (δ * ε) * Real.sqrt (δ * ε) = 1000 := by field_simp
    have h3 : (1000 / Real.sqrt (δ * ε) - 1) * Real.sqrt (δ * ε) ≤
        (kMax δ ε : ℝ) * Real.sqrt (δ * ε) :=
      mul_le_mul_of_nonneg_right (by unfold kMax; linarith) hs.le
    nlinarith

lemma δε_le_one {P : Matrix X X ℝ} {δ ε : ℝ} (h : DetectHyps P δ ε) : δ * ε ≤ 1 := by
  have := mul_le_mul (Sanity.δ_le_one h) h.ε_le h.ε_pos.le zero_le_one
  linarith

/-- **Sze04 Lemma 3**. -/
theorem lemma3 : Lemma3.{u} := by
  intro X _ _ _ P δ ε G h hG
  have hpos : 0 < δ * ε := mul_pos h.δ_pos h.ε_pos
  obtain ⟨hN1, -, hN999⟩ := kMax_facts hpos (δε_le_one h)
  set N := kMax δ ε with hN
  have hs : 0 < Real.sqrt (δ * ε) := Real.sqrt_pos.2 hpos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsum := sum_amp_le h hG N
  -- `2/√(δε) ≤ N/2`
  have hsmall : 2 / Real.sqrt (δ * ε) ≤ N / 2 := by
    rw [div_le_div_iff₀ hs (by norm_num)]
    nlinarith
  set S := Finset.Icc 1 N with hS
  have hcard : (S.card : ℝ) = N := by rw [hS, Nat.card_Icc]; norm_num
  set good := S.filter fun K => amp P G K ≤ 3 with hgood
  set bad := S.filter fun K => ¬ amp P G K ≤ 3 with hbad
  have hsplit : (good.card : ℝ) + bad.card = N := by
    rw [hgood, hbad, ← hcard]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun K => amp P G K ≤ 3)
  have hamp0 : ∀ K, 0 ≤ amp P G K := fun K => sq_nonneg _
  have hbad3 : 3 * (bad.card : ℝ) ≤ ∑ K ∈ S, amp P G K := by
    calc 3 * (bad.card : ℝ) = ∑ K ∈ bad, (3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ K ∈ bad, amp P G K := Finset.sum_le_sum fun K hK => by
          have := (Finset.mem_filter.1 hK).2
          linarith [not_le.1 this]
      _ ≤ ∑ K ∈ S, amp P G K :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun K _ _ => hamp0 K
  rw [le_div_iff₀ hNpos]
  linarith

end

end QCertBench.SZEGEDYDETECT
