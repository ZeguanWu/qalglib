import QCertBench.QREJSAMP.Statement

/-!
# QREJSAMP: Definition 5 and Lemma 1

ORR13 (arXiv:1103.2774v4) Definition 5 (p. 5) and Lemma 1 with its proof in Appendix A (pp. 18–19).

* `Admissible.wd`: the weak-duality bound behind Lemma 1. For `γ ≥ γ_min` and rows `b_i ∈ ℝⁿ` with
  `∑ᵢ b_{ik}² ≤ π_k²` and `p(γ) ∑ᵢ ‖bᵢ‖² ≤ ∑ᵢ (σᵀbᵢ)²`, `∑ᵢ ‖bᵢ‖² ≤ ‖ε(γ)‖²`. For `γ > γ_min` this is
  Appendix A's dual certificate `λ_k = μ((σ_k/ε_k)σᵀε − p) + 1`, `μ = (1 − ‖ε‖²)/(p − σᵀε ∑σ_kπ_k²/ε_k)`
  (here `μ = ‖ε‖²γ/(σᵀε (γσᵀε − ‖ε‖²))`, the same number by (27)), with the Cauchy–Schwarz step of p. 19
  in Sedrakyan's form. At `γ = γ_min` the denominator of `μ` vanishes; the bound there is the limit of the
  bounds for `γ' ↓ γ_min`.
* `lemma1`: ORR13 Lemma 1 (a PSD matrix is `BᵀB`, and its rows are the `bᵢ`).
* `Admissible.pOf_strictAnti`: `p(γ)` strictly decreases on `[γ_min, γ_max]` (from `wd`).
* `waterFill`: Definition 5's `ε^p` exists (intermediate value theorem, with `p(γ_min) = p_max` and
  `p(γ_max) = p_min`) and is unique.
-/

namespace QCertBench.QREJSAMP

open Finset Filter Topology

noncomputable section

variable {n : ℕ} {π σ : Fin n → ℝ}

/-! ## Basic facts -/

theorem norm2_sq (a : Fin n → ℝ) : norm2 a ^ 2 = ∑ k, a k ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem norm2_nonneg (a : Fin n → ℝ) : 0 ≤ norm2 a := Real.sqrt_nonneg _

theorem Admissible.sum_sq_pi (h : Admissible π σ) : ∑ k, π k ^ 2 = 1 := by
  rw [← norm2_sq, h.2.2.1, one_pow]

theorem Admissible.sum_sq_sigma (h : Admissible π σ) : ∑ k, σ k ^ 2 = 1 := by
  rw [← norm2_sq, h.2.2.2, one_pow]

theorem Admissible.exists_pos (h : Admissible π σ) : ∃ k, 0 < π k := by
  by_contra hc
  simp only [not_exists, not_lt] at hc
  have h0 : ∀ k, π k = 0 := fun k => le_antisymm (hc k) (h.1 k)
  have := h.sum_sq_pi
  simp [h0] at this

theorem Admissible.gammaMin_le (_h : Admissible π σ) {k : Fin n} (hk : 0 < π k) :
    gammaMin π σ ≤ π k / σ k :=
  csInf_le (Set.toFinite _).bddBelow (Set.mem_image_of_mem _ hk)

theorem Admissible.exists_gammaMin (h : Admissible π σ) :
    ∃ k, 0 < π k ∧ π k / σ k = gammaMin π σ := by
  obtain ⟨k, hk⟩ := h.exists_pos
  have hne : ((fun k => π k / σ k) '' {k | 0 < π k}).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ hk⟩
  obtain ⟨j, hj, hj'⟩ := hne.csInf_mem (Set.toFinite _)
  exact ⟨j, hj, hj'⟩

theorem Admissible.gammaMin_pos (h : Admissible π σ) : 0 < gammaMin π σ := by
  obtain ⟨k, hk, hk'⟩ := h.exists_gammaMin
  rw [← hk']
  exact div_pos hk (h.2.1 k)

theorem le_gammaMax (k : Fin n) : π k / σ k ≤ gammaMax π σ :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self k)

theorem Admissible.exists_gammaMax (h : Admissible π σ) : ∃ k, π k / σ k = gammaMax π σ := by
  obtain ⟨k, -⟩ := h.exists_pos
  have hne : (Set.range fun k => π k / σ k).Nonempty := ⟨_, k, rfl⟩
  obtain ⟨j, hj⟩ := hne.csSup_mem (Set.finite_range _)
  exact ⟨j, hj⟩

theorem Admissible.gammaMin_le_gammaMax (h : Admissible π σ) : gammaMin π σ ≤ gammaMax π σ := by
  obtain ⟨k, -, hk'⟩ := h.exists_gammaMin
  rw [← hk']
  exact le_gammaMax k

/-! ## The vector `ε(γ)` -/

theorem epsVec_le_pi (γ : ℝ) (k : Fin n) : epsVec π σ γ k ≤ π k := min_le_left _ _

theorem epsVec_le_mul (γ : ℝ) (k : Fin n) : epsVec π σ γ k ≤ γ * σ k := min_le_right _ _

theorem Admissible.epsVec_nonneg (h : Admissible π σ) {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) :
    0 ≤ epsVec π σ γ k :=
  le_min (h.1 k) (mul_nonneg hγ (h.2.1 k).le)

theorem Admissible.epsVec_pos (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) {k : Fin n}
    (hk : 0 < π k) : 0 < epsVec π σ γ k :=
  lt_min hk (mul_pos hγ (h.2.1 k))

theorem Admissible.pi_eq_zero (h : Admissible π σ) {k : Fin n} (hk : ¬ 0 < π k) : π k = 0 :=
  le_antisymm (not_lt.1 hk) (h.1 k)

theorem Admissible.epsVec_eq_zero (h : Admissible π σ) {γ : ℝ} (hγ : 0 ≤ γ) {k : Fin n}
    (hk : ¬ 0 < π k) : epsVec π σ γ k = 0 := by
  have h0 := h.pi_eq_zero hk
  simp only [epsVec, h0]
  exact min_eq_left (mul_nonneg hγ (h.2.1 k).le)

theorem Admissible.epsVec_sq_le (h : Admissible π σ) {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) :
    epsVec π σ γ k ^ 2 ≤ π k ^ 2 :=
  pow_le_pow_left₀ (h.epsVec_nonneg hγ k) (epsVec_le_pi γ k) 2

theorem Admissible.epsVec_of_le (h : Admissible π σ) {γ : ℝ} (hγ : gammaMax π σ ≤ γ) :
    epsVec π σ γ = π := by
  funext k
  refine min_eq_left ?_
  have := (le_gammaMax (π := π) (σ := σ) k).trans hγ
  rwa [div_le_iff₀ (h.2.1 k)] at this

theorem Admissible.epsVec_gammaMin (h : Admissible π σ) (k : Fin n) :
    epsVec π σ (gammaMin π σ) k = if 0 < π k then gammaMin π σ * σ k else 0 := by
  split_ifs with hk
  · refine min_eq_right ?_
    have := h.gammaMin_le hk
    rwa [le_div_iff₀ (h.2.1 k)] at this
  · exact h.epsVec_eq_zero h.gammaMin_pos.le hk

/-- `‖ε(γ)‖² > 0` for `γ > 0`. -/
theorem Admissible.sum_sq_eps_pos (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) :
    0 < ∑ k, epsVec π σ γ k ^ 2 := by
  obtain ⟨k, hk⟩ := h.exists_pos
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨k, mem_univ _, pow_pos (h.epsVec_pos hγ hk) 2⟩

/-- `σᵀε(γ) > 0` for `γ > 0`. -/
theorem Admissible.dot_eps_pos (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) :
    0 < dotR σ (epsVec π σ γ) := by
  obtain ⟨k, hk⟩ := h.exists_pos
  exact sum_pos' (fun j _ => mul_nonneg (h.2.1 j).le (h.epsVec_nonneg hγ.le j))
    ⟨k, mem_univ _, mul_pos (h.2.1 k) (h.epsVec_pos hγ hk)⟩

theorem pOf_eq (γ : ℝ) :
    pOf π σ γ = dotR σ (epsVec π σ γ) ^ 2 / ∑ k, epsVec π σ γ k ^ 2 := by
  rw [pOf, div_pow, norm2_sq]

/-- `p(γ)‖ε(γ)‖² = (σᵀε(γ))²`. -/
theorem Admissible.pOf_mul (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) :
    pOf π σ γ * ∑ k, epsVec π σ γ k ^ 2 = dotR σ (epsVec π σ γ) ^ 2 := by
  rw [pOf_eq, div_mul_cancel₀ _ (h.sum_sq_eps_pos hγ).ne']

theorem Admissible.pMax_pos (h : Admissible π σ) : 0 < pMax π σ := by
  obtain ⟨k, hk⟩ := h.exists_pos
  refine sum_pos' (fun j _ => ?_) ⟨k, mem_univ _, ?_⟩
  · split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  · simp only [hk, ite_true]
    exact pow_pos (h.2.1 k) 2

/-- `p(γ) ≤ p_max` for `γ > 0` (Cauchy–Schwarz on the support of `π`). -/
theorem Admissible.pOf_le_pMax (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) :
    pOf π σ γ ≤ pMax π σ := by
  rw [pOf_eq, div_le_iff₀ (h.sum_sq_eps_pos hγ)]
  have hs : dotR σ (epsVec π σ γ) =
      ∑ k, (if 0 < π k then σ k else 0) * epsVec π σ γ k := by
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [h.epsVec_eq_zero hγ.le hk, mul_zero, zero_mul]
  have hP : pMax π σ = ∑ k, (if 0 < π k then σ k else 0) ^ 2 := by
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hs, hP]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem Admissible.pOf_gammaMin (h : Admissible π σ) : pOf π σ (gammaMin π σ) = pMax π σ := by
  set g := gammaMin π σ
  have hg := h.gammaMin_pos
  have hs : dotR σ (epsVec π σ g) = g * pMax π σ := by
    rw [dotR, pMax, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [h.epsVec_gammaMin k]
    split_ifs <;> ring
  have hN : ∑ k, epsVec π σ g k ^ 2 = g ^ 2 * pMax π σ := by
    rw [pMax, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [h.epsVec_gammaMin k]
    split_ifs <;> ring
  rw [pOf_eq, hs, hN]
  have := h.pMax_pos
  have hg' : g ≠ 0 := ne_of_gt hg
  field_simp

theorem Admissible.pOf_gammaMax (h : Admissible π σ) : pOf π σ (gammaMax π σ) = pMin π σ := by
  rw [pOf, h.epsVec_of_le le_rfl, h.2.2.1, div_one, pMin]

/-! ## Weak duality (Lemma 1, Appendix A) -/

section WD

variable {ι : Type*} [Fintype ι]

/-- The rows vanish off the support of `π`. -/
theorem Admissible.row_eq_zero (h : Admissible π σ) (b : ι → Fin n → ℝ)
    (hdiag : ∀ k, ∑ i, b i k ^ 2 ≤ π k ^ 2) {k : Fin n} (hk : ¬ 0 < π k) (i : ι) : b i k = 0 := by
  have h0 : ∑ i, b i k ^ 2 = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => sq_nonneg _)
    simpa [h.pi_eq_zero hk] using hdiag k
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i k)).1 h0 i (mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- Cauchy–Schwarz in Sedrakyan's form on the support of `π` (ORR13 p. 19):
`(σᵀv)² ≤ σᵀε · ∑_{π_k > 0} σ_k v_k²/ε_k` for `v` supported on the support of `π`. -/
theorem Admissible.cs_eps (h : Admissible π σ) {γ : ℝ} (hγ : 0 < γ) (v : Fin n → ℝ)
    (hv : ∀ k, ¬ 0 < π k → v k = 0) :
    (∑ k, σ k * v k) ^ 2 ≤
      dotR σ (epsVec π σ γ) * ∑ k ∈ univ.filter (fun k => 0 < π k),
        σ k * v k ^ 2 / epsVec π σ γ k := by
  set F := univ.filter (fun k : Fin n => 0 < π k)
  set ε := epsVec π σ γ with hε
  have hε0 : ∀ k, ¬ 0 < π k → ε k = 0 := fun k hk => h.epsVec_eq_zero hγ.le hk
  have hF : ∀ k ∈ F, 0 < σ k * ε k := fun k hk =>
    mul_pos (h.2.1 k) (h.epsVec_pos hγ (mem_filter.1 hk).2)
  have h1 : ∑ k, σ k * v k = ∑ k ∈ F, σ k * v k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [hv k hk, mul_zero]
  have h2 : dotR σ ε = ∑ k ∈ F, σ k * ε k := by
    rw [dotR, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · rw [hε0 k hk, mul_zero]
  have h3 : ∑ k ∈ F, σ k * v k ^ 2 / ε k = ∑ k ∈ F, (σ k * v k) ^ 2 / (σ k * ε k) := by
    refine sum_congr rfl fun k hk => ?_
    have := (h.2.1 k).ne'
    have := (h.epsVec_pos hγ (mem_filter.1 hk).2).ne'
    field_simp
  have hpos : 0 < ∑ k ∈ F, σ k * ε k := by
    obtain ⟨k, hk⟩ := h.exists_pos
    exact sum_pos (fun j hj => hF j hj) ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
  have := sq_sum_div_le_sum_sq_div F (fun k => σ k * v k) hF
  rw [div_le_iff₀ hpos] at this
  rw [h1, h2, h3]
  linarith [this]

/-- Weak duality for `γ > γ_min`, by Appendix A's dual certificate. -/
theorem Admissible.wd_gt (h : Admissible π σ) {γ : ℝ} (hγ : gammaMin π σ < γ)
    (b : ι → Fin n → ℝ) (hdiag : ∀ k, ∑ i, b i k ^ 2 ≤ π k ^ 2)
    (hcone : pOf π σ γ * ∑ i, ∑ k, b i k ^ 2 ≤ ∑ i, (∑ k, σ k * b i k) ^ 2) :
    ∑ i, ∑ k, b i k ^ 2 ≤ ∑ k, epsVec π σ γ k ^ 2 := by
  have hγ0 : 0 < γ := h.gammaMin_pos.trans hγ
  set ε := epsVec π σ γ with hε
  set N := ∑ k, ε k ^ 2 with hN
  set s := dotR σ ε with hs
  set p := pOf π σ γ with hp
  set F := univ.filter (fun k : Fin n => 0 < π k) with hF
  have hε0 : ∀ k, ¬ 0 < π k → ε k = 0 := fun k hk => h.epsVec_eq_zero hγ0.le hk
  have hN0 : 0 < N := h.sum_sq_eps_pos hγ0
  have hs0 : 0 < s := h.dot_eps_pos hγ0
  have hpN : p = s ^ 2 / N := pOf_eq γ
  have htot : ∑ i, ∑ k, b i k ^ 2 ≤ 1 := by
    rw [sum_comm, ← h.sum_sq_pi]
    exact sum_le_sum fun k _ => hdiag k
  have hN1 : N ≤ 1 := by
    rw [hN, ← h.sum_sq_pi]
    exact sum_le_sum fun k _ => h.epsVec_sq_le hγ0.le k
  rcases hN1.lt_or_eq with hN1 | hN1
  swap
  · rw [hN1]; exact htot
  -- `D = γσᵀε − ‖ε‖² > 0`
  have hD : 0 < γ * s - N := by
    have hDsum : γ * s - N = ∑ k, ε k * (γ * σ k - ε k) := by
      rw [hs, dotR, hN, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [hDsum]
    obtain ⟨k, hk, hk'⟩ := h.exists_gammaMin
    have hlt : π k < γ * σ k := by
      rw [← hk', div_lt_iff₀ (h.2.1 k)] at hγ
      exact hγ
    have hek : ε k = π k := min_eq_left hlt.le
    refine sum_pos' (fun j _ => mul_nonneg (h.epsVec_nonneg hγ0.le j)
      (sub_nonneg.2 (epsVec_le_mul γ j))) ⟨k, mem_univ _, ?_⟩
    rw [hek]
    exact mul_pos hk (sub_pos.2 hlt)
  set D := γ * s - N with hDdef
  set μ := N * γ / (s * D) with hμ
  have hμ0 : 0 ≤ μ := div_nonneg (mul_nonneg hN0.le hγ0.le) (mul_pos hs0 hD).le
  -- the dual weights
  set lam : Fin n → ℝ := fun k => if 0 < π k then μ * (s * σ k / ε k - p) + 1 else 0 with hlam
  have hD0 : D ≠ 0 := hD.ne'
  have hN0' : N ≠ 0 := hN0.ne'
  have hs0' : s ≠ 0 := hs0.ne'
  have hγ0' : γ ≠ 0 := hγ0.ne'
  have hμp : μ * (s / γ - p) = -1 := by
    rw [hμ, hpN]
    field_simp
    rw [hDdef]
    ring
  have hlam0 : ∀ k, 0 ≤ lam k := by
    intro k
    simp only [hlam]
    split_ifs with hk
    · have hek := h.epsVec_pos hγ0 hk
      have h1 : s / γ ≤ s * σ k / ε k := by
        rw [div_le_div_iff₀ hγ0 hek]
        have := epsVec_le_mul (π := π) (σ := σ) γ k
        nlinarith
      have h2 : μ * (s / γ - p) ≤ μ * (s * σ k / ε k - p) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ0
      linarith
    · exact le_rfl
  -- (27): `∑ σ_kπ_k²/ε_k = σᵀε + (1 − ‖ε‖²)/γ`
  have h27 : ∑ k ∈ F, σ k * π k ^ 2 / ε k = s + (1 - N) / γ := by
    have hterm : ∀ k ∈ F, σ k * π k ^ 2 / ε k = σ k * ε k + (π k ^ 2 - ε k ^ 2) / γ := by
      intro k hk
      have hk' := (mem_filter.1 hk).2
      have hek := h.epsVec_pos hγ0 hk'
      have hσ := h.2.1 k
      rcases le_total (π k) (γ * σ k) with hle | hle
      · have : ε k = π k := min_eq_left hle
        rw [this]
        field_simp
        ring
      · have : ε k = γ * σ k := min_eq_right hle
        rw [this]
        field_simp
        ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_div, sum_sub_distrib]
    have hsF : ∑ k ∈ F, σ k * ε k = s := by
      rw [hs, dotR, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [hε0 k hk, mul_zero]
    have hπF : ∑ k ∈ F, π k ^ 2 = 1 := by
      rw [← h.sum_sq_pi, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [h.pi_eq_zero hk]; ring
    have hεF : ∑ k ∈ F, ε k ^ 2 = N := by
      rw [hN, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [hε0 k hk]; ring
    rw [hsF, hπF, hεF]
  -- the dual objective equals `‖ε‖²`
  have hobj : ∑ k, lam k * π k ^ 2 = N := by
    have h1 : ∑ k, lam k * π k ^ 2 =
        μ * s * ∑ k ∈ F, σ k * π k ^ 2 / ε k - μ * p * ∑ k ∈ F, π k ^ 2 + ∑ k ∈ F, π k ^ 2 := by
      have e1 : μ * s * ∑ k ∈ F, σ k * π k ^ 2 / ε k - μ * p * ∑ k ∈ F, π k ^ 2 +
          ∑ k ∈ F, π k ^ 2 =
          ∑ k ∈ F, (μ * s * (σ k * π k ^ 2 / ε k) - μ * p * π k ^ 2 + π k ^ 2) := by
        rw [sum_add_distrib, sum_sub_distrib, mul_sum, mul_sum]
      rw [e1, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp only [hlam]
      split_ifs with hk
      · ring
      · rw [h.pi_eq_zero hk]; ring
    have hπF : ∑ k ∈ F, π k ^ 2 = 1 := by
      rw [← h.sum_sq_pi, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rfl
      · rw [h.pi_eq_zero hk]; ring
    rw [h1, h27, hπF, hμ, hpN]
    field_simp
    rw [hDdef]
    ring
  -- the inequality for one row
  have hrow : ∀ i, ∑ k, b i k ^ 2 ≤
      ∑ k, lam k * b i k ^ 2 + μ * (p * ∑ k, b i k ^ 2 - (∑ k, σ k * b i k) ^ 2) := by
    intro i
    have hv : ∀ k, ¬ 0 < π k → b i k = 0 := fun k hk => h.row_eq_zero b hdiag hk i
    have hcs := h.cs_eps hγ0 (b i) hv
    have hsplit : ∑ k, lam k * b i k ^ 2 + μ * p * ∑ k, b i k ^ 2 - ∑ k, b i k ^ 2 =
        μ * s * ∑ k ∈ F, σ k * b i k ^ 2 / ε k := by
      have e1 : ∑ k, lam k * b i k ^ 2 + μ * p * ∑ k, b i k ^ 2 - ∑ k, b i k ^ 2 =
          ∑ k, (lam k * b i k ^ 2 + μ * p * b i k ^ 2 - b i k ^ 2) := by
        rw [sum_sub_distrib, sum_add_distrib, mul_sum]
      rw [e1, mul_sum, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp only [hlam]
      split_ifs with hk
      · ring
      · rw [hv k hk]; ring
    have : μ * (∑ k, σ k * b i k) ^ 2 ≤ μ * s * ∑ k ∈ F, σ k * b i k ^ 2 / ε k := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs hμ0
    nlinarith [this, hsplit]
  -- sum the rows
  calc ∑ i, ∑ k, b i k ^ 2
      ≤ ∑ i, (∑ k, lam k * b i k ^ 2 + μ * (p * ∑ k, b i k ^ 2 - (∑ k, σ k * b i k) ^ 2)) :=
        sum_le_sum fun i _ => hrow i
    _ = ∑ k, lam k * ∑ i, b i k ^ 2 +
          μ * (p * ∑ i, ∑ k, b i k ^ 2 - ∑ i, (∑ k, σ k * b i k) ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ k, lam k * π k ^ 2 + μ * 0 := by
        refine add_le_add (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdiag k) (hlam0 k)) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hμ0
    _ = N := by rw [hobj, mul_zero, add_zero]

/-- **Weak duality** for every `γ ≥ γ_min` (at `γ_min` as the limit of `γ' ↓ γ_min`). -/
theorem Admissible.wd (h : Admissible π σ) {γ : ℝ} (hγ : gammaMin π σ ≤ γ)
    (b : ι → Fin n → ℝ) (hdiag : ∀ k, ∑ i, b i k ^ 2 ≤ π k ^ 2)
    (hcone : pOf π σ γ * ∑ i, ∑ k, b i k ^ 2 ≤ ∑ i, (∑ k, σ k * b i k) ^ 2) :
    ∑ i, ∑ k, b i k ^ 2 ≤ ∑ k, epsVec π σ γ k ^ 2 := by
  rcases hγ.lt_or_eq with hγ | hγ
  · exact h.wd_gt hγ b hdiag hcone
  subst hγ
  have hb0 : 0 ≤ ∑ i, ∑ k, b i k ^ 2 := sum_nonneg fun i _ => sum_nonneg fun k _ => sq_nonneg _
  have key : ∀ γ' ∈ Set.Ioi (gammaMin π σ),
      ∑ i, ∑ k, b i k ^ 2 ≤ ∑ k, epsVec π σ γ' k ^ 2 := by
    intro γ' hγ'
    refine h.wd_gt hγ' b hdiag (le_trans ?_ hcone)
    rw [h.pOf_gammaMin]
    exact mul_le_mul_of_nonneg_right (h.pOf_le_pMax (h.gammaMin_pos.trans hγ')) hb0
  have hc : Continuous fun γ' : ℝ => ∑ k, epsVec π σ γ' k ^ 2 := by
    unfold epsVec
    fun_prop
  exact ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall key)

end WD

/-! ## Lemma 1 -/

open scoped MatrixOrder in
/-- A real PSD matrix is `BᵀB`. -/
theorem exists_eq_star_mul_self {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, M = star B * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg

theorem star_mul_self_apply {ι : Type*} [Fintype ι] (B : Matrix ι (Fin n) ℝ) (j k : Fin n) :
    (B.conjTranspose * B) j k = ∑ i, B i j * B i k := by
  simp [Matrix.mul_apply]

theorem trace_star_mul_self {ι : Type*} [Fintype ι] (B : Matrix ι (Fin n) ℝ) :
    (B.conjTranspose * B).trace = ∑ i, ∑ k, B i k ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, star_mul_self_apply, sq]
  exact sum_comm

theorem trace_cone_eq {ι : Type*} [Fintype ι] (B : Matrix ι (Fin n) ℝ) (p : ℝ) :
    ((Matrix.vecMulVec σ σ - p • (1 : Matrix (Fin n) (Fin n) ℝ)) * (B.conjTranspose * B)).trace =
      ∑ i, (∑ k, σ k * B i k) ^ 2 - p * ∑ i, ∑ k, B i k ^ 2 := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, trace_star_mul_self]
  congr 1
  have e : ∀ x, (Matrix.vecMulVec σ σ * (B.conjTranspose * B)) x x =
      ∑ i, σ x * B i x * ∑ j, σ j * B i j := by
    intro x
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, star_trivial,
      mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [Matrix.trace, Matrix.diag, e, sq]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]

/-- **ORR13 Lemma 1.** -/
theorem lemma1 : Lemma1 := by
  intro n π σ p ε h _ _ hw
  obtain ⟨γ, h1, -, hp, rfl⟩ := hw
  have hγ0 : 0 < γ := h.gammaMin_pos.trans_le h1
  set ε := epsVec π σ γ with hε
  set B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ k => ε k with hB
  have hBB : B.conjTranspose * B = Matrix.vecMulVec ε ε := by
    ext j k
    rw [star_mul_self_apply]
    simp [hB, Matrix.vecMulVec_apply]
  have htr : (Matrix.vecMulVec ε ε).trace = norm2 ε ^ 2 := by
    rw [← hBB, trace_star_mul_self, norm2_sq]
    simp [hB]
  refine ⟨⟨?_, fun k => ?_, ?_⟩, htr, ?_⟩
  · simpa using Matrix.posSemidef_vecMulVec_self_star ε
  · simpa [Matrix.vecMulVec_apply, sq] using h.epsVec_sq_le hγ0.le k
  · rw [← hBB, trace_cone_eq]
    have hpm : p * ∑ k, ε k ^ 2 = dotR σ ε ^ 2 := by rw [← hp]; exact h.pOf_mul hγ0
    simp only [hB, Matrix.of_apply, Fintype.univ_unit, sum_singleton]
    rw [hpm, dotR, sub_self]
  · rintro M ⟨hM, hdiag, hcone⟩
    obtain ⟨C, rfl⟩ := exists_eq_star_mul_self hM
    rw [Matrix.star_eq_conjTranspose] at hdiag hcone ⊢
    rw [trace_star_mul_self, norm2_sq]
    refine h.wd h1 (fun i k => C i k) (fun k => ?_) ?_
    · have := hdiag k
      rw [star_mul_self_apply] at this
      simpa [sq] using this
    · rw [trace_cone_eq] at hcone
      rw [hp]
      linarith

/-! ## Definition 5 is well defined -/

theorem Admissible.sum_sq_eps_lt (h : Admissible π σ) {γ₁ γ₂ : ℝ} (h0 : 0 ≤ γ₁) (h12 : γ₁ < γ₂)
    (h2 : γ₂ ≤ gammaMax π σ) :
    ∑ k, epsVec π σ γ₁ k ^ 2 < ∑ k, epsVec π σ γ₂ k ^ 2 := by
  obtain ⟨k, hk⟩ := h.exists_gammaMax
  refine sum_lt_sum (fun j _ => ?_) ⟨k, mem_univ _, ?_⟩
  · exact pow_le_pow_left₀ (h.epsVec_nonneg h0 j)
      (min_le_min le_rfl (mul_le_mul_of_nonneg_right h12.le (h.2.1 j).le)) 2
  · have hσ := h.2.1 k
    have hπk : γ₂ * σ k ≤ π k := by
      rw [← hk, le_div_iff₀ hσ] at h2
      exact h2
    have e1 : epsVec π σ γ₁ k = γ₁ * σ k :=
      min_eq_right ((mul_le_mul_of_nonneg_right h12.le hσ.le).trans hπk)
    have e2 : epsVec π σ γ₂ k = γ₂ * σ k := min_eq_right hπk
    rw [e1, e2]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right h12 hσ) (mul_nonneg h0 hσ.le) two_ne_zero

/-- `p(γ)` strictly decreases on `[γ_min, γ_max]` (ORR13 p. 5: "`p(γ)` is monotonically decreasing
with `γ`"); from the weak-duality bound applied to the single row `ε(γ₂)`. -/
theorem Admissible.pOf_strictAnti (h : Admissible π σ) {γ₁ γ₂ : ℝ} (h1 : gammaMin π σ ≤ γ₁)
    (h12 : γ₁ < γ₂) (h2 : γ₂ ≤ gammaMax π σ) : pOf π σ γ₂ < pOf π σ γ₁ := by
  have hγ1 : 0 < γ₁ := h.gammaMin_pos.trans_le h1
  have hγ2 : 0 < γ₂ := hγ1.trans h12
  by_contra hc
  rw [not_lt] at hc
  have hw := h.wd h1 (fun (_ : Unit) => epsVec π σ γ₂)
    (fun k => by simpa using h.epsVec_sq_le hγ2.le k) (by
      simp only [Fintype.univ_unit, sum_singleton]
      show _ ≤ dotR σ (epsVec π σ γ₂) ^ 2
      rw [← h.pOf_mul hγ2]
      exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun k _ => sq_nonneg _))
  simp only [Fintype.univ_unit, sum_singleton] at hw
  exact absurd hw (not_le.2 (h.sum_sq_eps_lt hγ1.le h12 h2))

theorem Admissible.continuousOn_pOf (h : Admissible π σ) :
    ContinuousOn (pOf π σ) (Set.Icc (gammaMin π σ) (gammaMax π σ)) := by
  have hN : ∀ γ ∈ Set.Icc (gammaMin π σ) (gammaMax π σ), norm2 (epsVec π σ γ) ≠ 0 := by
    intro γ hγ h0
    have := h.sum_sq_eps_pos (h.gammaMin_pos.trans_le hγ.1)
    rw [← norm2_sq, h0] at this
    simp at this
  have c1 : Continuous fun γ => dotR σ (epsVec π σ γ) := by
    unfold dotR epsVec
    fun_prop
  have c2 : Continuous fun γ => norm2 (epsVec π σ γ) := by
    unfold norm2 epsVec
    fun_prop
  exact (c1.continuousOn.div c2.continuousOn hN).pow 2

/-- **Definition 5 is well defined.** -/
theorem waterFill : WaterFill := by
  intro n π σ p h hp1 hp2
  have hmem : p ∈ Set.Icc (pOf π σ (gammaMax π σ)) (pOf π σ (gammaMin π σ)) := by
    rw [h.pOf_gammaMax, h.pOf_gammaMin]
    exact ⟨hp1, hp2⟩
  obtain ⟨γ, hγ, hpγ⟩ := intermediate_value_Icc' h.gammaMin_le_gammaMax h.continuousOn_pOf hmem
  refine ⟨epsVec π σ γ, ⟨γ, hγ.1, hγ.2, hpγ, rfl⟩, ?_⟩
  rintro ε ⟨γ', h1', h2', hp', rfl⟩
  rcases lt_trichotomy γ γ' with hlt | heq | hgt
  · exact absurd (hp'.trans hpγ.symm) (h.pOf_strictAnti hγ.1 hlt h2').ne
  · rw [heq]
  · exact absurd (hpγ.trans hp'.symm) (h.pOf_strictAnti h1' hgt hγ.2).ne

end

end QCertBench.QREJSAMP
