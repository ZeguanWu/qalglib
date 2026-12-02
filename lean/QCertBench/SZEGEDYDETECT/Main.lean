import QCertBench.SZEGEDYDETECT.Program

/-!
# SZEGEDYDETECT: Sze04 Theorem 2 (main theorem)

* `G = ∅`: `ν = μ`, so `ν^K u = u` (Lemma 1), and output 0 has probability 1 for every `K`.
* `|G| ≥ εn` (R16, issue SZD-2): if `|G|/n ≥ 1/16`, the measured `i` is marked with probability at least
  `|G|/(2n) ≥ 1/32` for every `K`. Otherwise, for each `K` with `amp_K ≤ 3` (at least a sixth of them,
  Lemma 3), `b = 1` has probability `‖u − ν^K u‖²/4 ≥ 1/32`. Either way the average is at least
  `1/192 ≥ 1/1000`.
-/

namespace QCertBench.SZEGEDYDETECT

open scoped InnerProductSpace
open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

universe u

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma startVec_apply (P : Matrix X X ℝ) (x : X × X) :
    startVec P x = (Real.sqrt (P x.1 x.2 / Fintype.card X) : ℂ) := by
  have h : startVec P = ∑ y : X × X,
      (Real.sqrt (P y.1 y.2 / Fintype.card X) : ℂ) • EuclideanSpace.single y (1 : ℂ) := by
    rw [startVec, Fintype.sum_prod_type]
  rw [h, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- `∑_{x.1 ∈ G} |u_x|² = |G|/n`. -/
lemma sum_marked_startVec [Nonempty X] {P : Matrix X X ℝ} (hP : P ∈ rowStochastic ℝ X)
    (G : Finset X) :
    ∑ x : X × X, (if x.1 ∈ G then 1 else 0) * ‖startVec P x‖ ^ 2 =
      (G.card : ℝ) / Fintype.card X := by
  obtain ⟨h0, h1⟩ := mem_rowStochastic_iff_sum.1 hP
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hx : ∀ x : X × X, ‖startVec P x‖ ^ 2 = P x.1 x.2 / Fintype.card X := fun x => by
    rw [startVec_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (h0 _ _) hn.le)]
  simp_rw [hx]
  rw [Fintype.sum_prod_type]
  simp only
  have : ∀ a : X, ∑ b, (if a ∈ G then (1 : ℝ) else 0) * (P a b / Fintype.card X) =
      (if a ∈ G then 1 else 0) / Fintype.card X := fun a => by
    rw [← Finset.mul_sum, ← Finset.sum_div, h1 a]
    ring
  simp_rw [this]
  rw [← Finset.sum_div, Finset.sum_boole]
  simp

/-- Coordinatewise parallelogram law. -/
lemma half_parallelogram (a b : ℂ) :
    ‖(1 / 2 : ℂ) * (a + b)‖ ^ 2 + ‖(1 / 2 : ℂ) * (a - b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h := parallelogram_law_with_norm ℂ a b
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

section Theorem

variable [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X} {q : ℕ}
  {enc : X × X ↪ Qubits q} {U : Op q}

/-- The two lower bounds on one run's output-1 probability. -/
theorem runProb_true_ge (hP : P ∈ rowStochastic ℝ X) (hU : IsWalkBox P G enc U) (K : ℕ) :
    (G.card : ℝ) / Fintype.card X / 2 ≤ runProb K enc G U (startVec P) true ∧
      ‖startVec P - (nu P G ^ K) (startVec P)‖ ^ 2 / 4 ≤ runProb K enc G U (startVec P) true := by
  set v := startVec P
  rw [(runProb_eq enc hU v K).1]
  set w := (nu P G ^ K) v with hwdef
  have hα : ∀ x, ((1 / 2 : ℂ) • (v + w)) x = (1 / 2 : ℂ) * (v x + w x) := fun x => by
    rw [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  have hβ : ∀ x, ((1 / 2 : ℂ) • (v - w)) x = (1 / 2 : ℂ) * (v x - w x) := fun x => by
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  simp_rw [hα, hβ]
  have hnn : 0 ≤ ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖(1 / 2 : ℂ) * (v x + w x)‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  constructor
  · -- `∑ |β_x|² + ∑_{x.1 ∈ G} |α_x|² ≥ ∑_{x.1 ∈ G} (|β_x|² + |α_x|²) ≥ ½ ∑_{x.1 ∈ G} |u_x|²`
    have h1 : ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖(1 / 2 : ℂ) * (v x - w x)‖ ^ 2 ≤
        ∑ x : X × X, ‖(1 / 2 : ℂ) * (v x - w x)‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => by
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]; exact sq_nonneg _
    have h2 : ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖v x‖ ^ 2 / 2 ≤
        ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖(1 / 2 : ℂ) * (v x - w x)‖ ^ 2 +
          ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖(1 / 2 : ℂ) * (v x + w x)‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := half_parallelogram (v x) (w x)
      split_ifs
      · nlinarith [sq_nonneg ‖w x‖]
      · simp
    have h3 : ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖v x‖ ^ 2 =
        (G.card : ℝ) / Fintype.card X := sum_marked_startVec hP G
    have h4 : ∑ x : X × X, (if x.1 ∈ G then (1 : ℝ) else 0) * ‖v x‖ ^ 2 / 2 =
        (G.card : ℝ) / Fintype.card X / 2 := by
      rw [← Finset.sum_div, h3]
    linarith
  · have h1 : ‖v - w‖ ^ 2 / 4 = ∑ x : X × X, ‖(1 / 2 : ℂ) * (v x - w x)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [norm_mul, mul_pow, PiLp.sub_apply]
      norm_num
      ring
    linarith

/-- For `amp_K ≤ 3` and `|G|/n < 1/16`: `‖u − ν^K u‖² ≥ 1/8` (R16). -/
theorem diff_bound (h : DetectHyps P δ ε) (K : ℕ) (hamp : amp P G K ≤ 3)
    (ht : (G.card : ℝ) / Fintype.card X < 1 / 16) :
    1 / 8 ≤ ‖startVec P - (nu P G ^ K) (startVec P)‖ ^ 2 := by
  have hP := h.stochastic
  set u := startVec P
  set u' := startVecOff P G
  set w := u - u' with hw
  have hu : u = u' + w := by rw [hw]; abel
  have ht0 : 0 ≤ (G.card : ℝ) / Fintype.card X := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpar := parallelogram_law_with_norm ℂ u' ((nu P G ^ K) u')
  rw [norm_nu_pow hP] at hpar
  have hu'2 := norm_sq_startVecOff hP G
  have hw2 : ‖w‖ ^ 2 = (G.card : ℝ) / Fintype.card X := norm_sq_startVec_sub hP G
  set A := ‖u' - (nu P G ^ K) u'‖ with hA
  set D := ‖w - (nu P G ^ K) w‖ with hD
  have hA2 : 3 / 4 < A ^ 2 := by
    have : amp P G K = ‖u' + (nu P G ^ K) u'‖ ^ 2 := rfl
    nlinarith
  have hD2 : D ≤ 2 * ‖w‖ := by
    calc D ≤ ‖w‖ + ‖(nu P G ^ K) w‖ := norm_sub_le _ _
      _ = 2 * ‖w‖ := by rw [norm_nu_pow hP]; ring
  have hwle : ‖w‖ < 1 / 4 := by
    have : ‖w‖ ^ 2 < (1 / 4) ^ 2 := by rw [hw2]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 this
  have hsplit : u - (nu P G ^ K) u = (u' - (nu P G ^ K) u') + (w - (nu P G ^ K) w) := by
    conv_lhs => rw [hu]
    rw [map_add]
    abel
  have hE : A - D ≤ ‖u - (nu P G ^ K) u‖ := by
    rw [hsplit]
    have := norm_sub_le (u' - (nu P G ^ K) u' + (w - (nu P G ^ K) w)) (w - (nu P G ^ K) w)
    rw [add_sub_cancel_right] at this
    linarith
  have hA0 : 0 ≤ A := norm_nonneg _
  have hA86 : (86 : ℝ) / 100 < A := by nlinarith
  have hE36 : (36 : ℝ) / 100 < ‖u - (nu P G ^ K) u‖ := by linarith
  nlinarith

/-- **Sze04 Theorem 2.** -/
theorem theorem2 : Theorem2.{u} := by
  intro X _ _ _ P δ ε h q enc
  have hP := h.stochastic
  have hpos : 0 < δ * ε := mul_pos h.δ_pos h.ε_pos
  obtain ⟨hN1, hNle, -⟩ := kMax_facts hpos (δε_le_one h)
  have hNpos : (0 : ℝ) < kMax δ ε := by exact_mod_cast hN1
  refine ⟨hN1, fun K hK => ?_, fun G U hU => ⟨fun hG0 => ?_, fun hG => ?_⟩⟩
  · rw [(walkSteps q K).1]
    exact (Nat.cast_le.2 (Finset.mem_Icc.1 hK).2).trans hNle
  · -- no marked state
    subst hG0
    have hnu : nu P ∅ = mu P := by rw [nu, mu, absorb_empty]
    have hK : ∀ K, runProb K enc ∅ U (startVec P) false = 1 := by
      intro K
      rw [(runProb_eq enc hU (startVec P) K).2, hnu, mu_pow_startVec hP h.symmetric]
      have : (1 / 2 : ℂ) • (startVec P + startVec P) = startVec P := by module
      rw [this]
      simp only [Finset.notMem_empty, ite_false, one_mul]
      rw [← EuclideanSpace.norm_sq_eq, norm_startVec hP, one_pow]
    rw [detectProb, Finset.sum_congr rfl fun K _ => hK K, Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul, mul_one]
    simp only [add_tsub_cancel_right]
    exact div_self hNpos.ne'
  · -- `|G| ≥ εn`
    set N := kMax δ ε with hN
    set S := Finset.Icc 1 N with hS
    have hcard : (S.card : ℝ) = N := by rw [hS, Nat.card_Icc]; norm_num
    have hnn : ∀ K, 0 ≤ runProb K enc G U (startVec P) true := fun K =>
      (div_nonneg (sq_nonneg _) (by norm_num)).trans (runProb_true_ge hP hU K).2
    rw [detectProb, le_div_iff₀ hNpos]
    by_cases ht : 1 / 16 ≤ (G.card : ℝ) / Fintype.card X
    · have hK : ∀ K ∈ S, (1 / 32 : ℝ) ≤ runProb K enc G U (startVec P) true := fun K _ => by
        have := (runProb_true_ge hP hU K).1
        linarith
      have := Finset.card_nsmul_le_sum S _ (1 / 32 : ℝ) hK
      rw [nsmul_eq_mul, hcard] at this
      linarith
    · rw [not_le] at ht
      set good := S.filter fun K => amp P G K ≤ 3 with hgood
      have h3 := lemma3 X P δ ε G h hG
      rw [le_div_iff₀ hNpos] at h3
      have hgood_ge : ∀ K ∈ good, (1 / 32 : ℝ) ≤ runProb K enc G U (startVec P) true := by
        intro K hK
        have hamp := (Finset.mem_filter.1 hK).2
        have h1 := diff_bound h K hamp ht
        have h2 := (runProb_true_ge hP hU K).2
        linarith
      have h4 := Finset.card_nsmul_le_sum good _ (1 / 32 : ℝ) hgood_ge
      have h5 : ∑ K ∈ good, runProb K enc G U (startVec P) true ≤
          ∑ K ∈ S, runProb K enc G U (startVec P) true :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun K _ _ => hnn K
      rw [nsmul_eq_mul] at h4
      have : ((good.card : ℕ) : ℝ) = ((S.filter fun K => amp P G K ≤ 3).card : ℝ) := rfl
      nlinarith

end Theorem

/-- **The statement of item SZEGEDYDETECT.** -/
theorem statement : Statement.{u} :=
  ⟨theorem2, lemma1, lemma2, lemma3, absorbingChain, finalState, walkSteps⟩

end

end QCertBench.SZEGEDYDETECT
