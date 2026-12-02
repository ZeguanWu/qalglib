import QCertBench.SZEGEDYDETECT.Walk

/-!
# SZEGEDYDETECT: Lemma 2

* `Pm_contract`: `‖X̂ d‖² ≤ (1 − δε)‖d‖²` for every real `d`, from MARKOV's `absorbing_bound` (the
  step of Sze04's proof of Lemma 2, through MARKOV's `contract`) with the uniform distribution.
* `lemma2`: every complex eigenvalue `z` of `P₁` has `|z|² ≤ 1 − δε`, so `|z| ≤ 1 − δε/2`.
-/

namespace QCertBench.SZEGEDYDETECT

open Matrix

noncomputable section

universe u

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `d` with the coordinates of `G` set to `0`. -/
def maskR (G : Finset X) (d : X → ℝ) : X → ℝ :=
  fun i => if i ∈ G then 0 else d i

lemma Pm_mulVec_eq (P : Matrix X X ℝ) (G : Finset X) (d : X → ℝ) (x : X) :
    (Pm P G *ᵥ d) x = if x ∈ G then 0 else (P *ᵥ maskR G d) x := by
  simp only [Pm, mulVec, dotProduct, Matrix.of_apply, maskR]
  by_cases hx : x ∈ G
  · simp [hx]
  · simp only [hx, ite_false, false_or]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ G <;> simp [hy]

lemma one_sub_nonneg {P : Matrix X X ℝ} {δ ε : ℝ} (h : DetectHyps P δ ε) : 0 ≤ 1 - δ * ε := by
  have := mul_le_mul (Sanity.δ_le_one h) h.ε_le h.ε_pos.le zero_le_one
  linarith

/-- **The contraction**: `‖X̂ d‖² ≤ (1 − δε)‖d‖²`, for `|G| ≥ εn`. -/
theorem Pm_contract [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X}
    (h : DetectHyps P δ ε) (hG : ε * Fintype.card X ≤ G.card) (d : X → ℝ) :
    ∑ x, (Pm P G *ᵥ d) x ^ 2 ≤ (1 - δ * ε) * ∑ x, d x ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hGne : G.Nonempty := by
    rw [← Finset.card_pos]
    have := (mul_pos h.ε_pos hn).trans_le hG
    exact_mod_cast this
  have hchain : MARKOV.ChainHyps P (fun _ => 1 / (Fintype.card X : ℝ)) δ ε G :=
    ⟨h.stochastic, h.ergodic, Sanity.uniform_stationary h.stochastic h.symmetric,
      Sanity.uniform_reversible h.symmetric, h.δ_pos, h.δ_le, h.ε_pos, h.ε_le, fun _ => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hn]
        exact hG⟩
  have hb := MARKOV.Sanity.absorbing_bound hchain hGne (ψ := maskR G d)
    (fun x hx => by simp [maskR, hx])
  rw [Sanity.disc_uniform] at hb
  have h1 : ∑ x, (Pm P G *ᵥ d) x ^ 2 =
      ∑ x, (if x ∈ G then 0 else (P *ᵥ maskR G d) x) ^ 2 := by
    simp_rw [Pm_mulVec_eq]
  have h2 : ∑ x, maskR G d x ^ 2 ≤ ∑ x, d x ^ 2 :=
    Finset.sum_le_sum fun x _ => by
      by_cases hx : x ∈ G
      · simp [maskR, hx, sq_nonneg]
      · simp [maskR, hx]
  rw [h1]
  exact hb.trans (mul_le_mul_of_nonneg_left h2 (one_sub_nonneg h))

/-- A sum over `X` of a function vanishing on `G` is a sum over `[n] ∖ G`. -/
lemma sum_off {G : Finset X} {g : X → ℝ} (hg : ∀ x ∈ G, g x = 0) :
    ∑ x, g x = ∑ x : {x // x ∉ G}, g x := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∉ G)) (by simp) g, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ G
  · simp [hx, hg x hx]
  · simp [hx]

/-- **The contraction on `P₁`**. -/
theorem offBlock_contract [Nonempty X] {P : Matrix X X ℝ} {δ ε : ℝ} {G : Finset X}
    (h : DetectHyps P δ ε) (hG : ε * Fintype.card X ≤ G.card) (f : {x // x ∉ G} → ℝ) :
    ∑ x, (offBlock P G *ᵥ f) x ^ 2 ≤ (1 - δ * ε) * ∑ x, f x ^ 2 := by
  set d : X → ℝ := fun x => if hx : x ∈ G then 0 else f ⟨x, hx⟩ with hd
  have hc := Pm_contract h hG d
  have hdx : ∀ x : {x // x ∉ G}, d x.1 = f x := fun x => by simp [hd, x.2]
  have hPd : ∀ x : {x // x ∉ G}, (Pm P G *ᵥ d) x.1 = (offBlock P G *ᵥ f) x := by
    intro x
    simp only [mulVec, dotProduct]
    rw [sum_off (G := G) (g := fun y => Pm P G x.1 y * d y) (fun y hy => by simp [Pm, hy])]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Pm, offBlock, x.2, y.2, hdx]
  have hL : ∑ x, (Pm P G *ᵥ d) x ^ 2 = ∑ x, (offBlock P G *ᵥ f) x ^ 2 := by
    rw [sum_off (fun x hx => by rw [Pm_mulVec_of_mem d hx]; ring)]
    exact Finset.sum_congr rfl fun x _ => by rw [hPd]
  have hR : ∑ x, d x ^ 2 = ∑ x, f x ^ 2 := by
    rw [sum_off (G := G) (fun x hx => by simp [hd, hx])]
    exact Finset.sum_congr rfl fun x _ => by rw [hdx]
  rw [← hL, ← hR]
  exact hc

/-- **Sze04 Lemma 2**: the spectral radius of `P₁` is at most `1 − δε/2`. -/
theorem lemma2 : Lemma2.{u} := by
  intro X _ _ _ P δ ε G h hG z hz
  obtain ⟨v, hv0, hv⟩ := Sanity.exists_eigvec hz
  have hns := Sanity.normSq_le_of_real_bound (S := fun _ => True)
    (fun f _ => offBlock_contract h hG f) hv0 hv trivial trivial
  have h0 := one_sub_nonneg h
  have hz2 : ‖z‖ ^ 2 ≤ (1 - δ * ε / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (δ * ε)]
  have h1 : 0 ≤ 1 - δ * ε / 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) h1 two_ne_zero).1 hz2

end

end QCertBench.SZEGEDYDETECT
