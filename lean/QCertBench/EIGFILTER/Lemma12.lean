import QCertBench.EIGFILTER.Poly

/-!
# EIGFILTER: Lemma 12 and Lemma 2 (i)

**Lemma 12** (LT20 App. E, p. 31), the source's proof. For `ℓ ≥ 1` the points
`x_k = √(Δ² + (1 − Δ²)(1 + cos(kπ/ℓ))/2)`, `k = 0, …, ℓ`, decrease from `x_0 = 1` to `x_ℓ = Δ`, and
`Q_ℓ(±x_k) = T_ℓ(cos(kπ/ℓ)) = (−1)^k` (the source's `x_j`, indexed from the other end). If `|q| ≤ 1` on `𝒟_Δ`
and `|q(y)| > |Q_ℓ(y)|` at some `y ∉ 𝒟_Δ`, then `h = Q_ℓ − q·Q_ℓ(y)/q(y)` has the sign of `(−1)^k` at
`±x_k`, hence a zero in each `(x_{k+1}, x_k)` and each `(−x_k, −x_{k+1})`, and one at `y`: `2ℓ + 1` zeros,
degree `≤ 2ℓ`, so `h = 0`, against `h(1) > 0`. At `ℓ = 0` the claim is direct (issue EIGFILTER-4).

**Lemma 2 (i)** from Lemma 12 at `y = 0` (`ITEM.md`, D1).
-/

namespace QCertBench.EIGFILTER

open Polynomial Set

noncomputable section

/-- The extremal points `x_k = √(Δ² + (1 − Δ²)(1 + cos(kπ/ℓ))/2)`. -/
def xk (ℓ : ℕ) (Δ : ℝ) (k : ℕ) : ℝ :=
  √(Δ ^ 2 + (1 - Δ ^ 2) * (1 + Real.cos (k * Real.pi / ℓ)) / 2)

/-- A continuous function with values of opposite signs at `a ≤ b` has a zero in `(a, b)`. -/
theorem exists_root {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a * f b < 0) :
    ∃ z ∈ Ioo a b, f z = 0 := by
  rcases lt_or_ge (f a) 0 with ha | ha
  · have hb : 0 < f b := by
      by_contra hb
      exact absurd h (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.1 hb)))
    exact intermediate_value_Ioo hab hf.continuousOn ⟨ha, hb⟩
  · have hb : f b < 0 := by
      by_contra hb
      exact absurd h (not_lt.2 (mul_nonneg ha (not_lt.1 hb)))
    have ha' : 0 < f a := by
      rcases ha.lt_or_eq with ha' | ha'
      · exact ha'
      · rw [← ha', zero_mul] at h
        exact absurd h (lt_irrefl 0)
    exact intermediate_value_Ioo' hab hf.continuousOn ⟨hb, ha'⟩

section Points

variable {ℓ : ℕ} {Δ : ℝ} (hℓ : 1 ≤ ℓ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
include hΔ0 hΔ1

theorem xk_inner_nonneg (k : ℕ) :
    0 ≤ Δ ^ 2 + (1 - Δ ^ 2) * (1 + Real.cos (k * Real.pi / ℓ)) / 2 := by
  have h := one_sub_sq_pos hΔ0 hΔ1
  have hc : 0 ≤ 1 + Real.cos (k * Real.pi / ℓ) := by linarith [Real.neg_one_le_cos (k * Real.pi / ℓ)]
  positivity

theorem arg_xk (k : ℕ) :
    -1 + 2 / (1 - Δ ^ 2) * (xk ℓ Δ k ^ 2 - Δ ^ 2) = Real.cos (k * Real.pi / ℓ) := by
  have h := (one_sub_sq_pos hΔ0 hΔ1).ne'
  rw [xk, Real.sq_sqrt (xk_inner_nonneg hΔ0 hΔ1 k)]
  field_simp
  ring

include hℓ

/-- `Q_ℓ(x_k) = (−1)^k`. -/
theorem Qpoly_xk (k : ℕ) : (Qpoly ℓ Δ).eval (xk ℓ Δ k) = (-1) ^ k := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hℓ)
  rw [Qpoly_eval, arg_xk hΔ0 hΔ1, Chebyshev.T_real_cos, Int.cast_natCast,
    show (ℓ : ℝ) * (k * Real.pi / ℓ) = k * Real.pi by field_simp]
  exact Real.cos_nat_mul_pi k

/-- `x_k` is strictly decreasing on `k = 0, …, ℓ`. -/
theorem xk_lt {k k' : ℕ} (hkk : k < k') (hk' : k' ≤ ℓ) : xk ℓ Δ k' < xk ℓ Δ k := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h := one_sub_sq_pos hΔ0 hΔ1
  have hmem : ∀ j : ℕ, j ≤ ℓ → (j : ℝ) * Real.pi / ℓ ∈ Icc 0 Real.pi := fun j hj => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hℓpos]
    have : (j : ℝ) ≤ ℓ := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (k' * Real.pi / ℓ) < Real.cos (k * Real.pi / ℓ) := by
    refine Real.strictAntiOn_cos (hmem k (hkk.le.trans hk')) (hmem k' hk') ?_
    have : (k : ℝ) < k' := by exact_mod_cast hkk
    rw [div_lt_div_iff_of_pos_right hℓpos]
    nlinarith [Real.pi_pos]
  refine Real.sqrt_lt_sqrt (xk_inner_nonneg hΔ0 hΔ1 k') ?_
  nlinarith

theorem xk_le {k k' : ℕ} (hkk : k ≤ k') (hk' : k' ≤ ℓ) : xk ℓ Δ k' ≤ xk ℓ Δ k := by
  rcases hkk.lt_or_eq with h | h
  · exact (xk_lt hℓ hΔ0 hΔ1 h hk').le
  · rw [h]

omit hℓ hΔ0 hΔ1 in
theorem xk_zero : xk ℓ Δ 0 = 1 := by
  have e : Δ ^ 2 + (1 - Δ ^ 2) * (1 + Real.cos (((0 : ℕ) : ℝ) * Real.pi / ℓ)) / 2 = 1 := by
    simp
    ring
  rw [xk, e, Real.sqrt_one]

omit hΔ1 in
theorem xk_last : xk ℓ Δ ℓ = Δ := by
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hℓ)
  rw [xk, show (ℓ : ℝ) * Real.pi / ℓ = Real.pi by field_simp, Real.cos_pi]
  simp [Real.sqrt_sq hΔ0.le]

theorem xk_mem {k : ℕ} (hk : k ≤ ℓ) : xk ℓ Δ k ∈ Icc Δ 1 := by
  constructor
  · calc Δ = xk ℓ Δ ℓ := (xk_last hℓ hΔ0).symm
      _ ≤ xk ℓ Δ k := xk_le hℓ hΔ0 hΔ1 hk le_rfl
  · calc xk ℓ Δ k ≤ xk ℓ Δ 0 := xk_le hℓ hΔ0 hΔ1 (Nat.zero_le k) hk
      _ = 1 := xk_zero

/-- A zero between each pair of consecutive points, for a function with the sign of `(−1)^k` at `x_k`. -/
theorem alt_roots {f : ℝ → ℝ} (hf : Continuous f)
    (hsign : ∀ k : ℕ, k ≤ ℓ → 0 < (-1) ^ k * f (xk ℓ Δ k)) :
    ∀ k : Fin ℓ, ∃ z ∈ Ioo (xk ℓ Δ (k + 1)) (xk ℓ Δ k), f z = 0 := by
  intro k
  refine exists_root hf (xk_lt hℓ hΔ0 hΔ1 (Nat.lt_succ_self k) k.isLt).le ?_
  have h1 := hsign k k.isLt.le
  have h2 := hsign (k + 1) k.isLt
  have hs : (-1 : ℝ) ^ (k : ℕ) * (-1) ^ (k : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [pow_succ] at h2
  nlinarith [mul_pos h1 h2]

/-- Roots in the intervals `(x_{k+1}, x_k)` are strictly decreasing in `k`, so distinct. -/
theorem strictAnti_roots {r : Fin ℓ → ℝ} (hr : ∀ k : Fin ℓ, r k ∈ Ioo (xk ℓ Δ (k + 1)) (xk ℓ Δ k)) :
    StrictAnti r := by
  intro k k' hkk
  have hle : (k : ℕ) + 1 ≤ k' := hkk
  calc r k' < xk ℓ Δ k' := (hr k').2
    _ ≤ xk ℓ Δ (k + 1) := xk_le hℓ hΔ0 hΔ1 hle k'.isLt.le
    _ < r k := (hr k).1

theorem root_mem {r : Fin ℓ → ℝ} (hr : ∀ k : Fin ℓ, r k ∈ Ioo (xk ℓ Δ (k + 1)) (xk ℓ Δ k))
    (k : Fin ℓ) : r k ∈ Icc Δ 1 :=
  ⟨((xk_mem hℓ hΔ0 hΔ1 k.isLt).1).trans (hr k).1.le, (hr k).2.le.trans (xk_mem hℓ hΔ0 hΔ1 k.isLt.le).2⟩

end Points

theorem zero_notMem_setD {Δ : ℝ} (hΔ : 0 < Δ) : (0 : ℝ) ∉ setD Δ := by
  rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith

/-- **LT20 Lemma 12.** -/
theorem lemma12 : Lemma12 := by
  intro ℓ Δ hΔ0 hΔ1 p hp hbd y hy
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · -- `ℓ = 0`: `p` is a constant with `|p| ≤ 1`, and `Q_0 = 1`
    have hpc : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hp)
    have h1 := hbd Δ (Or.inr ⟨le_rfl, hΔ1.le⟩)
    rw [hpc, eval_C] at h1 ⊢
    rw [Qpoly_eval]
    simpa using h1
  by_contra hlt
  replace hlt := not_le.1 hlt
  set Q := Qpoly ℓ Δ with hQdef
  have hpy : p.eval y ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlt
    exact absurd hlt (not_lt.2 (abs_nonneg _))
  set c := Q.eval y / p.eval y with hcdef
  have hc : |c| < 1 := by
    rw [hcdef, abs_div, div_lt_one (abs_pos.2 hpy)]
    exact hlt
  set h := Q - C c * p with hhdef
  have hhy : h.eval y = 0 := by
    rw [hhdef, eval_sub, eval_mul, eval_C, hcdef, div_mul_cancel₀ _ hpy, sub_self]
  have hsmall : ∀ z ∈ setD Δ, |c * p.eval z| < 1 := fun z hz => by
    rw [abs_mul]
    calc |c| * |p.eval z| ≤ |c| * 1 := mul_le_mul_of_nonneg_left (hbd z hz) (abs_nonneg c)
      _ < 1 := by rw [mul_one]; exact hc
  have hsign1 : ∀ k : ℕ, k ≤ ℓ → 0 < (-1) ^ k * h.eval (xk ℓ Δ k) := fun k hk => by
    have hmem : xk ℓ Δ k ∈ setD Δ := Or.inr (xk_mem hℓ hΔ0 hΔ1 hk)
    have hs := hsmall _ hmem
    rw [hhdef, eval_sub, eval_mul, eval_C, hQdef, Qpoly_xk hℓ hΔ0 hΔ1, mul_sub, ← pow_add, ← two_mul,
      pow_mul]
    have hpm : (-1 : ℝ) ^ k * (c * p.eval (xk ℓ Δ k)) ≤ |c * p.eval (xk ℓ Δ k)| := by
      calc (-1 : ℝ) ^ k * (c * p.eval (xk ℓ Δ k)) ≤ |(-1 : ℝ) ^ k * (c * p.eval (xk ℓ Δ k))| := le_abs_self _
        _ = |c * p.eval (xk ℓ Δ k)| := by rw [abs_mul, abs_neg_one_pow, one_mul]
    rw [show ((-1 : ℝ) ^ 2) ^ k = 1 by norm_num]
    linarith
  have hsign2 : ∀ k : ℕ, k ≤ ℓ → 0 < (-1) ^ k * h.eval (-xk ℓ Δ k) := fun k hk => by
    have hmem : -xk ℓ Δ k ∈ setD Δ := by
      have := xk_mem hℓ hΔ0 hΔ1 hk
      exact Or.inl ⟨by linarith [this.2], by linarith [this.1]⟩
    have hs := hsmall _ hmem
    rw [hhdef, eval_sub, eval_mul, eval_C, hQdef, Qpoly_eval_neg, Qpoly_xk hℓ hΔ0 hΔ1, mul_sub,
      ← pow_add, ← two_mul, pow_mul]
    have hpm : (-1 : ℝ) ^ k * (c * p.eval (-xk ℓ Δ k)) ≤ |c * p.eval (-xk ℓ Δ k)| := by
      calc (-1 : ℝ) ^ k * (c * p.eval (-xk ℓ Δ k)) ≤ |(-1 : ℝ) ^ k * (c * p.eval (-xk ℓ Δ k))| :=
            le_abs_self _
        _ = |c * p.eval (-xk ℓ Δ k)| := by rw [abs_mul, abs_neg_one_pow, one_mul]
    rw [show ((-1 : ℝ) ^ 2) ^ k = 1 by norm_num]
    linarith
  choose z hz hz0 using alt_roots hℓ hΔ0 hΔ1 (f := fun x => h.eval x) h.continuous hsign1
  choose w hw hw0 using alt_roots hℓ hΔ0 hΔ1 (f := fun x => h.eval (-x))
    (h.continuous.comp continuous_neg) hsign2
  have hzA := strictAnti_roots hℓ hΔ0 hΔ1 hz
  have hwA := strictAnti_roots hℓ hΔ0 hΔ1 hw
  -- the `2ℓ + 1` zeros
  let F : Option (Fin ℓ ⊕ Fin ℓ) → ℝ := fun o => match o with
    | none => y
    | some (Sum.inl k) => z k
    | some (Sum.inr k) => -w k
  have hFroot : ∀ o, h.eval (F o) = 0 := by
    rintro (_ | k | k)
    · exact hhy
    · exact hz0 k
    · exact hw0 k
  have hzD : ∀ k, z k ∈ Icc Δ 1 := root_mem hℓ hΔ0 hΔ1 hz
  have hwD : ∀ k, w k ∈ Icc Δ 1 := root_mem hℓ hΔ0 hΔ1 hw
  have hFinj : Function.Injective F := by
    rintro (_ | k | k) (_ | k' | k') hFF <;> simp only [F] at hFF
    · rfl
    · exact absurd (hFF ▸ Or.inr (hzD k')) hy
    · exact absurd (hFF ▸ Or.inl ⟨by linarith [(hwD k').2], by linarith [(hwD k').1]⟩) hy
    · exact absurd (hFF.symm ▸ Or.inr (hzD k)) hy
    · rw [hzA.injective hFF]
    · linarith [(hzD k).1, (hwD k').1]
    · exact absurd (hFF.symm ▸ Or.inl ⟨by linarith [(hwD k).2], by linarith [(hwD k).1]⟩) hy
    · linarith [(hzD k').1, (hwD k).1]
    · rw [hwA.injective (neg_inj.1 hFF)]
  have hdeg : h.natDegree < Fintype.card (Option (Fin ℓ ⊕ Fin ℓ)) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    have hQd : Q.natDegree = 2 * ℓ := natDegree_Qpoly ℓ hΔ0 hΔ1
    have hCp : (C c * p).natDegree ≤ 2 * ℓ := (natDegree_C_mul_le _ _).trans hp
    calc h.natDegree ≤ max Q.natDegree (C c * p).natDegree := natDegree_sub_le _ _
      _ ≤ 2 * ℓ := max_le hQd.le hCp
      _ < ℓ + ℓ + 1 := by omega
  have h0 : h = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hFinj hFroot hdeg
  have := hsign1 0 (Nat.zero_le ℓ)
  rw [h0, eval_zero, mul_zero] at this
  exact lt_irrefl 0 this

/-- **LT20 Lemma 2 (i)**, from Lemma 12 at `y = 0` (`ITEM.md`, D1). -/
theorem lemma2i : Lemma2i := by
  intro ℓ Δ hΔ0 hΔ1
  refine ⟨(shape ℓ Δ hΔ0 hΔ1).1.le, Rpoly_eval_zero hΔ0 hΔ1 ℓ, ?_⟩
  intro p hp hp0 M hM x hx
  have hTpos : 0 < (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
    linarith [one_le_T ℓ (one_le_cval hΔ0 hΔ1)]
  have hMpos : 0 < M := by
    by_contra hle
    replace hle := not_lt.1 hle
    have hsub : Icc Δ 1 ⊆ {z | p.IsRoot z} := fun z hz =>
      abs_nonpos_iff.1 ((hM z (Or.inr hz)).trans hle)
    have hp0' : p = 0 := eq_zero_of_infinite_isRoot p (Set.Infinite.mono hsub (Icc_infinite hΔ1))
    rw [hp0', eval_zero] at hp0
    exact zero_ne_one hp0
  have h12 := lemma12 ℓ Δ hΔ0 hΔ1 (C M⁻¹ * p) ((natDegree_C_mul_le _ _).trans hp) (fun z hz => by
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hMpos, inv_mul_le_iff₀ hMpos, mul_one]
      exact hM z hz) 0 (zero_notMem_setD hΔ0)
  rw [eval_mul, eval_C, hp0, mul_one, abs_inv, abs_of_pos hMpos, Qpoly_eval_zero,
    abs_denom hΔ0 hΔ1] at h12
  have h1 : 1 ≤ M * (Chebyshev.T ℝ ℓ).eval (cval Δ) := by
    have := mul_le_mul_of_nonneg_left h12 hMpos.le
    rwa [mul_inv_cancel₀ hMpos.ne'] at this
  rw [abs_Rpoly_eval hΔ0 hΔ1, div_le_iff₀ hTpos]
  linarith [abs_Qpoly_le_one hΔ0 hΔ1 ℓ hx]

end

end QCertBench.EIGFILTER
