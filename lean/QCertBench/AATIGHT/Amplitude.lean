import QCertBench.AATIGHT.Real
import QCertBench.ROT2.Main

/-!
# AATIGHT: the amplitude after `k` rounds

Item `ROT2`'s accepted theorems (Lemma 1 and Eq. (8) for any subspace `K`) give, for a unit
vector `ψ` with `α = ‖P_K ψ‖` and `(2k + 1) arcsin α ≤ π/2`:
* `good_iter_pow`: for `0 < α < 1`, `P_K (−R_ψ R_K)^k ψ = (sin((2k + 1)θ)/√a) P_K ψ`, `θ = arcsin α`
  (AA03's Lemma 8, the "usual geometric analysis" of CGJ);
* `norm_good_iter`: its norm is `sin((2k + 1) arcsin α)`; at `α = 1` the condition forces `k = 0`;
* `iter_pow_of_good_zero`: if `P_K ψ = 0`, every round fixes `ψ` (Amb12's `δ = 0`);
* `good_iter_scale`: the good part after `k` rounds is a nonnegative multiple of `P_K ψ`.
-/

namespace QCertBench.AATIGHT

open scoped InnerProductSpace

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (K : Submodule ℂ E)
  [K.HasOrthogonalProjection]

/-- `‖P_K ψ‖ ≤ 1` for a unit vector `ψ`. -/
theorem norm_good_le_one {ψ : E} (hψ : ‖ψ‖ = 1) : ‖ROT2.good K ψ‖ ≤ 1 := by
  have h := ROT2.norm_sq_eq K ψ
  rw [hψ, ROT2.succProb] at h
  have hb := sq_nonneg ‖ROT2.bad K ψ‖
  have hg := norm_nonneg (ROT2.good K ψ)
  nlinarith

/-- For `0 < a < 1`, the good part after `k` rounds (item `ROT2`'s Eq. (8)). -/
theorem good_iter_pow {ψ : E} (hψ : ‖ψ‖ = 1) (ha0 : 0 < ROT2.succProb K ψ)
    (ha1 : ROT2.succProb K ψ < 1) {θ : ℝ} (hθ : Real.sin θ ^ 2 = ROT2.succProb K ψ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 2) (k : ℕ) :
    ROT2.good K ((ROT2.iter K ψ ^ k) ψ) =
      ((Real.sin ((2 * k + 1) * θ) / Real.sqrt (ROT2.succProb K ψ) : ℝ) : ℂ) •
        ROT2.good K ψ := by
  rw [ROT2.eq8_proof ℂ E K ψ hψ ha0 ha1 θ hθ hθ0 hθ1 k]
  show K.starProjection _ = _
  rw [map_add, map_smul, map_smul, Submodule.starProjection_eq_self_iff.mpr (ROT2.good_mem K ψ),
    (Submodule.starProjection_apply_eq_zero_iff K).mpr (ROT2.bad_mem K ψ), smul_zero, add_zero]
  rfl

/-- At `α = 1` the condition allows `k = 0` only. -/
theorem k_eq_zero_of_one {k : ℕ} (hc : (2 * (k : ℝ) + 1) * Real.arcsin 1 ≤ Real.pi / 2) :
    k = 0 := by
  rw [Real.arcsin_one] at hc
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hπ := Real.pi_pos
  have hk : (k : ℝ) * Real.pi ≤ 0 := by linarith
  have hk' : (k : ℝ) ≤ 0 := by nlinarith
  exact_mod_cast le_antisymm hk' hk0

/-- **The amplitude after `k` rounds**: `‖P_K (−R_ψ R_K)^k ψ‖ = sin((2k + 1) arcsin α)` when
`(2k + 1) arcsin α ≤ π/2`. -/
theorem norm_good_iter {ψ : E} (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : ‖ROT2.good K ψ‖ = α) (h0 : 0 < α)
    (k : ℕ) (hc : (2 * (k : ℝ) + 1) * Real.arcsin α ≤ Real.pi / 2) :
    ‖ROT2.good K ((ROT2.iter K ψ ^ k) ψ)‖ = Real.sin ((2 * (k : ℝ) + 1) * Real.arcsin α) := by
  have h1 : α ≤ 1 := by
    rw [← hα]
    exact norm_good_le_one K hψ
  rcases h1.lt_or_eq with h1 | h1
  · have ha : ROT2.succProb K ψ = α ^ 2 := by rw [ROT2.succProb, hα]
    have hθ : Real.sin (Real.arcsin α) ^ 2 = ROT2.succProb K ψ := by
      rw [ha, Real.sin_arcsin (by linarith) h1.le]
    have hN : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
    rw [good_iter_pow K hψ (by rw [ha]; positivity) (by rw [ha]; nlinarith) hθ
      (Real.arcsin_nonneg.mpr h0.le) (Real.arcsin_le_pi_div_two α) k,
      norm_smul, hα, ha, Real.sqrt_sq h0.le, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sin_nonneg' h0 hN hc), abs_of_pos h0, div_mul_cancel₀ _ h0.ne']
  · subst h1
    obtain rfl := k_eq_zero_of_one hc
    rw [pow_zero, one_apply_eq_self, hα, Real.arcsin_one]
    norm_num

/-- If `P_K ψ = 0`, each round fixes `ψ` (item `ROT2`'s Lemma 1 at `a = 0`). -/
theorem iter_pow_of_good_zero {ψ : E} (hψ : ‖ψ‖ = 1) (hg : ROT2.good K ψ = 0) (k : ℕ) :
    (ROT2.iter K ψ ^ k) ψ = ψ := by
  have hb : ROT2.bad K ψ = ψ := by
    have h := ROT2.good_add_bad K ψ
    rwa [hg, zero_add] at h
  have ha : ROT2.succProb K ψ = 0 := by
    rw [ROT2.succProb, hg, norm_zero]
    norm_num
  have h1 := (ROT2.lemma1_proof ℂ E K ψ hψ).2
  rw [ha, hg, hb] at h1
  have hfix : ROT2.iter K ψ ψ = ψ := by
    rw [h1]
    simp
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ k ih => rw [pow_succ, mul_apply_eq_comp, hfix, ih]

/-- The good part after `k` rounds is `c ≥ 0` times `P_K ψ`, when `(2k + 1) arcsin ‖P_K ψ‖ ≤ π/2`
(Amb12's "outputs the same state"). -/
theorem good_iter_scale {ψ : E} (hψ : ‖ψ‖ = 1) (k : ℕ)
    (hc : (2 * (k : ℝ) + 1) * Real.arcsin ‖ROT2.good K ψ‖ ≤ Real.pi / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ ROT2.good K ((ROT2.iter K ψ ^ k) ψ) = (c : ℂ) • ROT2.good K ψ := by
  obtain ⟨α, hα⟩ : ∃ α, ‖ROT2.good K ψ‖ = α := ⟨_, rfl⟩
  rw [hα] at hc
  have h1 : α ≤ 1 := by
    rw [← hα]
    exact norm_good_le_one K hψ
  have h0 : 0 ≤ α := by
    rw [← hα]
    exact norm_nonneg _
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · have ha : ROT2.succProb K ψ = α ^ 2 := by rw [ROT2.succProb, hα]
      have hθ : Real.sin (Real.arcsin α) ^ 2 = ROT2.succProb K ψ := by
        rw [ha, Real.sin_arcsin (by linarith) h1.le]
      have hN : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
      refine ⟨Real.sin ((2 * k + 1) * Real.arcsin α) / Real.sqrt (ROT2.succProb K ψ),
        div_nonneg (sin_nonneg' h0 hN hc) (Real.sqrt_nonneg _), ?_⟩
      exact good_iter_pow K hψ (by rw [ha]; positivity) (by rw [ha]; nlinarith) hθ
        (Real.arcsin_nonneg.mpr h0.le) (Real.arcsin_le_pi_div_two α) k
    · subst h1
      obtain rfl := k_eq_zero_of_one hc
      refine ⟨1, zero_le_one, ?_⟩
      rw [pow_zero, one_apply_eq_self, Complex.ofReal_one, one_smul]
  · have hg : ROT2.good K ψ = 0 := by
      rw [← norm_eq_zero, hα, h0]
    refine ⟨1, zero_le_one, ?_⟩
    rw [iter_pow_of_good_zero K hψ hg k, Complex.ofReal_one, one_smul]

end

end QCertBench.AATIGHT
