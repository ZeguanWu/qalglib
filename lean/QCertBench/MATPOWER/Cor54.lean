import QCertBench.MATPOWER.Series

/-!
# MATPOWER: CGJ Corollaries 54–55 from Theorem 53

`Thm53` is CGJ Theorem 53 (= AGGW17 Theorem 40, item SMOOTHHAM) in this item's model, without its gate count: the
proposition the corollaries use. Item SMOOTHHAM proves AGGW17 Theorem 40; `Main` derives `Thm53` from SMOOTHHAM's
accepted theorem, so the final `statement` keeps no hypothesis.

* **Corollary 54** (p. 55): `f(y) = y^{−c}`, `x₀ = 1`, `r = 1 − 1/κ`, `δ = 1/(2κ max(1, c))`,
  `∑_k |C(−c, k)| (r + δ)^k = (1 − r − δ)^{−c} = κ^c (1 − 1/(2 max(1, c)))^{−c} ≤ 2κ^c =: B`, `ε′ = ε/(2κ^c)`.
* **Corollary 55** (p. 56): `f(y) = y^c` with `c ≤ 1`, `x₀ = 1`, `r = 1 − 1/κ`, `δ = 1/κ`,
  `∑_k |C(c, k)| ≤ 2 =: B`, `ε′ = ε/2`.

In both, `I/κ ⪯ H ⪯ I` gives `‖H − I‖ ≤ r` (`norm_sub_one_le`), and `V`'s precision `ε′/2` is the corollary's.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-- **CGJ Theorem 53** (p. 55; = AGGW17 Theorem 40), without its gate count: for `x₀ ∈ ℝ`, `r > 0` with
`f(x₀ + x) = ∑_ℓ a_ℓ x^ℓ` on `[−r, r]`, `B > 0`, `δ ∈ (0, r]` with `∑_ℓ (r + δ)^ℓ |a_ℓ| ≤ B`, and `ε′ ∈ (0, 1/2]`,
there are `M = 2^J = O(r log(1/ε′)/δ)`, `γ = O(1/r)` and an algorithm with a single use of `V` that, for every
Hermitian `H` with `‖H − x₀I‖ ≤ r` and every `(1, a, ε′/2)`-block-encoding `V` of the controlled
`(M, γ)`-simulation of `H`, is a `(B, a + O(log(r log(1/ε′)/δ)), Bε′)`-block-encoding of `f(H)`. -/
def Thm53 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a s : ℕ) (f : ℝ → ℝ) (coef : ℕ → ℝ) (x₀ r δ B ε' : ℝ),
    0 < r → 0 < δ → δ ≤ r → 0 < B → 0 < ε' → ε' ≤ 1 / 2 →
    (∀ x ∈ Set.Icc (-r) r, HasSum (fun k => coef k * x ^ k) (f (x₀ + x))) →
    Summable (fun k => (r + δ) ^ k * |coef k|) → ∑' k, (r + δ) ^ k * |coef k| ≤ B →
    ∃ (J : ℕ) (γ : ℝ) (b : ℕ) (A : Alg (a + ((J + 1) + s)) (b + s)),
      (2 : ℝ) ^ J ≤ C * (r / δ) * (Real.log (1 / ε') + 1) ∧ |γ| ≤ C / r ∧
      (b : ℝ) ≤ a + C * (Real.log (r / δ * (Real.log (1 / ε') + 1)) + 1) ∧ A.uses ≤ 1 ∧
      ∀ (H : Op s) (V : Op (a + ((J + 1) + s))), H.IsHermitian →
        ‖H - (x₀ : ℂ) • (1 : Op s)‖ ≤ r →
        IsBlockEncoding 1 a (ε' / 2) (ctrlSim J γ H) V →
        IsBlockEncoding B b (B * ε') (cfc f H) (A.eval V)

lemma inv_le_half {κ : ℝ} (hκ : 2 ≤ κ) : κ⁻¹ ≤ 1 / 2 := by
  rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  linarith

lemma div_one_sub_inv_le {C κ : ℝ} (hC : 0 < C) (hκ : 2 ≤ κ) : C / (1 - κ⁻¹) ≤ 2 * C := by
  have hi := inv_le_half hκ
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **CGJ Corollary 54**, from Theorem 53. -/
theorem corollary54_of (h53 : Thm53) : Corollary54 := by
  obtain ⟨C₃, hC₃, h3⟩ := h53
  refine ⟨4 * C₃, by positivity, ?_⟩
  intro a s κ c ε hκ hc hε hε1
  have hκ0 : 0 < κ := by linarith
  have hκi0 : 0 < κ⁻¹ := inv_pos.2 hκ0
  have hκi := inv_le_half hκ
  set m := max 1 c with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hκc : 1 ≤ κ ^ c := Real.one_le_rpow (by linarith) hc.le
  have hκc0 : 0 < κ ^ c := by positivity
  have hr : 0 < 1 - κ⁻¹ := by linarith
  have hδ : 0 < 1 / (2 * κ * m) := by positivity
  have hδκ : 1 / (2 * κ * m) ≤ κ⁻¹ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : κ⁻¹ / 2 * (2 * κ * m) = m := by field_simp
    linarith
  have hδr : 1 / (2 * κ * m) ≤ 1 - κ⁻¹ := by linarith
  have hε' : 0 < ε / (2 * κ ^ c) := by positivity
  have hε'2 : ε / (2 * κ ^ c) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- the coefficient sum (CGJ p. 55)
  have hy0 : 0 ≤ 1 - κ⁻¹ + 1 / (2 * κ * m) := by linarith
  have hy1 : 1 - κ⁻¹ + 1 / (2 * κ * m) < 1 := by linarith
  have hsum := hasSum_abs_binom_neg hc.le hy0 hy1
  have hq : 1 - (1 - κ⁻¹ + 1 / (2 * κ * m)) = κ⁻¹ * (1 - 1 / (2 * m)) := by ring
  have hq0 : 0 < 1 - 1 / (2 * m) := by
    have : 1 / (2 * m) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hqc := half_le_rpow hc
  rw [← hm] at hqc
  have hB : 1 / (1 - (1 - κ⁻¹ + 1 / (2 * κ * m))) ^ c ≤ 2 * κ ^ c := by
    rw [hq, Real.mul_rpow hκi0.le hq0.le, Real.inv_rpow hκ0.le, one_div, mul_inv, inv_inv]
    have hpos : 0 < (1 - 1 / (2 * m)) ^ c := Real.rpow_pos_of_pos hq0 c
    have hinv : ((1 - 1 / (2 * m)) ^ c)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    calc κ ^ c * ((1 - 1 / (2 * m)) ^ c)⁻¹ ≤ κ ^ c * 2 := mul_le_mul_of_nonneg_left hinv hκc0.le
      _ = 2 * κ ^ c := mul_comm _ _
  obtain ⟨J, γ, b, A, hJ, hγ, hb, hA, hE⟩ := h3 a s (fun y => y ^ (-c)) (Ring.choose (-c)) 1
    (1 - κ⁻¹) (1 / (2 * κ * m)) (2 * κ ^ c) (ε / (2 * κ ^ c)) hr hδ hδr (by positivity) hε' hε'2
    (fun x hx => by
      have hx1 : |x| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      exact hasSum_binom (-c) hx1)
    hsum.summable (by rw [hsum.tsum_eq]; exact hB)
  -- the bounds
  set L := Real.log (κ ^ c / ε) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hlog1 : Real.log (1 / (ε / (2 * κ ^ c))) = Real.log 2 + L := by
    rw [one_div_div, mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hl2 := log_two_le_one
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (1 / (ε / (2 * κ ^ c))) + 1 ≤ 2 * (L + 1) := by linarith
  have hlpos : 0 < Real.log (1 / (ε / (2 * κ ^ c))) + 1 := by linarith
  have hrδ : (1 - κ⁻¹) / (1 / (2 * κ * m)) ≤ 2 * κ * m := by
    rw [div_div_eq_mul_div, div_one]
    have : 0 ≤ κ⁻¹ * (2 * κ * m) := by positivity
    linarith
  have key : (1 - κ⁻¹) / (1 / (2 * κ * m)) * (Real.log (1 / (ε / (2 * κ ^ c))) + 1) ≤
      2 * κ * m * (2 * (L + 1)) :=
    mul_le_mul hrδ hlog hlpos.le (by positivity)
  refine ⟨J, γ, b, A, ?_, ?_, ?_, hA, ?_⟩
  · calc (2 : ℝ) ^ J ≤ C₃ * ((1 - κ⁻¹) / (1 / (2 * κ * m))) * (Real.log (1 / (ε / (2 * κ ^ c))) + 1) := hJ
      _ = C₃ * ((1 - κ⁻¹) / (1 / (2 * κ * m)) * (Real.log (1 / (ε / (2 * κ ^ c))) + 1)) := by ring
      _ ≤ C₃ * (2 * κ * m * (2 * (L + 1))) := mul_le_mul_of_nonneg_left key hC₃.le
      _ = 4 * C₃ * κ * m * (L + 1) := by ring
  · have := div_one_sub_inv_le hC₃ hκ
    linarith
  · have hX : 0 < (1 - κ⁻¹) / (1 / (2 * κ * m)) * (Real.log (1 / (ε / (2 * κ ^ c))) + 1) :=
      mul_pos (div_pos hr hδ) hlpos
    have hlk := Real.log_le_log hX key
    have hΛ1 : 1 ≤ κ * m * (L + 1) := by
      have h1 : 1 ≤ κ * m := by nlinarith
      have h2 : 1 ≤ L + 1 := by linarith
      nlinarith
    have hΛ := Real.log_nonneg hΛ1
    have h4 : Real.log (2 * κ * m * (2 * (L + 1))) = Real.log 4 + Real.log (κ * m * (L + 1)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith
    have hfin : Real.log ((1 - κ⁻¹) / (1 / (2 * κ * m)) * (Real.log (1 / (ε / (2 * κ ^ c))) + 1)) + 1 ≤
        4 * (Real.log (κ * m * (L + 1)) + 1) := by
      linarith
    have := mul_le_mul_of_nonneg_left hfin hC₃.le
    linarith
  · intro H V hH hS hV
    have hn : ‖H - ((1 : ℝ) : ℂ) • (1 : Op s)‖ ≤ 1 - κ⁻¹ := by
      rw [Complex.ofReal_one, one_smul]
      exact norm_sub_one_le hH (by linarith) hS
    have hV' : IsBlockEncoding 1 a (ε / (2 * κ ^ c) / 2) (ctrlSim J γ H) V := by
      have : ε / (2 * κ ^ c) / 2 = ε / (4 * κ ^ c) := by ring
      rw [this]
      exact hV
    have h := hE H V hH hn hV'
    have he : 2 * κ ^ c * (ε / (2 * κ ^ c)) = ε := by
      have : κ ^ c ≠ 0 := hκc0.ne'
      field_simp
    rw [he] at h
    exact h

/-- **CGJ Corollary 55**, from Theorem 53. -/
theorem corollary55_of (h53 : Thm53) : Corollary55 := by
  obtain ⟨C₃, hC₃, h3⟩ := h53
  refine ⟨4 * C₃, by positivity, ?_⟩
  intro a s κ c ε hκ hc hc1 hε hε1
  have hκ0 : 0 < κ := by linarith
  have hκi0 : 0 < κ⁻¹ := inv_pos.2 hκ0
  have hκi := inv_le_half hκ
  have hr : 0 < 1 - κ⁻¹ := by linarith
  have hδr : κ⁻¹ ≤ 1 - κ⁻¹ := by linarith
  have hε' : 0 < ε / 2 := by positivity
  have hε'2 : ε / 2 ≤ 1 / 2 := by linarith
  obtain ⟨hsm, hts⟩ := summable_abs_binom hc.le hc1
  have hrδ1 : 1 - κ⁻¹ + κ⁻¹ = 1 := by ring
  obtain ⟨J, γ, b, A, hJ, hγ, hb, hA, hE⟩ := h3 a s (fun y => y ^ c) (Ring.choose c) 1
    (1 - κ⁻¹) κ⁻¹ 2 (ε / 2) hr hκi0 hδr (by norm_num) hε' hε'2
    (fun x hx => by
      have hx1 : |x| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      exact hasSum_binom c hx1)
    (by rw [hrδ1]; simpa using hsm) (by rw [hrδ1]; simpa using hts)
  set L := Real.log (1 / ε) with hLdef
  have hL0 : 0 ≤ L := by
    rw [hLdef, one_div]
    exact Real.log_nonneg (one_le_inv_iff₀.2 ⟨hε, hε1.le⟩)
  have hlog1 : Real.log (1 / (ε / 2)) = Real.log 2 + L := by
    rw [one_div_div, div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity)]
  have hl2 := log_two_le_one
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (1 / (ε / 2)) + 1 ≤ 2 * (L + 1) := by linarith
  have hlpos : 0 < Real.log (1 / (ε / 2)) + 1 := by linarith
  have hrδ : (1 - κ⁻¹) / κ⁻¹ ≤ κ := by
    rw [div_le_iff₀ hκi0, mul_inv_cancel₀ hκ0.ne']
    linarith
  have key : (1 - κ⁻¹) / κ⁻¹ * (Real.log (1 / (ε / 2)) + 1) ≤ κ * (2 * (L + 1)) :=
    mul_le_mul hrδ hlog hlpos.le hκ0.le
  refine ⟨J, γ, b, A, ?_, ?_, ?_, hA, ?_⟩
  · have hp : 0 ≤ C₃ * κ * (L + 1) := mul_nonneg (mul_nonneg hC₃.le hκ0.le) (by linarith)
    calc (2 : ℝ) ^ J ≤ C₃ * ((1 - κ⁻¹) / κ⁻¹) * (Real.log (1 / (ε / 2)) + 1) := hJ
      _ = C₃ * ((1 - κ⁻¹) / κ⁻¹ * (Real.log (1 / (ε / 2)) + 1)) := by ring
      _ ≤ C₃ * (κ * (2 * (L + 1))) := mul_le_mul_of_nonneg_left key hC₃.le
      _ ≤ 4 * C₃ * κ * (L + 1) := by linarith
  · have := div_one_sub_inv_le hC₃ hκ
    linarith
  · have hX : 0 < (1 - κ⁻¹) / κ⁻¹ * (Real.log (1 / (ε / 2)) + 1) := mul_pos (div_pos hr hκi0) hlpos
    have hlk := Real.log_le_log hX key
    have hΛ1 : 1 ≤ κ * (L + 1) := by nlinarith
    have hΛ := Real.log_nonneg hΛ1
    have h2 : Real.log (κ * (2 * (L + 1))) = Real.log 2 + Real.log (κ * (L + 1)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have hfin : Real.log ((1 - κ⁻¹) / κ⁻¹ * (Real.log (1 / (ε / 2)) + 1)) + 1 ≤
        4 * (Real.log (κ * (L + 1)) + 1) := by
      linarith
    have := mul_le_mul_of_nonneg_left hfin hC₃.le
    linarith
  · intro H V hH hS hV
    have hn : ‖H - ((1 : ℝ) : ℂ) • (1 : Op s)‖ ≤ 1 - κ⁻¹ := by
      rw [Complex.ofReal_one, one_smul]
      exact norm_sub_one_le hH (by linarith) hS
    have hV' : IsBlockEncoding 1 a (ε / 2 / 2) (ctrlSim J γ H) V := by
      have : ε / 2 / 2 = ε / 4 := by ring
      rw [this]
      exact hV
    have h := hE H V hH hn hV'
    have he : (2 : ℝ) * (ε / 2) = ε := by ring
    rw [he] at h
    exact h

end

end QCertBench.MATPOWER
