import QCertBench.DMELOWER.Diag

/-!
# DMELOWER: the binomial bound, (28) and Lemma 4

KLLR17 (arXiv:1608.00281v1), Lemma 4 and its proof (pp. 6–7). The binomial bound, which the source
quotes "from many sources, e.g. [AJ06]" with an unspecified `C_η`, is proved here through the
Bhattacharyya coefficient (reading R11):
* `tvBinom_sq_le`: with `uₖ = √(binom n k x)`, `vₖ = √(binom n k y)`,
  `∑|uₖ² − vₖ²| = ∑|uₖ − vₖ|(uₖ + vₖ)`, and Cauchy–Schwarz gives
  `(2 TV)² ≤ (2 − 2B)(2 + 2B)` with `B = ∑uₖvₖ = (√x√y + √(1 − x)√(1 − y))ⁿ` (the binomial theorem);
* `one_sub_bc_le`: `(1 − √x√y − √(1 − x)√(1 − y))η ≤ (y − x)²` when `x, 1 − x ≥ η` and `x ≤ y ≤ 1`;
* `tvBinom_lt`: with Bernoulli's inequality, `n(y − x)² < η/18` gives `TV < 1/3`.
-/

namespace QCertBench.DMELOWER

open Matrix Finset QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.HELSTROM

noncomputable section

/-- The Bhattacharyya coefficient of the coins with probabilities `x` and `y`. -/
def bc (x y : ℝ) : ℝ := √x * √y + √(1 - x) * √(1 - y)

/-- `(√a − √c)² a ≤ (a − c)²` for `a, c ≥ 0`. -/
lemma sqrt_sub_sq_mul_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (√a - √c) ^ 2 * a ≤ (a - c) ^ 2 := by
  have hp := Real.sqrt_nonneg a
  have hq := Real.sqrt_nonneg c
  have e1 : (a - c) ^ 2 = (√a - √c) ^ 2 * (√a + √c) ^ 2 := by
    rw [show (√a - √c) ^ 2 * (√a + √c) ^ 2 = (√a ^ 2 - √c ^ 2) ^ 2 by ring, Real.sq_sqrt ha,
      Real.sq_sqrt hc]
  have e2 : a = √a ^ 2 := (Real.sq_sqrt ha).symm
  rw [e1]
  nth_rewrite 2 [e2]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

/-- **Cauchy–Schwarz for the binomial distributions**: `TV² ≤ 1 − B²`, `B = bc x y ^ n`. -/
theorem tvBinom_sq_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (n : ℕ) :
    tvBinom n x y ^ 2 ≤ 1 - bc x y ^ (2 * n) := by
  have h1x : 0 ≤ 1 - x := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  set u : ℕ → ℝ := fun k => √(n.choose k : ℝ) * √x ^ k * √(1 - x) ^ (n - k) with hu_def
  set v : ℕ → ℝ := fun k => √(n.choose k : ℝ) * √y ^ k * √(1 - y) ^ (n - k) with hv_def
  have hC : ∀ k, √(n.choose k : ℝ) ^ 2 = n.choose k := fun k => Real.sq_sqrt (Nat.cast_nonneg _)
  have hu : ∀ k, u k ^ 2 = binom n k x := fun k => by
    simp only [hu_def, binom, mul_pow, ← pow_mul, hC]
    rw [mul_comm k 2, mul_comm (n - k) 2, pow_mul, pow_mul, Real.sq_sqrt hx0, Real.sq_sqrt h1x]
  have hv : ∀ k, v k ^ 2 = binom n k y := fun k => by
    simp only [hv_def, binom, mul_pow, ← pow_mul, hC]
    rw [mul_comm k 2, mul_comm (n - k) 2, pow_mul, pow_mul, Real.sq_sqrt hy0, Real.sq_sqrt h1y]
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  have hv0 : ∀ k, 0 ≤ v k := fun k => by positivity
  have habs : ∀ k, |binom n k x - binom n k y| = |u k - v k| * (u k + v k) := fun k => by
    rw [← hu, ← hv, show u k ^ 2 - v k ^ 2 = (u k - v k) * (u k + v k) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hu0 k) (hv0 k))]
  have hsum1 : ∀ z : ℝ, ∑ k ∈ range (n + 1), binom n k z = 1 := fun z => by
    have h := add_pow z (1 - z) n
    rw [show z + (1 - z) = 1 by ring, one_pow] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    unfold binom
    ring
  have hsu : ∑ k ∈ range (n + 1), u k ^ 2 = 1 := by simp only [hu]; exact hsum1 x
  have hsv : ∑ k ∈ range (n + 1), v k ^ 2 = 1 := by simp only [hv]; exact hsum1 y
  have hsuv : ∑ k ∈ range (n + 1), u k * v k = bc x y ^ n := by
    rw [bc, add_pow]
    refine sum_congr rfl fun k _ => ?_
    simp only [hu_def, hv_def]
    have : √(n.choose k : ℝ) * √(n.choose k : ℝ) = n.choose k :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [mul_pow, mul_pow]
    linear_combination (√x ^ k * √(1 - x) ^ (n - k) * √y ^ k * √(1 - y) ^ (n - k)) * this
  have hcs := sum_mul_sq_le_sq_mul_sq (range (n + 1)) (fun k => |u k - v k|) (fun k => u k + v k)
  simp only [sq_abs] at hcs
  have e1 : ∑ k ∈ range (n + 1), (u k - v k) ^ 2 = 2 - 2 * bc x y ^ n := by
    have : ∀ k, (u k - v k) ^ 2 = u k ^ 2 + v k ^ 2 - 2 * (u k * v k) := fun k => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsu, hsv, hsuv]
    ring
  have e2 : ∑ k ∈ range (n + 1), (u k + v k) ^ 2 = 2 + 2 * bc x y ^ n := by
    have : ∀ k, (u k + v k) ^ 2 = u k ^ 2 + v k ^ 2 + 2 * (u k * v k) := fun k => by ring
    simp only [this, sum_add_distrib, ← mul_sum, hsu, hsv, hsuv]
    ring
  rw [e1, e2] at hcs
  have e3 : tvBinom n x y = (∑ k ∈ range (n + 1), |u k - v k| * (u k + v k)) / 2 := by
    rw [tvBinom]
    simp only [habs]
  rw [e3, pow_mul']
  have e4 : ((∑ k ∈ range (n + 1), |u k - v k| * (u k + v k)) / 2) ^ 2 =
      (∑ k ∈ range (n + 1), |u k - v k| * (u k + v k)) ^ 2 / 4 := by ring
  rw [e4]
  nlinarith [hcs]

/-- `2(1 − bc x y) = (√y − √x)² + (√(1 − x) − √(1 − y))²`, and each square is at most
`(y − x)²/η`. -/
theorem one_sub_bc_le {η x y : ℝ} (hη : 0 < η) (hx : η ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h1x : η ≤ 1 - x) : (1 - bc x y) * η ≤ (y - x) ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1y0 : 0 ≤ 1 - y := by linarith
  have e : 2 * (1 - bc x y) = (√y - √x) ^ 2 + (√(1 - x) - √(1 - y)) ^ 2 := by
    rw [bc, sub_sq, sub_sq, Real.sq_sqrt hy0, Real.sq_sqrt hx0, Real.sq_sqrt h1x0,
      Real.sq_sqrt h1y0]
    ring
  have h1 := sqrt_sub_sq_mul_le hy0 hx0
  have h2 := sqrt_sub_sq_mul_le h1x0 h1y0
  rw [show 1 - x - (1 - y) = y - x by ring] at h2
  have h3 := mul_le_mul_of_nonneg_left (hx.trans hxy) (sq_nonneg (√y - √x))
  have h4 := mul_le_mul_of_nonneg_left h1x (sq_nonneg (√(1 - x) - √(1 - y)))
  nlinarith

/-- **The binomial bound**: if `η ≤ x ≤ y ≤ 1`, `η ≤ 1 − x` and `n(y − x)² < η/18`, the binomial
distributions with `n` trials and probabilities `x` and `y` are at total variation distance less
than `1/3`. -/
theorem tvBinom_lt {η x y : ℝ} {n : ℕ} (hη : 0 < η) (hx : η ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h1x : η ≤ 1 - x) (hn : (n : ℝ) * (y - x) ^ 2 < η / 18) : tvBinom n x y < 1 / 3 := by
  have hb0 : 0 ≤ bc x y := by unfold bc; positivity
  have hB := tvBinom_sq_le (x := x) (y := y) (by linarith) (by linarith) (by linarith) hy n
  have hbern := one_add_mul_le_pow (a := bc x y - 1) (by linarith) (2 * n)
  rw [add_sub_cancel] at hbern
  have hc := one_sub_bc_le hη hx hxy hy h1x
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : (2 * n : ℝ) * ((1 - bc x y) * η) ≤ (2 * n : ℝ) * (y - x) ^ 2 :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h0 : 0 ≤ tvBinom n x y := by unfold tvBinom; positivity
  push_cast at hbern
  have h6 : tvBinom n x y ^ 2 * η < 1 / 9 * η := by nlinarith
  have h7 : tvBinom n x y ^ 2 < 1 / 9 := lt_of_mul_lt_mul_right h6 hη.le
  nlinarith

/-- **The claim `BinomialTV`**, with `C_η = η/18`. -/
theorem binomialTV : BinomialTV := by
  intro η hη _
  refine ⟨η / 18, by positivity, fun x ε hx hx1 hε hεη n hn => ?_⟩
  have hn' : (n : ℝ) * ε ^ 2 < η / 18 := (lt_div_iff₀ (by positivity)).1 hn
  exact tvBinom_lt hη hx.le (by linarith) (by linarith) (by linarith)
    (by rw [add_sub_cancel_left]; exact hn')

/-- **The claim `Eq28`**: HELSTROM's `n`-copy bound for `ρ(x)` and `ρ(y)`. -/
theorem eq28 : Eq28 := by
  intro x y hx0 hx1 hy0 hy1 n μ hμ
  have h := (nCopies_claim (Fin 2) (rhoX x) (rhoX y) n (isDensity_rhoX hx0 hx1)
    (isDensity_rhoX hy0 hy1)).1 μ hμ
  linarith

/-- With equal priors, the success probability on `n` copies is at most `½ + ½ TV`. -/
theorem successProb_le_tv {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {n : ℕ}
    {μ : Fin 2 → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hμ : IsMeasurement μ) :
    successProb (1 / 2) μ (tensorPower (rhoX x) n) (tensorPower (rhoX y) n) ≤
      1 / 2 + 1 / 2 * tvBinom n x y := by
  have h := eq28 x y hx0 hx1 hy0 hy1 n μ hμ
  have e := (totalVariation x y n).2
  have e1 := e.1
  rw [e.2, traceDist] at e1
  linarith

/-- **The bound behind Lemma 4**, in closed form: if `η ≤ x ≤ y ≤ 1`, `η ≤ 1 − x` and
`n(y − x)² < η/18`, every measurement on `n` copies identifies `ρ(x)` or `ρ(y)` with probability less
than `2/3`. -/
theorem successProb_lt {η x y : ℝ} {n : ℕ} (hη : 0 < η) (hx : η ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (h1x : η ≤ 1 - x) (hn : (n : ℝ) * (y - x) ^ 2 < η / 18)
    {μ : Fin 2 → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hμ : IsMeasurement μ) :
    successProb (1 / 2) μ (tensorPower (rhoX x) n) (tensorPower (rhoX y) n) < 2 / 3 := by
  have h := successProb_le_tv (x := x) (y := y) (by linarith) (by linarith) (by linarith) hy hμ
  have h2 := tvBinom_lt hη hx hxy hy h1x hn
  linarith

/-- **Lemma 4** (the claim `Lemma4`), with `C_η = η/18`. -/
theorem lemma4 : Lemma4 := by
  intro η hη _
  refine ⟨η / 18, by positivity, fun x ε hx hx1 hε hεη n hn μ hμ => ?_⟩
  have hn' : (n : ℝ) * ε ^ 2 < η / 18 := (lt_div_iff₀ (by positivity)).1 hn
  exact successProb_lt hη hx.le (by linarith) (by linarith) (by linarith)
    (by rw [add_sub_cancel_left]; exact hn') hμ

end

end QCertBench.DMELOWER
