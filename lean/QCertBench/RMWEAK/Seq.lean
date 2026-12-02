import QCertBench.RMWEAK.Statement

/-!
# RMWEAK: the real recursions behind CXS14 (C3) and (16)–(18)

Pure inequalities about real sequences, with no quantum objects.

* `filt e f n = ∑_{k=1}^{n} e^k f(n+1−k)` (`filt_eq_sum`), the sum in CXS14 (14)/(C3), defined by
  the recursion `filt e f (n+1) = e (f(n+1) + filt e f n)` that iterating (C2) produces.
* `coh_rec`: iterating (C2) gives `c_n ≤ ∏_{i=1}^{n} (1 + s_i²) · filt e s n`, CXS14's display
  before (C3).
* `prod_one_add_le`: `∏ (1 + x_i) ≤ 1/(1 − ∑ x_i)` for `x_i ≥ 0`, `∑ x_i < 1` (CXS14 App. C's
  geometric-series bound; here through `(1 + x)(1 − x) ≤ 1` and the union bound).
* `one_sub_sum_le_prod`: the union bound `∏ (1 − x_i) ≥ 1 − ∑ x_i` (CXS14 §III A).
* `pop_rec`: iterating (13) gives (16).
* `sum_mul_filt_le`: `∑_{j=1}^{q} s_j filt e s (j−1) ≤ ε e/(1 − e)` when `∑ s_j² ≤ ε`: CXS14 (17),
  Cauchy–Schwarz and the geometric series, through `ab ≤ (a² + b²)/2` (`mul_filt_le`) and a
  recursion for the sums of `filt e (s²)` (`sum_filt_le`).
-/

namespace QCertBench.RMWEAK.Seq

open Finset

/-- `filt e f n = ∑_{k=1}^{n} e^k f(n+1−k)` (`filt_eq_sum`), by recursion. -/
def filt (e : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => e * (f (n + 1) + filt e f n)

lemma filt_zero (e : ℝ) (f : ℕ → ℝ) : filt e f 0 = 0 := rfl

lemma filt_succ (e : ℝ) (f : ℕ → ℝ) (n : ℕ) : filt e f (n + 1) = e * (f (n + 1) + filt e f n) :=
  rfl

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ k ∈ Icc 1 n, g k = ∑ k ∈ range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma prod_Icc_one {M : Type*} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ k ∈ Icc 1 n, g k = ∏ k ∈ range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

/-- The closed form of `filt`: `∑_{k=1}^{n} e^k f(n+1−k)`. -/
lemma filt_eq_sum (e : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    filt e f n = ∑ k ∈ Icc 1 n, e ^ k * f (n + 1 - k) := by
  rw [sum_Icc_one]
  induction n with
  | zero => simp [filt]
  | succ n ih =>
    rw [filt_succ, ih, sum_range_succ', mul_add, mul_sum]
    have h1 : ∀ k ∈ range n, e * (e ^ (k + 1) * f (n + 1 - (k + 1))) =
        e ^ (k + 1 + 1) * f (n + 1 + 1 - (k + 1 + 1)) := by
      intro k _
      simp only [Nat.add_sub_add_right]
      ring
    rw [sum_congr rfl h1, show n + 1 + 1 - (0 + 1) = n + 1 by omega]
    ring

lemma filt_nonneg {e : ℝ} (he : 0 ≤ e) {f : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ f i) : 0 ≤ filt e f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [filt_succ]
    exact mul_nonneg he (add_nonneg (hf (n + 1) (by omega) le_rfl)
      (ih fun i h1 h2 => hf i h1 (by omega)))

/-- `∑_{k=1}^{n} e^k ≤ e/(1 − e)`. -/
lemma filt_one_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (n : ℕ) :
    filt e (fun _ => 1) n ≤ e / (1 - e) := by
  have h1e : 0 < 1 - e := by linarith
  induction n with
  | zero => exact div_nonneg he0 h1e.le
  | succ n ih =>
    rw [filt_succ, le_div_iff₀ h1e]
    have hF := (le_div_iff₀ h1e).1 ih
    have := mul_le_mul_of_nonneg_left hF he0
    nlinarith

/-- `x · filt e f n ≤ ½ filt e 1 n · x² + ½ filt e (f²) n`, from `xy ≤ (x² + y²)/2` term by term. -/
lemma mul_filt_le {e : ℝ} (he : 0 ≤ e) (f : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    x * filt e f n ≤ filt e (fun _ => 1) n * x ^ 2 / 2 + filt e (fun i => f i ^ 2) n / 2 := by
  induction n with
  | zero => simp [filt]
  | succ n ih =>
    rw [filt_succ, filt_succ, filt_succ]
    have h1 : x * f (n + 1) ≤ (x ^ 2 + f (n + 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg (x - f (n + 1))]
    have h2 := mul_le_mul_of_nonneg_left ih he
    have h3 := mul_le_mul_of_nonneg_left h1 he
    nlinarith

/-- `∑_{m<n} filt e f m + filt e f n/(1 − e) ≤ (e/(1 − e)) ∑_{k=1}^{n} f k` (with equality). -/
lemma sum_filt_le {e : ℝ} (he1 : e < 1) (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, filt e f m + filt e f n / (1 - e) ≤ e / (1 - e) * ∑ k ∈ Icc 1 n, f k := by
  have h1e : 0 < 1 - e := by linarith
  induction n with
  | zero => simp [filt]
  | succ n ih =>
    rw [sum_range_succ, filt_succ, sum_Icc_succ_top (by omega), mul_add (e / (1 - e))]
    have key : filt e f n + e * (f (n + 1) + filt e f n) / (1 - e) =
        filt e f n / (1 - e) + e / (1 - e) * f (n + 1) := by
      field_simp
      ring
    linarith [ih, key]

/-- The union bound `1 − ∑ x_i ≤ ∏ (1 − x_i)` for `x_i ∈ [0, 1]` (CXS14 §III A). -/
lemma one_sub_sum_le_prod {s : Finset ℕ} {x : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hx0 := h0 a (mem_insert_self a s)
    have hx1 := h1 a (mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hx1), mul_nonneg hx0 hS]

/-- `∏ (1 + x_i) ≤ 1/(1 − ∑ x_i)` for `x_i ≥ 0` with `∑ x_i < 1` (CXS14 App. C). -/
lemma prod_one_add_le {s : Finset ℕ} {x : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i)
    (hlt : ∑ i ∈ s, x i < 1) : ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  have h1 : ∀ i ∈ s, x i ≤ 1 := fun i hi => (single_le_sum h0 hi).trans hlt.le
  have hU := one_sub_sum_le_prod h0 h1
  have hP : (∏ i ∈ s, (1 + x i)) * ∏ i ∈ s, (1 - x i) ≤ 1 := by
    rw [← prod_mul_distrib]
    exact prod_le_one₀ (fun i hi => by nlinarith [h0 i hi, h1 i hi])
      (fun i hi => by nlinarith [h0 i hi])
  have hpos : 0 < 1 - ∑ i ∈ s, x i := by linarith
  have hQ : 0 ≤ ∏ i ∈ s, (1 + x i) := prod_nonneg fun i hi => by linarith [h0 i hi]
  rw [le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hU hQ]

lemma one_le_prod_one_add {s : Finset ℕ} {x : ℕ → ℝ} (h0 : ∀ i ∈ s, 0 ≤ x i) :
    1 ≤ ∏ i ∈ s, (1 + x i) := by
  have h := prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (g := fun i => 1 + x i)
    (fun _ _ => zero_le_one) (fun i hi => by linarith [h0 i hi])
  simpa using h

/-- **Iterating CXS14 (C2)**: if `c_0 = 0` and `c_{i+1} ≤ e(s_{i+1} + (1 + s_{i+1}²) c_i)`, then
`c_n ≤ ∏_{i=1}^{n} (1 + s_i²) · filt e s n`. -/
lemma coh_rec {q : ℕ} {e : ℝ} (he : 0 ≤ e) {c s : ℕ → ℝ} (hc0 : c 0 = 0)
    (hs : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ s i)
    (hstep : ∀ i < q, c (i + 1) ≤ e * (s (i + 1) + (1 + s (i + 1) ^ 2) * c i)) :
    ∀ n ≤ q, c n ≤ (∏ i ∈ Icc 1 n, (1 + s i ^ 2)) * filt e s n := by
  intro n
  induction n with
  | zero => intro _; simp [hc0, filt]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hst := hstep n (by omega)
    rw [prod_Icc_succ_top (by omega), filt_succ]
    set Q0 := ∏ i ∈ Icc 1 n, (1 + s i ^ 2) with hQ0
    have hQ1 : 1 ≤ Q0 := one_le_prod_one_add fun i _ => sq_nonneg (s i)
    have hsn : 0 ≤ s (n + 1) := hs (n + 1) (by omega) hn
    have hfac : 0 ≤ e * (1 + s (n + 1) ^ 2) := mul_nonneg he (by positivity)
    have h1 := mul_le_mul_of_nonneg_left ih' hfac
    have h2 : e * s (n + 1) ≤ Q0 * (1 + s (n + 1) ^ 2) * (e * s (n + 1)) := by
      have hb : 1 ≤ Q0 * (1 + s (n + 1) ^ 2) := by nlinarith [sq_nonneg (s (n + 1))]
      nlinarith [mul_nonneg he hsn]
    calc c (n + 1) ≤ e * (s (n + 1) + (1 + s (n + 1) ^ 2) * c n) := hst
      _ = e * s (n + 1) + e * (1 + s (n + 1) ^ 2) * c n := by ring
      _ ≤ Q0 * (1 + s (n + 1) ^ 2) * (e * s (n + 1)) +
          e * (1 + s (n + 1) ^ 2) * (Q0 * filt e s n) := add_le_add h2 h1
      _ = Q0 * (1 + s (n + 1) ^ 2) * (e * (s (n + 1) + filt e s n)) := by ring

/-- **Iterating CXS14 (13)** gives (16): if `P_0 = 1` and
`P_{i+1} ≥ k_{i+1} P_i − 2 s_{i+1} c_i` with `0 ≤ k_i ≤ 1` and `s_i c_{i−1} ≥ 0`, then
`P_n ≥ ∏_{i=1}^{n} k_i − 2 ∑_{i=1}^{n} s_i c_{i−1}`. -/
lemma pop_rec {q : ℕ} {P k s c : ℕ → ℝ} (hP0 : P 0 = 1)
    (hk0 : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ k i) (hk1 : ∀ i, 1 ≤ i → i ≤ q → k i ≤ 1)
    (hsc : ∀ i, 1 ≤ i → i ≤ q → 0 ≤ s i * c (i - 1))
    (hstep : ∀ i < q, k (i + 1) * P i - 2 * s (i + 1) * c i ≤ P (i + 1)) :
    ∀ n ≤ q, (∏ i ∈ Icc 1 n, k i) - 2 * ∑ i ∈ Icc 1 n, s i * c (i - 1) ≤ P n := by
  intro n
  induction n with
  | zero => intro _; simp [hP0]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hst := hstep n (by omega)
    rw [prod_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), Nat.add_sub_cancel]
    have hk0' := hk0 (n + 1) (by omega) hn
    have hk1' := hk1 (n + 1) (by omega) hn
    have hS0 : 0 ≤ ∑ i ∈ Icc 1 n, s i * c (i - 1) :=
      sum_nonneg fun i hi => hsc i (mem_Icc.1 hi).1 (by have := (mem_Icc.1 hi).2; omega)
    nlinarith [mul_le_mul_of_nonneg_left ih' hk0', mul_le_mul_of_nonneg_right hk1' hS0]

/-- **CXS14 (17) with Cauchy–Schwarz and the geometric series**: if `0 ≤ e < 1` and
`∑_{j=1}^{q} s_j² ≤ ε`, then `∑_{j=1}^{q} s_j filt e s (j − 1) ≤ ε · e/(1 − e)`. -/
lemma sum_mul_filt_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) {s : ℕ → ℝ} {q : ℕ} {ε : ℝ}
    (hsum : ∑ j ∈ Icc 1 q, s j ^ 2 ≤ ε) :
    ∑ j ∈ Icc 1 q, s j * filt e s (j - 1) ≤ ε * (e / (1 - e)) := by
  have h1e : 0 < 1 - e := by linarith
  have hr : 0 ≤ e / (1 - e) := div_nonneg he0 h1e.le
  -- term by term
  have hterm : ∀ j ∈ Icc 1 q, s j * filt e s (j - 1) ≤
      e / (1 - e) * s j ^ 2 / 2 + filt e (fun i => s i ^ 2) (j - 1) / 2 := by
    intro j _
    have h := mul_filt_le he0 s (s j) (j - 1)
    have hg := filt_one_le he0 he1 (j - 1)
    have := mul_le_mul_of_nonneg_right hg (sq_nonneg (s j))
    linarith
  have hV : ∑ j ∈ Icc 1 q, filt e (fun i => s i ^ 2) (j - 1) ≤ e / (1 - e) * ε := by
    have h := sum_filt_le he1 (fun i => s i ^ 2) q
    have hVq : 0 ≤ filt e (fun i => s i ^ 2) q / (1 - e) :=
      div_nonneg (filt_nonneg he0 fun i _ _ => sq_nonneg (s i)) h1e.le
    rw [sum_Icc_one]
    simp only [Nat.add_sub_cancel]
    have := mul_le_mul_of_nonneg_left hsum hr
    linarith
  calc ∑ j ∈ Icc 1 q, s j * filt e s (j - 1)
      ≤ ∑ j ∈ Icc 1 q, (e / (1 - e) * s j ^ 2 / 2 + filt e (fun i => s i ^ 2) (j - 1) / 2) :=
        sum_le_sum hterm
    _ = e / (1 - e) / 2 * ∑ j ∈ Icc 1 q, s j ^ 2 +
          (∑ j ∈ Icc 1 q, filt e (fun i => s i ^ 2) (j - 1)) / 2 := by
        rw [mul_sum, Finset.sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ e / (1 - e) / 2 * ε + e / (1 - e) * ε / 2 := by
        have := mul_le_mul_of_nonneg_left hsum (div_nonneg hr zero_le_two)
        linarith
    _ = ε * (e / (1 - e)) := by ring

end QCertBench.RMWEAK.Seq
