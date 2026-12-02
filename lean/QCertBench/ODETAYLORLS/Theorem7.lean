import QCertBench.ODETAYLORLS.Theorem6
import QCertBench.ODETAYLORLS.Statement2

/-!
# ODETAYLORLS: Theorem 7, the success probability

BCOW17's proof (pp. 11–12), with `q = ‖x(mh)‖` and `g = max_{t∈[0,mh]} ‖x(t)‖/q`:
* `|x_{m,j}⟩ = |x_{m,0}⟩` (the idle rows), so `‖|x⟩‖² = (p+1)‖|x_{m,0}⟩‖² + ‖|x_bad⟩‖²` (Eq. (94));
* Theorem 6 and the choice of `k` give `‖|x_{i,0}⟩ − x(ih)‖ ≤ 0.04q` (Eq. (95)), so `‖|x_{i,0}⟩‖ ≤ 1.04gq`
  and `‖|x_{m,0}⟩‖ ≥ 0.96q` (Eqs. (96)–(97));
* the Taylor rows give `‖|x_{i,j}⟩‖ ≤ ‖|x_{i,1}⟩‖/j!` (Eqs. (98)–(99)), and the step rows
  `(3 − e)‖|x_{i,1}⟩‖ ≤ 2.08gq` (Eqs. (100)–(102));
* `‖|x_bad⟩‖² ≤ (1.04² + 1.28·2.08²/(3−e)²)mg²q² ≤ 70.9mg²q²` (Eqs. (103)–(104)).

Two points the source leaves implicit are proved here. `g` is a supremum, and it bounds `‖x(t)‖/q` because
`‖x(t)‖ ≤ ‖V‖(‖V⁻¹x_in‖ + t‖V⁻¹b‖)` on `[0, mh]` (`norm_odeSol_le`, from `|e^{tλ}| ≤ 1` and `|ψ(λ, t)| ≤ t`);
the same bound gives `q ≤ κ_V(‖x_in‖ + mh‖b‖)`, so `(k+1)! ≥ 70m ≥ 2m`, the hypothesis of Theorem 6.
The last step is Eq. (105) with `(p + 1)(0.96q)²` from Eq. (94) in the denominator (`Statement2.lean`).
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

lemma norm_toLp_mulVec_le (V : Matrix (Fin N) (Fin N) ℂ) (f : Fin N → ℂ) :
    ‖(WithLp.toLp 2 (V *ᵥ f) : EuclideanSpace ℂ (Fin N))‖ ≤
      ‖V‖ * ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (Fin N))‖ :=
  Matrix.l2_opNorm_mulVec V (WithLp.toLp 2 f)

lemma toLp_sum {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℂ) :
    (WithLp.toLp 2 (∑ i ∈ s, f i) : EuclideanSpace ℂ (Fin N)) = ∑ i ∈ s, WithLp.toLp 2 (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, WithLp.toLp_add, ih]

/-! ## `x(t)` is bounded on `[0, T]`, so `g` bounds `‖x(t)‖/‖x(T)‖` -/

/-- `|ψ(λ, t)| ≤ t` for `Re λ ≤ 0`, `t ≥ 0`: `|e^{tλ} − 1| ≤ t|λ|` (module `Taylor`, `n = 0`). -/
lemma norm_psi_le {l : ℂ} (hl : l.re ≤ 0) {t : ℝ} (ht : 0 ≤ t) : ‖psi l t‖ ≤ t := by
  by_cases h0 : l = 0
  · subst h0
    rw [psi_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  · have hz : ((t : ℂ) * l).re ≤ 0 := by rw [Complex.re_ofReal_mul]; nlinarith
    have h1 := norm_exp_sub_taylor_le 0 ((t : ℂ) * l) hz
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h1
    have hl0 : 0 < ‖l‖ := norm_pos_iff.2 h0
    refine le_of_mul_le_mul_left ?_ hl0
    rw [← norm_mul, mul_psi, mul_comm ‖l‖ t]
    calc ‖Complex.exp (t * l) - 1‖ ≤ ‖(t : ℂ) * l‖ := h1
      _ = t * ‖l‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

/-- `‖x(t)‖ ≤ ‖V‖(‖V⁻¹x_in‖ + t‖V⁻¹b‖)` for `t ≥ 0`. -/
lemma norm_odeSol_le {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (hlam : ∀ a, (lam a).re ≤ 0) (xin b : EuclideanSpace ℂ (Fin N))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖odeSol A xin b t‖ ≤ ‖V‖ * (‖(WithLp.toLp 2 (V⁻¹ *ᵥ xin.ofLp) : EuclideanSpace ℂ (Fin N))‖ +
      t * ‖(WithLp.toLp 2 (V⁻¹ *ᵥ b.ofLp) : EuclideanSpace ℂ (Fin N))‖) := by
  rw [show ‖odeSol A xin b t‖ =
    ‖(WithLp.toLp 2 (odeSol A xin b t).ofLp : EuclideanSpace ℂ (Fin N))‖ from rfl, odeSol_ofLp hV hA]
  refine (norm_toLp_mulVec_le V _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hsplit : (WithLp.toLp 2 (fun a => Complex.exp (t * lam a) * (V⁻¹ *ᵥ xin.ofLp) a +
      psi (lam a) t * (V⁻¹ *ᵥ b.ofLp) a) : EuclideanSpace ℂ (Fin N)) =
      WithLp.toLp 2 (fun a => Complex.exp (t * lam a) * (V⁻¹ *ᵥ xin.ofLp) a) +
        WithLp.toLp 2 (fun a => psi (lam a) t * (V⁻¹ *ᵥ b.ofLp) a) := by
    rw [← WithLp.toLp_add]; rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_toLp_mul_le (fun a => Complex.exp (t * lam a)) (V⁻¹ *ᵥ xin.ofLp) zero_le_one
      fun a => norm_exp_le_one ?_).trans (le_of_eq (one_mul _))
    rw [Complex.re_ofReal_mul]; nlinarith [hlam a]
  · exact norm_toLp_mul_le (fun a => psi (lam a) t) (V⁻¹ *ᵥ b.ofLp) ht fun a => norm_psi_le (hlam a) ht

/-- `g ≥ 1`, and `‖x(t)‖ ≤ g‖x(T)‖` on `[0, T]`. -/
lemma gRatio_spec {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (hlam : ∀ a, (lam a).re ≤ 0) (xin b : EuclideanSpace ℂ (Fin N))
    {T : ℝ} (hT : 0 ≤ T) (hq : 0 < ‖odeSol A xin b T‖) :
    1 ≤ gRatio A xin b T ∧
      ∀ t ∈ Set.Icc 0 T, ‖odeSol A xin b t‖ ≤ gRatio A xin b T * ‖odeSol A xin b T‖ := by
  have hbdd : BddAbove ((fun t => ‖odeSol A xin b t‖ / ‖odeSol A xin b T‖) '' Set.Icc 0 T) := by
    refine ⟨‖V‖ * (‖(WithLp.toLp 2 (V⁻¹ *ᵥ xin.ofLp) : EuclideanSpace ℂ (Fin N))‖ +
      T * ‖(WithLp.toLp 2 (V⁻¹ *ᵥ b.ofLp) : EuclideanSpace ℂ (Fin N))‖) / ‖odeSol A xin b T‖, ?_⟩
    rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine div_le_div_of_nonneg_right ((norm_odeSol_le hV hA hlam xin b ht0).trans ?_) hq.le
    gcongr
  have hmem : ∀ t ∈ Set.Icc 0 T, ‖odeSol A xin b t‖ / ‖odeSol A xin b T‖ ≤ gRatio A xin b T :=
    fun t ht => le_csSup hbdd (Set.mem_image_of_mem _ ht)
  refine ⟨?_, fun t ht => ?_⟩
  · have h := hmem T ⟨hT, le_rfl⟩
    rwa [div_self hq.ne'] at h
  · exact (div_le_iff₀ hq).1 (hmem t ht)

/-! ## The rows of the linear system at its solution (Eqs. (11)–(15)) -/

lemma cMat_sol (A : Matrix (Fin N) (Fin N) ℂ) (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N)) :
    cMat m k p ((h : ℂ) • A) *ᵥ (sol m k p A h xin b).ofLp = (rhs m k p h xin b).ofLp := by
  rw [sol, Matrix.ofLp_toEuclideanCLM, mulVec_mulVec, cMat_mul_inv, one_mulVec]

lemma rhs_zero {m k p : ℕ} {h : ℝ} {xin b : EuclideanSpace ℂ (Fin N)} {pos : ℕ}
    (hpos : pos < dim m k p) (h0 : pos ≠ 0) (h1 : ∀ i < m, pos ≠ i * (k + 1) + 1) (a : Fin N) :
    (rhs m k p h xin b).ofLp (⟨pos, hpos⟩, a) = 0 := by
  simp only [rhs, WithLp.ofLp_toLp]
  rw [ite_eq_right h0, Finset.sum_eq_zero fun i hi => ite_eq_right (h1 i (Finset.mem_range.1 hi)),
    mul_zero, add_zero]

/-- `‖|x_n⟩‖`, the norm of the block at the position `n`. -/
def nb {D : ℕ} (x : Fin D × Fin N → ℂ) (n : ℕ) : ℝ :=
  ‖(WithLp.toLp 2 (bv x n) : EuclideanSpace ℂ (Fin N))‖

lemma norm_sq_eq_nb {D : ℕ} (v : EuclideanSpace ℂ (Fin D × Fin N)) :
    ‖v‖ ^ 2 = ∑ n ∈ range D, nb v.ofLp n ^ 2 := by
  rw [norm_sq_eq_bv]
  exact Finset.sum_congr rfl fun n _ =>
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (bv v.ofLp n) : EuclideanSpace ℂ (Fin N))).symm

section SolRows

variable (A : Matrix (Fin N) (Fin N) ℂ) (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N))

/-- **The Taylor rows** `j ≥ 2`: `|x_{i,j}⟩ = (Ah/j)|x_{i,j−1}⟩` (Eq. (98)). -/
lemma sol_taylor {i j : ℕ} (hi : i < m) (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    bv (sol m k p A h xin b).ofLp (i * (k + 1) + j) =
      ((j : ℂ)⁻¹ • ((h : ℂ) • A)) *ᵥ bv (sol m k p A h xin b).ofLp (i * (k + 1) + j - 1) := by
  have hl : i * (k + 1) + j < dim m k p := by
    have := taylor_lt_mk (m := m) hi hjk; unfold dim; omega
  have hr : ∀ a, (rhs m k p h xin b).ofLp (⟨i * (k + 1) + j, hl⟩, a) = 0 := fun a =>
    rhs_zero hl (by omega) (fun i' _ he => by
      have := pos_unique (k := k) (by omega) (by omega) he; omega) a
  funext a
  have h1 := congrFun (cMat_sol A m k p h xin b) (⟨i * (k + 1) + j, hl⟩, a)
  rw [row_taylor m k p _ _ hi (by omega) hjk hl, hr] at h1
  exact sub_eq_zero.1 h1

/-- **The step rows**: `|x_{i+1,0}⟩ = Σ_{j≤k} |x_{i,j}⟩` (Eq. (12)). -/
lemma sol_step (hk : 1 ≤ k) {i : ℕ} (hi : i < m) :
    bv (sol m k p A h xin b).ofLp ((i + 1) * (k + 1)) =
      ∑ j ∈ range (k + 1), bv (sol m k p A h xin b).ofLp (i * (k + 1) + j) := by
  have hle : (i + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi
  have hl : (i + 1) * (k + 1) < dim m k p := by unfold dim; omega
  have hr : ∀ a, (rhs m k p h xin b).ofLp (⟨(i + 1) * (k + 1), hl⟩, a) = 0 := fun a =>
    rhs_zero hl (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos k)).ne'
      (fun i' _ he => step_ne_taylor (le_refl 1) hk he) a
  funext a
  have h1 := congrFun (cMat_sol A m k p h xin b) (⟨(i + 1) * (k + 1), hl⟩, a)
  rw [row_step m k p _ _ hi hl, hr] at h1
  rw [Finset.sum_apply]
  exact sub_eq_zero.1 h1

/-- **The idle rows**: `|x_{m,j}⟩ = |x_{m,j−1}⟩` (Eq. (15)). -/
lemma sol_idle {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    bv (sol m k p A h xin b).ofLp (m * (k + 1) + j) =
      bv (sol m k p A h xin b).ofLp (m * (k + 1) + j - 1) := by
  have hl : m * (k + 1) + j < dim m k p := by unfold dim; omega
  have hr : ∀ a, (rhs m k p h xin b).ofLp (⟨m * (k + 1) + j, hl⟩, a) = 0 := fun a =>
    rhs_zero hl (by omega) (fun i' hi' he => by
      have h2 : (i' + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi'
      rw [succ_mul_eq] at h2; omega) a
  funext a
  have h1 := congrFun (cMat_sol A m k p h xin b) (⟨m * (k + 1) + j, hl⟩, a)
  rw [row_idle m k p _ _ hj1 hjp hl, hr] at h1
  exact sub_eq_zero.1 h1

lemma sol_final : ∀ j ≤ p, bv (sol m k p A h xin b).ofLp (m * (k + 1) + j) =
    bv (sol m k p A h xin b).ofLp (m * (k + 1)) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [sol_idle A m k p h xin b (by omega) hj,
      show m * (k + 1) + (j + 1) - 1 = m * (k + 1) + j by omega, ih (by omega)]

/-- **Eq. (99)**: `‖|x_{i,j}⟩‖ ≤ ‖|x_{i,1}⟩‖/j!` for `1 ≤ j ≤ k`. -/
lemma nb_taylor_le (hAh : ‖(h : ℂ) • A‖ ≤ 1) {i : ℕ} (hi : i < m) :
    ∀ j, 1 ≤ j → j ≤ k → nb (sol m k p A h xin b).ofLp (i * (k + 1) + j) ≤
      nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) / j ! := by
  intro j hj1
  induction j, hj1 using Nat.le_induction with
  | base => intro _; simp
  | succ j hj ih =>
    intro hjk
    have hn : ‖((j + 1 : ℕ) : ℂ)⁻¹ • ((h : ℂ) • A)‖ ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
      rw [norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hAh (by positivity)
    have hrow := sol_taylor A m k p h xin b hi (by omega : 2 ≤ j + 1) hjk
    rw [show i * (k + 1) + (j + 1) - 1 = i * (k + 1) + j by omega] at hrow
    calc nb (sol m k p A h xin b).ofLp (i * (k + 1) + (j + 1)) ≤
          ‖((j + 1 : ℕ) : ℂ)⁻¹ • ((h : ℂ) • A)‖ * nb (sol m k p A h xin b).ofLp (i * (k + 1) + j) := by
          rw [nb, nb, hrow]; exact norm_toLp_mulVec_le _ _
      _ ≤ 1 / ((j + 1 : ℕ) : ℝ) * (nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) / j !) :=
          mul_le_mul hn (ih (by omega)) (norm_nonneg _) (by positivity)
      _ = nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) / (j + 1)! := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring

end SolRows

lemma sum_split3 {β : Type*} [AddCommMonoid β] (f : ℕ → β) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ range (k + 1), f j = f 0 + f 1 + ∑ j ∈ Ico 1 k, f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
  simp only [zero_add]
  abel

/-- `Σ_{j=2}^k 1/j! ≤ e − 2`. -/
lemma sum_tail_le {k : ℕ} (hk : 1 ≤ k) : ∑ j ∈ Ico 1 k, (1 : ℝ) / (j + 1)! ≤ Real.exp 1 - 2 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (k + 1)
  rw [sum_split3 _ hk] at h
  simp only [one_pow, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
  linarith

/-- **Eq. (104)**: `Σ_{j=1}^k 1/(j!)² ≤ I_0(2) − 1 < 1.28`. -/
lemma sum_sq_tail_le (k : ℕ) : ∑ j ∈ range k, ((1 : ℝ) / (j + 1)!) ^ 2 ≤ 1.28 := by
  have h := sum_invFactSq_le_I0two (range (k + 1))
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_pow] at h
  linarith [I0two_lt]

/-- **Eq. (103)**: `1.04² + 1.28 · 2.08²/(3 − e)² ≤ 70.9`. -/
lemma const_709 : (1.04 : ℝ) ^ 2 + 1.28 * (2.08 / (3 - Real.exp 1)) ^ 2 ≤ 70.9 := by
  have he := Real.exp_one_lt_d9
  have hd : (0.2817181714 : ℝ) < 3 - Real.exp 1 := by linarith
  have h3 : 0 < (3 - Real.exp 1) ^ 2 := by positivity
  have h1 : 1.28 * (2.08 / (3 - Real.exp 1)) ^ 2 ≤ 69.8184 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ h3]
    nlinarith
  linarith [show (1.04 : ℝ) ^ 2 = 1.0816 by norm_num]

/-- **Eqs. (100)–(101)**: `(3 − e)‖|x_{i,1}⟩‖ ≤ ‖|x_{i+1,0}⟩‖ + ‖|x_{i,0}⟩‖`. -/
lemma nb_one_le (A : Matrix (Fin N) (Fin N) ℂ) (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N))
    (hk : 1 ≤ k) (hAh : ‖(h : ℂ) • A‖ ≤ 1) {i : ℕ} (hi : i < m) :
    (3 - Real.exp 1) * nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) ≤
      nb (sol m k p A h xin b).ofLp ((i + 1) * (k + 1)) + nb (sol m k p A h xin b).ofLp (i * (k + 1)) := by
  have hs := sol_step A m k p h xin b hk hi
  rw [sum_split3 _ hk, add_zero] at hs
  have htay : ∀ j ∈ Ico 1 k, nb (sol m k p A h xin b).ofLp (i * (k + 1) + (j + 1)) ≤
      nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) / (j + 1)! := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact nb_taylor_le A m k p h xin b hAh hi (j + 1) (by omega) (by omega)
  set x := (sol m k p A h xin b).ofLp with hx
  set T := ∑ j ∈ Ico 1 k, bv x (i * (k + 1) + (j + 1)) with hT
  have h1 : bv x (i * (k + 1) + 1) = bv x ((i + 1) * (k + 1)) - bv x (i * (k + 1)) - T := by
    rw [hs]; abel
  have hTn : ‖(WithLp.toLp 2 T : EuclideanSpace ℂ (Fin N))‖ ≤
      nb x (i * (k + 1) + 1) * (Real.exp 1 - 2) := by
    rw [hT, toLp_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Ico 1 k, nb x (i * (k + 1) + (j + 1)) ≤
          ∑ j ∈ Ico 1 k, nb x (i * (k + 1) + 1) / (j + 1)! := Finset.sum_le_sum htay
      _ = nb x (i * (k + 1) + 1) * ∑ j ∈ Ico 1 k, (1 : ℝ) / (j + 1)! := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ nb x (i * (k + 1) + 1) * (Real.exp 1 - 2) :=
          mul_le_mul_of_nonneg_left (sum_tail_le hk) (norm_nonneg _)
  have hle : nb x (i * (k + 1) + 1) ≤
      nb x ((i + 1) * (k + 1)) + nb x (i * (k + 1)) + nb x (i * (k + 1) + 1) * (Real.exp 1 - 2) := by
    calc nb x (i * (k + 1) + 1) = ‖(WithLp.toLp 2 (bv x ((i + 1) * (k + 1))) : EuclideanSpace ℂ (Fin N)) -
          WithLp.toLp 2 (bv x (i * (k + 1))) - WithLp.toLp 2 T‖ := by
          rw [nb, h1, WithLp.toLp_sub, WithLp.toLp_sub]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hTn)
  linarith

/-- **The arithmetic of Eq. (105)**, with `(p + 1)‖|x_{m,0}⟩‖²` from Eq. (94), and of the remark after
Theorem 7 (`B = ‖|x_bad⟩‖²`, `U = ‖|x_{m,0}⟩‖`, `s = ‖|x⟩‖`, `M = m`, `P = p`). -/
lemma final_arith {B U q g M P s : ℝ} (hB : B ≤ 70.9 * M * g ^ 2 * q ^ 2) (hB0 : 0 ≤ B)
    (hU : 0.96 * q ≤ U) (hq : 0 < q) (hg : 1 ≤ g) (hM : 1 ≤ M) (hP : 0 ≤ P) (hs0 : 0 ≤ s)
    (hs : s ^ 2 = B + (P + 1) * U ^ 2) :
    1 / √(P + 1 + 77 * M * g ^ 2) ≤ U / s ∧
      (M ≤ P + 1 → 1 / (78 * g ^ 2) ≤ (P + 1) * U ^ 2 / s ^ 2) := by
  have hUpos : 0 < U := by linarith
  have hU2 : 0.9216 * q ^ 2 ≤ U ^ 2 := by
    calc 0.9216 * q ^ 2 = (0.96 * q) ^ 2 := by ring
      _ ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) hU 2
  have hG : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hS0 : 0 < s ^ 2 := by rw [hs]; positivity
  have hsp : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hS0; norm_num at hS0
  have hX1 : 0 ≤ M * g ^ 2 * q ^ 2 := by positivity
  refine ⟨?_, fun hMP => ?_⟩
  · have hK : 0 < P + 1 + 77 * M * g ^ 2 := by positivity
    have hBU : B ≤ 77 * M * g ^ 2 * U ^ 2 := by
      have h1 : 70.9 * M * g ^ 2 * q ^ 2 ≤ 77 * M * g ^ 2 * (0.9216 * q ^ 2) := by linarith
      have h2 : 77 * M * g ^ 2 * (0.9216 * q ^ 2) ≤ 77 * M * g ^ 2 * U ^ 2 := by gcongr
      linarith
    have hS : s ^ 2 ≤ (P + 1 + 77 * M * g ^ 2) * U ^ 2 := by
      have e : (P + 1 + 77 * M * g ^ 2) * U ^ 2 = (P + 1) * U ^ 2 + 77 * M * g ^ 2 * U ^ 2 := by ring
      rw [hs, e]; linarith
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 hK) hsp, one_mul]
    calc s = √(s ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((P + 1 + 77 * M * g ^ 2) * U ^ 2) := Real.sqrt_le_sqrt hS
      _ = U * √(P + 1 + 77 * M * g ^ 2) := by
          rw [Real.sqrt_mul hK.le, Real.sqrt_sq hUpos.le, mul_comm]
  · have hX2 : 0 ≤ P * g ^ 2 * q ^ 2 := by positivity
    have hX3 : 0 ≤ g ^ 2 * q ^ 2 := by positivity
    have hBU : B ≤ 77 * (P + 1) * g ^ 2 * U ^ 2 := by
      have h1 : 70.9 * M * g ^ 2 * q ^ 2 ≤ 70.9 * (P + 1) * g ^ 2 * q ^ 2 := by gcongr
      have h2 : 70.9 * (P + 1) * g ^ 2 * q ^ 2 ≤ 77 * (P + 1) * g ^ 2 * (0.9216 * q ^ 2) := by
        linarith
      have h3 : 77 * (P + 1) * g ^ 2 * (0.9216 * q ^ 2) ≤ 77 * (P + 1) * g ^ 2 * U ^ 2 := by gcongr
      linarith
    rw [div_le_div_iff₀ (by positivity) hS0, one_mul, hs]
    have h4 : (P + 1) * U ^ 2 ≤ (P + 1) * U ^ 2 * g ^ 2 := le_mul_of_one_le_right (by positivity) hG
    have e : (P + 1) * U ^ 2 * (78 * g ^ 2) =
        77 * (P + 1) * g ^ 2 * U ^ 2 + (P + 1) * U ^ 2 * g ^ 2 := by ring
    linarith

/-- **Theorem 7 with `p + 1` final-time blocks** (BCOW17 p. 11) and the remark after it (p. 13). -/
theorem theorem7' : Theorem7' := by
  intro N A V lam h xin b m k p hV hA hlam hh hAh hm hk hp hq hkf
  have hk1 : 1 ≤ k := by omega
  have hT : (0 : ℝ) ≤ m * h := by positivity
  obtain ⟨hg1, hgle⟩ := gRatio_spec hV hA hlam xin b hT hq
  have hF : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  have h70 : 70 * (‖V‖ * ‖V⁻¹‖) * m * (‖xin‖ + m * h * ‖b‖) ≤
      (k + 1)! * ‖odeSol A xin b (m * h)‖ := (div_le_iff₀ hq).1 hkf
  -- `q ≤ κ_V(‖x_in‖ + mh‖b‖)`
  have hqX : ‖odeSol A xin b (m * h)‖ ≤ ‖V‖ * ‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖) := by
    have hy : ‖(WithLp.toLp 2 (V⁻¹ *ᵥ xin.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ ‖V⁻¹‖ * ‖xin‖ :=
      Matrix.l2_opNorm_mulVec V⁻¹ xin
    have hc : ‖(WithLp.toLp 2 (V⁻¹ *ᵥ b.ofLp) : EuclideanSpace ℂ (Fin N))‖ ≤ ‖V⁻¹‖ * ‖b‖ :=
      Matrix.l2_opNorm_mulVec V⁻¹ b
    calc _ ≤ _ := norm_odeSol_le hV hA hlam xin b hT
      _ ≤ ‖V‖ * (‖V⁻¹‖ * ‖xin‖ + m * h * (‖V⁻¹‖ * ‖b‖)) := by gcongr
      _ = _ := by ring
  -- `(k+1)! ≥ 70m ≥ 2m`, the hypothesis of Theorem 6
  have hfac : 2 * m ≤ (k + 1)! := by
    have hm0 : (0 : ℝ) ≤ 70 * m := by positivity
    have h1 := mul_le_mul_of_nonneg_left hqX hm0
    have h2 : (70 * m : ℝ) * ‖odeSol A xin b (m * h)‖ ≤ (k + 1)! * ‖odeSol A xin b (m * h)‖ := by
      linarith
    have h3 : (70 * m : ℝ) ≤ (k + 1)! := le_of_mul_le_mul_right h2 hq
    have h4 : ((2 * m : ℕ) : ℝ) ≤ (k + 1)! := by push_cast; linarith
    exact_mod_cast h4
  have h6 := theorem6 N A V lam h xin b m k p hV hA hlam hh hAh hm hk hp hfac
  -- Eq. (95)
  have hclose : ∀ i ≤ m, ‖odeSol A xin b (i * h) - blk (sol m k p A h xin b) (i * (k + 1))‖ ≤
      0.04 * ‖odeSol A xin b (m * h)‖ := by
    intro i hi
    refine (h6 i hi).trans ?_
    rw [div_le_iff₀ hF]
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
    have hκX : 0 ≤ ‖V‖ * ‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hi' hκX
    linarith
  -- Eqs. (96)–(97)
  have hup : ∀ i ≤ m, nb (sol m k p A h xin b).ofLp (i * (k + 1)) ≤
      1.04 * gRatio A xin b (m * h) * ‖odeSol A xin b (m * h)‖ := by
    intro i hi
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
    have h1 := hclose i hi
    have h2 := hgle (i * h) ⟨by positivity, mul_le_mul_of_nonneg_right hi' hh.le⟩
    have h3 := norm_sub_norm_le (blk (sol m k p A h xin b) (i * (k + 1))) (odeSol A xin b (i * h))
    rw [norm_sub_rev] at h3
    have h4 := le_mul_of_one_le_left hq.le hg1
    show ‖blk (sol m k p A h xin b) (i * (k + 1))‖ ≤ _
    linarith
  have hlow : 0.96 * ‖odeSol A xin b (m * h)‖ ≤ nb (sol m k p A h xin b).ofLp (m * (k + 1)) := by
    have h1 := hclose m le_rfl
    have h3 := norm_sub_norm_le (odeSol A xin b (m * h)) (blk (sol m k p A h xin b) (m * (k + 1)))
    show _ ≤ ‖blk (sol m k p A h xin b) (m * (k + 1))‖
    linarith
  have he : 0 < 3 - Real.exp 1 := by linarith [Real.exp_one_lt_d9]
  -- Eqs. (100)–(102)
  have hone : ∀ i < m, nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) ≤
      2.08 * gRatio A xin b (m * h) * ‖odeSol A xin b (m * h)‖ / (3 - Real.exp 1) := by
    intro i hi
    have h1 := nb_one_le A m k p h xin b hk1 hAh hi
    have h2 := hup (i + 1) hi
    have h3 := hup i hi.le
    rw [le_div_iff₀ he]
    linarith
  -- Eq. (103)
  have hbad : ∑ i ∈ range m, ∑ j ∈ range (k + 1), nb (sol m k p A h xin b).ofLp (i * (k + 1) + j) ^ 2 ≤
      70.9 * m * gRatio A xin b (m * h) ^ 2 * ‖odeSol A xin b (m * h)‖ ^ 2 := by
    have hper : ∀ i ∈ range m,
        ∑ j ∈ range (k + 1), nb (sol m k p A h xin b).ofLp (i * (k + 1) + j) ^ 2 ≤
          70.9 * gRatio A xin b (m * h) ^ 2 * ‖odeSol A xin b (m * h)‖ ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.sum_range_succ', add_zero]
      have h0 := hup i hi.le
      have h1 := hone i hi
      have hn1 : 0 ≤ nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) := norm_nonneg _
      have htail : ∑ j ∈ range k, nb (sol m k p A h xin b).ofLp (i * (k + 1) + (j + 1)) ^ 2 ≤
          nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) ^ 2 * 1.28 := by
        calc _ ≤ ∑ j ∈ range k,
              (nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) * (1 / (j + 1)!)) ^ 2 := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              have := nb_taylor_le A m k p h xin b hAh hi (j + 1) (by omega) (by omega)
              exact pow_le_pow_left₀ (norm_nonneg _) (by rw [mul_one_div]; exact this) 2
          _ = nb (sol m k p A h xin b).ofLp (i * (k + 1) + 1) ^ 2 *
                ∑ j ∈ range k, ((1 : ℝ) / (j + 1)!) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_tail_le k) (by positivity)
      have hb0 : nb (sol m k p A h xin b).ofLp (i * (k + 1)) ^ 2 ≤
          (1.04 * gRatio A xin b (m * h) * ‖odeSol A xin b (m * h)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h0 2
      have hb1 := pow_le_pow_left₀ hn1 h1 2
      have hgq : 0 ≤ gRatio A xin b (m * h) ^ 2 * ‖odeSol A xin b (m * h)‖ ^ 2 := by positivity
      have hc' := mul_le_mul_of_nonneg_right const_709 hgq
      have e : (2.08 * gRatio A xin b (m * h) * ‖odeSol A xin b (m * h)‖ / (3 - Real.exp 1)) ^ 2 *
          1.28 + (1.04 * gRatio A xin b (m * h) * ‖odeSol A xin b (m * h)‖) ^ 2 =
          ((1.04 : ℝ) ^ 2 + 1.28 * (2.08 / (3 - Real.exp 1)) ^ 2) *
            (gRatio A xin b (m * h) ^ 2 * ‖odeSol A xin b (m * h)‖ ^ 2) := by ring
      linarith
    calc _ ≤ ∑ _i ∈ range m, 70.9 * gRatio A xin b (m * h) ^ 2 * ‖odeSol A xin b (m * h)‖ ^ 2 :=
          Finset.sum_le_sum hper
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Eq. (94)
  have hfinal : ∀ j ≤ p, nb (sol m k p A h xin b).ofLp (m * (k + 1) + j) =
      nb (sol m k p A h xin b).ofLp (m * (k + 1)) := by
    intro j hj
    rw [nb, nb, sol_final A m k p h xin b j hj]
  have hgood : ∑ j ∈ range (p + 1), nb (sol m k p A h xin b).ofLp (m * (k + 1) + j) ^ 2 =
      (p + 1) * nb (sol m k p A h xin b).ofLp (m * (k + 1)) ^ 2 := by
    have hc : ∑ j ∈ range (p + 1), nb (sol m k p A h xin b).ofLp (m * (k + 1) + j) ^ 2 =
        ∑ _j ∈ range (p + 1), nb (sol m k p A h xin b).ofLp (m * (k + 1)) ^ 2 :=
      Finset.sum_congr rfl fun j hj =>
        congrArg (· ^ 2) (hfinal j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hSeq : ‖sol m k p A h xin b‖ ^ 2 =
      ∑ i ∈ range m, ∑ j ∈ range (k + 1), nb (sol m k p A h xin b).ofLp (i * (k + 1) + j) ^ 2 +
        (p + 1) * nb (sol m k p A h xin b).ofLp (m * (k + 1)) ^ 2 := by
    rw [norm_sq_eq_nb, sum_positions (fun n => nb (sol m k p A h xin b).ofLp n ^ 2) m k p, hgood]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨c1, c2⟩ := final_arith hbad (by positivity) hlow hq hg1 hm1 (Nat.cast_nonneg p)
    (norm_nonneg _) hSeq
  refine ⟨fun j hj => ?_, fun hpm => ?_⟩
  · rw [show ‖blk (sol m k p A h xin b) (m * (k + 1) + j)‖ =
      nb (sol m k p A h xin b).ofLp (m * (k + 1)) from hfinal j hj]
    exact c1
  · have hmp : (m : ℝ) ≤ p + 1 := by
      have : (m : ℝ) = p := by exact_mod_cast hpm.symm
      linarith
    rw [finalProb, show (∑ j ∈ range (p + 1), ‖blk (sol m k p A h xin b) (m * (k + 1) + j)‖ ^ 2) =
      (p + 1) * nb (sol m k p A h xin b).ofLp (m * (k + 1)) ^ 2 from hgood]
    exact c2 hmp

end

end QCertBench.ODETAYLORLS
