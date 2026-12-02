import QCertBench.ODETAYLORLS.Lemma3

/-!
# ODETAYLORLS: Lemma 4, `‖C_{m,k,p}(A)‖ ≤ 2√k`, and Theorem 5

BCOW17's proof of Lemma 4 (p. 8): `C = C_1 + C_2 + C_3` (Eqs. (65)–(68)) with `C_1` the identity, `C_2`
the step rows (`−Σ_{j≤k} x_{i,j}` at the position `(i+1)(k+1)`), and `C_3` the Taylor rows
(`−(A/j)x_{i,j−1}`) and the idle rows (`−x_{j−1}`); `‖C_2‖ = √(k+1)` and `‖C_3‖ = max{‖A‖, 1} = 1`
("from a calculation of `C_2†C_2` and `C_3†C_3`"), so `‖C‖ ≤ 1 + √(k+1) + 1 ≤ 2√k` (Eq. (69)).
Here `C_2 x` and `C_3 x` are bounded vector by vector (`norm_fS_le`, `norm_fT_le`): each row of
`C_2 x` or `C_3 x` takes blocks of `x` at positions that no other row uses (`sum_sq_scatter_le`), and
Cauchy–Schwarz on the `k + 1` blocks of a step gives the factor `√(k+1)`.

Theorem 5 (p. 8) is Lemma 3 times Lemma 4; `‖A‖ ≤ 1` bounds the eigenvalues (`norm_eig_le`).
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-! ## Vectors by position -/

/-- A vector of `ℂ^D ⊗ ℂ^N` from its blocks by position. -/
def lift (D : ℕ) (F : ℕ → Fin N → ℂ) : EuclideanSpace ℂ (Fin D × Fin N) :=
  WithLp.toLp 2 fun y => F y.1 y.2

lemma norm_sq_lift (D : ℕ) (F : ℕ → Fin N → ℂ) :
    ‖lift D F‖ ^ 2 = ∑ n ∈ range D, ∑ a, ‖F n a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun n => ∑ a, ‖F n a‖ ^ 2)]
  rfl

lemma norm_sq_eq_bv {D : ℕ} (v : EuclideanSpace ℂ (Fin D × Fin N)) :
    ‖v‖ ^ 2 = ∑ n ∈ range D, ∑ a, ‖bv v.ofLp n a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun n => ∑ a, ‖bv v.ofLp n a‖ ^ 2)]
  simp [bv]

lemma norm_le_of_sq_le {x y c : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (h : x ^ 2 ≤ c ^ 2 * y ^ 2)
    (hx : 0 ≤ x) : x ≤ c * y := by
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h

/-- **Rows at distinct positions**: if the row at the position `π q` is `w_q` (and other rows are `0`),
with `π` injective, the squared norm is `Σ_q ‖w_q‖²` at most. -/
lemma sum_sq_scatter_le {ι : Type*} (s : Finset ι) (π : ι → ℕ) (hπ : Set.InjOn π s)
    (w : ι → Fin N → ℂ) (D : ℕ) :
    ∑ n ∈ range D, ∑ a, ‖∑ q ∈ s, (if n = π q then w q a else 0)‖ ^ 2 ≤
      ∑ q ∈ s, ∑ a, ‖w q a‖ ^ 2 := by
  have h1 : ∀ n a, ‖∑ q ∈ s, (if n = π q then w q a else 0)‖ ^ 2 =
      ∑ q ∈ s, (if n = π q then ‖w q a‖ ^ 2 else 0) := by
    intro n a
    by_cases h : ∃ q ∈ s, n = π q
    · obtain ⟨q, hq, rfl⟩ := h
      have hz : ∀ q' ∈ s, q' ≠ q → (if π q = π q' then w q' a else 0) = 0 := fun q' hq' hne =>
        ite_eq_right_iff.2 fun he => absurd (hπ hq' hq he.symm) hne
      have hz' : ∀ q' ∈ s, q' ≠ q → (if π q = π q' then ‖w q' a‖ ^ 2 else 0) = 0 :=
        fun q' hq' hne => ite_eq_right_iff.2 fun he => absurd (hπ hq' hq he.symm) hne
      rw [Finset.sum_eq_single_of_mem q hq hz, Finset.sum_eq_single_of_mem q hq hz']
      simp
    · have hz : ∀ q ∈ s, (if n = π q then w q a else 0) = 0 := fun q hq =>
        ite_eq_right_iff.2 fun he => absurd ⟨q, hq, he⟩ h
      have hz' : ∀ q ∈ s, (if n = π q then ‖w q a‖ ^ 2 else 0) = 0 := fun q hq =>
        ite_eq_right_iff.2 fun he => absurd ⟨q, hq, he⟩ h
      rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero hz']
      simp
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  exacts [le_rfl, by positivity]

/-! ## The terms `C_2` and `C_3` of Eq. (65) -/

/-- The step rows of `C x` (`−C_2 x`, Eq. (67)): `Σ_{j≤k} x_{i,j}` at the position `(i+1)(k+1)`. -/
def fS (m k : ℕ) {D : ℕ} (x : Fin D × Fin N → ℂ) (n : ℕ) (a : Fin N) : ℂ :=
  ∑ i ∈ range m, ∑ j ∈ range (k + 1),
    (if n = (i + 1) * (k + 1) then bv x (i * (k + 1) + j) a else 0)

/-- The Taylor rows of `C x` (the first part of `−C_3 x`, Eq. (68)). -/
def fTay (m k : ℕ) {D : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin D × Fin N → ℂ) (n : ℕ)
    (a : Fin N) : ℂ :=
  ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
    (if n = i * (k + 1) + j then (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a else 0)

/-- The idle rows of `C x` (the second part of `−C_3 x`, Eq. (68)). -/
def fIdle (m k p : ℕ) {D : ℕ} (x : Fin D × Fin N → ℂ) (n : ℕ) (a : Fin N) : ℂ :=
  ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p), (if n = j then bv x (j - 1) a else 0)

/-- `C x = x − C_2' x − C_3' x` (Eqs. (65)–(68)). -/
lemma op_cMat_eq (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin (dim m k p) × Fin N)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (cMat m k p M) v =
      lift _ (bv v.ofLp) - lift _ (fS m k v.ofLp) -
        lift _ (fun n a => fTay m k M v.ofLp n a + fIdle m k p v.ofLp n a) := by
  rw [show v = WithLp.toLp 2 v.ofLp from rfl, Matrix.toEuclideanCLM_toLp, lift, lift, lift,
    ← WithLp.toLp_sub, ← WithLp.toLp_sub]
  congr 1
  funext y
  rw [cMat_mulVec]
  simp only [Pi.sub_apply, fS, fTay, fIdle]
  ring

lemma sum_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ s.card * ∑ i ∈ s, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq

/-- `‖C_2 x‖² ≤ (k+1)‖x‖²`. -/
lemma norm_fS_le (m k p : ℕ) (x : Fin (dim m k p) × Fin N → ℂ) :
    ∑ n ∈ range (dim m k p), ∑ a, ‖fS m k x n a‖ ^ 2 ≤
      (k + 1) * ∑ n ∈ range (dim m k p), ∑ a, ‖bv x n a‖ ^ 2 := by
  have hS : ∀ n a, fS m k x n a = ∑ i ∈ range m,
      (if n = (i + 1) * (k + 1) then ∑ j ∈ range (k + 1), bv x (i * (k + 1) + j) a else 0) := by
    intro n a
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [hS]
  have hinj : Set.InjOn (fun i => (i + 1) * (k + 1)) (range m : Set ℕ) := fun i _ i' _ he => by
    have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) he; omega
  refine (sum_sq_scatter_le _ _ hinj _ _).trans ?_
  have hpos := sum_positions (fun n => ∑ a, ‖bv x n a‖ ^ 2) m k p
  have h0 : 0 ≤ ∑ j ∈ range (p + 1), ∑ a, ‖bv x (m * (k + 1) + j) a‖ ^ 2 := by positivity
  calc ∑ i ∈ range m, ∑ a, ‖∑ j ∈ range (k + 1), bv x (i * (k + 1) + j) a‖ ^ 2 ≤
        ∑ i ∈ range m, ∑ a, (k + 1) * ∑ j ∈ range (k + 1), ‖bv x (i * (k + 1) + j) a‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
        have := sum_sq_sum_le (range (k + 1)) fun j => bv x (i * (k + 1) + j) a
        simpa using this
    _ = (k + 1) * ∑ i ∈ range m, ∑ j ∈ range (k + 1), ∑ a, ‖bv x (i * (k + 1) + j) a‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (k + 1) * ∑ n ∈ range (dim m k p), ∑ a, ‖bv x n a‖ ^ 2 := by
        rw [hpos]; gcongr; linarith

/-- `‖(M/j) u‖ ≤ ‖u‖` for `‖M‖ ≤ 1`, `j ≥ 1`. -/
lemma sum_sq_mulVec_le (M : Matrix (Fin N) (Fin N) ℂ) (hM : ‖M‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (u : Fin N → ℂ) : ∑ a, ‖(((j : ℂ)⁻¹ • M) *ᵥ u) a‖ ^ 2 ≤ ∑ a, ‖u a‖ ^ 2 := by
  have hn : ‖(j : ℂ)⁻¹ • M‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    calc (j : ℝ)⁻¹ * ‖M‖ ≤ 1 * 1 :=
          mul_le_mul (inv_le_one_of_one_le₀ this) hM (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h := (Matrix.l2_opNorm_mulVec ((j : ℂ)⁻¹ • M) (WithLp.toLp 2 u)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2

lemma sum_Icc_one_sub (k : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Icc 1 k, f (j - 1) = ∑ j ∈ range k, f j := by
  rw [Icc_eq_Ico_succ, Finset.sum_Ico_eq_sum_range]
  simp

lemma sum_Icc_shift_sub (M p : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Icc (M + 1) (M + p), f (j - 1) = ∑ j ∈ range p, f (M + j) := by
  rw [Icc_eq_Ico_succ, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1; omega) fun j _ => ?_
  congr 1; omega

/-- `‖C_3 x‖² ≤ ‖x‖²` for `‖M‖ ≤ 1`. -/
lemma norm_fT_le (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (hM : ‖M‖ ≤ 1)
    (x : Fin (dim m k p) × Fin N → ℂ) :
    ∑ n ∈ range (dim m k p), ∑ a, ‖fTay m k M x n a + fIdle m k p x n a‖ ^ 2 ≤
      ∑ n ∈ range (dim m k p), ∑ a, ‖bv x n a‖ ^ 2 := by
  -- the Taylor rows lie before `m(k+1)`, the idle rows after
  have hsplit : ∀ n a, ‖fTay m k M x n a + fIdle m k p x n a‖ ^ 2 ≤
      ‖fTay m k M x n a‖ ^ 2 + ‖fIdle m k p x n a‖ ^ 2 := by
    intro n a
    by_cases hn : n ≤ m * (k + 1)
    · rw [show fIdle m k p x n a = 0 from sum_idle_zero m k p x hn a, add_zero]
      simp
    · rw [show fTay m k M x n a = 0 from sum_taylor_zero m k p M x (fun i hi j _ hj he => by
          have := taylor_lt_mk hi hj; omega) a, zero_add]
      simp
  have hT : ∀ n a, fTay m k M x n a = ∑ q ∈ range m ×ˢ Icc 1 k,
      (if n = q.1 * (k + 1) + q.2 then
        (((q.2 : ℂ)⁻¹ • M) *ᵥ bv x (q.1 * (k + 1) + q.2 - 1)) a else 0) := by
    intro n a; rw [Finset.sum_product]; rfl
  have hinjT : Set.InjOn (fun q : ℕ × ℕ => q.1 * (k + 1) + q.2)
      (↑(range m ×ˢ Icc 1 k) : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hq ⟨i', j'⟩ hq' he
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hq hq'
    obtain ⟨h1, h2⟩ := pos_unique (k := k) (by omega) (by omega) he
    exact Prod.ext h1 h2
  have hinjI : Set.InjOn (fun j : ℕ => j) (Icc (m * (k + 1) + 1) (m * (k + 1) + p) : Set ℕ) :=
    fun _ _ _ _ he => he
  have hTb := sum_sq_scatter_le (range m ×ˢ Icc 1 k) _ hinjT
    (fun q a => (((q.2 : ℂ)⁻¹ • M) *ᵥ bv x (q.1 * (k + 1) + q.2 - 1)) a) (dim m k p)
  have hIb := sum_sq_scatter_le (Icc (m * (k + 1) + 1) (m * (k + 1) + p)) _ hinjI
    (fun j a => bv x (j - 1) a) (dim m k p)
  simp_rw [← hT] at hTb
  have hpos := sum_positions (fun n => ∑ a, ‖bv x n a‖ ^ 2) m k p
  set g : ℕ → ℝ := fun n => ∑ a, ‖bv x n a‖ ^ 2 with hg
  have hT2 : ∑ q ∈ range m ×ˢ Icc 1 k,
      ∑ a, ‖(((q.2 : ℂ)⁻¹ • M) *ᵥ bv x (q.1 * (k + 1) + q.2 - 1)) a‖ ^ 2 ≤
      ∑ i ∈ range m, ∑ j ∈ range (k + 1), g (i * (k + 1) + j) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j ∈ Icc 1 k, ∑ a, ‖(((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a‖ ^ 2 ≤
          ∑ j ∈ Icc 1 k, g (i * (k + 1) + (j - 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          rw [hg, show i * (k + 1) + (j - 1) = i * (k + 1) + j - 1 by omega]
          exact sum_sq_mulVec_le M hM hj.1 _
      _ = ∑ j ∈ range k, g (i * (k + 1) + j) := sum_Icc_one_sub k (fun j => g (i * (k + 1) + j))
      _ ≤ ∑ j ∈ range (k + 1), g (i * (k + 1) + j) := by
          rw [Finset.sum_range_succ]; have : 0 ≤ g (i * (k + 1) + k) := by positivity
          linarith
  have hI2 : ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p), ∑ a, ‖bv x (j - 1) a‖ ^ 2 ≤
      ∑ j ∈ range (p + 1), g (m * (k + 1) + j) := by
    rw [sum_Icc_shift_sub (m * (k + 1)) p g, Finset.sum_range_succ]
    have : 0 ≤ g (m * (k + 1) + p) := by positivity
    linarith
  calc ∑ n ∈ range (dim m k p), ∑ a, ‖fTay m k M x n a + fIdle m k p x n a‖ ^ 2 ≤
        ∑ n ∈ range (dim m k p), ∑ a, ‖fTay m k M x n a‖ ^ 2 +
          ∑ n ∈ range (dim m k p), ∑ a, ‖fIdle m k p x n a‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun a _ => hsplit n a
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range (k + 1), g (i * (k + 1) + j) +
          ∑ j ∈ range (p + 1), g (m * (k + 1) + j) := by
        gcongr
        · exact hTb.trans hT2
        · exact hIb.trans hI2
    _ = ∑ n ∈ range (dim m k p), g n := hpos.symm

/-- `2 + √(k+1) ≤ 2√k` for `k ≥ 5` (Eq. (69)). -/
lemma two_add_sqrt_le {k : ℕ} (hk : 5 ≤ k) : 2 + √((k : ℝ) + 1) ≤ 2 * √(k : ℝ) := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  set s := √(k : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = k := Real.sq_sqrt (by positivity)
  have hs1 : 2.23 ≤ s := by nlinarith
  have h : (k : ℝ) + 1 ≤ (2 * s - 2) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (by linarith : (0 : ℝ) ≤ 3 * s - 1.31)]
  have := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by linarith)] at this
  linarith

/-- **Lemma 4** (BCOW17 p. 8). -/
theorem lemma4 : Lemma4 := by
  intro N A m k p hA _ hk _
  refine ADIABATIC.norm_le_of_forall_apply (by positivity) fun v => ?_
  rw [op_cMat_eq]
  have hv := norm_sq_eq_bv v
  have h0 : ‖lift (dim m k p) (bv v.ofLp)‖ ≤ 1 * ‖v‖ := by
    refine norm_le_of_sq_le zero_le_one (norm_nonneg _) ?_ (norm_nonneg _)
    rw [norm_sq_lift, hv, one_pow, one_mul]
  have hS : ‖lift (dim m k p) (fS m k v.ofLp)‖ ≤ √((k : ℝ) + 1) * ‖v‖ := by
    refine norm_le_of_sq_le (Real.sqrt_nonneg _) (norm_nonneg _) ?_ (norm_nonneg _)
    rw [norm_sq_lift, hv, Real.sq_sqrt (by positivity)]
    exact norm_fS_le m k p v.ofLp
  have hT : ‖lift (dim m k p) (fun n a => fTay m k A v.ofLp n a + fIdle m k p v.ofLp n a)‖ ≤
      1 * ‖v‖ := by
    refine norm_le_of_sq_le zero_le_one (norm_nonneg _) ?_ (norm_nonneg _)
    rw [norm_sq_lift, hv, one_pow, one_mul]
    exact norm_fT_le m k p A hA v.ofLp
  calc _ ≤ ‖lift (dim m k p) (bv v.ofLp)‖ + ‖lift (dim m k p) (fS m k v.ofLp)‖ +
        ‖lift (dim m k p) (fun n a => fTay m k A v.ofLp n a + fIdle m k p v.ofLp n a)‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 * ‖v‖ + √((k : ℝ) + 1) * ‖v‖ + 1 * ‖v‖ := by gcongr
    _ = (2 + √((k : ℝ) + 1)) * ‖v‖ := by ring
    _ ≤ 2 * √(k : ℝ) * ‖v‖ := by gcongr; exact two_add_sqrt_le hk

/-! ## Theorem 5 -/

/-- The eigenvalues of `A = V diag(λ) V⁻¹` are at most `‖A‖`: `A(Ve_i) = λ_i Ve_i` with `Ve_i ≠ 0`. -/
lemma norm_eig_le {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (i : Fin N) : ‖lam i‖ ≤ ‖A‖ := by
  have hd := (Matrix.isUnit_iff_isUnit_det V).1 hV
  set u : Fin N → ℂ := V *ᵥ Pi.single i 1 with hu
  have hAu : A *ᵥ u = lam i • u := by
    rw [hA, hu, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul V hd,
      Matrix.mul_one, ← mulVec_mulVec, mulVec_single_one, ← mulVec_smul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [diagonal, h]
  have hu0 : 0 < ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ := by
    rw [norm_pos_iff]
    intro h0
    have h1 : u = 0 := by simpa using congrArg WithLp.ofLp h0
    have h2 := congrArg (fun w => V⁻¹ *ᵥ w) h1
    simp only [hu, mulVec_mulVec, Matrix.nonsing_inv_mul V hd, one_mulVec, mulVec_zero] at h2
    simpa using congrFun h2 i
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 u)
  have heq : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (A *ᵥ u)‖ =
      ‖lam i‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ := by
    rw [hAu, ← norm_smul]
    rfl
  rw [show (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)).ofLp = u from rfl, heq] at h
  exact le_of_mul_le_mul_right h hu0

/-- **Theorem 5** (BCOW17 p. 8): `κ_C ≤ 2√k · 3κ_V√k(m+p) = 6κ_V k(m+p)`. -/
theorem theorem5 : Theorem5 := by
  intro N A V lam m k p hV hA hA1 hlam hm hk hp hfac
  have h4 := lemma4 N A m k p hA1 hm hk hp
  have h3 := lemma3 N A V lam m k p hV hA (fun i => (norm_eig_le hV hA i).trans hA1) hlam hm hk
    hp hfac
  have hsk : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  calc ‖cMat m k p A‖ * ‖(cMat m k p A)⁻¹‖ ≤
        (2 * √(k : ℝ)) * (3 * (‖V‖ * ‖V⁻¹‖) * √(k : ℝ) * (m + p)) :=
        mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
    _ = 6 * (‖V‖ * ‖V⁻¹‖) * (√(k : ℝ) * √(k : ℝ)) * (m + p) := by ring
    _ = 6 * (‖V‖ * ‖V⁻¹‖) * k * (m + p) := by rw [hsk]

end

end QCertBench.ODETAYLORLS
