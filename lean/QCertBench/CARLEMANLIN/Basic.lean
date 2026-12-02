import QCertBench.CARLEMANLIN.Statement

/-!
# CARLEMANLIN: tensor powers, the Kronecker sums, and the Carleman hierarchy

Helper results for `QCertBench.CARLEMANLIN.Main`, in the namespace `QCertBench.CARLEMANLIN.P`.

* `norm_tpow`, `norm_sq'`: `‖u^{⊗j}‖ = ‖u‖^j`, `‖u^{⊗2}‖ = ‖u‖²`.
* `norm_upOp_le`, `norm_lowOp_le`: `‖A^j_{j+1}x‖ ≤ j‖F₂‖‖x‖`, `‖A^{m+1}_m x‖ ≤ (m+1)‖f‖‖x‖` (the bounds
  "(3.3) gives `‖A^j_{j+1}‖ = j‖F₂‖`" of LKK20, as inequalities).
* `inner_diagOp_le`: `⟨x, A^j_j x⟩ ≤ jℓ‖x‖²` when `⟨v, F₁v⟩ ≤ ℓ‖v‖²` (the middle line of (4.17), in the
  reading R2).
* `hasDerivWithinAt_tpow_hier`: the Carleman hierarchy (4.13): for a solution `u` of (2.1),
  `d(u^{⊗(m+1)})/dt = A^{m+1}_{m+2}u^{⊗(m+2)} + A^{m+1}_{m+1}u^{⊗(m+1)} + A^{m+1}_m(t)u^{⊗m}`.
-/

namespace QCertBench.CARLEMANLIN.P

open Set
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## Euclidean-space bookkeeping -/

theorem normSq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) (_ha : 0 ≤ a) : a ≤ b := by
  nlinarith

/-- A function into a Euclidean space has a derivative if every coordinate has. -/
theorem hasDerivWithinAt_euclid {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι} {s : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun t => f t i) (f' i) s t) : HasDerivWithinAt f f' s t := by
  have hp : HasDerivWithinAt (fun t => WithLp.ofLp (f t)) (WithLp.ofLp f') s t :=
    hasDerivWithinAt_pi.mpr h
  have := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt
    t hp
  simpa [Function.comp_def] using this

/-- The coordinates of a differentiable function into a Euclidean space are differentiable. -/
theorem hasDerivWithinAt_coord {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℝ ι}
    {f' : EuclideanSpace ℝ ι} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t) (i : ι) :
    HasDerivWithinAt (fun t => f t i) (f' i) s t := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h

/-- Sums over words of length `m + 1` split into the first letter and the rest. -/
theorem sum_cons {m : ℕ} (g : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ i, g i = ∑ a, ∑ r, g (Fin.cons a r : Fin (m + 1) → Fin n) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem tpow_cons (u : Vec n) (m : ℕ) (a : Fin n) (r : Fin m → Fin n) :
    tpow u (m + 1) (Fin.cons a r : Fin (m + 1) → Fin n) = u a * tpow u m r := by
  simp [tpow, Fin.prod_univ_succ]

theorem tpow_zero (u v : Vec n) : tpow u 0 = tpow v 0 := by
  ext i
  simp [tpow]

/-! ## Norms of tensor powers -/

theorem norm_tpow (u : Vec n) (j : ℕ) : ‖tpow u j‖ = ‖u‖ ^ j := by
  have h : ∀ j, ‖tpow u j‖ ^ 2 = (‖u‖ ^ 2) ^ j := by
    intro j
    induction j with
    | zero =>
      rw [normSq]
      simp [tpow]
    | succ m ih =>
      rw [normSq (tpow u (m + 1)), sum_cons, pow_succ, ← ih, normSq (tpow u m), normSq u,
        mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tpow_cons]
      ring
  have h2 : (‖u‖ ^ 2) ^ j = (‖u‖ ^ j) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [← Real.sqrt_sq (norm_nonneg (tpow u j)), h j, h2, Real.sqrt_sq (by positivity)]

theorem norm_sq' (u : Vec n) : ‖sq u‖ = ‖u‖ ^ 2 := by
  have h : ‖sq u‖ ^ 2 = (‖u‖ ^ 2) ^ 2 := by
    rw [normSq, normSq, Fintype.sum_prod_type, pow_two (∑ i, _), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [sq, PiLp.toLp_apply]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (sq u)), h, Real.sqrt_sq (by positivity)]

/-! ## The first-factor operators -/

/-- The slice of `x ∈ ℝ^{n^{m+1}}` along the first factor, with the rest fixed to `r`. -/
def slice1 {m : ℕ} (x : TVec n (m + 1)) (r : Fin m → Fin n) : Vec n :=
  WithLp.toLp 2 fun a => x (Fin.cons a r : Fin (m + 1) → Fin n)

/-- The slice of `x ∈ ℝ^{n^{m+2}}` along the first two factors. -/
def slice2 {m : ℕ} (x : TVec n (m + 1 + 1)) (r : Fin m → Fin n) : Vec2 n :=
  WithLp.toLp 2 fun pq : Fin n × Fin n =>
    x (Fin.cons pq.1 (Fin.cons pq.2 r : Fin (m + 1) → Fin n) : Fin (m + 1 + 1) → Fin n)

/-- The slice of `x ∈ ℝ^{n^{a+1}}` with the first factor fixed to `b`. -/
def sliceRest {a : ℕ} (x : TVec n (a + 1)) (b : Fin n) : TVec n a :=
  WithLp.toLp 2 fun r => x (Fin.cons b r : Fin (a + 1) → Fin n)

theorem kron1_apply (F : Vec n →L[ℝ] Vec n) (m : ℕ) (x : TVec n (m + 1))
    (i : Fin (m + 1) → Fin n) : kron1 F m x i = F (slice1 x (Fin.tail i)) (i 0) := rfl

theorem kron2_apply (F : Vec2 n →L[ℝ] Vec n) (m : ℕ) (x : TVec n (m + 1 + 1))
    (i : Fin (m + 1) → Fin n) : kron2 F m x i = F (slice2 x (Fin.tail i)) (i 0) := rfl

theorem kron0_apply (f : Vec n) (m : ℕ) (x : TVec n m) (i : Fin (m + 1) → Fin n) :
    kron0 f m x i = f (i 0) * x (Fin.tail i) := rfl

theorem idTensor_apply {a b : ℕ} (G : TVec n a →ₗ[ℝ] TVec n b) (x : TVec n (a + 1))
    (i : Fin (b + 1) → Fin n) : idTensor G x i = G (sliceRest x (i 0)) (Fin.tail i) := rfl

theorem normSq_cons {m : ℕ} (x : TVec n (m + 1)) :
    ‖x‖ ^ 2 = ∑ a, ∑ r, x (Fin.cons a r : Fin (m + 1) → Fin n) ^ 2 := by
  rw [normSq, sum_cons]

theorem normSq_slice1 {m : ℕ} (x : TVec n (m + 1)) :
    ‖x‖ ^ 2 = ∑ r, ‖slice1 x r‖ ^ 2 := by
  rw [normSq_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [normSq]
  rfl

theorem normSq_sliceRest {a : ℕ} (x : TVec n (a + 1)) :
    ‖x‖ ^ 2 = ∑ b, ‖sliceRest x b‖ ^ 2 := by
  rw [normSq_cons]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [normSq]
  rfl

theorem normSq_slice2 {m : ℕ} (x : TVec n (m + 1 + 1)) :
    ‖x‖ ^ 2 = ∑ r, ‖slice2 x r‖ ^ 2 := by
  rw [normSq_cons]
  have h : ∀ p : Fin n, ∑ r' : Fin (m + 1) → Fin n,
      x (Fin.cons p r' : Fin (m + 1 + 1) → Fin n) ^ 2 =
      ∑ q, ∑ r : Fin m → Fin n,
        x (Fin.cons p (Fin.cons q r : Fin (m + 1) → Fin n) : Fin (m + 1 + 1) → Fin n) ^ 2 :=
    fun p => sum_cons (fun r' => x (Fin.cons p r' : Fin (m + 1 + 1) → Fin n) ^ 2)
  rw [Finset.sum_congr rfl fun p _ => h p]
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [normSq, Fintype.sum_prod_type]
  rfl

theorem norm_kron1_le (F : Vec n →L[ℝ] Vec n) (m : ℕ) (x : TVec n (m + 1)) :
    ‖kron1 F m x‖ ≤ ‖F‖ * ‖x‖ := by
  refine norm_le_of_sq (by positivity) ?_ (norm_nonneg _)
  have h1 : ‖kron1 F m x‖ ^ 2 = ∑ r, ‖F (slice1 x r)‖ ^ 2 := by
    rw [normSq_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [normSq]
    rfl
  rw [h1, mul_pow, normSq_slice1, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2

theorem norm_kron2_le (F : Vec2 n →L[ℝ] Vec n) (m : ℕ) (x : TVec n (m + 1 + 1)) :
    ‖kron2 F m x‖ ≤ ‖F‖ * ‖x‖ := by
  refine norm_le_of_sq (by positivity) ?_ (norm_nonneg _)
  have h1 : ‖kron2 F m x‖ ^ 2 = ∑ r, ‖F (slice2 x r)‖ ^ 2 := by
    rw [normSq_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [normSq]
    rfl
  rw [h1, mul_pow, normSq_slice2, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm _) 2

theorem norm_kron0_le (f : Vec n) (m : ℕ) (x : TVec n m) : ‖kron0 f m x‖ ≤ ‖f‖ * ‖x‖ := by
  refine norm_le_of_sq (by positivity) (le_of_eq ?_) (norm_nonneg _)
  rw [normSq_cons, mul_pow, normSq f, normSq x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [kron0_apply]
  simp only [Fin.cons_zero, Fin.tail_cons]
  ring

theorem norm_idTensor_le {a b : ℕ} (G : TVec n a →ₗ[ℝ] TVec n b) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ y, ‖G y‖ ≤ C * ‖y‖) (x : TVec n (a + 1)) : ‖idTensor G x‖ ≤ C * ‖x‖ := by
  refine norm_le_of_sq (by positivity) ?_ (norm_nonneg _)
  have h1 : ‖idTensor G x‖ ^ 2 = ∑ b, ‖G (sliceRest x b)‖ ^ 2 := by
    rw [normSq_cons]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [normSq]
    rfl
  rw [h1, mul_pow, normSq_sliceRest, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hG _) 2

theorem inner_kron1_le (F : Vec n →L[ℝ] Vec n) (ℓ : ℝ) (hF : ∀ v : Vec n, ⟪v, F v⟫ ≤ ℓ * ‖v‖ ^ 2)
    (m : ℕ) (x : TVec n (m + 1)) : ⟪x, kron1 F m x⟫ ≤ ℓ * ‖x‖ ^ 2 := by
  have h1 : ⟪x, kron1 F m x⟫ = ∑ r, ⟪slice1 x r, F (slice1 x r)⟫ := by
    rw [inner_eq, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_eq]
    rfl
  rw [h1, normSq_slice1, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => hF _

theorem inner_idTensor_le {a : ℕ} (G : TVec n a →ₗ[ℝ] TVec n a) (c : ℝ)
    (hG : ∀ y, ⟪y, G y⟫ ≤ c * ‖y‖ ^ 2) (x : TVec n (a + 1)) :
    ⟪x, idTensor G x⟫ ≤ c * ‖x‖ ^ 2 := by
  have h1 : ⟪x, idTensor G x⟫ = ∑ b, ⟪sliceRest x b, G (sliceRest x b)⟫ := by
    rw [inner_eq, sum_cons]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_eq]
    rfl
  rw [h1, normSq_sliceRest, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hG _

/-! ## The Kronecker sums -/

theorem idTensor_zero' {a b : ℕ} : idTensor (0 : TVec n a →ₗ[ℝ] TVec n b) = 0 := by
  ext x i
  simp [idTensor]

/-- `‖A^j_{j+1}x‖ ≤ j‖F₂‖‖x‖`. -/
theorem norm_upOp_le (F : Vec2 n →L[ℝ] Vec n) :
    ∀ (j : ℕ) (x : TVec n (j + 1)), ‖upOp F j x‖ ≤ j * ‖F‖ * ‖x‖
  | 0, x => by simp [upOp]
  | m + 1, x => by
    simp only [upOp, LinearMap.add_apply]
    calc ‖kron2 F m x + idTensor (upOp F m) x‖
        ≤ ‖kron2 F m x‖ + ‖idTensor (upOp F m) x‖ := norm_add_le _ _
      _ ≤ ‖F‖ * ‖x‖ + (m * ‖F‖) * ‖x‖ :=
          add_le_add (norm_kron2_le F m x)
            (norm_idTensor_le _ _ (by positivity) (fun y => norm_upOp_le F m y) x)
      _ = ((m + 1 : ℕ) : ℝ) * ‖F‖ * ‖x‖ := by push_cast; ring

/-- `‖A^{m+1}_m x‖ ≤ (m+1)‖f‖‖x‖`. -/
theorem norm_lowOp_le (f : Vec n) :
    ∀ (m : ℕ) (x : TVec n m), ‖lowOp f m x‖ ≤ (m + 1) * ‖f‖ * ‖x‖
  | 0, x => by
    simp only [lowOp, CharP.cast_eq_zero, zero_add, one_mul]
    exact norm_kron0_le f 0 x
  | m + 1, x => by
    simp only [lowOp, LinearMap.add_apply]
    calc ‖kron0 f (m + 1) x + idTensor (lowOp f m) x‖
        ≤ ‖kron0 f (m + 1) x‖ + ‖idTensor (lowOp f m) x‖ := norm_add_le _ _
      _ ≤ ‖f‖ * ‖x‖ + ((m + 1) * ‖f‖) * ‖x‖ :=
          add_le_add (norm_kron0_le f (m + 1) x)
            (norm_idTensor_le _ _ (by positivity) (fun y => norm_lowOp_le f m y) x)
      _ = ((m + 1 : ℕ) + 1) * ‖f‖ * ‖x‖ := by push_cast; ring

/-- `⟨x, A^j_j x⟩ ≤ jℓ‖x‖²` when `⟨v, F₁v⟩ ≤ ℓ‖v‖²` (reading R2). -/
theorem inner_diagOp_le (F : Vec n →L[ℝ] Vec n) (ℓ : ℝ) (hF : ∀ v : Vec n, ⟪v, F v⟫ ≤ ℓ * ‖v‖ ^ 2) :
    ∀ (j : ℕ) (x : TVec n j), ⟪x, diagOp F j x⟫ ≤ j * ℓ * ‖x‖ ^ 2
  | 0, x => by simp [diagOp]
  | m + 1, x => by
    simp only [diagOp, LinearMap.add_apply, inner_add_right]
    have h1 := inner_kron1_le F ℓ hF m x
    have h2 := inner_idTensor_le (diagOp F m) (m * ℓ) (fun y => inner_diagOp_le F ℓ hF m y) x
    push_cast
    linarith

theorem lowOp_zero' : ∀ m : ℕ, lowOp (0 : Vec n) m = 0
  | 0 => by
    ext x i
    simp [lowOp, kron0]
  | m + 1 => by
    rw [lowOp, lowOp_zero' m, idTensor_zero', add_zero]
    ext x i
    simp [kron0]

/-! ## The Carleman hierarchy (4.13) -/

/-- The derivative of `u^{⊗j}` along `w`: `Σₖ u ⊗ ⋯ ⊗ w ⊗ ⋯ ⊗ u` (`w` in slot `k`). -/
noncomputable def dtpow (u w : Vec n) : (j : ℕ) → TVec n j
  | 0 => 0
  | m + 1 => WithLp.toLp 2 fun i => w (i 0) * tpow u m (Fin.tail i) +
      u (i 0) * dtpow u w m (Fin.tail i)

theorem hasDerivWithinAt_tpow {u : ℝ → Vec n} {u' : Vec n} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    ∀ j : ℕ, HasDerivWithinAt (fun t => tpow (u t) j) (dtpow (u t) u' j) s t
  | 0 => by
    have : (fun t => tpow (u t) 0) = fun _ => tpow (u t) 0 := by
      funext s
      exact tpow_zero _ _
    rw [this]
    exact hasDerivWithinAt_const _ _ _
  | m + 1 => by
    refine hasDerivWithinAt_euclid fun i => ?_
    have hc : (fun t => tpow (u t) (m + 1) i) =
        fun t => u t (i 0) * tpow (u t) m (Fin.tail i) := by
      funext s
      rw [← tpow_cons, Fin.cons_self_tail]
    rw [hc]
    have h1 := hasDerivWithinAt_coord hu (i 0)
    have h2 := hasDerivWithinAt_coord (hasDerivWithinAt_tpow hu m) (Fin.tail i)
    convert h1.mul h2 using 1
    simp only [dtpow]

theorem slice2_tpow (u : Vec n) (m : ℕ) (r : Fin m → Fin n) :
    slice2 (tpow u (m + 1 + 1)) r = tpow u m r • sq u := by
  ext pq
  simp only [slice2, sq, PiLp.smul_apply, smul_eq_mul]
  rw [tpow_cons, tpow_cons]
  ring

theorem slice1_tpow (u : Vec n) (m : ℕ) (r : Fin m → Fin n) :
    slice1 (tpow u (m + 1)) r = tpow u m r • u := by
  ext a
  simp only [slice1, PiLp.smul_apply, smul_eq_mul]
  rw [tpow_cons]
  ring

theorem sliceRest_tpow (u : Vec n) (a : ℕ) (b : Fin n) :
    sliceRest (tpow u (a + 1)) b = u b • tpow u a := by
  ext r
  simp only [sliceRest, PiLp.smul_apply, smul_eq_mul]
  rw [tpow_cons]

/-- The algebraic part of (4.13): along `w = F₂u^{⊗2} + F₁u + f`, the derivative of `u^{⊗(m+1)}` is
`A^{m+1}_{m+2}u^{⊗(m+2)} + A^{m+1}_{m+1}u^{⊗(m+1)} + A^{m+1}_m u^{⊗m}`. -/
theorem dtpow_eq (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (f u : Vec n) :
    ∀ m : ℕ, dtpow u (F2 (sq u) + F1 u + f) (m + 1) =
      upOp F2 (m + 1) (tpow u (m + 1 + 1)) + diagOp F1 (m + 1) (tpow u (m + 1)) +
        lowOp f m (tpow u m)
  | 0 => by
    ext i
    rw [show upOp F2 (0 + 1) = kron2 F2 0 + idTensor (upOp F2 0) from rfl,
      show diagOp F1 (0 + 1) = kron1 F1 0 + idTensor (diagOp F1 0) from rfl,
      show lowOp f 0 = kron0 f 0 from rfl,
      show upOp F2 0 = 0 from rfl, show diagOp F1 0 = 0 from rfl, idTensor_zero', idTensor_zero']
    have hd : dtpow u (F2 (sq u) + F1 u + f) (0 + 1) i =
        (F2 (sq u) + F1 u + f) (i 0) * tpow u 0 (Fin.tail i) +
          u (i 0) * dtpow u (F2 (sq u) + F1 u + f) 0 (Fin.tail i) := rfl
    rw [hd]
    simp only [dtpow, add_zero, PiLp.add_apply,
      PiLp.zero_apply, kron2_apply, kron1_apply, kron0_apply, slice2_tpow, slice1_tpow, map_smul,
      PiLp.smul_apply, smul_eq_mul, mul_zero]
    ring
  | m + 1 => by
    ext i
    have ih := congrArg (fun z : TVec n (m + 1) => z (Fin.tail i)) (dtpow_eq F2 F1 f u m)
    simp only [PiLp.add_apply] at ih
    have hd : dtpow u (F2 (sq u) + F1 u + f) (m + 1 + 1) i =
        (F2 (sq u) + F1 u + f) (i 0) * tpow u (m + 1) (Fin.tail i) +
          u (i 0) * dtpow u (F2 (sq u) + F1 u + f) (m + 1) (Fin.tail i) := rfl
    rw [hd, ih]
    rw [show upOp F2 (m + 1 + 1) = kron2 F2 (m + 1) + idTensor (upOp F2 (m + 1)) from rfl,
      show diagOp F1 (m + 1 + 1) = kron1 F1 (m + 1) + idTensor (diagOp F1 (m + 1)) from rfl,
      show lowOp f (m + 1) = kron0 f (m + 1) + idTensor (lowOp f m) from rfl]
    simp only [LinearMap.add_apply, PiLp.add_apply, kron2_apply, kron1_apply, kron0_apply,
      idTensor_apply, slice2_tpow, slice1_tpow, sliceRest_tpow, map_smul, PiLp.smul_apply,
      smul_eq_mul]
    ring

/-- The Carleman hierarchy (4.13) for a solution of (2.1). -/
theorem hasDerivWithinAt_tpow_hier (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n)
    {u : ℝ → Vec n} {f : Vec n} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (F2 (sq (u t)) + F1 (u t) + f) s t) (m : ℕ) :
    HasDerivWithinAt (fun t => tpow (u t) (m + 1))
      (upOp F2 (m + 1) (tpow (u t) (m + 1 + 1)) + diagOp F1 (m + 1) (tpow (u t) (m + 1)) +
        lowOp f m (tpow (u t) m)) s t := by
  rw [← dtpow_eq]
  exact hasDerivWithinAt_tpow hu (m + 1)

end QCertBench.CARLEMANLIN.P
