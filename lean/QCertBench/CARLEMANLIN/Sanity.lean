import QCertBench.CARLEMANLIN.Statement

/-!
# CARLEMANLIN: sanity checks for the statement

Everything here is proved; nothing here is part of the statement or of its proof.

1. **The definitions are the source's.**
   * `u^{⊗1}` is `u` and `‖u^{⊗1} − ŷ₁‖ = ‖u − ŷ₁‖` under the identification `lvl1` of `ℝ^{n^1}` with
     `ℝⁿ` (`tpow_one`, `norm_lvl1`, `norm_eta1`).
   * The first block row of (3.2) and (4.13) is (2.1): `A^1_1 = F₁`, `A^1_2 u^{⊗2} = F₂u^{⊗2}`,
     `A^1_0 ŷ₀ = F₀(t)` (`diagOp_one`, `upOp_one_tpow`, `lowOp_zero_tpow`).
   * `A^2_2 = F₁ ⊗ I + I ⊗ F₁` (`diagOp_two`).
   * `F₁ = c·I` gives `A^j_j = jc·I`; `F₂ = 0` gives `A^j_{j+1} = 0`; `F₀ = 0` gives `A^{m+1}_m = 0`
     (`diagOp_smul_id`, `upOp_zero`, `lowOp_zero`).
2. **The hypotheses can hold.**
   * Scalar linear case `F₂ = 0`, `F₀ = 0`, `F₁ = c·I` (`c < 0`), in every dimension `n`, every `N`,
     every `T`: `u(t) = e^{ct}u_in`, `ŷⱼ(t) = e^{jct}u_in^{⊗j}` satisfy every hypothesis of `Lemma2`
     and `Corollary1` (`linear_hyps_lemma2`, `linear_hyps_cor1`); there `η ≡ 0`
     (`linear_exact`). `Lemma1` assumes `F₂ ≠ 0`, so it does not apply here.
   * Scalar quadratic case `u' = u²/2 − u`, `u_in = 1` (`R ≤ 1/2`), `N = 1`:
     `u(t) = 2/(eᵗ + 1)`, `ŷ₁(t) = e^{−t}` satisfy every hypothesis of `Lemma1`, `Lemma2` and
     `Corollary1` (`quad_hyps`).
   * Scalar inhomogeneous case `u' = u² − (5/2)u + 1`, `u_in = 1` (`R ≤ 4/5`, `‖F₂‖ = 1 = f₀`),
     `N = 1`: `u(t) = 1/2 + (3/2)/(1 + 2e^{3t/2})`, `ŷ₁(t) = 2/5 + (3/5)e^{−5t/2}` satisfy every
     hypothesis of `Lemma1` and `Lemma2` (`inhom_hyps`).
3. **The numerical-range hypothesis (R2) on 2×2 matrices.**
   * The normal `F₁ = [[−1, 1], [−1, −1]]` (eigenvalues `−1 ± i`, so `Re(λ₁) = −1`) satisfies it with
     `ℓ = Re(λ₁) = −1` (`normal_ex_normal`, `normal_ex_eigen`, `normal_ex_numRange`).
   * The non-normal `F₁ = [[−1, 1], [0, −2]]` (`Re(λ₁) = −1`) satisfies it with `ℓ = −1/2` but not with
     `ℓ = Re(λ₁)` (`nonnormal_ex_numRange`, `nonnormal_ex_not_eig`).
   * CARLEMAN-2's `F₁ = [[−1, 10], [0, −2]]` satisfies it for no `ℓ < 0`: `⟨v, F₁v⟩ = 7 > 0` at
     `v = (1, 1)` (`carleman2_ex`).
-/

namespace QCertBench.CARLEMANLIN

open Set
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## 1. Definitions -/

/-- `‖x‖² = Σᵢ xᵢ²` on a real Euclidean space. -/
theorem norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- `ℝⁿ` as the level-1 space `ℝ^{n^1}`. -/
def lvl1 (v : Vec n) : TVec n 1 :=
  WithLp.toLp 2 fun i => v (i 0)

/-- The inverse of `lvl1`. -/
def unlvl1 (y : TVec n 1) : Vec n :=
  WithLp.toLp 2 fun a => y (fun _ => a)

theorem lvl1_unlvl1 (y : TVec n 1) : lvl1 (unlvl1 y) = y := by
  ext i
  have hi : (fun _ : Fin 1 => i 0) = i := by
    funext k
    rw [Fin.fin_one_eq_zero k]
  show y (fun _ => i 0) = y i
  rw [hi]

theorem lvl1_sub (v w : Vec n) : lvl1 (v - w) = lvl1 v - lvl1 w := by
  ext i
  simp [lvl1]

/-- Words of length 1 are letters. -/
def fin1Equiv : (Fin 1 → Fin n) ≃ Fin n where
  toFun i := i 0
  invFun a _ := a
  left_inv i := by funext k; rw [Fin.fin_one_eq_zero k]
  right_inv _ := rfl

/-- `lvl1` keeps the norm. -/
theorem norm_lvl1 (v : Vec n) : ‖lvl1 v‖ = ‖v‖ := by
  have h : ‖lvl1 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    exact Fintype.sum_equiv fin1Equiv _ _ (fun i => rfl)
  rw [← Real.sqrt_sq (norm_nonneg (lvl1 v)), h, Real.sqrt_sq (norm_nonneg v)]

/-- `u^{⊗1}` is `u`. -/
theorem tpow_one (u : Vec n) : tpow u 1 = lvl1 u := by
  ext i
  simp [tpow, lvl1]

/-- `‖η₁‖ = ‖u^{⊗1} − ŷ₁‖` is `‖u − ŷ₁‖` with `ŷ₁` read in `ℝⁿ`. -/
theorem norm_eta1 (u : Vec n) (y : TVec n 1) : ‖tpow u 1 - y‖ = ‖u - unlvl1 y‖ := by
  rw [tpow_one, ← lvl1_unlvl1 y, ← lvl1_sub, norm_lvl1, lvl1_unlvl1]

/-- `u^{⊗0}` is the constant `1`. -/
theorem tpow_zero_apply (u : Vec n) (i : Fin 0 → Fin n) : tpow u 0 i = 1 := by
  simp [tpow]

theorem idTensor_zero {a b : ℕ} : idTensor (0 : TVec n a →ₗ[ℝ] TVec n b) = 0 := by
  ext x i
  simp [idTensor]

/-- `A^1_1 = F₁`. -/
theorem diagOp_one (F : Vec n →L[ℝ] Vec n) (v : Vec n) : diagOp F 1 (lvl1 v) = lvl1 (F v) := by
  simp only [diagOp, idTensor_zero, add_zero]
  ext i
  simp only [kron1, LinearMap.coe_mk, AddHom.coe_mk, lvl1, Fin.cons_zero]

/-- `A^1_2 u^{⊗2} = F₂ u^{⊗2}`. -/
theorem upOp_one_tpow (F : Vec2 n →L[ℝ] Vec n) (v : Vec n) :
    upOp F 1 (tpow v 2) = lvl1 (F (sq v)) := by
  simp only [upOp, idTensor_zero, add_zero]
  ext i
  simp only [kron2, LinearMap.coe_mk, AddHom.coe_mk, lvl1, tpow, Fin.prod_univ_two]
  rfl

/-- `A^1_0 ŷ₀ = F₀(t)` when `ŷ₀ = u^{⊗0} = 1`. -/
theorem lowOp_zero_tpow (f : Vec n) (v : Vec n) : lowOp f 0 (tpow v 0) = lvl1 f := by
  ext i
  simp [lowOp, kron0, lvl1, tpow]

/-- `A^2_2 = F₁ ⊗ I + I ⊗ F₁`: `kron1 F 1` is `F ⊗ I` and `idTensor (kron1 F 0)` is `I ⊗ F`. -/
theorem diagOp_two (F : Vec n →L[ℝ] Vec n) :
    diagOp F 2 = kron1 F 1 + idTensor (kron1 F 0) := by
  simp [diagOp, idTensor_zero]

theorem kron1_smul_id (c : ℝ) (m : ℕ) (x : TVec n (m + 1)) :
    kron1 (c • ContinuousLinearMap.id ℝ (Vec n)) m x = c • x := by
  ext i
  simp [kron1]

theorem idTensor_smul_id {a : ℕ} (s : ℝ) (x : TVec n (a + 1)) :
    idTensor (s • LinearMap.id : TVec n a →ₗ[ℝ] TVec n a) x = s • x := by
  ext i
  simp [idTensor]

/-- `F₁ = c·I` gives `A^j_j = jc·I`. -/
theorem diagOp_smul_id (c : ℝ) : ∀ (j : ℕ) (x : TVec n j),
    diagOp (c • ContinuousLinearMap.id ℝ (Vec n)) j x = ((j : ℝ) * c) • x
  | 0, x => by simp [diagOp]
  | m + 1, x => by
    have h : diagOp (c • ContinuousLinearMap.id ℝ (Vec n)) m = ((m : ℝ) * c) • LinearMap.id := by
      ext y : 1
      simp [diagOp_smul_id c m y]
    simp only [diagOp, LinearMap.add_apply, kron1_smul_id, h, idTensor_smul_id]
    rw [← add_smul]
    push_cast
    ring_nf

theorem kron2_zero (m : ℕ) : kron2 (0 : Vec2 n →L[ℝ] Vec n) m = 0 := by
  ext x i
  simp [kron2]

/-- `F₂ = 0` gives `A^j_{j+1} = 0`. -/
theorem upOp_zero : ∀ j : ℕ, upOp (0 : Vec2 n →L[ℝ] Vec n) j = 0
  | 0 => rfl
  | m + 1 => by simp [upOp, kron2_zero, upOp_zero m, idTensor_zero]

theorem kron0_zero (m : ℕ) : kron0 (0 : Vec n) m = 0 := by
  ext x i
  simp [kron0]

/-- `F₀ = 0` gives `A^{m+1}_m = 0`. -/
theorem lowOp_zero : ∀ m : ℕ, lowOp (0 : Vec n) m = 0
  | 0 => by simp [lowOp, kron0_zero]
  | m + 1 => by simp [lowOp, kron0_zero, lowOp_zero m, idTensor_zero]

/-! ## 2. The hypotheses can hold -/

/-! ### Scalar linear case in every dimension -/

/-- `(e^{s}u)^{⊗j} = e^{js}u^{⊗j}`. -/
theorem tpow_exp_smul (s : ℝ) (u : Vec n) (j : ℕ) :
    tpow (Real.exp s • u) j = Real.exp (j * s) • tpow u j := by
  ext i
  simp only [tpow, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_nat_mul]

/-- The linear example's truncated solution: `ŷⱼ(t) = e^{jct}u_in^{⊗j}` for `j ≤ N`, `0` above. -/
noncomputable def linY (c : ℝ) (uin : Vec n) (N : ℕ) : (j : ℕ) → ℝ → TVec n j :=
  fun j t => if j ≤ N then Real.exp (j * c * t) • tpow uin j else 0

theorem hasDerivAt_exp_smul (a : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (t : ℝ) : HasDerivAt (fun s => Real.exp (a * s) • v) ((a * Real.exp (a * t)) • v) t := by
  have h := ((Real.hasDerivAt_exp (a * t)).comp t ((hasDerivAt_id t).const_mul a)).smul_const v
  simpa [mul_comm] using h

/-- Scalar linear case: every hypothesis of `Lemma2` holds, with `f₀ = 0` and `ℓ = c`. -/
theorem linear_hyps_lemma2 (N : ℕ) (c : ℝ) (hc : c < 0) (uin : Vec n) (huin : uin ≠ 0) (T : ℝ) :
    let F2 : Vec2 n →L[ℝ] Vec n := 0
    let F1 : Vec n →L[ℝ] Vec n := c • ContinuousLinearMap.id ℝ (Vec n)
    let F0 : ℝ → Vec n := fun _ => 0
    let u : ℝ → Vec n := fun t => Real.exp (c * t) • uin
    c < 0 ∧ (∀ v : Vec n, ⟪v, F1 v⟫ ≤ c * ‖v‖ ^ 2) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ 0) ∧ uin ≠ 0 ∧ Rnum F2 uin c 0 < 1 ∧ (0 : ℝ) ≤ ‖F2‖ ∧
      ‖F2‖ + 0 < |c| ∧ SolvesQuad F2 F1 F0 uin T u ∧ SolvesTrunc F2 F1 F0 uin T N (linY c uin N) := by
  intro F2 F1 F0 u
  refine ⟨hc, ?_, le_rfl, by simp [F0], huin, ?_, norm_nonneg _, ?_, ?_, ?_⟩
  · intro v
    simp [F1, real_inner_smul_right]
  · simp [Rnum, F2]
  · simp [F2, abs_of_neg hc, hc]
  · refine ⟨by simp [u], fun t _ => ?_⟩
    have h := (hasDerivAt_exp_smul c uin t).hasDerivWithinAt (s := Icc 0 T)
    convert h using 1
    simp [F2, F1, F0, u, smul_smul, mul_comm]
  · refine ⟨fun t => by simp [linY, tpow], fun t => by simp [linY],
      fun j _ hj => by simp [linY, hj], fun m hm t _ => ?_⟩
    have h := (hasDerivAt_exp_smul ((m + 1 : ℕ) * c) (tpow uin (m + 1)) t).hasDerivWithinAt
      (s := Icc 0 T)
    have hy : linY c uin N (m + 1) = fun s => Real.exp (((m + 1 : ℕ) : ℝ) * c * s) •
        tpow uin (m + 1) := by
      funext s
      simp [linY, hm]
    rw [hy]
    convert h using 1
    simp only [F2, F1, F0, upOp_zero, lowOp_zero, LinearMap.zero_apply, zero_add, add_zero,
      diagOp_smul_id, smul_smul]

/-- Scalar linear case: every hypothesis of `Corollary1` holds, with `ℓ = c`. -/
theorem linear_hyps_cor1 (N : ℕ) (c : ℝ) (hc : c < 0) (uin : Vec n) (huin : uin ≠ 0) (T : ℝ) :
    let F2 : Vec2 n →L[ℝ] Vec n := 0
    let F1 : Vec n →L[ℝ] Vec n := c • ContinuousLinearMap.id ℝ (Vec n)
    let u : ℝ → Vec n := fun t => Real.exp (c * t) • uin
    c < 0 ∧ (∀ v : Vec n, ⟪v, F1 v⟫ ≤ c * ‖v‖ ^ 2) ∧ uin ≠ 0 ∧ Rnum F2 uin c 0 < 1 ∧
      SolvesQuad F2 F1 (fun _ => 0) uin T u ∧
      SolvesTrunc F2 F1 (fun _ => 0) uin T N (linY c uin N) := by
  intro F2 F1 u
  obtain ⟨h1, h2, -, -, h5, h6, -, -, h9, h10⟩ := linear_hyps_lemma2 N c hc uin huin T
  exact ⟨h1, h2, h5, h6, h9, h10⟩

/-- In the scalar linear case the truncation is exact: `ηⱼ ≡ 0` for `1 ≤ j ≤ N`. -/
theorem linear_exact (N : ℕ) (c : ℝ) (uin : Vec n) (t : ℝ) (j : ℕ) (hj : j ≤ N) :
    tpow (Real.exp (c * t) • uin) j - linY c uin N j t = 0 := by
  rw [tpow_exp_smul]
  simp [linY, hj, mul_assoc]

/-! ### Scalar examples (`n = 1`) -/

/-- The unit vector of `ℝ¹`. -/
noncomputable def e0 : Vec 1 := EuclideanSpace.single 0 1

theorem e0_apply (i : Fin 1) : e0 i = 1 := by
  rw [Fin.fin_one_eq_zero i]
  simp [e0]

theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

/-- The scalar `F₂ = a`: `F₂ w = a w_{(0,0)} e₀`. -/
noncomputable def F2a (a : ℝ) : Vec2 1 →L[ℝ] Vec 1 :=
  (EuclideanSpace.proj ((0, 0) : Fin 1 × Fin 1)).smulRight (a • e0)

theorem F2a_apply (a : ℝ) (w : Vec2 1) : F2a a w = (a * w (0, 0)) • e0 := by
  simp [F2a, smul_smul, mul_comm]

theorem norm_F2a_le (a : ℝ) : ‖F2a a‖ ≤ |a| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun w => ?_
  rw [F2a_apply, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_mul]
  gcongr
  have := PiLp.norm_apply_le w (0, 0)
  simpa [Real.norm_eq_abs] using this

theorem sq_smul_e0 (x : ℝ) : sq (x • e0) (0, 0) = x * x := by
  simp [sq, e0_apply]

theorem le_norm_F2a (a : ℝ) : |a| ≤ ‖F2a a‖ := by
  have h := (F2a a).le_opNorm (sq e0)
  have hs : sq e0 = EuclideanSpace.single ((0, 0) : Fin 1 × Fin 1) 1 := by
    ext pq
    rw [show pq = (0, 0) from Prod.ext (Fin.fin_one_eq_zero _) (Fin.fin_one_eq_zero _)]
    simp [sq, e0_apply]
  have h1 : F2a a (sq e0) = a • e0 := by
    rw [F2a_apply, hs]
    simp
  have hn : ‖EuclideanSpace.single ((0, 0) : Fin 1 × Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [h1, norm_smul, norm_e0, hs, hn] at h
  simpa [Real.norm_eq_abs] using h

/-- The general scalar instance: `u' = a u² + c u + b` with `u(t) = x(t) e₀`, `ŷ₁(t) = z(t) e₀` (level
1), `N = 1`. If `x' = a x² + c x + b` and `z' = c z + b` on `[0, T]`, `x(0) = z(0) = 1`, the solution
hypotheses hold. -/
theorem scalar_solves (a c b : ℝ) (x z x' z' : ℝ → ℝ) (T : ℝ) (hx0 : x 0 = 1) (hz0 : z 0 = 1)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hz : ∀ t, HasDerivAt z (z' t) t)
    (hxe : ∀ t, x' t = a * x t ^ 2 + c * x t + b) (hze : ∀ t, z' t = c * z t + b) :
    let F1 : Vec 1 →L[ℝ] Vec 1 := c • ContinuousLinearMap.id ℝ (Vec 1)
    let F0 : ℝ → Vec 1 := fun _ => b • e0
    let y : (j : ℕ) → ℝ → TVec 1 j :=
      fun j t => if j = 0 then tpow e0 j else if j = 1 then z t • tpow e0 j else 0
    SolvesQuad (F2a a) F1 F0 e0 T (fun t => x t • e0) ∧ SolvesTrunc (F2a a) F1 F0 e0 T 1 y := by
  intro F1 F0 y
  refine ⟨⟨by simp [hx0], fun t _ => ?_⟩, ⟨fun t => by simp [y], fun t => by simp [y],
    fun j hj1 hj2 => ?_, fun m hm t _ => ?_⟩⟩
  · have h := ((hx t).smul_const e0).hasDerivWithinAt (s := Icc 0 T)
    convert h using 1
    rw [F2a_apply, sq_smul_e0, hxe t]
    simp only [F1, F0, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      ← add_smul]
    congr 1
    ring
  · obtain rfl : j = 1 := le_antisymm hj2 hj1
    simp [y, hz0]
  · obtain rfl : m = 0 := by omega
    have hy : y 1 = fun s => z s • tpow e0 1 := by
      funext s
      simp [y]
    have h := ((hz t).smul_const (tpow e0 1)).hasDerivWithinAt (s := Icc 0 T)
    rw [← hy] at h
    convert h using 1
    show upOp (F2a a) 1 (y 2 t) + diagOp F1 1 (y 1 t) + lowOp (F0 t) 0 (y 0 t) = z' t • tpow e0 1
    have hy2 : y 2 t = 0 := by simp [y]
    have hy0 : y 0 t = tpow e0 0 := by simp [y]
    simp only [hy2, hy0, map_zero, zero_add, hze t, congrFun hy t]
    ext i
    have hi : i 0 = 0 := Fin.fin_one_eq_zero _
    simp [F1, F0, diagOp_smul_id, lowOp, kron0, tpow, e0_apply]
    ring

theorem hasDerivAt_quadX (t : ℝ) :
    HasDerivAt (fun s => 2 / (Real.exp s + 1))
      (-(2 * Real.exp t) / (Real.exp t + 1) ^ 2) t := by
  have hd : Real.exp t + 1 ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_exp t).add_const 1).inv hd
  have h2 := h.const_mul 2
  convert h2 using 1
  · funext s
    simp [div_eq_mul_inv]
  · field_simp

/-- Scalar quadratic case `u' = u²/2 − u`, `u_in = 1`, `N = 1`: `u(t) = 2/(eᵗ + 1)`,
`ŷ₁(t) = e^{−t}`. Every hypothesis of `Lemma1`, `Lemma2` (with `f₀ = 0`, `ℓ = −1`) and `Corollary1`
holds. -/
theorem quad_hyps (T : ℝ) :
    let F2 := F2a (1 / 2)
    let F1 : Vec 1 →L[ℝ] Vec 1 := (-1 : ℝ) • ContinuousLinearMap.id ℝ (Vec 1)
    let F0 : ℝ → Vec 1 := fun _ => (0 : ℝ) • e0
    let u : ℝ → Vec 1 := fun t => (2 / (Real.exp t + 1)) • e0
    let y : (j : ℕ) → ℝ → TVec 1 j := fun j t =>
      if j = 0 then tpow e0 j else if j = 1 then Real.exp (-1 * t) • tpow e0 j else 0
    (-1 : ℝ) < 0 ∧ (∀ v : Vec 1, ⟪v, F1 v⟫ ≤ -1 * ‖v‖ ^ 2) ∧ (0 : ℝ) ≤ 0 ∧
      (∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ 0) ∧ e0 ≠ 0 ∧ F2 ≠ 0 ∧ Rnum F2 e0 (-1) 0 < 1 ∧
      (0 : ℝ) ≤ ‖F2‖ ∧ ‖F2‖ + 0 < |(-1 : ℝ)| ∧
      SolvesQuad F2 F1 F0 e0 T u ∧ SolvesTrunc F2 F1 F0 e0 T 1 y ∧
      SolvesQuad F2 F1 (fun _ => 0) e0 T u ∧ SolvesTrunc F2 F1 (fun _ => 0) e0 T 1 y := by
  intro F2 F1 F0 u y
  have hF2 : ‖F2‖ ≤ 1 / 2 := (norm_F2a_le (1 / 2)).trans (by norm_num)
  have hF2' : 1 / 2 ≤ ‖F2‖ := (by norm_num : (1 / 2 : ℝ) ≤ |1 / 2|).trans (le_norm_F2a _)
  have hS := scalar_solves (1 / 2) (-1) 0 (fun s => 2 / (Real.exp s + 1))
    (fun s => Real.exp (-1 * s)) (fun s => -(2 * Real.exp s) / (Real.exp s + 1) ^ 2)
    (fun s => -1 * Real.exp (-1 * s)) T (by norm_num) (by simp) hasDerivAt_quadX
    (fun s => by simpa [mul_comm] using hasDerivAt_exp_smul (-1) (1 : ℝ) s)
    (fun s => by
      have hd : Real.exp s + 1 ≠ 0 := by positivity
      field_simp
      ring)
    (fun s => by ring)
  have hF0 : F0 = fun _ => 0 := by funext; simp [F0]
  refine ⟨by norm_num, fun v => ?_, le_rfl, fun t _ => by simp [F0], ?_, ?_, ?_,
    norm_nonneg _, ?_, hS.1, hS.2, ?_, ?_⟩
  · simp [F1]
  · intro h
    have : e0 = 0 := h
    simpa [this] using norm_e0
  · intro h
    have := le_norm_F2a (1 / 2)
    rw [show F2a (1 / 2) = 0 from h, norm_zero] at this
    norm_num at this
  · simp only [Rnum, norm_e0, one_mul, add_zero, abs_neg, abs_one, div_one]
    linarith
  · simp only [abs_neg, abs_one, add_zero]
    linarith
  · rw [← hF0]
    exact hS.1
  · rw [← hF0]
    exact hS.2

theorem hasDerivAt_inhomX (t : ℝ) :
    HasDerivAt (fun s => 1 / 2 + (3 / 2) / (1 + 2 * Real.exp (3 / 2 * s)))
      (-(9 / 2 * Real.exp (3 / 2 * t)) / (1 + 2 * Real.exp (3 / 2 * t)) ^ 2) t := by
  have hd : 1 + 2 * Real.exp (3 / 2 * t) ≠ 0 := by positivity
  have he := (Real.hasDerivAt_exp (3 / 2 * t)).comp t ((hasDerivAt_id t).const_mul (3 / 2))
  have h := ((he.const_mul 2).const_add 1).inv hd
  have h2 := (h.const_mul (3 / 2)).const_add (1 / 2)
  convert h2 using 1
  · funext s
    simp [div_eq_mul_inv]
  · simp only [Function.comp_apply, mul_one]
    field_simp
    ring

/-- Scalar inhomogeneous case `u' = u² − (5/2)u + 1`, `u_in = 1`, `N = 1`:
`u(t) = 1/2 + (3/2)/(1 + 2e^{3t/2})`, `ŷ₁(t) = 2/5 + (3/5)e^{−5t/2}`. Every hypothesis of `Lemma1` and
`Lemma2` holds with `ℓ = −5/2`, `f₀ = 1 = ‖F₂‖`, `R ≤ 4/5`, `‖F₂‖ + f₀ = 2 < 5/2`. -/
theorem inhom_hyps (T : ℝ) :
    let F2 := F2a 1
    let F1 : Vec 1 →L[ℝ] Vec 1 := (-5 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 1)
    let F0 : ℝ → Vec 1 := fun _ => (1 : ℝ) • e0
    let u : ℝ → Vec 1 := fun t => (1 / 2 + (3 / 2) / (1 + 2 * Real.exp (3 / 2 * t))) • e0
    let y : (j : ℕ) → ℝ → TVec 1 j := fun j t =>
      if j = 0 then tpow e0 j else
        if j = 1 then (2 / 5 + 3 / 5 * Real.exp (-5 / 2 * t)) • tpow e0 j else 0
    (-5 / 2 : ℝ) < 0 ∧ (∀ v : Vec 1, ⟪v, F1 v⟫ ≤ -5 / 2 * ‖v‖ ^ 2) ∧ (0 : ℝ) ≤ 1 ∧
      (∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ 1) ∧ e0 ≠ 0 ∧ F2 ≠ 0 ∧ Rnum F2 e0 (-5 / 2) 1 < 1 ∧
      (1 : ℝ) ≤ ‖F2‖ ∧ ‖F2‖ + 1 < |(-5 / 2 : ℝ)| ∧
      SolvesQuad F2 F1 F0 e0 T u ∧ SolvesTrunc F2 F1 F0 e0 T 1 y := by
  intro F2 F1 F0 u y
  have hF2 : ‖F2‖ ≤ 1 := (norm_F2a_le 1).trans (by norm_num)
  have hF2' : 1 ≤ ‖F2‖ := (by norm_num : (1 : ℝ) ≤ |1|).trans (le_norm_F2a _)
  have hz : ∀ s, HasDerivAt (fun s => 2 / 5 + 3 / 5 * Real.exp (-5 / 2 * s))
      (3 / 5 * (-5 / 2 * Real.exp (-5 / 2 * s))) s := fun s => by
    have h := hasDerivAt_exp_smul (-5 / 2) (1 : ℝ) s
    simp only [smul_eq_mul, mul_one] at h
    exact (h.const_mul (3 / 5)).const_add (2 / 5)
  have hS := scalar_solves 1 (-5 / 2) 1 (fun s => 1 / 2 + (3 / 2) / (1 + 2 * Real.exp (3 / 2 * s)))
    (fun s => 2 / 5 + 3 / 5 * Real.exp (-5 / 2 * s))
    (fun s => -(9 / 2 * Real.exp (3 / 2 * s)) / (1 + 2 * Real.exp (3 / 2 * s)) ^ 2)
    (fun s => 3 / 5 * (-5 / 2 * Real.exp (-5 / 2 * s))) T (by norm_num) (by norm_num)
    hasDerivAt_inhomX hz
    (fun s => by
      have hd : 1 + 2 * Real.exp (3 / 2 * s) ≠ 0 := by positivity
      field_simp
      ring)
    (fun s => by ring)
  refine ⟨by norm_num, fun v => ?_, by norm_num, fun t _ => by simp [F0, norm_e0], ?_, ?_, ?_,
    hF2', ?_, hS.1, hS.2⟩
  · simp [F1, real_inner_smul_right]
  · intro h
    have : e0 = 0 := h
    simpa [this] using norm_e0
  · intro h
    have := le_norm_F2a 1
    rw [show F2a 1 = 0 from h, norm_zero] at this
    norm_num at this
  · simp only [Rnum, norm_e0, one_mul, div_one]
    rw [abs_of_neg (by norm_num : (-5 / 2 : ℝ) < 0)]
    rw [div_lt_one (by norm_num)]
    linarith
  · rw [abs_of_neg (by norm_num : (-5 / 2 : ℝ) < 0)]
    linarith

/-! ## 3. The numerical-range hypothesis on 2×2 matrices -/

theorem inner_toEuclideanCLM_two (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Vec 2) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫ =
      v 0 * (M 0 0 * v 0 + M 0 1 * v 1) + v 1 * (M 1 0 * v 0 + M 1 1 * v 1) := by
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) M v = WithLp.toLp 2 (M.mulVec (WithLp.ofLp v)) from
    Matrix.toEuclideanCLM_toLp M (WithLp.ofLp v)]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem norm_sq_two (v : Vec 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]

/-- The normal example `[[−1, 1], [−1, −1]]`. -/
def normalEx : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -1, -1]

theorem normal_ex_normal : normalEx.transpose * normalEx = normalEx * normalEx.transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normalEx, Matrix.mul_apply, Fin.sum_univ_two]

/-- `−1 + i` is an eigenvalue of `normalEx` (eigenvector `(1, i)`); the other is its conjugate, so
`Re(λ₁) = −1`. -/
theorem normal_ex_eigen :
    (normalEx.map (algebraMap ℝ ℂ)).mulVec ![1, Complex.I] = (-1 + Complex.I) • ![1, Complex.I] := by
  funext i
  fin_cases i <;> simp [normalEx, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The normal example satisfies the hypothesis with `ℓ = Re(λ₁) = −1`, with equality. -/
theorem normal_ex_numRange (v : Vec 2) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) normalEx v⟫ = -1 * ‖v‖ ^ 2 := by
  rw [inner_toEuclideanCLM_two, norm_sq_two]
  simp [normalEx]
  ring

/-- The non-normal example `[[−1, 1], [0, −2]]` (eigenvalues `−1`, `−2`). -/
def nonnormalEx : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -2]

theorem nonnormal_ex_numRange (v : Vec 2) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) nonnormalEx v⟫ ≤ -1 / 2 * ‖v‖ ^ 2 := by
  rw [inner_toEuclideanCLM_two, norm_sq_two]
  simp [nonnormalEx]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]

/-- …but not with `ℓ = Re(λ₁) = −1`: at `v = (2, 1)`, `⟨v, F₁v⟩ = −4 > −5 = −‖v‖²`. -/
theorem nonnormal_ex_not_eig :
    ¬ ∀ v : Vec 2, ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) nonnormalEx v⟫ ≤ -1 * ‖v‖ ^ 2 := by
  intro h
  have h1 := h (WithLp.toLp 2 ![2, 1])
  rw [inner_toEuclideanCLM_two, norm_sq_two] at h1
  simp [nonnormalEx] at h1
  norm_num at h1

/-- CARLEMAN-2's example `[[−1, 10], [0, −2]]` (eigenvalues `−1`, `−2`) satisfies the hypothesis for
no `ℓ < 0`: `⟨v, F₁v⟩ = 7 > 0` at `v = (1, 1)`. -/
theorem carleman2_ex (ℓ : ℝ) (hℓ : ℓ < 0) :
    ¬ ∀ v : Vec 2, ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) !![-1, 10; 0, -2] v⟫ ≤ ℓ * ‖v‖ ^ 2 := by
  intro h
  have h1 := h (WithLp.toLp 2 ![1, 1])
  rw [inner_toEuclideanCLM_two, norm_sq_two] at h1
  simp at h1
  linarith

end QCertBench.CARLEMANLIN
