import QCertBench.FPAA.Phases

/-!
# FPAA: the amplitudes of `S_L|s⟩` on the plane

On YLC's plane, `S_L` has the matrix `∏ G(α_j, β_j)` with `G(α, β) = −S_s(α)S_t(β)` (matrices (6),
(7)), and `|s⟩ = (√(1−λ), √λ)`. With `w = (∏ G) s`:

* `|w₀|² = δ² T_L(T_{1/L}(1/δ)√(1 − λ))²` (`normSq_amp_zero`), the failure amplitude;
* `|w₁|² = 1 − |w₀|²`, the right side of YLC Eq. (1) (`normSq_amp_one`).

Route (`items/FPAA/ITEM.md`, "Proof route", steps 2–6): `S_s(α) = R D(α) Rᵀ` and `Rᵀ = Z R Z` give
`(∏ G) R = (−1)^l R ∏ (D_j Z) R (Z T_j) R`; the phase identities (`alpha_rel`, `beta_rel`) turn
`D_j Z` and `Z T_j` into multiples of `E_{2j}` and `E_{2j−1}`; and `K₀₀` is known (`K_zero_zero`).
-/

namespace QCertBench.FPAA

open Matrix QCertBench.CIRCUIT QCertBench.PHASEREFL Complex

noncomputable section

/-- `D(α) = diag(e^{−iα}, 1)`. -/
def Dmat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![expI (-α), 0; 0, 1]

/-- `Z = diag(1, −1)`. -/
def Zm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- YLC's `G(α, β) = −S_s(α) S_t(β)` as a matrix on the plane (matrices (6), (7)). -/
def Gm (lam α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(matSs lam α * matSt β)

/-! ## The factorization of `S_s(α)` -/

lemma matSs_eq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (α : ℝ) :
    matSs lam α = Rmat (√(1 - lam)) (√lam) * Dmat α * (Rmat (√(1 - lam)) (√lam))ᵀ := by
  have hl1 : (((1 - lam : ℝ)) : ℂ) = (√(1 - lam) : ℂ) * (√(1 - lam) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hl2 : (lam : ℂ) = (√lam : ℂ) * (√lam : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt h0]
  have hl3 : ((√(lam * (1 - lam)) : ℝ) : ℂ) = (√lam : ℂ) * (√(1 - lam) : ℂ) := by
    rw [Real.sqrt_mul h0, ofReal_mul]
  have hsum : (√(1 - lam) : ℂ) * (√(1 - lam) : ℂ) + (√lam : ℂ) * (√lam : ℂ) = 1 := by
    rw [← hl1, ← hl2]; push_cast; ring
  rw [matSs, hl1, hl2, hl3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, Dmat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (-1 : ℂ) * hsum

lemma Rmat_transpose (x σ : ℝ) : (Rmat x σ)ᵀ = Zm * Rmat x σ * Zm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rmat, Zm, Matrix.mul_apply, Fin.sum_univ_two]

lemma Gm_mul_R {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (α β : ℝ) :
    Gm lam α β * Rmat (√(1 - lam)) (√lam) =
      -(Rmat (√(1 - lam)) (√lam) * (Dmat α * Zm * Rmat (√(1 - lam)) (√lam) * (Zm * matSt β) *
        Rmat (√(1 - lam)) (√lam))) := by
  rw [Gm, matSs_eq h0 h1, Rmat_transpose]
  simp only [Matrix.mul_assoc, Matrix.neg_mul]

/-! ## Products -/

lemma descProd_congr {M : Type*} [Monoid M] {f f' : ℕ → M} :
    ∀ l, (∀ j, 1 ≤ j → j ≤ l → f j = f' j) → descProd f l = descProd f' l
  | 0, _ => rfl
  | l + 1, h => by
    rw [descProd, descProd, h (l + 1) (by omega) le_rfl,
      descProd_congr l fun j hj1 hj2 => h j hj1 (by omega)]

lemma descProd_smul (c : ℕ → ℂ) (F : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ l, descProd (fun j => c j • F j) l = (∏ j ∈ Finset.range l, c (j + 1)) • descProd F l
  | 0 => by simp [descProd]
  | l + 1 => by
    simp only [descProd]
    rw [descProd_smul c F l, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.prod_range_succ,
      mul_comm (c (l + 1))]

lemma descProd_Gm_mul_R {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (α β : ℕ → ℝ) :
    ∀ l, descProd (fun j => Gm lam (α j) (β j)) l * Rmat (√(1 - lam)) (√lam) =
      (-1 : ℂ) ^ l • (Rmat (√(1 - lam)) (√lam) * descProd (fun j => Dmat (α j) * Zm *
        Rmat (√(1 - lam)) (√lam) * (Zm * matSt (β j)) * Rmat (√(1 - lam)) (√lam)) l)
  | 0 => by simp [descProd]
  | l + 1 => by
    rw [descProd, Matrix.mul_assoc, descProd_Gm_mul_R h0 h1 α β l, Matrix.mul_smul,
      ← Matrix.mul_assoc, Gm_mul_R h0 h1, descProd, pow_succ, mul_neg_one, neg_smul,
      Matrix.neg_mul, smul_neg]
    simp only [Matrix.mul_assoc]

/-- `∏_{j < l} f(2(j+1)) f(2(j+1) − 1) = ∏_{k < 2l} f(k + 1)`. -/
lemma prod_pairs (f : ℕ → ℂ) : ∀ l,
    ∏ j ∈ Finset.range l, (f (2 * (j + 1)) * f (2 * (j + 1) - 1)) =
      ∏ k ∈ Finset.range (2 * l), f (k + 1)
  | 0 => by simp
  | l + 1 => by
    rw [Finset.prod_range_succ, prod_pairs f l, show 2 * (l + 1) = 2 * l + 1 + 1 by ring,
      Finset.prod_range_succ, Finset.prod_range_succ, show 2 * l + 1 + 1 - 1 = 2 * l + 1 by omega]
    ring

/-- The `(0, 0)` entry of a product of the diagonal `E_k`: `∏ z_k`. -/
lemma pdesc_one_zero_zero (L : ℕ) (g : ℝ) :
    ∀ n, pdesc (1 : Matrix (Fin 2) (Fin 2) ℂ) (Emat L g) 0 n 0 0 =
      ∏ k ∈ Finset.range n, zk L g (k + 1)
  | 0 => by simp [pdesc]
  | n + 1 => by
    rw [pdesc, Finset.prod_range_succ, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_two,
      pdesc_one_zero_zero L g n, Nat.zero_add]
    simp [Emat]
    ring

lemma Rmat_one_zero : Rmat 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rmat]

/-- **`∏_{k=1}^{L−1} z_k = (−1)^l V_L(1, (1 − g²)/4)`.** -/
lemma prod_zk (g : ℝ) (l : ℕ) :
    ∏ k ∈ Finset.range (2 * l), zk (2 * l + 1) g (k + 1) =
      (-1) ^ l * lucasV 1 ((1 - g ^ 2) / 4 : ℝ) (2 * l + 1) := by
  rw [← pdesc_one_zero_zero, ← Rmat_one_zero]
  have h := K_zero_zero (x := 1) (σ := 0) (by norm_num) g l
  rw [Complex.ofReal_one] at h
  exact h

/-! ## The failure amplitude -/

lemma Dmat_mul_Zm {α : ℝ} {z zb : ℂ} (hz : z ≠ 0) (h : -expI α * z = zb) :
    Dmat α * Zm = (expI (-α) / z) • !![z, 0; 0, zb] := by
  have hexp := expI_mul_expI_neg α
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dmat, Zm, Matrix.mul_apply, Fin.sum_univ_two, hz]
  rw [← h]
  field_simp
  linear_combination hexp

lemma Zm_mul_matSt {β : ℝ} {z zb : ℂ} (hz : z ≠ 0) (h : -expI β * z = zb) :
    Zm * matSt β = (1 / z) • !![z, 0; 0, zb] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matSt, Zm, Matrix.mul_apply, Fin.sum_univ_two, hz]
  rw [← h]
  field_simp

variable {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (l : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)

/-- The coefficient of the `j`-th pair. -/
def cj (l : ℕ) (δ : ℝ) (j : ℕ) : ℂ :=
  expI (-alpha l δ j) / zk (2 * l + 1) (gL l δ) (2 * j) * (1 / zk (2 * l + 1) (gL l δ) (2 * j - 1))

include h0 h1 in
/-- `w₀ = (∏ c_j) V_L(x, (1 − g²)/4)`. -/
lemma amp_zero_eq :
    (descProd (fun j => Gm lam (alpha l δ j) (beta l δ j)) l *ᵥ
        ![(√(1 - lam) : ℂ), (√lam : ℂ)]) 0 =
      (∏ j ∈ Finset.range l, cj l δ (j + 1)) *
        lucasV (√(1 - lam)) ((1 - gL l δ ^ 2) / 4 : ℝ) (2 * l + 1) := by
  set R := Rmat (√(1 - lam)) (√lam) with hR
  set g := gL l δ
  have hRv : ![(√(1 - lam) : ℂ), (√lam : ℂ)] = R *ᵥ ![1, 0] := by
    ext i; fin_cases i <;> simp [hR, Rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB : ∀ j, 1 ≤ j → j ≤ l →
      Dmat (alpha l δ j) * Zm * R * (Zm * matSt (beta l δ j)) * R =
        cj l δ j • (Emat (2 * l + 1) g (2 * j) * R * Emat (2 * l + 1) g (2 * j - 1) * R) := by
    intro j hj1 hjl
    rw [Dmat_mul_Zm (zk_ne_zero l g (2 * j)) (alpha_rel l δ j),
      Zm_mul_matSt (zk_ne_zero l g (2 * j - 1)) (beta_rel l δ hj1 hjl), cj]
    simp only [Emat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hx2 : √(1 - lam) ^ 2 + √lam ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]; ring
  rw [hRv, Matrix.mulVec_mulVec, descProd_Gm_mul_R h0 h1, descProd_congr l hB, descProd_smul,
    Matrix.mul_smul, mul_descProd_pairs]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
  rw [K_zero_zero hx2 g l]
  have : ((-1 : ℂ) ^ l) * ((-1) ^ l) = 1 := by rw [← mul_pow]; norm_num
  linear_combination (∏ j ∈ Finset.range l, cj l δ (j + 1)) *
    lucasV (√(1 - lam)) ((1 - g ^ 2) / 4 : ℝ) (2 * l + 1) * this

/-- `‖∏ c_j‖ = ‖∏_k z_k‖⁻¹`. -/
lemma norm_prod_cj :
    ‖∏ j ∈ Finset.range l, cj l δ (j + 1)‖ =
      ‖∏ k ∈ Finset.range (2 * l), zk (2 * l + 1) (gL l δ) (k + 1)‖⁻¹ := by
  rw [← prod_pairs (zk (2 * l + 1) (gL l δ)) l, norm_prod, norm_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cj, norm_mul, norm_div, norm_expI, norm_div, norm_one, norm_mul, mul_inv]
  ring

include h0 h1 hδ0 hδ1 in
/-- **The failure amplitude**: `|w₀|² = δ² T_L(T_{1/L}(1/δ)√(1 − λ))²`. -/
theorem normSq_amp_zero :
    ‖(descProd (fun j => Gm lam (alpha l δ j) (beta l δ j)) l *ᵥ
        ![(√(1 - lam) : ℂ), (√lam : ℂ)]) 0‖ ^ 2 =
      δ ^ 2 * chebT (2 * l + 1) (chebTInv (2 * l + 1) δ⁻¹ * √(1 - lam)) ^ 2 := by
  have hγ0 : 0 < gam (2 * l + 1) δ := gam_pos _ δ
  have hγ1 : gam (2 * l + 1) δ ≤ 1 := gam_le_one _ δ
  have hg2 : gL l δ ^ 2 = 1 - gam (2 * l + 1) δ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq : (((1 - gL l δ ^ 2) / 4 : ℝ) : ℂ) = (gam (2 * l + 1) δ : ℂ) ^ 2 / 4 := by
    rw [hg2]; push_cast; ring
  have hV1 := lucasV_cheb hγ0.ne' 1 (2 * l + 1)
  rw [Complex.ofReal_one] at hV1
  rw [amp_zero_eq h0 h1, norm_mul, norm_prod_cj, prod_zk, hq, hV1, lucasV_cheb hγ0.ne']
  have e1 : (-1 : ℂ) ^ l * (2 * ((gam (2 * l + 1) δ : ℂ) / 2) ^ (2 * l + 1) *
      (chebT (2 * l + 1) (1 / gam (2 * l + 1) δ) : ℂ)) =
      (((-1) ^ l * (2 * (gam (2 * l + 1) δ / 2) ^ (2 * l + 1) *
        chebT (2 * l + 1) (1 / gam (2 * l + 1) δ)) : ℝ) : ℂ) := by push_cast; ring
  have e2 : 2 * ((gam (2 * l + 1) δ : ℂ) / 2) ^ (2 * l + 1) *
      (chebT (2 * l + 1) (√(1 - lam) / gam (2 * l + 1) δ) : ℂ) =
      ((2 * (gam (2 * l + 1) δ / 2) ^ (2 * l + 1) *
        chebT (2 * l + 1) (√(1 - lam) / gam (2 * l + 1) δ) : ℝ) : ℂ) := by push_cast; ring
  have hx : √(1 - lam) / gam (2 * l + 1) δ = chebTInv (2 * l + 1) δ⁻¹ * √(1 - lam) := by
    rw [gam, div_inv_eq_mul, mul_comm]
  rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, one_div, chebT_inv_gam (by omega) hδ0 hδ1, hx,
    mul_pow, inv_pow, sq_abs, sq_abs]
  have hp : (gam (2 * l + 1) δ / 2) ^ (2 * l + 1) ≠ 0 := by positivity
  field_simp

/-! ## Unitarity -/

lemma Rmat_mem {x σ : ℝ} (h : x ^ 2 + σ ^ 2 = 1) : Rmat x σ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h' : (x : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    first | ring1 | linear_combination h'

lemma Rmat_transpose_eq (x σ : ℝ) : (Rmat x σ)ᵀ = Rmat x (-σ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rmat]

lemma Dmat_mem (α : ℝ) : Dmat α ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Dmat, ← diagonal_two]
  refine diagonal_mem_unitaryGroup _ fun i => ?_
  fin_cases i
  · exact expI_mul_conj (-α)
  · simp

lemma matSt_mem (β : ℝ) : matSt β ∈ unitaryGroup (Fin 2) ℂ := by
  rw [matSt, ← diagonal_two]
  refine diagonal_mem_unitaryGroup _ fun i => ?_
  fin_cases i
  · simp
  · exact expI_mul_conj β

lemma Gm_mem {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (α β : ℝ) :
    Gm lam α β ∈ unitaryGroup (Fin 2) ℂ := by
  have hx2 : √(1 - lam) ^ 2 + √lam ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt h0]; ring
  have hx2' : √(1 - lam) ^ 2 + (-√lam) ^ 2 = 1 := by rw [neg_sq]; exact hx2
  rw [Gm, matSs_eq h0 h1, Rmat_transpose_eq]
  exact neg_mem_unitaryGroup (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Rmat_mem hx2) (Dmat_mem α)) (Rmat_mem hx2')) (matSt_mem β))

lemma descProd_mem {f : ℕ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ unitaryGroup (Fin 2) ℂ) :
    ∀ l, descProd f l ∈ unitaryGroup (Fin 2) ℂ
  | 0 => Submonoid.one_mem _
  | l + 1 => Submonoid.mul_mem _ (hf (l + 1)) (descProd_mem hf l)

lemma normSq_mulVec_unitary {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ unitaryGroup (Fin 2) ℂ)
    (v : Fin 2 → ℂ) :
    ‖(M *ᵥ v) 0‖ ^ 2 + ‖(M *ᵥ v) 1‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have hM' : Mᴴ * M = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hM
    rwa [Matrix.star_eq_conjTranspose] at this
  have key : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM',
      Matrix.vecMul_one]
  have hn : ∀ u : Fin 2 → ℂ, star u ⬝ᵥ u = ((‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 : ℝ) : ℂ) := by
    intro u
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    push_cast
    ring
  rw [hn, hn] at key
  exact_mod_cast key

include h0 h1 hδ0 hδ1 in
/-- **YLC Eq. (1) on the plane**: `|w₁|² = 1 − δ² T_L(T_{1/L}(1/δ)√(1 − λ))²`. -/
theorem normSq_amp_one :
    ‖(descProd (fun j => Gm lam (alpha l δ j) (beta l δ j)) l *ᵥ
        ![(√(1 - lam) : ℂ), (√lam : ℂ)]) 1‖ ^ 2 = succFormula (2 * l + 1) δ lam := by
  have hn := normSq_mulVec_unitary (descProd_mem (fun j => Gm_mem h0 h1 (alpha l δ j) (beta l δ j)) l)
    ![(√(1 - lam) : ℂ), (√lam : ℂ)]
  have hv : ‖(√(1 - lam) : ℂ)‖ ^ 2 + ‖(√lam : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (by linarith), Real.sq_sqrt h0]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
  rw [succFormula, ← normSq_amp_zero h0 h1 l hδ0 hδ1]
  linarith

end

end QCertBench.FPAA
