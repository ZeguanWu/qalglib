import QCertBench.ODETAYLORLS.Lemma4

/-!
# ODETAYLORLS: Theorem 6, the solution error

BCOW17's proof (pp. 9–11), in the eigenbasis of `A = VDV⁻¹`: with `y = V⁻¹x`, `|y_in⟩ = V⁻¹|x_in⟩`,
`|c⟩ = V⁻¹|b⟩`, the exact solution satisfies `y((j+1)h) = e^{Dh}y(jh) + (e^{Dh} − I)D⁻¹|c⟩` (Eq. (74)) and
the blocks of the linear system satisfy `y_{j+1,0} = T_k(Dh)y_{j,0} + S_k(Dh)h|c⟩` (Eq. (75)). Lemmas 10 and
12 bound the differences of the coefficients by `1/(k+1)!` and `h/(k+1)!` (Eqs. (76)–(77)), so
`δ_{j+1} ≤ δ_j + (‖y_{j,0}‖ + h‖c‖)/(k+1)!` (Eq. (78)); Lemma 2's entry bound gives
`‖y_{j,0}‖ ≤ √(1.04e)(‖y_in‖ + mh‖c‖)` (Eqs. (80)–(88)); and `x = Vy` gives Eq. (71) with
`√(1.04e) + 1 ≤ 2.8` (Eqs. (89)–(90)).

* `psi`: the eigenvalue `ψ(λ, t) = Σ_n t^{n+1}/(n+1)! λⁿ` of `phiInt A t`; `λψ = e^{tλ} − 1`, `ψ(0, t) = t`,
  and `ψ(λ, s + t) = e^{tλ}ψ(λ, s) + ψ(λ, t)` (the recurrence (72)–(74) for the `b` part).
* `odeSol_ofLp`: `x(t) = V(e^{tλ_a}y_in,a + ψ(λ_a, t)c_a)_a` (`exp_eq`, `phiInt_eq`).
* `sol_blk`: `x_{j,0} = V(T_k(hλ_a)^j y_in,a + h Σ_{i<j} T_k(hλ_a)^{j−1−i}S_k(hλ_a) c_a)_a`, from
  `C(Ah)⁻¹ = Ṽ C(Dh)⁻¹ Ṽ⁻¹` (module `Lemma3`) and the columns of `C(λ)⁻¹` (module `Lemma2`); the coefficients
  are entries of `C(λ)⁻¹` (`inv_step_zero`, `inv_step_col`), so Lemma 2 bounds them (`pow_T_le`, `bcoef_le`).
  This closed form gives Eq. (73).
* `errC_succ`: the error recurrence per eigencomponent, the identity behind Eq. (78).
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-! ## The series `ψ(λ, t)` -/

/-- **The eigenvalue of `phiInt A t`** for the eigenvalue `λ` of `A`: `Σ_n t^{n+1}/(n+1)! λⁿ`. -/
def psi (l : ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * l ^ n

lemma hasSum_exp_sub_one (w : ℂ) :
    HasSum (fun n : ℕ => w ^ (n + 1) / ((n + 1)! : ℂ)) (Complex.exp w - 1) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) w
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul] at hs
  rw [Complex.exp_eq_exp_ℂ]
  convert hs using 1
  funext n
  rw [smul_eq_mul, div_eq_inv_mul]

lemma psi_hasSum (l : ℂ) (t : ℝ) :
    HasSum (fun n : ℕ => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * l ^ n) (psi l t) := by
  by_cases hl : l = 0
  · subst hl
    have h0 : HasSum (fun n : ℕ => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * (0 : ℂ) ^ n) (t : ℂ) := by
      convert hasSum_single (f := fun n : ℕ => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * (0 : ℂ) ^ n) 0
        (fun n hn => by simp [zero_pow hn]) using 1
      simp
    rw [psi, h0.tsum_eq]
    exact h0
  · have h := (hasSum_exp_sub_one ((t : ℂ) * l)).div_const l
    have heq : (fun n : ℕ => ((t : ℂ) * l) ^ (n + 1) / ((n + 1)! : ℂ) / l) =
        fun n => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * l ^ n := by
      funext n
      have hf : ((n + 1)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
      ring
    rw [heq] at h
    rw [psi, h.tsum_eq]
    exact h

lemma psi_zero_left (t : ℝ) : psi 0 t = t := by
  rw [psi, tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp

lemma psi_zero_right (l : ℂ) : psi l 0 = 0 := by
  simp [psi]

lemma mul_psi (l : ℂ) (t : ℝ) : l * psi l t = Complex.exp (t * l) - 1 := by
  by_cases hl : l = 0
  · subst hl; simp
  · refine ((psi_hasSum l t).mul_left l).unique ?_
    convert hasSum_exp_sub_one ((t : ℂ) * l) using 1
    funext n
    ring

/-- `ψ(λ, s + t) = e^{tλ}ψ(λ, s) + ψ(λ, t)`. -/
lemma psi_add (l : ℂ) (s t : ℝ) : psi l (s + t) = Complex.exp (t * l) * psi l s + psi l t := by
  by_cases hl : l = 0
  · subst hl; simp [psi_zero_left]
  · apply mul_left_cancel₀ hl
    rw [mul_add, mul_left_comm, mul_psi, mul_psi, mul_psi]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring

/-! ## Diagonalization of `exp(tA)` and `phiInt A t` -/

variable {N : ℕ}

lemma smul_conj {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ}
    (hA : A = V * diagonal lam * V⁻¹) (t : ℝ) :
    (t : ℂ) • A = V * diagonal (fun a => (t : ℂ) * lam a) * V⁻¹ := by
  rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp [diagonal_apply]

lemma conj_pow (V D W : Matrix (Fin N) (Fin N) ℂ) (hVW : V * W = 1) (hWV : W * V = 1) (n : ℕ) :
    (V * D * W) ^ n = V * D ^ n * W := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hVW]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V, hWV, Matrix.one_mul]

lemma exp_eq {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) = V * diagonal (fun a => Complex.exp (t * lam a)) * V⁻¹ := by
  have h : NormedSpace.exp (fun a => (t : ℂ) * lam a) = fun a => Complex.exp (t * lam a) := by
    funext a
    rw [Complex.exp_eq_exp_ℂ]
    exact Pi.coe_exp _ a
  rw [smul_conj hA t, Matrix.exp_conj V _ hV, Matrix.exp_diagonal, h]

lemma phiInt_eq {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (t : ℝ) :
    phiInt A t = V * diagonal (fun a => psi (lam a) t) * V⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hs : HasSum (fun n : ℕ =>
      V * diagonal (fun a => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * lam a ^ n) * V⁻¹)
      (V * diagonal (fun a => psi (lam a) t) * V⁻¹) :=
    ((HasSum.matrix_diagonal (Pi.hasSum.2 fun a => psi_hasSum (lam a) t)).mul_left V).mul_right V⁻¹
  have hterm : ∀ n : ℕ, ((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n =
      V * diagonal (fun a => (t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) * lam a ^ n) * V⁻¹ := by
    intro n
    rw [hA, conj_pow _ _ _ (Matrix.mul_nonsing_inv V hd) (Matrix.nonsing_inv_mul V hd), diagonal_pow,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp [diagonal_apply]
  rw [phiInt, tsum_congr hterm, hs.tsum_eq]

/-- **`x(t) = V(e^{tλ_a} y_in,a + ψ(λ_a, t) c_a)_a`** with `y_in = V⁻¹x_in`, `c = V⁻¹b`. -/
lemma odeSol_ofLp {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) (xin b : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    (odeSol A xin b t).ofLp = V *ᵥ fun a => Complex.exp (t * lam a) * (V⁻¹ *ᵥ xin.ofLp) a +
      psi (lam a) t * (V⁻¹ *ᵥ b.ofLp) a := by
  rw [odeSol, WithLp.ofLp_add, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    exp_eq hV hA, phiInt_eq hV hA]
  simp only [← mulVec_mulVec, ← mulVec_add]
  congr 1
  funext a
  rw [Pi.add_apply, mulVec_diagonal, mulVec_diagonal]

/-! ## The blocks `x_{j,0}` of the linear system -/

lemma taylorTb_one (k : ℕ) (z : ℂ) : taylorTb 1 k z = taylorS k z := by
  simp [taylorTb, taylorS]

lemma step_lt_dim {m k p j : ℕ} (hj : j ≤ m) : j * (k + 1) < dim m k p := by
  have := Nat.mul_le_mul_right (k + 1) hj
  unfold dim; omega

lemma col_lt_dim {m k p i : ℕ} (hi : i < m) : i * (k + 1) + 1 < dim m k p := by
  have : (i + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi
  unfold dim; nlinarith

/-- `⟨j(k+1)|C(λ)⁻¹|0⟩ = T_k(λ)^j` (Eqs. (38)–(41) for the column `0`). -/
lemma inv_step_zero {m k p : ℕ} (z : ℂ) (hm : 0 < m) {j : ℕ} (hj : j ≤ m) :
    (cScalar m k p z)⁻¹ ⟨j * (k + 1), step_lt_dim hj⟩ ⟨0, dim_pos m k p⟩ = taylorT k z ^ j := by
  rw [cScalar_inv_apply]
  have hX : col m k p z ⟨0, dim_pos m k p⟩ (⟨j * (k + 1), step_lt_dim hj⟩, 0) =
      X m k p z ⟨0, dim_pos m k p⟩ (j * (k + 1)) := by
    simp [X, bv, step_lt_dim (p := p) hj]
  rw [hX]
  have hL : ((⟨0, dim_pos m k p⟩ : Fin (dim m k p)) : ℕ) = 0 * (k + 1) + 0 := by simp
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa using X_at_l m k p z ⟨0, dim_pos m k p⟩ hL hm (Nat.zero_le k)
  · have h := X_steps m k p z ⟨0, dim_pos m k p⟩ hL hm (Nat.zero_le k) (j - 1) (by omega)
    rw [show 0 + 1 + (j - 1) = j by omega, taylorTb_zero_left] at h
    rw [h, ← pow_succ, show j - 1 + 1 = j by omega]

/-- `⟨j(k+1)|C(λ)⁻¹|i(k+1)+1⟩ = T_k(λ)^{j−1−i} S_k(λ)` for `i < j`, and `0` for `i ≥ j` (Eqs. (35)–(41)
for the column `i(k+1)+1`, where `T_{1,k} = S_k`). -/
lemma inv_step_col {m k p : ℕ} (z : ℂ) (hk : 1 ≤ k) {i j : ℕ} (hi : i < m) (hj : j ≤ m) :
    (cScalar m k p z)⁻¹ ⟨j * (k + 1), step_lt_dim hj⟩ ⟨i * (k + 1) + 1, col_lt_dim hi⟩ =
      if i < j then taylorT k z ^ (j - 1 - i) * taylorS k z else 0 := by
  rw [cScalar_inv_apply]
  have hX : col m k p z ⟨i * (k + 1) + 1, col_lt_dim hi⟩ (⟨j * (k + 1), step_lt_dim hj⟩, 0) =
      X m k p z ⟨i * (k + 1) + 1, col_lt_dim hi⟩ (j * (k + 1)) := by
    simp [X, bv, step_lt_dim (p := p) hj]
  rw [hX]
  split_ifs with hij
  · have h := X_steps m k p z ⟨i * (k + 1) + 1, col_lt_dim hi⟩ (a := i) (b := 1) rfl hi hk
      (j - 1 - i) (by omega)
    rw [show i + 1 + (j - 1 - i) = j by omega, taylorTb_one] at h
    exact h
  · have : j * (k + 1) ≤ i * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    exact X_below m k p z _ (show j * (k + 1) < i * (k + 1) + 1 by omega)

lemma sum_range_ite_lt {β : Type*} [AddCommMonoid β] (f : ℕ → β) {j m : ℕ} (hj : j ≤ m) :
    ∑ i ∈ range m, (if i < j then f i else 0) = ∑ i ∈ range j, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- `Σ_{i<j} T_k(z)^{j−1−i} S_k(z)`, the coefficient of `h c` in `y_{j,0}`. -/
def bcoef (k j : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range j, taylorT k z ^ (j - 1 - i) * taylorS k z

lemma bcoef_succ (k j : ℕ) (z : ℂ) :
    bcoef k (j + 1) z = taylorT k z * bcoef k j z + taylorS k z := by
  rw [bcoef, bcoef, Finset.sum_range_succ, Finset.mul_sum, show j + 1 - 1 - j = 0 by omega, pow_zero,
    one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ]
  ring

/-- The right-hand side of Eq. (7) in the eigenbasis, row by row (Eq. (81)). -/
lemma rhs_eig (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N))
    (W : Matrix (Fin N) (Fin N) ℂ) (l : Fin (dim m k p)) :
    (W *ᵥ fun c => (rhs m k p h xin b).ofLp (l, c)) =
      fun a => (if (l : ℕ) = 0 then (W *ᵥ xin.ofLp) a else 0) +
        (h : ℂ) * ∑ i ∈ range m, (if (l : ℕ) = i * (k + 1) + 1 then (W *ᵥ b.ofLp) a else 0) := by
  have hr : (fun c => (rhs m k p h xin b).ofLp (l, c)) =
      (if (l : ℕ) = 0 then (1 : ℂ) else 0) • xin.ofLp +
        ((h : ℂ) * ∑ i ∈ range m, (if (l : ℕ) = i * (k + 1) + 1 then (1 : ℂ) else 0)) • b.ofLp := by
    funext c
    simp only [rhs, WithLp.ofLp_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      mul_assoc, ite_mul, one_mul, zero_mul]
  rw [hr, mulVec_add, mulVec_smul, mulVec_smul]
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, ite_mul, one_mul,
    zero_mul]

lemma sum_mul_rhs {D : ℕ} (G A : Fin D → ℂ) (h : ℂ) (F : ℕ → Fin D → ℂ) (m : ℕ) :
    ∑ i', G i' * (A i' + h * ∑ i ∈ range m, F i i') =
      ∑ i', G i' * A i' + h * ∑ i ∈ range m, ∑ i', G i' * F i i' := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

lemma cScalar_inv_mulVec (m k p : ℕ) (z : ℂ) (v : Fin (dim m k p) → ℂ) (n : Fin (dim m k p)) :
    ((cScalar m k p z)⁻¹ *ᵥ v) n = ∑ i', (cScalar m k p z)⁻¹ n i' * v i' := rfl

lemma sum_mul_ite_fin {D : ℕ} (G : Fin D → ℂ) {l0 : ℕ} (hl0 : l0 < D) (y : ℂ) :
    ∑ i' : Fin D, G i' * (if (i' : ℕ) = l0 then y else 0) = G ⟨l0, hl0⟩ * y := by
  simp only [mul_ite, mul_zero]
  rw [sum_fin_val_eq]
  simp [hl0]

/-- **The blocks `x_{j,0}`** (Eqs. (73), (80)–(81)): `x_{j,0} = V(T_k(hλ_a)^j y_in,a +
h Σ_{i<j} T_k(hλ_a)^{j−1−i} S_k(hλ_a) c_a)_a` for `j ≤ m`. -/
lemma sol_blk {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) {m k p : ℕ} (hm : 0 < m) (hk : 1 ≤ k) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) {j : ℕ} (hj : j ≤ m) :
    (blk (sol m k p A h xin b) (j * (k + 1))).ofLp =
      V *ᵥ fun a => taylorT k (h * lam a) ^ j * (V⁻¹ *ᵥ xin.ofLp) a +
        h * bcoef k j (h * lam a) * (V⁻¹ *ᵥ b.ofLp) a := by
  funext a
  simp only [blk, WithLp.ofLp_toLp, step_lt_dim (p := p) hj, ↓reduceDIte]
  rw [sol, Matrix.ofLp_toEuclideanCLM, cMat_inv_eq m k p hV (smul_conj hA h), ← mulVec_mulVec,
    ← mulVec_mulVec, vt_mulVec]
  congr 2
  funext a'
  rw [gBlk, blockDiagonal_mulVec]
  simp only [vt_mulVec, rhs_eig]
  rw [cScalar_inv_mulVec, sum_mul_rhs, sum_mul_ite_fin _ (dim_pos m k p), inv_step_zero _ hm hj]
  have hcol : ∀ i ∈ range m, ∑ i', (cScalar m k p (h * lam a'))⁻¹ ⟨j * (k + 1), step_lt_dim hj⟩ i' *
      (if (i' : ℕ) = i * (k + 1) + 1 then (V⁻¹ *ᵥ b.ofLp) a' else 0) =
      (if i < j then taylorT k (h * lam a') ^ (j - 1 - i) * taylorS k (h * lam a') else 0) *
        (V⁻¹ *ᵥ b.ofLp) a' := by
    intro i hi
    rw [sum_mul_ite_fin _ (col_lt_dim (Finset.mem_range.1 hi)),
      inv_step_col _ hk (Finset.mem_range.1 hi) hj]
  rw [Finset.sum_congr rfl hcol, ← Finset.sum_mul, sum_range_ite_lt _ hj, bcoef]
  ring

/-! ## The error recurrence (Eq. (78)) -/

/-- The error `y(jh) − y_{j,0}` on the eigencomponent `λ`, with `y = (V⁻¹x_in)_a`, `c = (V⁻¹b)_a`. -/
def errC (k : ℕ) (h : ℝ) (l y c : ℂ) (j : ℕ) : ℂ :=
  Complex.exp (((j : ℝ) * h : ℝ) * l) * y + psi l ((j : ℝ) * h) * c -
    (taylorT k (h * l) ^ j * y + h * bcoef k j (h * l) * c)

lemma errC_zero (k : ℕ) (h : ℝ) (l y c : ℂ) : errC k h l y c 0 = 0 := by
  simp [errC, psi_zero_right, bcoef]

lemma errC_succ (k : ℕ) (h : ℝ) (l y c : ℂ) (j : ℕ) :
    errC k h l y c (j + 1) = Complex.exp (h * l) * errC k h l y c j +
      (Complex.exp (h * l) - taylorT k (h * l)) *
        (taylorT k (h * l) ^ j * y + h * bcoef k j (h * l) * c) +
      (psi l h - h * taylorS k (h * l)) * c := by
  have e1 : ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) * l = (((j : ℝ) * h : ℝ) : ℂ) * l + (h : ℂ) * l := by
    push_cast; ring
  have e2 : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
  rw [errC, errC, e1, Complex.exp_add, e2, psi_add, bcoef_succ, pow_succ]
  ring

lemma taylorS_zero {k : ℕ} (hk : 0 < k) : taylorS k 0 = 1 := by
  rw [taylorS, Finset.sum_eq_single 1]
  · simp
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    rw [zero_pow (by omega), zero_div]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hk⟩) h

/-- **Eq. (77)** on an eigencomponent: `|ψ(λ, h) − hS_k(hλ)| ≤ h/(k+1)!` (Lemma 12, or `ψ(0, h) = h =
hS_k(0)`). -/
lemma psi_sub_le {k : ℕ} (hk : 0 < k) {l : ℂ} {h : ℝ} (hh : 0 < h) (hz1 : ‖(h : ℂ) * l‖ ≤ 1)
    (hz : ((h : ℂ) * l).re ≤ 0) : ‖psi l h - h * taylorS k (h * l)‖ ≤ h / (k + 1)! := by
  by_cases hl : l = 0
  · subst hl
    rw [psi_zero_left, mul_zero, taylorS_zero hk, mul_one, sub_self, norm_zero]
    positivity
  · have hz0 : (h : ℂ) * l ≠ 0 := mul_ne_zero (by exact_mod_cast hh.ne') hl
    have h12 := lemma12 k _ hk hz0 hz1 hz
    have hpsi : psi l h = h * ((Complex.exp (h * l) - 1) * ((h : ℂ) * l)⁻¹) := by
      rw [← mul_psi, show (h : ℂ) * (l * psi l h * ((h : ℂ) * l)⁻¹) =
        psi l h * (((h : ℂ) * l) * ((h : ℂ) * l)⁻¹) by ring, mul_inv_cancel₀ hz0, mul_one]
    rw [hpsi, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, norm_sub_rev]
    calc h * ‖taylorS k (h * l) - (Complex.exp (h * l) - 1) * ((h : ℂ) * l)⁻¹‖ ≤
          h * (1 / (k + 1)!) := by gcongr
      _ = h / (k + 1)! := by ring

/-! ## Lemma 2 bounds the coefficients (Eqs. (84)–(88)) -/

section Bounds

variable {z : ℂ} {m k p : ℕ} (hz1 : ‖z‖ ≤ 1) (hz : z.re ≤ 0) (hm : 0 < m) (hk : 5 ≤ k) (hp : 0 < p)
  (hfac : 2 * m ≤ (k + 1)!)
include hz1 hz hm hk hp hfac

lemma pow_T_le {j : ℕ} (hj : j ≤ m) : ‖taylorT k z ^ j‖ ≤ √(1.04 * Real.exp 1) := by
  rw [← inv_step_zero (p := p) z hm hj]
  exact (lemma2.2 z m k p hz1 hz hm hk hp hfac _ _).2

lemma bcoef_le {j : ℕ} (hj : j ≤ m) : ‖bcoef k j z‖ ≤ m * √(1.04 * Real.exp 1) := by
  rw [bcoef, ← sum_range_ite_lt _ hj]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range m, ‖if i < j then taylorT k z ^ (j - 1 - i) * taylorS k z else 0‖ ≤
        ∑ _i ∈ range m, √(1.04 * Real.exp 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← inv_step_col (p := p) z (by omega) (Finset.mem_range.1 hi) hj]
        exact (lemma2.2 z m k p hz1 hz hm hk hp hfac _ _).2
    _ = m * √(1.04 * Real.exp 1) := by simp

end Bounds

/-- `‖(d_a u_a)_a‖ ≤ c‖u‖` when every `|d_a| ≤ c`. -/
lemma norm_toLp_mul_le (d u : Fin N → ℂ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ a, ‖d a‖ ≤ c) :
    ‖(WithLp.toLp 2 (fun a => d a * u a) : EuclideanSpace ℂ (Fin N))‖ ≤
      c * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ := by
  refine norm_le_of_sq_le hc (norm_nonneg _) ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  show ‖d a * u a‖ ^ 2 ≤ c ^ 2 * ‖u a‖ ^ 2
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd a) 2) (by positivity)

/-- **Eq. (87)**: `‖y_{j,0}‖ ≤ √(1.04e)(‖y_in‖ + mh‖c‖)` for `j ≤ m`. -/
lemma norm_Y_le {lam : Fin N → ℂ} {h : ℝ} (hh : 0 < h) {m k p : ℕ}
    (hz1 : ∀ a, ‖(h : ℂ) * lam a‖ ≤ 1) (hz : ∀ a, ((h : ℂ) * lam a).re ≤ 0) (hm : 0 < m)
    (hk : 5 ≤ k) (hp : 0 < p) (hfac : 2 * m ≤ (k + 1)!) {i : ℕ} (hi : i ≤ m) (y c : Fin N → ℂ) :
    ‖(WithLp.toLp 2 (fun a => taylorT k (h * lam a) ^ i * y a + h * bcoef k i (h * lam a) * c a) :
        EuclideanSpace ℂ (Fin N))‖ ≤
      √(1.04 * Real.exp 1) * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin N))‖ +
        h * m * √(1.04 * Real.exp 1) * ‖(WithLp.toLp 2 c : EuclideanSpace ℂ (Fin N))‖ := by
  have hsplit : (WithLp.toLp 2 (fun a => taylorT k (h * lam a) ^ i * y a +
      h * bcoef k i (h * lam a) * c a) : EuclideanSpace ℂ (Fin N)) =
      WithLp.toLp 2 (fun a => taylorT k (h * lam a) ^ i * y a) +
        WithLp.toLp 2 (fun a => (h * bcoef k i (h * lam a)) * c a) := by
    rw [← WithLp.toLp_add]; rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_toLp_mul_le _ y (Real.sqrt_nonneg _) fun a =>
      pow_T_le (p := p) (hz1 a) (hz a) hm hk hp hfac hi
  · refine norm_toLp_mul_le _ c (by positivity) fun a => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bcoef_le (p := p) (hz1 a) (hz a) hm hk hp hfac hi) hh.le

/-- **Theorem 6** (BCOW17 p. 9). -/
theorem theorem6 : Theorem6 := by
  intro N A V lam h xin b m k p hV hA hlam hh hAh hm hk hp hfac j hj
  have hA' := smul_conj hA h
  have hz1 : ∀ a, ‖(h : ℂ) * lam a‖ ≤ 1 := fun a => (norm_eig_le hV hA' a).trans hAh
  have hz : ∀ a, ((h : ℂ) * lam a).re ≤ 0 := fun a => by
    rw [Complex.re_ofReal_mul]; nlinarith [hlam a]
  have hk1 : 0 < k := by omega
  set s := √(1.04 * Real.exp 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set y : Fin N → ℂ := V⁻¹ *ᵥ xin.ofLp with hy
  set c : Fin N → ℂ := V⁻¹ *ᵥ b.ofLp with hc
  set Y0 := ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin N))‖ with hY0
  set C0 := ‖(WithLp.toLp 2 c : EuclideanSpace ℂ (Fin N))‖ with hC0
  have hfk : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
  set B := (s * (Y0 + m * h * C0) + h * C0) / (k + 1)! with hB
  let ev : ℕ → EuclideanSpace ℂ (Fin N) := fun i =>
    WithLp.toLp 2 fun a => errC k h (lam a) (y a) (c a) i
  -- Eq. (78)
  have hstep : ∀ i < m, ‖ev (i + 1)‖ ≤ ‖ev i‖ + B := by
    intro i hi
    have hsplit : ev (i + 1) =
        WithLp.toLp 2 (fun a => Complex.exp (h * lam a) * errC k h (lam a) (y a) (c a) i) +
        WithLp.toLp 2 (fun a => (Complex.exp (h * lam a) - taylorT k (h * lam a)) *
          (taylorT k (h * lam a) ^ i * y a + h * bcoef k i (h * lam a) * c a)) +
        WithLp.toLp 2 (fun a => (psi (lam a) h - h * taylorS k (h * lam a)) * c a) := by
      have hfun : (fun a => errC k h (lam a) (y a) (c a) (i + 1)) =
          (fun a => Complex.exp (h * lam a) * errC k h (lam a) (y a) (c a) i) +
          (fun a => (Complex.exp (h * lam a) - taylorT k (h * lam a)) *
            (taylorT k (h * lam a) ^ i * y a + h * bcoef k i (h * lam a) * c a)) +
          (fun a => (psi (lam a) h - h * taylorS k (h * lam a)) * c a) := by
        funext a
        exact errC_succ k h (lam a) (y a) (c a) i
      show WithLp.toLp 2 (fun a => errC k h (lam a) (y a) (c a) (i + 1)) = _
      rw [hfun, WithLp.toLp_add, WithLp.toLp_add]
    have h1 := norm_toLp_mul_le (fun a => Complex.exp (h * lam a))
      (fun a => errC k h (lam a) (y a) (c a) i) zero_le_one fun a => norm_exp_le_one (hz a)
    have h2 := norm_toLp_mul_le (fun a => Complex.exp (h * lam a) - taylorT k (h * lam a))
      (fun a => taylorT k (h * lam a) ^ i * y a + h * bcoef k i (h * lam a) * c a)
      (by positivity : (0 : ℝ) ≤ 1 / (k + 1)!) fun a => by
        rw [norm_sub_rev]; exact (lemma10 k _ hk1 (hz1 a) (hz a)).1
    have h3 := norm_toLp_mul_le (fun a => psi (lam a) h - h * taylorS k (h * lam a)) c
      (by positivity : (0 : ℝ) ≤ h / (k + 1)!) fun a => psi_sub_le hk1 hh (hz1 a) (hz a)
    have hY := norm_Y_le hh hz1 hz hm hk hp hfac (le_of_lt hi) y c
    rw [hsplit]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ 1 * ‖ev i‖ + 1 / (k + 1)! * (s * Y0 + h * m * s * C0) + h / (k + 1)! * C0 :=
          add_le_add (add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left hY (by positivity)))) h3
      _ = ‖ev i‖ + B := by rw [hB]; ring
  -- Eq. (79)
  have hind : ∀ i ≤ m, ‖ev i‖ ≤ i * B := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : ev 0 = 0 := by
        show WithLp.toLp 2 (fun a => errC k h (lam a) (y a) (c a) 0) = 0
        simp only [errC_zero]
        rfl
      rw [h0, norm_zero]
      simp
    | succ i ih =>
      intro hi
      have h1 := hstep i (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  -- Eq. (90)
  have hE : (odeSol A xin b (j * h) - blk (sol m k p A h xin b) (j * (k + 1))).ofLp =
      V *ᵥ (ev j).ofLp := by
    rw [WithLp.ofLp_sub, odeSol_ofLp hV hA, sol_blk hV hA hm (by omega) h xin b hj, ← mulVec_sub]
    congr 1
  have hnorm : ‖odeSol A xin b (j * h) - blk (sol m k p A h xin b) (j * (k + 1))‖ ≤ ‖V‖ * ‖ev j‖ := by
    rw [show ‖odeSol A xin b (j * h) - blk (sol m k p A h xin b) (j * (k + 1))‖ =
      ‖(WithLp.toLp 2 (odeSol A xin b (j * h) - blk (sol m k p A h xin b) (j * (k + 1))).ofLp :
        EuclideanSpace ℂ (Fin N))‖ from rfl, hE]
    exact Matrix.l2_opNorm_mulVec V (ev j)
  have hy1 : Y0 ≤ ‖V⁻¹‖ * ‖xin‖ := Matrix.l2_opNorm_mulVec V⁻¹ xin
  have hc1 : C0 ≤ ‖V⁻¹‖ * ‖b‖ := Matrix.l2_opNorm_mulVec V⁻¹ b
  have hs28 : s + 1 ≤ 2.8 := by
    have : s ≤ 1.8 := by
      calc s ≤ √((1.8 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Real.exp_one_lt_d9])
        _ = 1.8 := Real.sqrt_sq (by norm_num)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hY0 : 0 ≤ Y0 := norm_nonneg _
  have hC0 : 0 ≤ C0 := norm_nonneg _
  have hinner : s * (Y0 + m * h * C0) + h * C0 ≤ 2.8 * (‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖)) := by
    have e1 : h * C0 ≤ m * h * C0 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hm1) hh.le) hC0]
    have e2 : Y0 + m * h * C0 ≤ ‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖) := by
      have : m * h * C0 ≤ m * h * (‖V⁻¹‖ * ‖b‖) := by gcongr
      nlinarith
    calc s * (Y0 + m * h * C0) + h * C0 ≤ (s + 1) * (Y0 + m * h * C0) := by nlinarith
      _ ≤ 2.8 * (‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖)) := by gcongr
  calc _ ≤ ‖V‖ * ‖ev j‖ := hnorm
    _ ≤ ‖V‖ * (j * B) := mul_le_mul_of_nonneg_left (hind j hj) (norm_nonneg _)
    _ = ‖V‖ * j * (s * (Y0 + m * h * C0) + h * C0) / (k + 1)! := by rw [hB]; ring
    _ ≤ ‖V‖ * j * (2.8 * (‖V⁻¹‖ * (‖xin‖ + m * h * ‖b‖))) / (k + 1)! := by gcongr
    _ = 2.8 * (‖V‖ * ‖V⁻¹‖) * j * (‖xin‖ + m * h * ‖b‖) / (k + 1)! := by ring

end

end QCertBench.ODETAYLORLS
