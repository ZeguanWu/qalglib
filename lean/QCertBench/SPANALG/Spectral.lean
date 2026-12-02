import QCertBench.SPANALG.Graph

/-!
# SPANALG: Lemma 8.10, Theorem 8.9, Theorem 8.7

Proof module. The route (`ITEM.md`, "Proof route", items 1–2):

* `key810`: Lemma 8.10's (8.20) by Cauchy–Schwarz. If `⟨φ|X'ξ⟩ = ⟨φ|t⟩⟨t|ξ⟩` for all `ξ` and
  `|⟨t|φ⟩|² ≥ δ‖φ‖²` with `φ ≠ 0`, then `δ|⟨t|ξ⟩|² ≤ ‖X'ξ‖²`.
* `theorem89_claim`: (8.19) by one test vector `ξ = ∑_{β ∈ K} λ(β)^{-1}⟨β|t⟩|β⟩`, which gives
  `δS² ≤ ΛS`, so `δS ≤ Λ ≤ 4Λ`.
* `theorem87_claim`: the eigenvector equations of `A_{G'}` give `X'|α_T⟩ = ρ(α)²|α_T⟩` for
  `X' = |t⟩⟨t| + B_GB_G†`, and `ρ(α)⟨0|α⟩ = ⟨t|α_T⟩`; an eigenvector with `ρ(α) = 0` has `⟨0|α⟩ = 0`
  (the proof's (8.32)). The test vector `ξ = ∑ ρ(α)^{-2}⟨α_T|t⟩|α_T⟩` gives `δS² ≤ Υ²S`, so
  `S ≤ Υ²/δ ≤ 8Υ²/δ`.
-/

namespace QCertBench.SPANALG

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

noncomputable section

/-- **(8.20)**, the core: `δ|⟨t|ξ⟩|² ≤ ‖X'ξ‖²` whenever `⟨φ|X'ξ⟩ = ⟨φ|t⟩⟨t|ξ⟩`. -/
lemma key810 {m : Type*} [Fintype m] (X : Matrix m m ℂ) (t φ : m → ℂ) (δ : ℝ) (hφ : φ ≠ 0)
    (hδ : δ * sqNorm φ ≤ ‖ip t φ‖ ^ 2) (hX : ∀ ξ, ip φ (X *ᵥ ξ) = ip φ t * ip t ξ) (ξ : m → ℂ) :
    δ * ‖ip t ξ‖ ^ 2 ≤ sqNorm (X *ᵥ ξ) := by
  have hpos := sqNorm_pos_of_ne_zero hφ
  have hcs := norm_ip_sq_le φ (X *ᵥ ξ)
  rw [hX, norm_mul, mul_pow, norm_ip_comm φ t] at hcs
  have h1 : δ * sqNorm φ * ‖ip t ξ‖ ^ 2 ≤ ‖ip t φ‖ ^ 2 * ‖ip t ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have h2 : sqNorm φ * (δ * ‖ip t ξ‖ ^ 2) ≤ sqNorm φ * sqNorm (X *ᵥ ξ) := by
    linarith [h1.trans hcs]
  exact le_of_mul_le_mul_left h2 hpos

lemma vecMulVec_mulVec_eq {m : Type*} [Fintype m] (t ξ : m → ℂ) :
    Matrix.vecMulVec t (star t) *ᵥ ξ = ip t ξ • t := by
  funext k
  rw [vecMulVec_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma ip_star_mul_self {m : Type*} [Fintype m] (u v : m → ℂ) :
    ip v u * ip u v = ((‖ip u v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← star_ip u v]
  push_cast
  rw [← Complex.conj_mul']
  rfl

/-! ## Lemma 8.10 and Theorem 8.9 -/

section PSD

variable {m : Type*} [Fintype m] [DecidableEq m]

lemma ip_X'_eq {X : Matrix m m ℂ} (hX : X.PosSemidef) {φ : m → ℂ} (hXφ : X *ᵥ φ = 0) (t ξ : m → ℂ) :
    ip φ ((X + Matrix.vecMulVec t (star t)) *ᵥ ξ) = ip φ t * ip t ξ := by
  rw [add_mulVec, ip_add_right, ip_mulVec, hX.isHermitian.eq, hXφ, ip_zero_left, zero_add,
    vecMulVec_mulVec_eq, ip_smul_right, mul_comm]

/-- `⟨ξ|X'ξ⟩ = ⟨ξ|Xξ⟩ + |⟨t|ξ⟩|²`, with `re⟨ξ|Xξ⟩ ≥ 0`. -/
lemma re_ip_X' {X : Matrix m m ℂ} (hX : X.PosSemidef) (t ξ : m → ℂ) :
    ‖ip t ξ‖ ^ 2 ≤ (ip ξ ((X + Matrix.vecMulVec t (star t)) *ᵥ ξ)).re := by
  rw [add_mulVec, ip_add_right, vecMulVec_mulVec_eq, ip_smul_right, ip_star_mul_self, Complex.add_re,
    Complex.ofReal_re]
  have h := hX.dotProduct_mulVec_nonneg ξ
  have h' : 0 ≤ (ip ξ (X *ᵥ ξ)).re := by
    have := (Complex.le_def.1 h).1
    simpa [ip] using this
  rw [norm_ip_comm ξ t]
  linarith

lemma eig_formula {X : Matrix m m ℂ} {t : m → ℂ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : κ → m → ℂ} {lam : κ → ℝ} (hβ : IsOrthonormalEigenbasis (X + Matrix.vecMulVec t (star t)) β lam)
    (k : κ) : (ip (β k) ((X + Matrix.vecMulVec t (star t)) *ᵥ β k)).re = lam k := by
  rw [hβ.2.2 k, ip_smul_right, hβ.2.1, ite_eq_left rfl, mul_one, Complex.ofReal_re]

lemma eig_nonneg {X : Matrix m m ℂ} (hX : X.PosSemidef) {t : m → ℂ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {β : κ → m → ℂ} {lam : κ → ℝ}
    (hβ : IsOrthonormalEigenbasis (X + Matrix.vecMulVec t (star t)) β lam) (k : κ) :
    ‖ip t (β k)‖ ^ 2 ≤ lam k := by
  rw [← eig_formula hβ k]
  exact re_ip_X' hX t (β k)

theorem lemma810_claim : Lemma810 := by
  intro m _ _ X t φ δ hX hφ hXφ hδ
  have hcore := key810 (X + Matrix.vecMulVec t (star t)) t φ δ hφ hδ (ip_X'_eq hX hXφ t)
  refine ⟨hcore, ?_⟩
  intro κ _ _ β lam hβ kap ξ hξ
  set K := univ.filter (fun k => lam k ≤ kap)
  have hXξ : (X + Matrix.vecMulVec t (star t)) *ᵥ ξ = ∑ k ∈ K, (ip (β k) ξ * lam k) • β k := by
    conv_lhs => rw [hξ]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, hβ.2.2 k, smul_smul]
  have hnorm : sqNorm ((X + Matrix.vecMulVec t (star t)) *ᵥ ξ) ≤ kap ^ 2 * sqNorm ξ := by
    rw [hXξ, sqNorm_sum_ortho hβ.2.1]
    conv_rhs => rw [hξ, sqNorm_sum_ortho hβ.2.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : lam k ≤ kap := (Finset.mem_filter.1 hk).2
    have h0 : 0 ≤ lam k := (sq_nonneg _).trans (eig_nonneg hX hβ k)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hk' 2) (sq_nonneg _)
  exact (hcore ξ).trans hnorm

theorem theorem89_claim : Theorem89 := by
  intro m _ _ X t φ δ hX hφ hXφ hδ κ _ _ β lam hβ
  have hpos : ∀ k, ip t (β k) ≠ 0 → 0 < lam k := fun k hk =>
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hk) 2) (eig_nonneg hX hβ k)
  refine ⟨fun k => (sq_nonneg _).trans (eig_nonneg hX hβ k), hpos, fun Λ hΛ => ?_⟩
  have hcore := key810 (X + Matrix.vecMulVec t (star t)) t φ δ hφ hδ (ip_X'_eq hX hXφ t)
  set K := univ.filter (fun k => lam k ≤ Λ ∧ ip t (β k) ≠ 0)
  set S := ∑ k ∈ K, 1 / lam k * ‖ip t (β k)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k hk =>
    mul_nonneg (one_div_nonneg.2 (hpos k (Finset.mem_filter.1 hk).2.2).le) (sq_nonneg _)
  set ξ := ∑ k ∈ K, ((lam k : ℂ)⁻¹ * ip (β k) t) • β k
  have hip : ip t ξ = (S : ℂ) := by
    rw [ip_sum_right, hS]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ip_smul_right, mul_assoc, ip_star_mul_self, one_div]
    push_cast
    ring
  have hXξ : (X + Matrix.vecMulVec t (star t)) *ᵥ ξ = ∑ k ∈ K, ip (β k) t • β k := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hl : (lam k : ℂ) ≠ 0 := by
      exact_mod_cast (hpos k (Finset.mem_filter.1 hk).2.2).ne'
    rw [mulVec_smul, hβ.2.2 k, smul_smul]
    congr 1
    field_simp
  have hnorm : sqNorm ((X + Matrix.vecMulVec t (star t)) *ᵥ ξ) ≤ Λ * S := by
    rw [hXξ, sqNorm_sum_ortho hβ.2.1, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := (Finset.mem_filter.1 hk).2
    have hl := hpos k hk2
    rw [norm_ip_comm, ← mul_assoc, ← mul_one (‖ip t (β k)‖ ^ 2)]
    rw [show Λ * (1 / lam k) * (‖ip t (β k)‖ ^ 2 * 1) = (Λ / lam k) * ‖ip t (β k)‖ ^ 2 by ring,
      mul_one]
    have : 1 ≤ Λ / lam k := (one_le_div hl).2 hk1
    nlinarith [sq_nonneg ‖ip t (β k)‖]
  have h := (hcore ξ).trans hnorm
  rw [hip, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  -- `δS² ≤ ΛS` gives `δS ≤ Λ`
  rcases hS0.lt_or_eq with hSp | hSz
  · have : δ * S ≤ Λ := by
      have h' : S * (δ * S) ≤ S * Λ := by linarith
      exact le_of_mul_le_mul_left h' hSp
    linarith
  · rw [← hSz]
    linarith

end PSD

/-! ## Theorem 8.7 -/

section Bipartite

variable {T U : Type*} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

/-- `X' = |t⟩⟨t| + B_GB_G†`, the matrix `B_{G'}B_{G'}†` of the proof of Theorem 8.7. -/
def Xprime (t : T → ℂ) (B : Matrix T U ℂ) : Matrix T T ℂ :=
  Matrix.vecMulVec t (star t) + B * Bᴴ

lemma Xprime_mulVec (t : T → ℂ) (B : Matrix T U ℂ) (ξ : T → ℂ) :
    Xprime t B *ᵥ ξ = ip t ξ • t + B *ᵥ (Bᴴ *ᵥ ξ) := by
  rw [Xprime, add_mulVec, vecMulVec_mulVec_eq, mulVec_mulVec]

theorem theorem87_claim : Theorem87 := by
  intro T U _ _ _ _ B t δ ψ hδ hψ hA hψt κ _ _ β ρ hβ Υ hΥ
  set ψT : T → ℂ := fun i => ψ (Sum.inl i)
  have hBψ : Bᴴ *ᵥ ψT = 0 := by
    funext j
    have := congrFun hA (Sum.inr j)
    rwa [adjacency_mulVec_inr] at this
  have hψpos := sqNorm_pos_of_ne_zero hψ
  have htψ : 0 < ‖ip t ψT‖ ^ 2 := lt_of_lt_of_le (mul_pos hδ hψpos) hψt
  have hψT : ψT ≠ 0 := by
    intro h0
    rw [h0, ip_zero_right, norm_zero] at htψ
    norm_num at htψ
  have hδT : δ * sqNorm ψT ≤ ‖ip t ψT‖ ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (sqNorm_inl_le ψ) hδ.le) hψt
  have hX : ∀ ξ, ip ψT (Xprime t B *ᵥ ξ) = ip ψT t * ip t ξ := by
    intro ξ
    rw [Xprime_mulVec, ip_add_right, ip_smul_right, ip_mulVec, hBψ, ip_zero_left, add_zero, mul_comm]
  have hcore := key810 (Xprime t B) t ψT δ hψT hδT hX
  have hψt0 : ip ψT t ≠ 0 := by
    intro h0
    rw [← norm_ip_comm, h0, norm_zero] at htψ
    norm_num at htψ
  -- the eigenvector equations
  set βT : κ → T → ℂ := fun k i => β k (Sum.inl i)
  set βU : κ → U → ℂ := fun k j => β k (Sum.inr (Sum.inr j))
  have hE1 : ∀ k i, (ρ k : ℂ) * βT k i = t i * β k outVertex + (B *ᵥ βU k) i := by
    intro k i
    have := congrFun (hβ.2.2 k) (Sum.inl i)
    rw [adjOut_T, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hE2 : ∀ k, (ρ k : ℂ) * β k outVertex = ip t (βT k) := by
    intro k
    have := congrFun (hβ.2.2 k) outVertex
    rw [adjOut_out, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hE3 : ∀ k, Bᴴ *ᵥ βT k = (ρ k : ℂ) • βU k := by
    intro k
    funext j
    have := congrFun (hβ.2.2 k) (Sum.inr (Sum.inr j))
    rw [adjOut_U, Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.smul_apply, smul_eq_mul]
    exact this
  have hXβ : ∀ k, Xprime t B *ᵥ βT k = ((ρ k : ℂ) ^ 2) • βT k := by
    intro k
    rw [Xprime_mulVec, hE3, mulVec_smul, ← hE2]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(ρ k : ℂ)) * hE1 k i
  -- `|⟨α|0⟩|² = ρ(α)^{-2}|⟨t|α_T⟩|²`, also for `ρ(α) = 0`
  have hover : ∀ k, ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 =
      ((ρ k) ^ 2)⁻¹ * ‖ip t (βT k)‖ ^ 2 := by
    intro k
    have hip : ip (β k) (Pi.single outVertex 1) = star (β k outVertex) := by
      simp [ip_apply, Pi.single_apply]
    rw [hip, norm_star]
    by_cases hρ : ρ k = 0
    · have h0 : β k outVertex = 0 := by
        have hz : β k outVertex • t + B *ᵥ βU k = 0 := by
          funext i
          have := hE1 k i
          rw [hρ, Complex.ofReal_zero, zero_mul] at this
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [this, mul_comm]
        have := congrArg (ip ψT) hz
        rw [ip_add_right, ip_smul_right, ip_mulVec, hBψ, ip_zero_left, add_zero, ip_zero_right] at this
        exact (mul_eq_zero.1 this).resolve_right hψt0
      rw [h0, hρ]
      simp
    · have hρc : (ρ k : ℂ) ≠ 0 := by exact_mod_cast hρ
      have : β k outVertex = ip t (βT k) / (ρ k : ℂ) := by
        rw [eq_div_iff hρc, mul_comm, hE2]
      rw [this, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
      ring
  set K := univ.filter (fun k => |ρ k| ≤ Υ)
  set S := ∑ k ∈ K, ((ρ k) ^ 2)⁻¹ * ‖ip t (βT k)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have hgoal : ∑ k ∈ K, ‖ip (β k) (Pi.single outVertex 1)‖ ^ 2 = S :=
    Finset.sum_congr rfl fun k _ => hover k
  rw [hgoal]
  set ξ := ∑ k ∈ K, ((((ρ k) ^ 2)⁻¹ : ℝ) * ip (βT k) t) • βT k
  have hip : ip t ξ = (S : ℂ) := by
    rw [ip_sum_right, hS]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ip_smul_right, mul_assoc, ip_star_mul_self]
    push_cast
    ring
  -- `X'ξ` is the `T` part of `∑ d_k |α_k⟩`
  set d : κ → ℂ := fun k => (((((ρ k) ^ 2)⁻¹ * (ρ k) ^ 2 : ℝ)) : ℂ) * ip (βT k) t
  have hXξ : Xprime t B *ᵥ ξ = fun i => (∑ k ∈ K, d k • β k) (Sum.inl i) := by
    rw [Matrix.mulVec_sum]
    funext i
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, hXβ k, smul_smul]
    simp only [Pi.smul_apply, smul_eq_mul, d]
    push_cast
    ring
  have hnorm : sqNorm (Xprime t B *ᵥ ξ) ≤ Υ ^ 2 * S := by
    rw [hXξ]
    refine (sqNorm_inl_le _).trans ?_
    rw [sqNorm_sum_ortho hβ.2.1, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : |ρ k| ≤ Υ := (Finset.mem_filter.1 hk).2
    simp only [d]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ip_comm, mul_pow]
    by_cases hρ : ρ k = 0
    · rw [hρ]
      simp
    · have hρ2 : 0 < ρ k ^ 2 := by positivity
      rw [inv_mul_cancel₀ hρ2.ne', abs_one, one_pow, one_mul]
      have hsq : ρ k ^ 2 ≤ Υ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hk' 2
      have : 1 ≤ Υ ^ 2 * (ρ k ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hρ2]
        exact hsq
      nlinarith [sq_nonneg ‖ip t (βT k)‖]
  have h := (hcore ξ).trans hnorm
  rw [hip, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hSle : S ≤ Υ ^ 2 / δ := by
    rcases hS0.lt_or_eq with hSp | hSz
    · rw [le_div_iff₀ hδ]
      have h' : S * (S * δ) ≤ S * Υ ^ 2 := by linarith
      exact le_of_mul_le_mul_left h' hSp
    · rw [← hSz]
      positivity
  calc S ≤ Υ ^ 2 / δ := hSle
    _ ≤ 8 * Υ ^ 2 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      nlinarith [sq_nonneg Υ]

end Bipartite

end

end QCertBench.SPANALG
