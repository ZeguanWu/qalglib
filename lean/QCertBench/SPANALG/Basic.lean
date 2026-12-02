import QCertBench.SPANALG.Statement

/-!
# SPANALG: vector algebra for `ip` and `sqNorm`

Proof module. The inner product `ip u v = ∑ conj(u k) v k` and the squared length `sqNorm` of
`Defs.lean`: sesquilinearity, Cauchy–Schwarz (through `EuclideanSpace`), adjoints, and sums over
orthonormal families.
-/

namespace QCertBench.SPANALG

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

section Vec

variable {m : Type*} [Fintype m]

lemma ip_apply (u v : m → ℂ) : ip u v = ∑ k, star (u k) * v k := by
  simp [ip, dotProduct]

lemma ip_eq_inner (u v : m → ℂ) : ip u v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma sqNorm_eq_norm_sq (v : m → ℂ) : sqNorm v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma sqNorm_nonneg (v : m → ℂ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ip_self (v : m → ℂ) : ip v v = (sqNorm v : ℂ) := by
  rw [ip_apply, sqNorm]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.conj_mul']
  rfl

lemma star_ip (u v : m → ℂ) : star (ip u v) = ip v u := by
  simp only [ip_apply, star_sum, star_mul, star_star]

lemma norm_ip_comm (u v : m → ℂ) : ‖ip u v‖ = ‖ip v u‖ := by
  rw [← star_ip, norm_star]

lemma norm_ip_sq_le (u v : m → ℂ) : ‖ip u v‖ ^ 2 ≤ sqNorm u * sqNorm v := by
  rw [ip_eq_inner, sqNorm_eq_norm_sq, sqNorm_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

@[simp] lemma ip_zero_right (u : m → ℂ) : ip u 0 = 0 := by simp [ip]
@[simp] lemma ip_zero_left (v : m → ℂ) : ip 0 v = 0 := by simp [ip]

lemma ip_add_right (u v w : m → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp [ip, dotProduct_add]

lemma ip_sub_right (u v w : m → ℂ) : ip u (v - w) = ip u v - ip u w := by
  simp [ip, dotProduct_sub]

lemma ip_neg_right (u v : m → ℂ) : ip u (-v) = -ip u v := by
  simp [ip, dotProduct_neg]

lemma ip_smul_right (u v : m → ℂ) (c : ℂ) : ip u (c • v) = c * ip u v := by
  simp [ip, dotProduct_smul, smul_eq_mul]

lemma ip_add_left (u v w : m → ℂ) : ip (u + v) w = ip u w + ip v w := by
  simp [ip, add_dotProduct]

lemma ip_sub_left (u v w : m → ℂ) : ip (u - v) w = ip u w - ip v w := by
  simp [ip, sub_dotProduct]

lemma ip_smul_left (u v : m → ℂ) (c : ℂ) : ip (c • u) v = star c * ip u v := by
  rw [← star_ip, ip_smul_right, star_mul', star_ip]

lemma ip_sum_right {κ : Type*} (u : m → ℂ) (K : Finset κ) (v : κ → m → ℂ) :
    ip u (∑ k ∈ K, v k) = ∑ k ∈ K, ip u (v k) := by
  simp [ip, dotProduct_sum]

lemma ip_sum_left {κ : Type*} (u : κ → m → ℂ) (K : Finset κ) (v : m → ℂ) :
    ip (∑ k ∈ K, u k) v = ∑ k ∈ K, ip (u k) v := by
  rw [← star_ip, ip_sum_right, star_sum]
  exact Finset.sum_congr rfl fun k _ => star_ip _ _

lemma sqNorm_smul (c : ℂ) (v : m → ℂ) : sqNorm (c • v) = ‖c‖ ^ 2 * sqNorm v := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

lemma sqNorm_neg (v : m → ℂ) : sqNorm (-v) = sqNorm v := by
  simp [sqNorm]

lemma sqNorm_zero : sqNorm (0 : m → ℂ) = 0 := by
  simp [sqNorm]

lemma sqNorm_eq_zero_iff (v : m → ℂ) : sqNorm v = 0 ↔ v = 0 := by
  rw [sqNorm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    funext k
    have := h k (Finset.mem_univ _)
    simpa using this
  · rintro rfl k _
    simp

lemma sqNorm_pos_of_ne_zero {v : m → ℂ} (h : v ≠ 0) : 0 < sqNorm v :=
  lt_of_le_of_ne (sqNorm_nonneg v) fun h0 => h ((sqNorm_eq_zero_iff v).1 h0.symm)

/-- `⟨u|Mv⟩ = ⟨M†u|v⟩`. -/
lemma ip_mulVec {m' : Type*} [Fintype m'] (u : m → ℂ) (M : Matrix m m' ℂ) (v : m' → ℂ) :
    ip u (M *ᵥ v) = ip (Mᴴ *ᵥ u) v := by
  simp only [ip]
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

/-- `⟨Mu|v⟩ = ⟨u|M†v⟩`. -/
lemma mulVec_ip {m' : Type*} [Fintype m'] (M : Matrix m m' ℂ) (u : m' → ℂ) (v : m → ℂ) :
    ip (M *ᵥ u) v = ip u (Mᴴ *ᵥ v) := by
  rw [← star_ip, ip_mulVec, star_ip]

lemma sqNorm_sum_type {α β : Type*} [Fintype α] [Fintype β] (v : α ⊕ β → ℂ) :
    sqNorm v = sqNorm (fun a => v (Sum.inl a)) + sqNorm (fun b => v (Sum.inr b)) := by
  simp [sqNorm, Fintype.sum_sum_type]

lemma sqNorm_inl_le {α β : Type*} [Fintype α] [Fintype β] (v : α ⊕ β → ℂ) :
    sqNorm (fun a => v (Sum.inl a)) ≤ sqNorm v := by
  rw [sqNorm_sum_type]
  linarith [sqNorm_nonneg (fun b => v (Sum.inr b))]

lemma ip_sum_type {α β : Type*} [Fintype α] [Fintype β] (u v : α ⊕ β → ℂ) :
    ip u v = ip (fun a => u (Sum.inl a)) (fun a => v (Sum.inl a)) +
      ip (fun b => u (Sum.inr b)) (fun b => v (Sum.inr b)) := by
  simp [ip_apply, Fintype.sum_sum_type]

end Vec

/-! ## Orthonormal families -/

section Ortho

variable {m κ : Type*} [Fintype m] [DecidableEq κ] {β : κ → m → ℂ}

lemma ip_sum_ortho (hβ : ∀ k l, ip (β k) (β l) = if k = l then 1 else 0) (K : Finset κ)
    (c : κ → ℂ) (l : κ) :
    ip (β l) (∑ k ∈ K, c k • β k) = if l ∈ K then c l else 0 := by
  rw [ip_sum_right]
  simp_rw [ip_smul_right, hβ]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

lemma sqNorm_sum_ortho (hβ : ∀ k l, ip (β k) (β l) = if k = l then 1 else 0) (K : Finset κ)
    (c : κ → ℂ) : sqNorm (∑ k ∈ K, c k • β k) = ∑ k ∈ K, ‖c k‖ ^ 2 := by
  have h := ip_self (∑ k ∈ K, c k • β k)
  rw [ip_sum_left] at h
  simp_rw [ip_smul_left, ip_sum_ortho hβ] at h
  have h2 : ∑ k ∈ K, star (c k) * (if k ∈ K then c k else 0) = ∑ k ∈ K, ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left hk]
    push_cast
    rw [← Complex.conj_mul']
    rfl
  rw [h2] at h
  exact_mod_cast h.symm

end Ortho

end

end QCertBench.SPANALG
