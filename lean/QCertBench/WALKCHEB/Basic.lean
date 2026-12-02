import QCertBench.WALKCHEB.Statement
import QCertBench.QUBITIZATION.Chebyshev

/-!
# WALKCHEB: `T†T = 𝟙` and `T†ST = H`

CKS's "Observe that `T†T = 𝟙` and `T†ST = H`" (proof of Lemma 15), by computing the coordinates of
the states `|ψ_j⟩` of Eq. (56).

* `psi_inl_inl`, `psi_inl_inr`, `psi_inr`: `⟨a, b|ψ_j⟩` is `r_{jk}/√d` at `(j, k)`,
  `√(1 − |A_{jk}|)/√d` at `(j, k + N)` for a listed position `k`, and `0` elsewhere. Only the
  injectivity of `ν j`, the covering of the nonzero entries and `r_{jk}² = A*_{jk}` are used.
* `isometry`: `T†T = 𝟙`. It needs `‖A‖_max ≤ 1` and `d > 0`, and not the consistency of the roots.
* `swap_entry`: `(T†ST)_{jk} = r̄_{jk} r_{kj}/d` for any roots; `swap_eq`: with consistent roots this
  is `A_{jk}/d`.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (mv mv_apply mv_mul mv_smul inner_mv mv_ext)
open scoped ComplexConjugate InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Sums over the oracle's positions -/

omit [Fintype ι] in
lemma sum_ite_pos {d : ℕ} {ν : ι → Fin d → ι} {j : ι} (hinj : Function.Injective (ν j)) (k : ι)
    (c : ℂ) : ∑ ℓ, (if ν j ℓ = k then c else 0) = if ∃ ℓ, ν j ℓ = k then c else 0 := by
  by_cases h : ∃ ℓ, ν j ℓ = k
  · obtain ⟨ℓ0, h0⟩ := h
    have h' : ∃ ℓ, ν j ℓ = k := ⟨ℓ0, h0⟩
    rw [Finset.sum_eq_single ℓ0]
    · simp only [h0, h', ite_true]
    · intro ℓ _ hne
      simp only [ite_eq_right_iff]
      exact fun h'' => absurd (hinj (h''.trans h0.symm)) hne
    · simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    simp only [ite_eq_right_iff]
    exact fun h' => absurd ⟨ℓ, h'⟩ h

/-- A sum over the listed positions of row `j` is a sum over `ℓ ∈ [d]`. -/
lemma sum_listed {d : ℕ} {ν : ι → Fin d → ι} {j : ι} (hinj : Function.Injective (ν j))
    (f : ι → ℂ) : ∑ k, (if ∃ ℓ, ν j ℓ = k then f k else 0) = ∑ ℓ, f (ν j ℓ) := by
  have h : ∀ ℓ, f (ν j ℓ) = ∑ k, if ν j ℓ = k then f k else 0 := fun ℓ => by
    rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun ℓ _ => h ℓ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (sum_ite_pos hinj k (f k)).symm

/-! ## The coordinates of `|ψ_j⟩` -/

variable {d : ℕ} {A : Matrix ι ι ℂ} {ν : ι → Fin d → ι} {r : ι → ι → ℂ}

omit [Fintype ι] [DecidableEq ι] in
/-- A root of `A*_{jk} = 0` is `0`. -/
lemma root_eq_zero (hsq : ∀ j k, r j k ^ 2 = conj (A j k)) {j k : ι} (h : A j k = 0) :
    r j k = 0 := by
  have := hsq j k
  rw [h, map_zero] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

omit [Fintype ι] in
lemma psi_apply (j : ι) (x : WalkIdx ι) :
    psi d A ν r j x = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ∑ ℓ : Fin d,
      ((if x = (Sum.inl j, Sum.inl (ν j ℓ)) then r j (ν j ℓ) else 0) +
        (if x = (Sum.inl j, Sum.inr (ν j ℓ)) then
          ((Real.sqrt (1 - ‖A j (ν j ℓ)‖) : ℝ) : ℂ) else 0)) := by
  simp only [psi, ketJK, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.add_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero]

lemma psi_inl_inl (hinj : ∀ j, Function.Injective (ν j)) (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k)
    (hsq : ∀ j k, r j k ^ 2 = conj (A j k)) (j a k : ι) :
    psi d A ν r j (Sum.inl a, Sum.inl k) =
      if a = j then ((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k else 0 := by
  rw [psi_apply]
  have h : ∀ ℓ, ((if ((Sum.inl a, Sum.inl k) : WalkIdx ι) = (Sum.inl j, Sum.inl (ν j ℓ)) then
        r j (ν j ℓ) else 0) +
      (if ((Sum.inl a, Sum.inl k) : WalkIdx ι) = (Sum.inl j, Sum.inr (ν j ℓ)) then
        ((Real.sqrt (1 - ‖A j (ν j ℓ)‖) : ℝ) : ℂ) else 0)) =
      if a = j then (if ν j ℓ = k then r j k else 0) else 0 := by
    intro ℓ
    by_cases haj : a = j
    · subst haj
      by_cases hk : ν a ℓ = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · simp [haj]
  simp only [h]
  by_cases haj : a = j
  · simp only [haj, ite_true]
    rw [sum_ite_pos (hinj j)]
    split_ifs with hk
    · rfl
    · rw [root_eq_zero hsq (by by_contra hA; exact hk (hcov j k hA)), mul_zero]
  · simp [haj]

lemma psi_inl_inr (hinj : ∀ j, Function.Injective (ν j)) (j a k : ι) :
    psi d A ν r j (Sum.inl a, Sum.inr k) =
      if a = j ∧ ∃ ℓ, ν j ℓ = k then
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) else 0 := by
  rw [psi_apply]
  have h : ∀ ℓ, ((if ((Sum.inl a, Sum.inr k) : WalkIdx ι) = (Sum.inl j, Sum.inl (ν j ℓ)) then
        r j (ν j ℓ) else 0) +
      (if ((Sum.inl a, Sum.inr k) : WalkIdx ι) = (Sum.inl j, Sum.inr (ν j ℓ)) then
        ((Real.sqrt (1 - ‖A j (ν j ℓ)‖) : ℝ) : ℂ) else 0)) =
      if a = j then (if ν j ℓ = k then ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) else 0) else 0 := by
    intro ℓ
    by_cases haj : a = j
    · subst haj
      by_cases hk : ν a ℓ = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    · simp [haj]
  simp only [h]
  by_cases haj : a = j
  · simp only [haj, ite_true, true_and]
    rw [sum_ite_pos (hinj j)]
    split_ifs <;> simp
  · simp [haj]

lemma psi_inr (j a : ι) (b : Dbl ι) : psi d A ν r j (Sum.inr a, b) = 0 := by
  rw [psi_apply]
  simp


/-! ## `T` column by column -/

/-- The second register of `|ψ_j⟩ = |j⟩ ⊗ |φ_j⟩`: `⟨k|φ_j⟩ = r_{jk}/√d` and
`⟨k + N|φ_j⟩ = √(1 − |A_{jk}|)/√d` for a listed `k`, `0` for an unlisted one. -/
def colv (d : ℕ) (A : Matrix ι ι ℂ) (ν : ι → Fin d → ι) (r : ι → ι → ℂ) (j : ι) : Dbl ι → ℂ :=
  Sum.elim (fun k => ((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k)
    (fun k => if ∃ ℓ, ν j ℓ = k then
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) else 0)

lemma isoT_apply (hinj : ∀ j, Function.Injective (ν j))
    (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k) (hsq : ∀ j k, r j k ^ 2 = conj (A j k))
    (x : WalkIdx ι) (j : ι) :
    isoT d A ν r x j = if x.1 = Sum.inl j then colv d A ν r j x.2 else 0 := by
  obtain ⟨a, b⟩ := x
  rcases a with a | a
  · rcases b with k | k
    · simp only [isoT, of_apply, psi_inl_inl hinj hcov hsq, colv, Sum.inl.injEq, Sum.elim_inl]
    · simp only [isoT, of_apply, psi_inl_inr hinj, colv, Sum.inl.injEq, Sum.elim_inr]
      by_cases haj : a = j <;> simp [haj]
  · simp [isoT, psi_inr]

lemma inv_sqrt_d_sq :
    conj (((Real.sqrt d : ℝ) : ℂ)⁻¹) * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = ((d : ℂ))⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg d)]
  push_cast; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma norm_root_sq (hsq : ∀ j k, r j k ^ 2 = conj (A j k)) (j k : ι) :
    conj (r j k) * r j k = (‖A j k‖ : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, hsq, Complex.norm_conj]

/-- `∑_b |⟨b|φ_j⟩|² = 1`: `(1/d) ∑_k (|A_{jk}| + 1 − |A_{jk}|)` over the `d` listed `k`. -/
lemma colv_norm (hd : 0 < d) (hmax : ∀ j k, ‖A j k‖ ≤ 1) (hinj : ∀ j, Function.Injective (ν j))
    (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k) (hsq : ∀ j k, r j k ^ 2 = conj (A j k)) (j : ι) :
    ∑ b, conj (colv d A ν r j b) * colv d A ν r j b = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [colv, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ k, conj (((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k) =
      if ∃ ℓ, ν j ℓ = k then ((d : ℂ))⁻¹ * (‖A j k‖ : ℂ) else 0 := fun k => by
    have e : conj (((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k) * (((Real.sqrt d : ℝ) : ℂ)⁻¹ * r j k) =
        ((d : ℂ))⁻¹ * (‖A j k‖ : ℂ) := by
      rw [map_mul, ← inv_sqrt_d_sq, ← norm_root_sq hsq j k]; ring
    rw [e]
    split_ifs with hk
    · rfl
    · have : A j k = 0 := by by_contra hA; exact hk (hcov j k hA)
      simp [this]
  have h2 : ∀ k, conj (if ∃ ℓ, ν j ℓ = k then
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) else 0) *
      (if ∃ ℓ, ν j ℓ = k then
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) else 0) =
      if ∃ ℓ, ν j ℓ = k then ((d : ℂ))⁻¹ * (1 - (‖A j k‖ : ℂ)) else 0 := fun k => by
    split_ifs
    · have hs : ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖A j k‖) : ℝ) : ℂ) =
          1 - (‖A j k‖ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [hmax j k])]; push_cast; rfl
      rw [map_mul, Complex.conj_ofReal, ← inv_sqrt_d_sq, ← hs]; ring
    · simp
  simp only [h1, h2, ← Finset.sum_add_distrib]
  have h3 : ∀ k, ((if ∃ ℓ, ν j ℓ = k then ((d : ℂ))⁻¹ * (‖A j k‖ : ℂ) else 0) +
      (if ∃ ℓ, ν j ℓ = k then ((d : ℂ))⁻¹ * (1 - (‖A j k‖ : ℂ)) else 0)) =
      if ∃ ℓ, ν j ℓ = k then ((d : ℂ))⁻¹ else 0 := fun k => by
    split_ifs <;> ring
  simp only [h3]
  rw [sum_listed (hinj j) (fun _ => ((d : ℂ))⁻¹), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  field_simp

/-! ## `T†T = 𝟙` -/

/-- **`T†T = 𝟙`.** Column `j` of `T` is `|j⟩ ⊗ |φ_j⟩` with `‖φ_j‖ = 1` (`colv_norm`), and columns
`j ≠ k` live on different first registers. -/
theorem isometry (hd : 0 < d) (hmax : ∀ j k, ‖A j k‖ ≤ 1)
    (hinj : ∀ j, Function.Injective (ν j)) (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k)
    (hsq : ∀ j k, r j k ^ 2 = conj (A j k)) :
    (isoT d A ν r)ᴴ * isoT d A ν r = 1 := by
  ext j k
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ b : Dbl ι, ∑ a : Dbl ι, (isoT d A ν r)ᴴ j (a, b) * isoT d A ν r (a, b) k =
      conj (colv d A ν r j b) * (if j = k then colv d A ν r k b else 0) := by
    intro b
    rw [Finset.sum_eq_single (Sum.inl j)]
    · simp [conjTranspose_apply, isoT_apply hinj hcov hsq]
    · intro a _ ha
      simp [conjTranspose_apply, isoT_apply hinj hcov hsq, ha]
    · simp
  simp only [hcol]
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true, one_apply_eq]
    exact colv_norm hd hmax hinj hcov hsq j
  · simp [hjk, one_apply_ne hjk]

/-! ## `T†ST = H` -/

/-- `(MS)_{jy} = M_{j, y.swap}`. -/
lemma mul_swapOp_apply {κ : Type*} (M : Matrix κ (WalkIdx ι) ℂ) (j : κ) (y : WalkIdx ι) :
    (M * swapOp ι) j y = M j y.swap := by
  simp [mul_apply, swapOp]

/-- **`(T†ST)_{jk} = r̄_{jk} r_{kj}/d`**, for any choice of roots: the only basis state where both
`|ψ_j⟩` and `S|ψ_k⟩` are nonzero is `|j, k⟩`. -/
theorem swap_entry (hinj : ∀ j, Function.Injective (ν j))
    (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k) (hsq : ∀ j k, r j k ^ 2 = conj (A j k))
    (j k : ι) :
    ((isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r) j k = ((d : ℂ))⁻¹ * (conj (r j k) * r k j) := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [mul_swapOp_apply, conjTranspose_apply, Prod.swap_prod_mk, isoT_apply hinj hcov hsq]
  rw [Finset.sum_eq_single (Sum.inl k)]
  · rw [Finset.sum_eq_single (Sum.inl j)]
    · simp only [ite_true, colv, Sum.elim_inl, RCLike.star_def, map_mul, ← inv_sqrt_d_sq]
      ring
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · simp

/-- **`T†ST = H`** with consistent roots: `r̄_{jk} r_{kj}` is the conjugate of
`r_{jk} r̄_{kj} = A*_{jk}`. -/
theorem swap_eq (hinj : ∀ j, Function.Injective (ν j))
    (hcov : ∀ j k, A j k ≠ 0 → ∃ ℓ, ν j ℓ = k) (hr : IsConsistentRoot A r) :
    (isoT d A ν r)ᴴ * swapOp ι * isoT d A ν r = hamH d A := by
  ext j k
  rw [swap_entry hinj hcov (fun j k => (hr j k).1), hamH, Matrix.smul_apply, smul_eq_mul]
  congr 1
  have h := congrArg conj (hr j k).2
  rw [map_mul, Complex.conj_conj, Complex.conj_conj] at h
  exact h

/-- **CKS, proof of Lemma 15: `T†T = 𝟙` and `T†ST = H`.** -/
theorem observe_proof : Observe := by
  intro ι _ _ d A ν r h
  obtain ⟨hd, -, hmax, ⟨hinj, hcov⟩, hr⟩ := h
  exact ⟨isometry hd hmax hinj hcov (fun j k => (hr j k).1), swap_eq hinj hcov hr⟩

end

end QCertBench.WALKCHEB
