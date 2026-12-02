import QCertBench.KROVIODE.Theorem3

/-!
# KROVIODE: the linear system of Kro22 §4

* `N` and `M₁` shift a register by one, so they are nilpotent and `L = I − N`, `I − M₁` are invertible.
* `(I − M₁)⁻¹(|ℓ⟩ ⊗ v) = Σ_{j≥ℓ} |j⟩ ⊗ ℓ!Mʲ⁻ˡv/j!` (Eq. (4.17)) and
  `M₂(I − M₁)⁻¹(|ℓ⟩ ⊗ v) = |0⟩ ⊗ T_{ℓ,k}(M)v` (Eq. (4.18)); `T_{0,k} = T_k` and `T_{1,k} = S_k`.
* `linearSystem`: `L solState = |ψ_in⟩` (readings (c) and (f)).
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

local notation "toE" => toEuclideanCLM (𝕜 := ℂ)

lemma ite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

lemma ite_neg' {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-! ## Shifts -/

lemma pow_shift_apply {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (B : Matrix (Fin n × β) (Fin n × β) ℂ) (hB : ∀ x y, (x.1 : ℕ) ≠ y.1 + 1 → B x y = 0) :
    ∀ q x y, (x.1 : ℕ) ≠ y.1 + q → (B ^ q) x y = 0 := by
  intro q
  induction q with
  | zero =>
    intro x y hxy
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    exact hxy (by simp)
  | succ q ih =>
    intro x y hxy
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : (x.1 : ℕ) = z.1 + 1
    · rw [ih z y (by omega), mul_zero]
    · rw [hB x z hxz, zero_mul]

lemma isUnit_one_sub_shift {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (B : Matrix (Fin n × β) (Fin n × β) ℂ) (hB : ∀ x y, (x.1 : ℕ) ≠ y.1 + 1 → B x y = 0) :
    IsUnit (1 - B) := by
  have hnil : IsNilpotent B := by
    refine ⟨n, ?_⟩
    ext x y
    rw [pow_shift_apply B hB n x y (by have := x.1.isLt; omega)]
    rfl
  exact hnil.isUnit_one_sub

lemma mOne_shift (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∀ x y, (x.1 : ℕ) ≠ y.1 + 1 → mOne k M x y = 0 := by
  intro x y h
  simp [mOne, h]

lemma nMat_shift (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ∀ x y, (x.1 : ℕ) ≠ y.1 + 1 → nMat m p k M x y = 0 := by
  intro x y h
  simp [nMat, h]

lemma isUnit_one_sub_mOne (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : IsUnit (1 - mOne k M) :=
  isUnit_one_sub_shift _ (mOne_shift k M)

lemma isUnit_lMat (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : IsUnit (lMat m p k M) :=
  isUnit_one_sub_shift _ (nMat_shift m p k M)

/-- A sum over `Fin n` with the indicator of `x = i + 1`, at `x = j + 1`. -/
lemma sum_ite_succ {n : ℕ} {V : Type*} [AddCommMonoid V] (j : ℕ) (hj : j < n) (f : Fin n → V) :
    ∑ i : Fin n, (if j + 1 = (i : ℕ) + 1 then f i else 0) = f ⟨j, hj⟩ := by
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · exact ite_pos' rfl _ _
  · intro i _ hi
    exact ite_neg' (fun h => hi (Fin.ext (by simp only; omega))) _ _
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_ite_zero {n : ℕ} {V : Type*} [AddCommMonoid V] (f : Fin n → V) :
    ∑ i : Fin n, (if (0 : ℕ) = (i : ℕ) + 1 then f i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ => by simp

/-! ## The Taylor block `M₂(I − M₁)⁻¹` -/

/-- `|ℓ⟩ ⊗ v` on the Taylor register `Fin (k+1)` and the space. -/
def basisVec (k l : ℕ) (v : Fin N → ℂ) : Fin (k + 1) × Fin N → ℂ :=
  fun w => if (w.1 : ℕ) = l then v w.2 else 0

/-- `Σ_{j≥ℓ} |j⟩ ⊗ ℓ!M^{j−ℓ}v/j!` (Eq. (4.17)). -/
def zVec (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (l : ℕ) (v : Fin N → ℂ) : Fin (k + 1) × Fin N → ℂ :=
  fun w => if l ≤ (w.1 : ℕ) then
    ((l ! : ℂ) / (((w.1 : ℕ) ! : ℕ) : ℂ)) * (M ^ ((w.1 : ℕ) - l) *ᵥ v) w.2 else 0

lemma mOne_mulVec_zero (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (z : Fin (k + 1) × Fin N → ℂ) (a : Fin N) :
    (mOne k M *ᵥ z) (⟨0, by omega⟩, a) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp [mOne]

lemma mOne_mulVec_succ (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (z : Fin (k + 1) × Fin N → ℂ) (j : ℕ)
    (hj : j + 1 < k + 1) (a : Fin N) :
    (mOne k M *ᵥ z) (⟨j + 1, hj⟩, a) =
      (((j + 1 : ℕ) : ℂ))⁻¹ * (M *ᵥ fun a' => z (⟨j, by omega⟩, a')) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have e : ∀ j' : Fin (k + 1), ∑ a' : Fin N, mOne k M (⟨j + 1, hj⟩, a) (j', a') * z (j', a') =
      if j + 1 = (j' : ℕ) + 1 then
        (((j + 1 : ℕ) : ℂ))⁻¹ * (M *ᵥ fun a' => z (j', a')) a else 0 := by
    intro j'
    by_cases h1 : j + 1 = (j' : ℕ) + 1
    · rw [ite_pos' h1]
      obtain ⟨j'', hj''⟩ := j'
      have h2 : j'' = j := by simp only at h1; omega
      subst h2
      simp only [mOne, Matrix.of_apply, ↓reduceIte, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by ring
    · rw [ite_neg' h1]
      refine Finset.sum_eq_zero fun a' _ => ?_
      simp only [mOne, Matrix.of_apply]
      rw [ite_neg' h1, zero_mul]
  simp_rw [e]
  exact sum_ite_succ j (by omega) (fun j' => (((j + 1 : ℕ) : ℂ))⁻¹ * (M *ᵥ fun a' => z (j', a')) a)

lemma mulVec_fun_zero (M : Matrix (Fin N) (Fin N) ℂ) : (M *ᵥ fun _ => (0 : ℂ)) = 0 := by
  funext a
  simp [Matrix.mulVec, dotProduct]

lemma one_sub_mOne_mulVec_zVec (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (l : ℕ) (v : Fin N → ℂ) :
    (1 - mOne k M) *ᵥ zVec k M l v = basisVec k l v := by
  funext w
  obtain ⟨⟨j, hj⟩, a⟩ := w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rcases j with _ | j
  · rw [mOne_mulVec_zero, sub_zero]
    simp only [zVec, basisVec]
    by_cases hl : l = 0
    · subst hl
      simp
    · have h0l : ¬ l ≤ 0 := by omega
      have h0l' : ¬ (0 = l) := by omega
      simp only [h0l, h0l', ↓reduceIte]
  · rw [mOne_mulVec_succ]
    simp only [zVec, basisVec]
    rcases lt_trichotomy (j + 1) l with hlt | heq | hgt
    · -- below `ℓ`
      have h1 : ¬ l ≤ j + 1 := by omega
      have h2 : ¬ l ≤ j := by omega
      have h3 : j + 1 ≠ l := by omega
      simp only [h1, h2, h3, ↓reduceIte, mulVec_fun_zero, Pi.zero_apply, mul_zero, sub_zero]
    · -- at `ℓ`
      subst heq
      have h2 : ¬ j + 1 ≤ j := by omega
      simp only [le_refl, h2, ↓reduceIte, mulVec_fun_zero, Pi.zero_apply, mul_zero, sub_zero,
        Nat.sub_self, pow_zero, Matrix.one_mulVec]
      rw [div_self (by exact_mod_cast Nat.factorial_ne_zero _), one_mul]
    · -- above `ℓ`: `z_{j+1} = M z_j/(j+1)`
      have h1 : l ≤ j + 1 := by omega
      have h2 : l ≤ j := by omega
      have h3 : j + 1 ≠ l := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      have e1 : (M *ᵥ fun a' => ((l ! : ℂ) / ((j ! : ℕ) : ℂ)) * (M ^ (j - l) *ᵥ v) a') a =
          ((l ! : ℂ) / ((j ! : ℕ) : ℂ)) * (M ^ (j + 1 - l) *ᵥ v) a := by
        have : (fun a' => ((l ! : ℂ) / ((j ! : ℕ) : ℂ)) * (M ^ (j - l) *ᵥ v) a') =
            ((l ! : ℂ) / ((j ! : ℕ) : ℂ)) • (M ^ (j - l) *ᵥ v) := rfl
        rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ',
          show j - l + 1 = j + 1 - l by omega]
        rfl
      rw [e1, Nat.factorial_succ]
      have hj' : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hf' : ((j ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      push_cast
      field_simp
      ring

lemma sum_zVec (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (l : ℕ) (hl : l ≤ k) (v : Fin N → ℂ) (a : Fin N) :
    ∑ j : Fin (k + 1), zVec k M l v (j, a) = (tayTl l k M *ᵥ v) a := by
  set g : ℕ → ℂ := fun n => if l ≤ n then ((l ! : ℂ) / ((n ! : ℕ) : ℂ)) * (M ^ (n - l) *ᵥ v) a else 0
  have e : ∀ j : Fin (k + 1), zVec k M l v (j, a) = g j := fun j => rfl
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range g (k + 1), tayTl, Matrix.sum_mulVec, Finset.sum_apply]
  have hsplit : Finset.range (k + 1) = Finset.range l ∪ Finset.Ico l (k + 1) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun x hx hx' => by
    simp only [Finset.mem_range, Finset.mem_Ico] at hx hx'
    omega)]
  rw [Finset.sum_eq_zero (fun x hx => by
      simp only [Finset.mem_range] at hx
      simp only [g, show ¬ l ≤ x by omega, ↓reduceIte]),
    zero_add, Finset.sum_Ico_eq_sum_range, show k + 1 - l = k - l + 1 by omega]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g, show l ≤ l + i by omega, ↓reduceIte, show l + i - l = i by omega, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul]

lemma stepMat_mulVec_basisVec (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (l : ℕ) (hl : l ≤ k)
    (v : Fin N → ℂ) :
    stepMat k M *ᵥ basisVec k l v = basisVec k 0 (tayTl l k M *ᵥ v) := by
  have hz : (1 - mOne k M)⁻¹ *ᵥ basisVec k l v = zVec k M l v := by
    rw [← one_sub_mOne_mulVec_zVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub_mOne k M)),
      Matrix.one_mulVec]
  rw [stepMat, ← Matrix.mulVec_mulVec, hz]
  funext w
  obtain ⟨⟨j, hj⟩, a⟩ := w
  simp only [basisVec]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    have e1 : ∀ j' : Fin (k + 1), ∑ a' : Fin N, mTwo k (⟨0, hj⟩, a) (j', a') * zVec k M l v (j', a') =
        zVec k M l v (j', a) := by
      intro j'
      rw [Finset.sum_eq_single a]
      · simp [mTwo]
      · intro b _ hb
        simp [mTwo, Ne.symm hb]
      · simp
    simp_rw [e1]
    exact sum_zVec k M l hl v a
  · rw [ite_neg' hj0]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun a' _ => ?_
    simp [mTwo, hj0]

lemma tayTl_zero (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : tayTl 0 k M = tayT k M := by
  simp [tayTl, tayT]

lemma tayTl_one (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (hk : 1 ≤ k) : tayTl 1 k M = tayS k M := by
  rw [tayTl, tayS_eq, show k - 1 + 1 = k by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.factorial_one, Nat.cast_one, one_div, add_comm]

/-! ## The solution -/

lemma toE_apply (M : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) (a : Fin N) :
    (toE M v) a = (M *ᵥ ⇑v) a := by
  rw [← Matrix.ofLp_toEuclideanCLM]

lemma ySeq_succ_apply (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N))
    (i : ℕ) (a : Fin N) :
    ySeq A h k x0 b (i + 1) a = (tayT k ((h : ℂ) • A) *ᵥ ⇑(ySeq A h k x0 b i)) a +
      (h : ℂ) * (tayS k ((h : ℂ) • A) *ᵥ ⇑b) a := by
  rw [ySeq, PiLp.add_apply, toE_apply, toE_apply]
  congr 1
  rw [show ⇑((h : ℂ) • b) = (h : ℂ) • ⇑b from rfl, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

lemma nMat_mulVec_zero (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) (hmp : 0 < m + p) (w : Fin (k + 1) × Fin N) :
    (nMat m p k M *ᵥ Y) (⟨0, hmp⟩, w) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp [nMat]

lemma nMat_mulVec_succ (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ)
    (Y : Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ) (i : ℕ) (hi : i + 1 < m + p) (w : Fin (k + 1) × Fin N) :
    (nMat m p k M *ᵥ Y) (⟨i + 1, hi⟩, w) =
      if i < m then (stepMat k M *ᵥ fun w' => Y (⟨i, by omega⟩, w')) w else Y (⟨i, by omega⟩, w) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have e : ∀ i' : Fin (m + p), ∑ w' : Fin (k + 1) × Fin N,
      nMat m p k M (⟨i + 1, hi⟩, w) (i', w') * Y (i', w') =
      if i + 1 = (i' : ℕ) + 1 then
        (if (i' : ℕ) < m then (stepMat k M *ᵥ fun w' => Y (i', w')) w else Y (i', w)) else 0 := by
    intro i'
    by_cases h1 : i + 1 = (i' : ℕ) + 1
    · rw [ite_pos' h1]
      obtain ⟨i'', hi''⟩ := i'
      have h2 : i'' = i := by simp only at h1; omega
      subst h2
      by_cases h3 : i'' < m
      · simp only [nMat, Matrix.of_apply, ↓reduceIte, h3, Matrix.mulVec,
          dotProduct]
      · simp only [nMat, Matrix.of_apply, ↓reduceIte, h3]
        rw [Finset.sum_eq_single w]
        · simp
        · intro w'' _ hw
          rw [Matrix.one_apply_ne (Ne.symm hw), zero_mul]
        · simp
    · rw [ite_neg' h1]
      refine Finset.sum_eq_zero fun w' _ => ?_
      simp only [nMat, Matrix.of_apply]
      rw [ite_neg' h1, zero_mul]
  simp_rw [e]
  exact sum_ite_succ i (by omega) (fun i' => if (i' : ℕ) < m then
    (stepMat k M *ᵥ fun w' => Y (i', w')) w else Y (i', w))

/-- **The linear system** (`LinearSystem`): `L` is invertible and `L solState = |ψ_in⟩`. -/
theorem linearSystem : LinearSystem := by
  intro N A h m p k x0 b hk hp
  refine ⟨isUnit_lMat m p k _, ?_⟩
  funext x
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, a⟩ := x
  rw [lMat, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rcases i with _ | i
  · -- time `0`: `Y₀ = |0, x₀⟩ + h|1, b⟩` when `m > 0`
    rw [nMat_mulVec_zero, sub_zero]
    simp [solState, psiIn, ySeq]
  · rw [nMat_mulVec_succ]
    by_cases him : i < m
    · -- a Taylor step: `M₂(I − M₁)⁻¹(|0, y_i⟩ + h|1, b⟩) = |0, y_{i+1}⟩`
      rw [ite_pos' him]
      have hY : (fun w' => solState A h m p k x0 b (⟨i, by omega⟩, w')) =
          basisVec k 0 ⇑(ySeq A h k x0 b i) + (h : ℂ) • basisVec k 1 ⇑b := by
        funext w'
        simp only [solState, basisVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, him, true_and,
          min_eq_left him.le]
      rw [hY, Matrix.mulVec_add, Matrix.mulVec_smul, stepMat_mulVec_basisVec k _ 0 (Nat.zero_le _),
        stepMat_mulVec_basisVec k _ 1 hk, tayTl_zero, tayTl_one k _ hk]
      have hmin : min (i + 1) m = i + 1 := min_eq_left him
      simp only [solState, psiIn, basisVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmin]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceIte, Nat.succ_ne_zero, false_and, zero_ne_one, and_false, mul_zero, add_zero,
          ySeq_succ_apply]
        ring
      · rw [ite_neg' hj0, ite_neg' hj0, ite_neg' hj0]
        simp only [Nat.succ_ne_zero, false_and, ↓reduceIte, mul_zero, add_zero, zero_add, sub_zero]
    · -- an identity step: `|0, y_m⟩` is copied
      rw [ite_neg' him]
      simp only [solState, psiIn, min_eq_right (show m ≤ i + 1 by omega), min_eq_right (show m ≤ i by omega),
        him, false_and, ↓reduceIte, show ¬ (i + 1 < m) by omega, Nat.succ_ne_zero, mul_zero, add_zero,
        sub_self]

end

end QCertBench.KROVIODE
