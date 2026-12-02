import QCertBench.ODETAYLORLS.Statement

/-!
# ODETAYLORLS: the rows of `C_{m,k,p}(M)` and its invertibility

* `cMat_mulVec`: the block `l` of `C_{m,k,p}(M) x` is `x_l` minus the three sums of Eq. (6) applied to the
  blocks of `x`.
* The rows by kind (`row_zero`, `row_taylor`, `row_step`, `row_idle`): `x_0`; `x_l − (M/j)x_{l−1}` at
  `l = i(k+1)+j`, `1 ≤ j ≤ k`; `x_l − Σ_{j≤k} x_{i(k+1)+j}` at `l = (i+1)(k+1)`; `x_l − x_{l−1}` at the idle
  positions. These are the relations (11)–(15) of BCOW17 for a solution of `C x = r`.
* `nonsingular`: if `C x = 0`, every block vanishes by induction on its position (each row involves only
  earlier blocks), so `C` is injective and invertible (the remark on p. 3).
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Nat

noncomputable section

variable {N : ℕ}

/-- The block at the position `l` of a vector of `ℂ^D ⊗ ℂ^N`, as a function (`0` when `l ≥ D`). -/
def bv {D : ℕ} (x : Fin D × Fin N → ℂ) (l : ℕ) : Fin N → ℂ :=
  fun a => if hl : l < D then x (⟨l, hl⟩, a) else 0

lemma bv_of_le {D : ℕ} (x : Fin D × Fin N → ℂ) {l : ℕ} (hl : D ≤ l) : bv x l = 0 := by
  funext a; simp [bv, not_lt.2 hl]

lemma sum_fin_val_eq {D : ℕ} {β : Type*} [AddCommMonoid β] (l0 : ℕ) (f : Fin D → β) :
    ∑ l' : Fin D, (if (l' : ℕ) = l0 then f l' else 0) = if h : l0 < D then f ⟨l0, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l0, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      exact fun he => hb (Fin.ext he)
    · simp
  · refine Finset.sum_eq_zero fun l' _ => ?_
    rw [ite_eq_right]
    exact fun he => h (he ▸ l'.2)

/-- A term `⟨l|·|l'⟩ ⊗ B` of Eq. (6) applied to a vector: the block `l0` of `x` under `B`, at the row `l1`. -/
lemma sum_term_mulVec {D : ℕ} (P : Prop) [Decidable P] (l0 : ℕ) (B : Matrix (Fin N) (Fin N) ℂ)
    (x : Fin D × Fin N → ℂ) (a : Fin N) :
    ∑ y : Fin D × Fin N, (if P ∧ (y.1 : ℕ) = l0 then B else 0) a y.2 * x y =
      if P then (B *ᵥ bv x l0) a else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hP : P
  · simp only [hP, true_and, ↓reduceIte]
    have : ∀ l' : Fin D, ∑ a' : Fin N, (if (l' : ℕ) = l0 then B else 0) a a' * x (l', a') =
        if (l' : ℕ) = l0 then ∑ a' : Fin N, B a a' * x (l', a') else 0 := by
      intro l'
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun l' _ => this l', sum_fin_val_eq]
    split_ifs with h
    · simp [mulVec, dotProduct, bv, h]
    · simp [mulVec, dotProduct, bv, h]
  · simp [hP]

/-- **The blocks of `C_{m,k,p}(M) x`** (Eq. (6) applied to a vector). -/
theorem cMat_mulVec (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin (dim m k p) × Fin N → ℂ)
    (l : Fin (dim m k p)) (a : Fin N) :
    (cMat m k p M *ᵥ x) (l, a) =
      bv x l a
        - ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
            (if (l : ℕ) = i * (k + 1) + j then (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a
              else 0)
        - ∑ i ∈ range m, ∑ j ∈ range (k + 1),
            (if (l : ℕ) = (i + 1) * (k + 1) then bv x (i * (k + 1) + j) a else 0)
        - ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p),
            (if (l : ℕ) = j then bv x (j - 1) a else 0) := by
  simp only [mulVec, dotProduct, cMat, Matrix.of_apply, cBlock, Matrix.sub_apply, Matrix.sum_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have hid : ∑ y : Fin (dim m k p) × Fin N,
      (if (l : ℕ) = (y.1 : ℕ) then (1 : Matrix (Fin N) (Fin N) ℂ) else 0) a y.2 * x y = bv x l a := by
    have := sum_term_mulVec (D := dim m k p) True (l : ℕ) 1 x a
    simp only [true_and, ↓reduceIte, one_mulVec] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [eq_comm]
  have h1 : ∑ y : Fin (dim m k p) × Fin N, ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
      (if (l : ℕ) = i * (k + 1) + j ∧ (y.1 : ℕ) = i * (k + 1) + j - 1 then (j : ℂ)⁻¹ • M else 0)
        a y.2 * x y =
      ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
        (if (l : ℕ) = i * (k + 1) + j then (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a
          else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_term_mulVec _ _ _ x a
  have h2 : ∑ y : Fin (dim m k p) × Fin N, ∑ i ∈ range m, ∑ j ∈ range (k + 1),
      (if (l : ℕ) = (i + 1) * (k + 1) ∧ (y.1 : ℕ) = i * (k + 1) + j then
        (1 : Matrix (Fin N) (Fin N) ℂ) else 0) a y.2 * x y =
      ∑ i ∈ range m, ∑ j ∈ range (k + 1),
        (if (l : ℕ) = (i + 1) * (k + 1) then bv x (i * (k + 1) + j) a else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_term_mulVec, one_mulVec]
  have h3 : ∑ y : Fin (dim m k p) × Fin N, ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p),
      (if (l : ℕ) = j ∧ (y.1 : ℕ) = j - 1 then (1 : Matrix (Fin N) (Fin N) ℂ) else 0) a y.2 * x y =
      ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p), (if (l : ℕ) = j then bv x (j - 1) a else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_term_mulVec, one_mulVec]
  rw [hid, h1, h2, h3]
  rfl

/-! ## Positions -/

lemma pos_unique {k i j i' j' : ℕ} (hj : j < k + 1) (hj' : j' < k + 1)
    (h : i * (k + 1) + j = i' * (k + 1) + j') : i = i' ∧ j = j' := by
  have hk : 0 < k + 1 := Nat.succ_pos k
  have h1 : (i * (k + 1) + j) / (k + 1) = i := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]
  have h2 : (i' * (k + 1) + j') / (k + 1) = i' := by
    rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj', add_zero]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

lemma step_ne_taylor {k i i' j' : ℕ} (hj1 : 1 ≤ j') (hj' : j' ≤ k) :
    (i + 1) * (k + 1) ≠ i' * (k + 1) + j' := by
  intro h
  have := pos_unique (k := k) (j := 0) (j' := j') (i := i + 1) (i' := i') (by omega) (by omega)
    (by simpa using h)
  omega

lemma taylor_lt_mk {m k i j : ℕ} (hi : i < m) (hj : j ≤ k) : i * (k + 1) + j < m * (k + 1) := by
  have : (i + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi
  nlinarith

/-! ## The rows by kind -/

section Rows

variable (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin (dim m k p) × Fin N → ℂ)

lemma sum_taylor_zero {l : ℕ} (hl : ∀ i < m, ∀ j, 1 ≤ j → j ≤ k → l ≠ i * (k + 1) + j) (a : Fin N) :
    ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
      (if l = i * (k + 1) + j then (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a else 0) = 0 :=
  Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_right (hl i (Finset.mem_range.1 hi) j hj.1 hj.2)]

lemma sum_step_zero {l : ℕ} (hl : ∀ i < m, l ≠ (i + 1) * (k + 1)) (a : Fin N) :
    ∑ i ∈ range m, ∑ j ∈ range (k + 1),
      (if l = (i + 1) * (k + 1) then bv x (i * (k + 1) + j) a else 0) = 0 :=
  Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
    rw [ite_eq_right (hl i (Finset.mem_range.1 hi))]

lemma sum_idle_zero {l : ℕ} (hl : l ≤ m * (k + 1)) (a : Fin N) :
    ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p), (if l = j then bv x (j - 1) a else 0) = 0 :=
  Finset.sum_eq_zero fun j hj => by
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_right (by omega)]

/-- **Row `0`** (Eq. (11)). -/
lemma row_zero (h0 : 0 < dim m k p) (a : Fin N) :
    (cMat m k p M *ᵥ x) (⟨0, h0⟩, a) = bv x 0 a := by
  rw [cMat_mulVec]
  simp only
  rw [sum_taylor_zero m k p M x (fun i _ j hj _ => by omega),
    sum_step_zero m k p x (fun i _ h => by simp at h), sum_idle_zero m k p x (by positivity)]
  simp

/-- **A Taylor row** `l = i(k+1)+j`, `1 ≤ j ≤ k` (Eqs. (13)–(14)). -/
lemma row_taylor {i j : ℕ} (hi : i < m) (hj1 : 1 ≤ j) (hjk : j ≤ k) (hl : i * (k + 1) + j < dim m k p)
    (a : Fin N) :
    (cMat m k p M *ᵥ x) (⟨i * (k + 1) + j, hl⟩, a) =
      bv x (i * (k + 1) + j) a - (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a := by
  rw [cMat_mulVec]
  have h1 : ∑ i' ∈ range m, ∑ j' ∈ Icc 1 k,
      (if i * (k + 1) + j = i' * (k + 1) + j' then
        (((j' : ℂ)⁻¹ • M) *ᵥ bv x (i' * (k + 1) + j' - 1)) a else 0) =
      (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro j' hj' hne
      rw [Finset.mem_Icc] at hj'
      rw [ite_eq_right]
      intro he
      exact hne (pos_unique (by omega) (by omega) he).2.symm
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨hj1, hjk⟩) h
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' hj' => ?_
      rw [Finset.mem_Icc] at hj'
      rw [ite_eq_right]
      intro he
      exact hne (pos_unique (by omega) (by omega) he).1.symm
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  simp only at h1 ⊢
  rw [h1, sum_step_zero m k p x (fun i' _ he => step_ne_taylor hj1 hjk he.symm),
    sum_idle_zero m k p x (taylor_lt_mk hi hjk).le]
  simp

/-- **A step row** `l = (i+1)(k+1)`, `i < m` (Eq. (12)). -/
lemma row_step {i : ℕ} (hi : i < m) (hl : (i + 1) * (k + 1) < dim m k p) (a : Fin N) :
    (cMat m k p M *ᵥ x) (⟨(i + 1) * (k + 1), hl⟩, a) =
      bv x ((i + 1) * (k + 1)) a - ∑ j ∈ range (k + 1), bv x (i * (k + 1) + j) a := by
  rw [cMat_mulVec]
  have h2 : ∑ i' ∈ range m, ∑ j ∈ range (k + 1),
      (if (i + 1) * (k + 1) = (i' + 1) * (k + 1) then bv x (i' * (k + 1) + j) a else 0) =
      ∑ j ∈ range (k + 1), bv x (i * (k + 1) + j) a := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right]
      intro he
      exact hne (by have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) he; omega)
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  have hle : (i + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi
  simp only at h2 ⊢
  rw [h2, sum_taylor_zero m k p M x (fun i' _ j hj1 hjk he => step_ne_taylor hj1 hjk he),
    sum_idle_zero m k p x hle]
  simp

/-- **An idle row** `l = m(k+1)+j`, `1 ≤ j ≤ p` (Eq. (15)). -/
lemma row_idle {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) (hl : m * (k + 1) + j < dim m k p) (a : Fin N) :
    (cMat m k p M *ᵥ x) (⟨m * (k + 1) + j, hl⟩, a) =
      bv x (m * (k + 1) + j) a - bv x (m * (k + 1) + j - 1) a := by
  rw [cMat_mulVec]
  have h3 : ∑ j' ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p),
      (if m * (k + 1) + j = j' then bv x (j' - 1) a else 0) = bv x (m * (k + 1) + j - 1) a := by
    rw [Finset.sum_eq_single (m * (k + 1) + j)]
    · simp
    · intro j' _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h
  simp only at h3 ⊢
  rw [h3, sum_taylor_zero m k p M x (fun i' hi' j' hj1 hjk he => by
      have := taylor_lt_mk (m := m) hi' hjk; omega),
    sum_step_zero m k p x (fun i' hi' he => by
      have : (i' + 1) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hi'; omega)]
  simp

end Rows

/-! ## Invertibility -/

/-- If the rows of `C x` before the position `L` vanish, so do the blocks of `x` before `L` (forward
substitution). -/
lemma blocks_zero_below (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin (dim m k p) × Fin N → ℂ)
    (L : ℕ) (hx : ∀ (n : Fin (dim m k p)) (a : Fin N), (n : ℕ) < L → (cMat m k p M *ᵥ x) (n, a) = 0) :
    ∀ l < L, bv x l = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hlL
    by_cases hl : l < dim m k p
    · funext a
      have h := hx ⟨l, hl⟩ a hlL
      rw [cMat_mulVec] at h
      have hT : ∑ i ∈ range m, ∑ j ∈ Icc 1 k,
          (if l = i * (k + 1) + j then (((j : ℂ)⁻¹ • M) *ᵥ bv x (i * (k + 1) + j - 1)) a
            else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_Icc] at hj
          split_ifs with he
          · rw [ih _ (by omega) (by omega), mulVec_zero]; rfl
          · rfl
      have hS : ∑ i ∈ range m, ∑ j ∈ range (k + 1),
          (if l = (i + 1) * (k + 1) then bv x (i * (k + 1) + j) a else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_range] at hj
          split_ifs with he
          · have hlt : i * (k + 1) + j < l := by rw [he]; nlinarith
            rw [ih _ hlt (by omega)]; rfl
          · rfl
      have hI : ∑ j ∈ Icc (m * (k + 1) + 1) (m * (k + 1) + p),
          (if l = j then bv x (j - 1) a else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [Finset.mem_Icc] at hj
          split_ifs with he
          · rw [ih _ (by omega) (by omega)]; rfl
          · rfl
      simp only at h hT hS hI
      rw [hT, hS, hI] at h
      simpa using h
    · exact bv_of_le x (not_lt.1 hl)

/-- If `C x = 0`, every block of `x` vanishes. -/
lemma blocks_zero (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin (dim m k p) × Fin N → ℂ)
    (hx : cMat m k p M *ᵥ x = 0) : ∀ l, bv x l = 0 := by
  intro l
  by_cases hl : l < dim m k p
  · exact blocks_zero_below m k p M x (dim m k p) (fun n a _ => congrFun hx (n, a)) l hl
  · exact bv_of_le x (not_lt.1 hl)

/-- **`C_{m,k,p}(M)` is nonsingular** (BCOW17 p. 3). -/
theorem nonsingular : Nonsingular := by
  intro N m k p M
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h0 : cMat m k p M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hb := blocks_zero m k p M (x - y) h0
  funext z
  have := congrFun (hb z.1) z.2
  simp only [bv, z.1.2, ↓reduceDIte, Pi.sub_apply] at this
  exact sub_eq_zero.1 (by simpa using this)

end

end QCertBench.ODETAYLORLS
