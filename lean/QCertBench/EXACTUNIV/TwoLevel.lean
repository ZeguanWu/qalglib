import QCertBench.EXACTUNIV.Euler

/-!
# EXACTUNIV: two-level unitaries are universal (proof)

NC §4.5.1 (book pp. 189–191), with the `d × d` case written out (reading choice R7: NC's "in a
similar fashion to the `3 × 3` case" is the elimination step below, inside a written proof).

* `twoLev p q A`: the matrix with the `2 × 2` block `A` on the indices `p ≠ q` (`p` first) and the
  identity elsewhere; products, adjoints and unitarity are computed blockwise.
* `givens a b`: NC's `U₁` of Eq. (4.45), `(1/r)[[a*, b*], [b, −a]]` with `r = √(|a|² + |b|²)` (the
  identity if `a = b = 0`), which maps `(a, b)` to `(r, 0)`.
* Column step (`column_reduce`): against a pivot `j`, one `givens` for each other index `k` of a set
  `F` zeroes `v_k` and puts `√(|v_j|² + Σ_{k∈F} |v_k|²)` at `j`.
* `reduce`: column by column (columns `0, …, d − 3`), the product `L` of at most
  `(d − 1) + ⋯ + 2` two-level unitaries makes the first `d − 2` columns of `LU` standard; then `LU`
  is two-level on the last two indices (NC's `U₃`), and `U = L⁻¹(LU)` has at most `d(d − 1)/2`
  factors.
* Transfer to any finite index set along `Fintype.equivFin`.
-/

namespace QCertBench.EXACTUNIV

open Matrix

noncomputable section

universe u

/-! ## Two-level matrices on a pair -/

section TwoLev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The position of `x` in the pair `(p, q)`: `0` at `p`, `1` elsewhere. -/
def pidx (p x : ι) : Fin 2 := if x = p then 0 else 1

/-- The two-level matrix with the block `A` on `p ≠ q` and the identity elsewhere. -/
def twoLev (p q : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun x y =>
    if (x = p ∨ x = q) ∧ (y = p ∨ y = q) then A (pidx p x) (pidx p y)
    else if x = y then 1 else 0

omit [Fintype ι] in
lemma twoLev_apply (p q : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : ι) :
    twoLev p q A x y = if (x = p ∨ x = q) ∧ (y = p ∨ y = q) then A (pidx p x) (pidx p y)
      else if x = y then 1 else 0 := rfl

omit [Fintype ι] in
lemma pidx_self (p : ι) : pidx p p = 0 := by simp [pidx]

omit [Fintype ι] in
lemma pidx_of_ne {p q : ι} (h : q ≠ p) : pidx p q = 1 := by simp [pidx, h]

omit [Fintype ι] in
lemma isTwoLevel_twoLev (p q : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) : IsTwoLevel (twoLev p q A) := by
  refine ⟨p, q, fun k l h => ?_⟩
  have hc : ¬((k = p ∨ k = q) ∧ (l = p ∨ l = q)) := by tauto
  simp only [twoLev_apply, hc, ite_false, one_apply]

omit [Fintype ι] in
lemma twoLev_off {p q : ι} (A : Matrix (Fin 2) (Fin 2) ℂ) {x z : ι} (hz : z ≠ p ∧ z ≠ q)
    (hx : x = p ∨ x = q) : twoLev p q A x z = 0 := by
  have hxz : x ≠ z := by rintro rfl; tauto
  simp [twoLev_apply, hz.1, hz.2, hxz]

omit [Fintype ι] in
lemma twoLev_out {p q : ι} (A : Matrix (Fin 2) (Fin 2) ℂ) {x : ι} (hx : ¬(x = p ∨ x = q))
    (z : ι) : twoLev p q A x z = if x = z then 1 else 0 := by
  simp [twoLev_apply, hx]

lemma twoLev_mul {p q : ι} (hpq : p ≠ q) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLev p q A * twoLev p q B = twoLev p q (A * B) := by
  ext x y
  rw [mul_apply]
  by_cases hx : x = p ∨ x = q
  · rw [Fintype.sum_eq_add p q hpq (fun z hz => by rw [twoLev_off A hz hx, zero_mul])]
    by_cases hy : y = p ∨ y = q
    · simp [twoLev_apply, hx, hy, pidx_self, pidx_of_ne hpq.symm, mul2]
    · have hpy : p ≠ y := fun h => hy (Or.inl h.symm)
      have hqy : q ≠ y := fun h => hy (Or.inr h.symm)
      have hxy : x ≠ y := by rcases hx with rfl | rfl <;> assumption
      simp [twoLev_apply, hx, hy, hpy, hqy, hxy]
  · simp only [twoLev_out A hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [twoLev_out B hx, twoLev_out _ hx]

omit [Fintype ι] in
lemma twoLev_one {p q : ι} (hpq : p ≠ q) : twoLev p q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  by_cases h : (x = p ∨ x = q) ∧ (y = p ∨ y = q)
  · obtain ⟨hx | hx, hy | hy⟩ := h <;> subst hx <;> subst hy <;>
      simp [twoLev_apply, pidx_self, pidx_of_ne hpq.symm, hpq, hpq.symm, one_apply]
  · simp [twoLev_apply, h, one_apply]

omit [Fintype ι] in
lemma twoLev_conjTranspose (p q : ι) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoLev p q A)ᴴ = twoLev p q Aᴴ := by
  ext x y
  rw [conjTranspose_apply, twoLev_apply, twoLev_apply, conjTranspose_apply]
  by_cases h : (x = p ∨ x = q) ∧ (y = p ∨ y = q)
  · simp only [h, and_self, ite_true]
  · have h' : ¬((y = p ∨ y = q) ∧ (x = p ∨ x = q)) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ite_false]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy, Ne.symm hxy]

lemma twoLev_mem {p q : ι} (hpq : p ≠ q) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) : twoLev p q A ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, twoLev_conjTranspose, twoLev_mul hpq,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hA, twoLev_one hpq]

lemma twoLev_mulVec {p q : ι} (hpq : p ≠ q) (A : Matrix (Fin 2) (Fin 2) ℂ) (v : ι → ℂ) (i : ι) :
    (twoLev p q A *ᵥ v) i = if i = p then A 0 0 * v p + A 0 1 * v q
      else if i = q then A 1 0 * v p + A 1 1 * v q else v i := by
  rw [mulVec, dotProduct]
  by_cases hi : i = p ∨ i = q
  · rw [Fintype.sum_eq_add p q hpq (fun z hz => by rw [twoLev_off A hz hi, zero_mul])]
    rcases hi with rfl | rfl
    · simp [twoLev_apply, pidx_self, pidx_of_ne hpq.symm]
    · simp [twoLev_apply, pidx_self, pidx_of_ne hpq.symm, hpq.symm]
  · have hp : i ≠ p := fun h => hi (Or.inl h)
    have hq : i ≠ q := fun h => hi (Or.inr h)
    simp [twoLev_out A hi, hp, hq]

end TwoLev

/-! ## NC's elimination matrix -/

/-- `√(|a|² + |b|²)`. -/
def gnorm (a b : ℂ) : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)

/-- **NC's `U₁`** (Eq. (4.45)): `(1/r)[[a*, b*], [b, −a]]`, `r = √(|a|² + |b|²)`, or `I` if
`r = 0`. -/
def givens (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if gnorm a b = 0 then 1 else ((gnorm a b : ℂ))⁻¹ • !![star a, star b; b, -a]

lemma gnorm_nonneg (a b : ℂ) : 0 ≤ gnorm a b := Real.sqrt_nonneg _

lemma gnorm_sq (a b : ℂ) : (gnorm a b) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma conj_mul_add (a b : ℂ) : star a * a + star b * b = ((gnorm a b : ℂ)) ^ 2 := by
  rw [← Complex.ofReal_pow, gnorm_sq]
  push_cast
  rw [← Complex.conj_mul', ← Complex.conj_mul']
  rfl

lemma givens_mem (a b : ℂ) : givens a b ∈ unitaryGroup (Fin 2) ℂ := by
  rw [givens]
  split_ifs with h
  · exact one_mem _
  · have hr : (gnorm a b : ℂ) ≠ 0 := by exact_mod_cast h
    have hs := conj_mul_add a b
    have hsr : star (gnorm a b : ℂ) = (gnorm a b : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [mem_unitaryGroup_iff]
    apply ext2 <;> simp only [mul2, star_apply, Matrix.smul_apply, smul_eq_mul, m00, m01, m10, m11,
      star_mul', star_inv₀, hsr, star_neg, star_star, one_apply_eq,
      one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    · field_simp
      linear_combination hs
    · ring
    · ring
    · field_simp
      linear_combination hs

lemma givens_apply (a b : ℂ) :
    givens a b 0 0 * a + givens a b 0 1 * b = (gnorm a b : ℂ) ∧
      givens a b 1 0 * a + givens a b 1 1 * b = 0 := by
  rw [givens]
  split_ifs with h
  · have h2 := gnorm_sq a b
    rw [h] at h2
    have ha : a = 0 := by
      have : ‖a‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hb : b = 0 := by
      have : ‖b‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    subst ha hb
    simp [h]
  · have hr : (gnorm a b : ℂ) ≠ 0 := by exact_mod_cast h
    have hs := conj_mul_add a b
    simp only [Matrix.smul_apply, smul_eq_mul, m00, m01, m10, m11]
    constructor
    · field_simp
      linear_combination hs
    · ring

/-! ## The column step -/

section Column

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The column step**: against the pivot `j ∉ F`, a product of `|F|` two-level unitaries on the
pairs `(j, k)`, `k ∈ F`, maps `v` to a vector with `w` at `j`, `|w|² = |v_j|² + Σ_{k∈F} |v_k|²`
(`w ≥ 0` once `F` is non-empty), zeros on `F` and `v` elsewhere. -/
theorem column_reduce (j : ι) (v : ι → ℂ) (F : Finset ι) (hjF : j ∉ F) :
    ∃ L : List (Matrix ι ι ℂ), L.length = F.card ∧
      (∀ X ∈ L, ∃ k ∈ F, ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A ∈ unitaryGroup (Fin 2) ℂ ∧
        X = twoLev j k A) ∧
      ∃ w : ℂ, ‖w‖ ^ 2 = ‖v j‖ ^ 2 + ∑ k ∈ F, ‖v k‖ ^ 2 ∧ (F.Nonempty → w = (‖w‖ : ℂ)) ∧
        ∀ i, (L.prod *ᵥ v) i = if i = j then w else if i ∈ F then 0 else v i := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨[], rfl, by simp, v j, by simp, by simp, fun i => ?_⟩
    simp only [List.prod_nil, one_mulVec, Finset.notMem_empty, ite_false]
    split_ifs with h
    · rw [h]
    · rfl
  | insert k F hk ih =>
    have hjk : j ≠ k := fun h => hjF (h ▸ Finset.mem_insert_self _ _)
    have hjF' : j ∉ F := fun h => hjF (Finset.mem_insert_of_mem h)
    obtain ⟨L, hlen, hL, w, hw, -, hv⟩ := ih hjF'
    have hnn : ‖((gnorm w (v k) : ℝ) : ℂ)‖ = gnorm w (v k) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (gnorm_nonneg _ _)]
    refine ⟨twoLev j k (givens w (v k)) :: L, ?_, ?_, (gnorm w (v k) : ℂ), ?_, fun _ => ?_,
      fun i => ?_⟩
    · rw [List.length_cons, hlen, Finset.card_insert_of_notMem hk]
    · intro X hX
      rcases List.mem_cons.1 hX with rfl | hX
      · exact ⟨k, Finset.mem_insert_self _ _, _, givens_mem _ _, rfl⟩
      · obtain ⟨k', hk', A, hA, rfl⟩ := hL X hX
        exact ⟨k', Finset.mem_insert_of_mem hk', A, hA, rfl⟩
    · rw [hnn, gnorm_sq, hw, Finset.sum_insert hk]
      ring
    · rw [hnn]
    · obtain ⟨g1, g2⟩ := givens_apply w (v k)
      have hwj : (L.prod *ᵥ v) j = w := by rw [hv j, ite_eq_left rfl]
      have hwk : (L.prod *ᵥ v) k = v k := by rw [hv k, ite_eq_right (Ne.symm hjk), ite_eq_right hk]
      rw [List.prod_cons, ← mulVec_mulVec, twoLev_mulVec hjk, hwj, hwk]
      by_cases hi : i = j
      · rw [ite_eq_left hi, ite_eq_left hi, g1]
      · by_cases hik : i = k
        · rw [ite_eq_right hi, ite_eq_left hik, ite_eq_right hi,
            ite_eq_left (hik ▸ Finset.mem_insert_self _ _), g2]
        · rw [ite_eq_right hi, ite_eq_right hik, hv i, ite_eq_right hi, ite_eq_right hi]
          simp [Finset.mem_insert, hik]

end Column

/-! ## Unitary matrices with standard columns -/

section Std

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix whose column `c` is standard has a standard row `c`. -/
lemma row_of_col {M : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) {c : ι}
    (hc : ∀ i, M i c = (1 : Matrix ι ι ℂ) i c) (l : ι) : M c l = (1 : Matrix ι ι ℂ) c l := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hM) c) l
  rw [mul_apply] at h
  simp only [star_apply, hc, one_apply] at h
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, one_apply]

/-- A product of matrices with standard column `c` has a standard column `c`. -/
lemma col_fixed (L : List (Matrix ι ι ℂ)) (c : ι)
    (h : ∀ X ∈ L, ∀ i, X i c = (1 : Matrix ι ι ℂ) i c) :
    ∀ i, L.prod i c = (1 : Matrix ι ι ℂ) i c := by
  induction L with
  | nil => simp
  | cons X L ih =>
    intro i
    have ih' := ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY))
    rw [List.prod_cons, mul_apply]
    simp only [ih', one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simpa [one_apply] using h X List.mem_cons_self i

omit [Fintype ι] in
lemma IsTwoLevel.star {X : Matrix ι ι ℂ} (hX : IsTwoLevel X) : IsTwoLevel (star X) := by
  obtain ⟨i, j, h⟩ := hX
  refine ⟨i, j, fun k l hkl => ?_⟩
  rw [star_apply, h l k (by tauto), one_apply, one_apply]
  by_cases hkl' : k = l
  · subst hkl'; simp
  · rw [ite_eq_right (Ne.symm hkl'), ite_eq_right hkl', star_zero]

/-- `L⁻¹ L = I` for a list of unitaries, with `L⁻¹` the reversed list of adjoints. -/
lemma inv_prod (L : List (Matrix ι ι ℂ)) (hL : ∀ X ∈ L, X ∈ unitaryGroup ι ℂ) :
    (L.map star).reverse.prod * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons X L ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one]
    have hX := mem_unitaryGroup_iff'.1 (hL X List.mem_cons_self)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star X), hX, Matrix.one_mul]
    exact ih (fun Y hY => hL Y (List.mem_cons_of_mem _ hY))

end Std

/-! ## The reduction on `Fin d` -/

section Reduce

variable {d : ℕ}

/-- **Column by column** (NC §4.5.1): after `j ≤ d − 2` columns, a product `L` of at most
`(d − 1) + ⋯ + (d − j)` two-level unitaries makes the first `j` columns of `LU` standard. -/
theorem reduce (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    ∀ j : ℕ, j + 2 ≤ d → ∃ L : List (Matrix (Fin d) (Fin d) ℂ),
      2 * L.length ≤ j * (2 * d - 1 - j) ∧
      (∀ X ∈ L, X ∈ unitaryGroup (Fin d) ℂ ∧ IsTwoLevel X) ∧
      ∀ c : Fin d, (c : ℕ) < j → ∀ i, (L.prod * U) i c = (1 : Matrix (Fin d) (Fin d) ℂ) i c := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨[], by simp, by simp, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨L, hlen, hL, hcol⟩ := ih (by omega)
    have hM : L.prod * U ∈ unitaryGroup (Fin d) ℂ :=
      Submonoid.mul_mem _ (Submonoid.list_prod_mem _ fun X hX => (hL X hX).1) hU
    set M := L.prod * U with hMdef
    let jj : Fin d := ⟨j, by omega⟩
    let v : Fin d → ℂ := fun i => M i jj
    have hjF : jj ∉ Finset.Ioi jj := by simp
    obtain ⟨L', hlen', hL', w, hw, hwr, hv⟩ := column_reduce jj v (Finset.Ioi jj) hjF
    have hlow : ∀ i : Fin d, (i : ℕ) < j → v i = 0 := fun i hi => by
      have h := row_of_col hM (hcol i hi) jj
      simp only [v, h, one_apply]
      rw [ite_eq_right]
      intro he
      rw [he] at hi
      exact lt_irrefl _ hi
    have hnorm : ∑ i, ‖v i‖ ^ 2 = 1 := by
      have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hM) jj) jj
      rw [mul_apply, one_apply_eq] at h
      simp only [star_apply] at h
      have h' : ∑ i, (starRingEnd ℂ) (M i jj) * M i jj = 1 := h
      simp only [Complex.conj_mul'] at h'
      exact_mod_cast h'
    have hsum : ‖v jj‖ ^ 2 + ∑ k ∈ Finset.Ioi jj, ‖v k‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => jj < i)]
      have e1 : Finset.univ.filter (fun i => jj < i) = Finset.Ioi jj := by ext; simp
      rw [e1, add_comm]
      congr 1
      rw [Finset.sum_eq_single jj]
      · intro i hi hij
        have : (i : ℕ) < j := by
          have h1 : (i : ℕ) ≤ j := Fin.le_def.1 (not_lt.1 (Finset.mem_filter.1 hi).2)
          have h2 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          omega
        rw [hlow i this, norm_zero, zero_pow two_ne_zero]
      · intro h
        exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ jj, lt_irrefl jj⟩)).elim
    have hne : (Finset.Ioi jj).Nonempty := ⟨⟨j + 1, by omega⟩, by simp [Fin.lt_def, jj]⟩
    have hw1 : w = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw, hsum, hnorm]
      have h2 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
      rw [hwr hne, h2, Complex.ofReal_one]
    refine ⟨L' ++ L, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen', Fin.card_Ioi]
      obtain ⟨m, rfl⟩ : ∃ m, d = j + 3 + m := ⟨d - (j + 3), by omega⟩
      have e1 : j + 3 + m - 1 - (j : ℕ) = m + 2 := by omega
      have e2 : 2 * (j + 3 + m) - 1 - j = j + 5 + 2 * m := by omega
      have e3 : 2 * (j + 3 + m) - 1 - (j + 1) = j + 4 + 2 * m := by omega
      simp only [jj] at *
      rw [e1, e3]
      rw [e2] at hlen
      nlinarith
    · intro X hX
      rcases List.mem_append.1 hX with hX | hX
      · obtain ⟨k, hk, A, hA, rfl⟩ := hL' X hX
        have hjk : jj ≠ k := by
          rintro rfl
          exact hjF hk
        exact ⟨twoLev_mem hjk hA, isTwoLevel_twoLev _ _ _⟩
      · exact hL X hX
    · intro c hc i
      rw [List.prod_append, Matrix.mul_assoc, ← hMdef]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
      · have hfix : ∀ i, L'.prod i c = (1 : Matrix (Fin d) (Fin d) ℂ) i c := by
          refine col_fixed L' c fun X hX i => ?_
          obtain ⟨k, hk, A, -, rfl⟩ := hL' X hX
          have hck : c ≠ k := by
            rintro rfl
            have h1 : j < (c : ℕ) := Fin.lt_def.1 (Finset.mem_Ioi.1 hk)
            omega
          have hcj : c ≠ jj := fun h => by
            rw [h] at hc
            exact lt_irrefl _ hc
          rw [twoLev_apply, ite_eq_right (by tauto)]
          rfl
        rw [mul_apply]
        simp only [hcol c hc, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        simpa [one_apply] using hfix i
      · have hcj : c = jj := Fin.ext hc
        subst hcj
        have h := hv i
        rw [mulVec, dotProduct] at h
        rw [mul_apply, h, hw1, one_apply]
        by_cases hi : i = jj
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi]
          split_ifs with h2
          · rfl
          · apply hlow
            have h3 : ¬ jj < i := by simpa using h2
            have h4 : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
            simp only [not_lt, Fin.le_def] at h3
            omega

/-- **NC §4.5.1 on `Fin d`**: for `d ≥ 2`, every unitary is a product of at most `d(d − 1)/2`
two-level unitaries. -/
theorem twoLevel_fin (hd : 2 ≤ d) (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    ∃ L : List (Matrix (Fin d) (Fin d) ℂ), L.length ≤ d * (d - 1) / 2 ∧
      (∀ X ∈ L, X ∈ unitaryGroup (Fin d) ℂ ∧ IsTwoLevel X) ∧ U = L.prod := by
  obtain ⟨L, hlen, hL, hcol⟩ := reduce U hU (d - 2) (by omega)
  have hLu : ∀ X ∈ L, X ∈ unitaryGroup (Fin d) ℂ := fun X hX => (hL X hX).1
  have hM : L.prod * U ∈ unitaryGroup (Fin d) ℂ :=
    Submonoid.mul_mem _ (Submonoid.list_prod_mem _ hLu) hU
  have hTL : IsTwoLevel (L.prod * U) := by
    refine ⟨⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩, fun k l h => ?_⟩
    rcases h with ⟨hk1, hk2⟩ | ⟨hl1, hl2⟩
    · have hk : (k : ℕ) < d - 2 := by
        have := k.isLt
        have h1 : (k : ℕ) ≠ d - 2 := fun e => hk1 (Fin.ext e)
        have h2 : (k : ℕ) ≠ d - 1 := fun e => hk2 (Fin.ext e)
        omega
      exact row_of_col hM (hcol k hk) l
    · have hl : (l : ℕ) < d - 2 := by
        have := l.isLt
        have h1 : (l : ℕ) ≠ d - 2 := fun e => hl1 (Fin.ext e)
        have h2 : (l : ℕ) ≠ d - 1 := fun e => hl2 (Fin.ext e)
        omega
      exact hcol l hl k
  refine ⟨(L.map star).reverse ++ [L.prod * U], ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_reverse, List.length_map, List.length_singleton,
      Nat.le_div_iff_mul_le two_pos]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    have e1 : m + 2 - 2 = m := by omega
    have e2 : 2 * (m + 2) - 1 - m = m + 3 := by omega
    have e3 : m + 2 - 1 = m + 1 := by omega
    rw [e1, e2] at hlen
    rw [e3]
    nlinarith
  · intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hX)
      exact ⟨Unitary.star_mem (hL Y hY).1, (hL Y hY).2.star⟩
    · rw [List.mem_singleton.1 hX]
      exact ⟨hM, hTL⟩
  · rw [List.prod_append, List.prod_singleton, ← Matrix.mul_assoc, inv_prod L hLu, Matrix.one_mul]

end Reduce

/-! ## Any finite index set -/

section Transfer

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma submatrix_list_prod (e : ι ≃ κ) (L : List (Matrix κ κ ℂ)) :
    L.prod.submatrix e e = (L.map fun X => X.submatrix e e).prod := by
  induction L with
  | nil => simp [submatrix_one_equiv]
  | cons X L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, submatrix_mul_equiv]

lemma submatrix_mem (e : ι ≃ κ) {X : Matrix κ κ ℂ} (hX : X ∈ unitaryGroup κ ℂ) :
    X.submatrix e e ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hX, submatrix_one_equiv]

omit [Fintype κ] [Fintype ι] in
lemma IsTwoLevel.submatrix (e : ι ≃ κ) {X : Matrix κ κ ℂ} (hX : IsTwoLevel X) :
    IsTwoLevel (X.submatrix e e) := by
  obtain ⟨i, j, h⟩ := hX
  refine ⟨e.symm i, e.symm j, fun k l hkl => ?_⟩
  have hkl' : (e k ≠ i ∧ e k ≠ j) ∨ (e l ≠ i ∧ e l ≠ j) := by
    rcases hkl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨fun h => h1 (by rw [← h, Equiv.symm_apply_apply]),
        fun h => h2 (by rw [← h, Equiv.symm_apply_apply])⟩
    · exact Or.inr ⟨fun h => h1 (by rw [← h, Equiv.symm_apply_apply]),
        fun h => h2 (by rw [← h, Equiv.symm_apply_apply])⟩
  rw [submatrix_apply, h (e k) (e l) hkl']
  exact congrFun (congrFun (submatrix_one_equiv e) k) l

/-- **NC §4.5.1 on a finite index set**. -/
theorem twoLevel_any (hd : 2 ≤ Fintype.card ι) (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    ∃ L : List (Matrix ι ι ℂ), L.length ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 ∧
      (∀ X ∈ L, X ∈ unitaryGroup ι ℂ ∧ IsTwoLevel X) ∧ U = L.prod := by
  set e := Fintype.equivFin ι
  obtain ⟨L, hlen, hL, hU'⟩ := twoLevel_fin hd (U.submatrix e.symm e.symm) (submatrix_mem _ hU)
  refine ⟨L.map fun X => X.submatrix e e, by rwa [List.length_map], ?_, ?_⟩
  · intro X hX
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hX
    exact ⟨submatrix_mem e (hL Y hY).1, (hL Y hY).2.submatrix e⟩
  · rw [← submatrix_list_prod, ← hU', submatrix_submatrix]
    simp

end Transfer

/-- **NC §4.5.1** (`TwoLevelDecomposition`). -/
theorem twoLevelDecomposition : TwoLevelDecomposition.{u} := by
  refine ⟨fun ι _ _ hd U hU => ?_, fun n hn U hU => ?_⟩
  · obtain ⟨L, hlen, hL, rfl⟩ := twoLevel_any hd U hU
    exact ⟨L.length, L.get, hlen, fun i => hL _ (List.get_mem _ _), by rw [List.ofFn_get]⟩
  · have hcard : Fintype.card (QCertBench.CIRCUIT.Qubits n) = 2 ^ n := by
      simp [QCertBench.CIRCUIT.Qubits]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
    obtain ⟨L, hlen, hL, rfl⟩ := twoLevel_any (by rw [hcard]; exact h2) U hU
    refine ⟨L.length, L.get, ?_, fun i => hL _ (List.get_mem _ _), by rw [List.ofFn_get]⟩
    rw [hcard] at hlen
    have e : 2 ^ n * (2 ^ n - 1) / 2 = 2 ^ (n - 1) * (2 ^ n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, mul_comm (2 ^ m) 2, mul_assoc,
        Nat.mul_div_cancel_left _ two_pos]
    rwa [e] at hlen

end

end QCertBench.EXACTUNIV
