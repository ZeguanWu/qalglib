import QCertBench.MARKOV.Statement

/-!
# MARKOV: the spectral part

For a reversible chain `P` with `π > 0`, the matrix `disc π P = Π^{1/2} P Π^{-1/2}` (for symmetric
`P` it is `P`).
* `disc_pow`, `disc_transpose`, `disc_mulVec_root`: it is multiplicative, symmetric, and fixes `√π`.
* `eigenvalue_one_const`: a harmonic function is constant, by irreducibility.
* `disc_bound`: on the orthogonal complement of `√π`, `‖Df‖ ≤ (1 − δ)‖f‖`, by the spectral theorem.
* `disc_pow_bound`: and `‖D^k f‖ ≤ (1 − δ)^k ‖f‖`.
* `contract`: **the step of Sze04 Lemma 2**: if `B` is symmetric, fixes the unit vector `a`, and has
  `‖Bf‖ ≤ r‖f‖` on `a^⊥`, then `‖Bψ‖² ≤ (1 − ε(1 − r²))‖ψ‖²` for `ψ` vanishing on `M`, if `a`
  has mass at least `ε` on `M`.
-/

namespace QCertBench.MARKOV

open Matrix

noncomputable section

universe u

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- `Π^{1/2} P Π^{-1/2}`. -/
def disc (π : X → ℝ) (P : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => Real.sqrt (π x) * P x y / Real.sqrt (π y)

omit [Fintype X] [DecidableEq X] in
lemma disc_apply (π : X → ℝ) (P : Matrix X X ℝ) (x y : X) :
    disc π P x y = Real.sqrt (π x) * P x y / Real.sqrt (π y) := rfl

variable {π : X → ℝ} {P : Matrix X X ℝ}

omit [Fintype X] [DecidableEq X] in
lemma root_pos (hπ : ∀ x, 0 < π x) (x : X) : 0 < Real.sqrt (π x) := Real.sqrt_pos.2 (hπ x)

omit [Fintype X] [DecidableEq X] in
lemma root_mul_self (hπ : ∀ x, 0 < π x) (x : X) : Real.sqrt (π x) * Real.sqrt (π x) = π x :=
  Real.mul_self_sqrt (hπ x).le

lemma disc_one (hπ : ∀ x, 0 < π x) : disc π (1 : Matrix X X ℝ) = 1 := by
  ext x y
  rw [disc_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    have := (root_pos hπ x).ne'
    simp only [if_true, mul_one]
    field_simp
  · simp [h]

lemma disc_mul (hπ : ∀ x, 0 < π x) (P Q : Matrix X X ℝ) :
    disc π (P * Q) = disc π P * disc π Q := by
  ext x y
  simp only [disc_apply, Matrix.mul_apply]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  have := (root_pos hπ z).ne'
  have := (root_pos hπ y).ne'
  field_simp

lemma disc_pow (hπ : ∀ x, 0 < π x) (P : Matrix X X ℝ) (k : ℕ) :
    disc π (P ^ k) = disc π P ^ k := by
  induction k with
  | zero => simpa using disc_one hπ
  | succ k ih => rw [pow_succ, pow_succ, disc_mul hπ, ih]

omit [Fintype X] [DecidableEq X] in
lemma disc_transpose (hπ : ∀ x, 0 < π x) (hrev : IsReversible π P) :
    (disc π P)ᵀ = disc π P := by
  ext x y
  rw [Matrix.transpose_apply, disc_apply, disc_apply]
  have hx := (root_pos hπ x).ne'
  have hy := (root_pos hπ y).ne'
  rw [div_eq_div_iff hx hy]
  have h := hrev x y
  have e1 := root_mul_self hπ x
  have e2 := root_mul_self hπ y
  rw [← e1, ← e2] at h
  linarith

lemma disc_mulVec_root (hπ : ∀ x, 0 < π x) (hP : P ∈ rowStochastic ℝ X) :
    disc π P *ᵥ (fun x => Real.sqrt (π x)) = fun x => Real.sqrt (π x) := by
  funext x
  simp only [mulVec, dotProduct, disc_apply]
  have h1 : ∀ y, Real.sqrt (π x) * P x y / Real.sqrt (π y) * Real.sqrt (π y)
      = Real.sqrt (π x) * P x y := fun y => div_mul_cancel₀ _ (root_pos hπ y).ne'
  simp_rw [h1]
  rw [← Finset.mul_sum, (mem_rowStochastic_iff_sum.1 hP).2 x, mul_one]

/-- The Dirichlet identity gives: a harmonic function of a reversible chain is constant on edges. -/
lemma harmonic_edge (hπ : ∀ x, 0 < π x) (h1 : IsStationary π P) (hrev : IsReversible π P)
    (hP : P ∈ rowStochastic ℝ X) {u : X → ℝ} (hu : P *ᵥ u = u) {x y : X} (hxy : 0 < P x y) :
    u x = u y := by
  obtain ⟨hP0, hP1⟩ := mem_rowStochastic_iff_sum.1 hP
  have hrow : ∀ x, ∑ y, P x y * u y = u x := fun x => congrFun hu x
  -- `∑∑ π_x P_xy (u_x − u_y)² = 2∑π u² − 2∑π_x u_x (Pu)_x`, using stationarity.
  have hsum : ∑ x, ∑ y, π x * P x y * (u x - u y) ^ 2 = 0 := by
    have h2 : ∀ x, ∑ y, π x * P x y * (u x - u y) ^ 2
        = π x * u x ^ 2 - 2 * (π x * u x * ∑ y, P x y * u y) + ∑ y, π x * P x y * u y ^ 2 := by
      intro x
      have e1 : ∑ y, π x * P x y * u x ^ 2 = π x * u x ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hP1, mul_one]
      rw [← e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [h2, hrow]
    have h3 : ∑ x, ∑ y, π x * P x y * u y ^ 2 = ∑ y, π y * u y ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := congrFun h1.fixed y
      simp only [vecMul, dotProduct] at this
      rw [← Finset.sum_mul, this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, ← Finset.mul_sum]
    have h4 : ∑ x, π x * u x * u x = ∑ x, π x * u x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
    ring
  have hn : ∀ x y, 0 ≤ π x * P x y * (u x - u y) ^ 2 := fun x y =>
    mul_nonneg (mul_nonneg (hπ x).le (hP0 x y)) (sq_nonneg _)
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hn x y).1 hsum x (Finset.mem_univ x)
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hn x y).1 h5 y (Finset.mem_univ y)
  have h7 : (u x - u y) ^ 2 = 0 := by
    have := mul_pos (hπ x) hxy
    exact (mul_eq_zero.1 h6).resolve_left this.ne'
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h7
  linarith

/-- A harmonic function of an irreducible reversible chain is constant. -/
lemma harmonic_const (hπ : ∀ x, 0 < π x) (h1 : IsStationary π P) (hrev : IsReversible π P)
    (hP : P ∈ rowStochastic ℝ X) (hirr : P.IsIrreducible) {u : X → ℝ} (hu : P *ᵥ u = u) (x y : X) :
    u x = u y := by
  obtain ⟨hP0, -⟩ := mem_rowStochastic_iff_sum.1 hP
  have hpow : ∀ (k : ℕ) (x y : X), 0 < (P ^ k) x y → u x = u y := by
    intro k
    induction k with
    | zero =>
      intro x y h
      rw [pow_zero, Matrix.one_apply] at h
      by_cases hxy : x = y
      · rw [hxy]
      · simp [hxy] at h
    | succ k ih =>
      intro x y h
      rw [pow_succ, Matrix.mul_apply] at h
      have hk0 : ∀ k x y, 0 ≤ (P ^ k) x y := by
        intro k
        induction k with
        | zero =>
          intro x y
          rw [pow_zero, Matrix.one_apply]
          split_ifs <;> norm_num
        | succ k ih2 =>
          intro x y
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun z _ => mul_nonneg (ih2 x z) (hP0 z y)
      obtain ⟨z, -, hz⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (by simpa using h)
      have h2 : 0 < (P ^ k) x z ∧ 0 < P z y := by
        have h3 := hk0 k x z
        have h4 := hP0 z y
        constructor
        · by_contra hc
          have : (P ^ k) x z = 0 := le_antisymm (not_lt.1 hc) h3
          simp [this] at hz
        · by_contra hc
          have : P z y = 0 := le_antisymm (not_lt.1 hc) h4
          simp [this] at hz
      rw [ih x z h2.1]
      exact harmonic_edge hπ h1 hrev hP hu h2.2
  obtain ⟨k, -, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP0).1 hirr x y
  exact hpow k x y hk

/-- A real eigenvector gives a point of the complex spectrum. -/
lemma mem_spectrum_of_eigen {u : X → ℝ} (hu0 : u ≠ 0) {l : ℝ} (hu : P *ᵥ u = l • u) :
    (l : ℂ) ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ)) := by
  intro hres
  have hunit : IsUnit (algebraMap ℂ (Matrix X X ℂ) (l : ℂ) - P.map (algebraMap ℝ ℂ)) := hres
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
  apply hunit
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun x => (u x : ℂ), ?_, ?_⟩
  · intro h
    apply hu0
    funext x
    have := congrFun h x
    simpa using this
  · funext x
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun hu x
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    simp only [mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.map_apply, Complex.coe_algebraMap]
    have h3 : ∑ y, ((P x y : ℂ) * (u y : ℂ)) = ((∑ y, P x y * u y : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h3, h2]
    push_cast
    ring

lemma lam_nonneg (P : Matrix X X ℝ) : 0 ≤ lam P := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, -, rfl⟩
  exact norm_nonneg z

lemma norm_le_lam {z : ℂ} (hz : z ∈ spectrum ℂ (P.map (algebraMap ℝ ℂ))) (h1 : z ≠ 1) :
    ‖z‖ ≤ lam P := by
  refine le_csSup ?_ ⟨z, ⟨hz, h1⟩, rfl⟩
  exact (((Matrix.finite_spectrum _).subset Set.diff_subset).image _).bddAbove

lemma eigGap_le_one (P : Matrix X X ℝ) : eigGap P ≤ 1 := by
  rw [eigGap]
  linarith [lam_nonneg P]

/-- The sum of squares is preserved by a matrix with orthonormal columns. -/
lemma sum_sq_mulVec {U : Matrix X X ℝ} (hU : Uᵀ * U = 1) (h : X → ℝ) :
    ∑ x, (U *ᵥ h) x ^ 2 = ∑ j, h j ^ 2 := by
  have h1 : (U *ᵥ h) ⬝ᵥ (U *ᵥ h) = h ⬝ᵥ h := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  simpa [dotProduct, pow_two] using h1

/-- `a ⬝ (B h) = a ⬝ h` for a symmetric `B` that fixes `a`. -/
lemma dot_mulVec_symm {B : Matrix X X ℝ} {a : X → ℝ} (hBT : Bᵀ = B) (hBa : B *ᵥ a = a)
    (h : X → ℝ) : ∑ x, a x * (B *ᵥ h) x = ∑ x, a x * h x := by
  have h1 : a ⬝ᵥ (B *ᵥ h) = a ⬝ᵥ h := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT, hBa]
  simpa [dotProduct] using h1

/-- **The gap on `√π^⊥`**, by the spectral theorem: eigenvalue `1` has only `√π` as eigenvector
(irreducibility), and every other eigenvalue is at most `lam P ≤ 1 − δ` in modulus. -/
theorem disc_bound (hπ : ∀ x, 0 < π x) (h1 : IsStationary π P) (hrev : IsReversible π P)
    (hP : P ∈ rowStochastic ℝ X) (hirr : P.IsIrreducible) {δ : ℝ} (hδ : δ ≤ eigGap P)
    {f : X → ℝ} (hf : ∑ x, Real.sqrt (π x) * f x = 0) :
    ∑ x, (disc π P *ᵥ f) x ^ 2 ≤ (1 - δ) ^ 2 * ∑ x, f x ^ 2 := by
  classical
  set B := disc π P with hBdef
  have hBT : Bᵀ = B := disc_transpose hπ hrev
  have hB : B.IsHermitian := by
    ext x y
    show star (B y x) = B x y
    rw [star_trivial]
    exact congrFun (congrFun hBT x) y
  set U : Matrix X X ℝ := (hB.eigenvectorUnitary : Matrix X X ℝ) with hUdef
  set l : X → ℝ := hB.eigenvalues with hl
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU1 : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.1 hB.eigenvectorUnitary.2
    rwa [hstar] at this
  have hU2 : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.1 hB.eigenvectorUnitary.2
    rwa [hstar] at this
  have hcol : ∀ j x, ∑ y, B x y * U y j = l j * U x j := by
    intro j x
    have h2 := hB.mulVec_eigenvectorBasis j
    have e : ⇑(hB.eigenvectorBasis j) = fun i => U i j := rfl
    rw [e] at h2
    exact congrFun h2 x
  set c : X → ℝ := Uᵀ *ᵥ f with hc
  have hfc : U *ᵥ c = f := by
    rw [hc, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  set g : X → ℝ := fun j => l j * c j with hg
  have hBf : B *ᵥ f = U *ᵥ g := by
    rw [← hfc, Matrix.mulVec_mulVec]
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcol j x]
    ring
  rw [hBf, sum_sq_mulVec hU2, ← hfc, sum_sq_mulVec hU2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  -- the column `j` as an eigenfunction of `P`
  set u : X → ℝ := fun x => U x j / Real.sqrt (π x) with hu
  have huv : P *ᵥ u = l j • u := by
    funext x
    have h2 := hcol j x
    have hx := (root_pos hπ x).ne'
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hu]
    have h3 : ∑ y, B x y * U y j
        = Real.sqrt (π x) * ∑ y, P x y * (U y j / Real.sqrt (π y)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hBdef, disc_apply]
      ring
    rw [h3] at h2
    have h4 : ∑ y, P x y * (U y j / Real.sqrt (π y)) = l j * U x j / Real.sqrt (π x) := by
      rw [eq_div_iff hx]
      linarith
    rw [h4]
    ring
  by_cases hl1 : l j = 1
  · -- `c j = 0`
    have hu1 : P *ᵥ u = u := by rw [huv, hl1, one_smul]
    have hconst := harmonic_const hπ h1 hrev hP hirr hu1
    have hval : ∀ x, U x j = u j * Real.sqrt (π x) := by
      intro x
      rw [← hconst x j, hu]
      exact (div_mul_cancel₀ _ (root_pos hπ x).ne').symm
    have hc0 : c j = 0 := by
      have : c j = ∑ x, U x j * f x := rfl
      rw [this]
      simp_rw [hval, mul_assoc]
      rw [← Finset.mul_sum, hf, mul_zero]
    simp [hg, hc0]
  · -- `|l j| ≤ 1 − δ`
    have hu0 : u ≠ 0 := by
      intro h0
      have h3 : (Uᵀ * U) j j = 1 := by rw [hU2, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h3
      have h4 : ∀ x, U x j = 0 := by
        intro x
        have := congrFun h0 x
        simp only [hu, Pi.zero_apply] at this
        exact (div_eq_zero_iff.1 this).resolve_right (root_pos hπ x).ne'
      simp [h4] at h3
    have hspec := mem_spectrum_of_eigen hu0 huv
    have hne : (l j : ℂ) ≠ 1 := by exact_mod_cast hl1
    have hle := norm_le_lam hspec hne
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    have hle2 : |l j| ≤ 1 - δ := by
      rw [eigGap] at hδ
      linarith
    have hsq : l j ^ 2 ≤ (1 - δ) ^ 2 := by
      rw [← sq_abs (l j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle2 2
    simp only [hg, mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- `‖B^k f‖ ≤ r^k ‖f‖` on `a^⊥`, for a symmetric `B` that fixes `a`. -/
theorem pow_bound {B : Matrix X X ℝ} {a : X → ℝ} (hBT : Bᵀ = B) (hBa : B *ᵥ a = a) {r : ℝ}
    (hr : ∀ f : X → ℝ, ∑ x, a x * f x = 0 → ∑ x, (B *ᵥ f) x ^ 2 ≤ r ^ 2 * ∑ x, f x ^ 2)
    (k : ℕ) {f : X → ℝ} (hf : ∑ x, a x * f x = 0) :
    ∑ x, ((B ^ k) *ᵥ f) x ^ 2 ≤ (r ^ k) ^ 2 * ∑ x, f x ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have horth : ∀ k, ∑ x, a x * ((B ^ k) *ᵥ f) x = 0 := by
      intro k
      induction k with
      | zero => simpa using hf
      | succ k ih2 =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, dot_mulVec_symm hBT hBa]
        exact ih2
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc ∑ x, (B *ᵥ ((B ^ k) *ᵥ f)) x ^ 2
        ≤ r ^ 2 * ∑ x, ((B ^ k) *ᵥ f) x ^ 2 := hr _ (horth k)
      _ ≤ r ^ 2 * ((r ^ k) ^ 2 * ∑ x, f x ^ 2) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      _ = (r ^ (k + 1)) ^ 2 * ∑ x, f x ^ 2 := by ring

/-- `B^k` is symmetric and fixes `a`. -/
lemma pow_symm {B : Matrix X X ℝ} (hBT : Bᵀ = B) (k : ℕ) : (B ^ k)ᵀ = B ^ k := by
  rw [Matrix.transpose_pow, hBT]

lemma pow_fix {B : Matrix X X ℝ} {a : X → ℝ} (hBa : B *ᵥ a = a) (k : ℕ) : (B ^ k) *ᵥ a = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hBa, ih]

/-- **The step of Sze04 Lemma 2.** If `B` is symmetric, fixes the unit vector `a`, and has
`‖Bf‖ ≤ r‖f‖` on `a^⊥`, and `a` has mass at most `1 − ε` off `M`, then for `ψ` vanishing on `M`:
`‖Bψ‖² ≤ (1 − ε(1 − r²))‖ψ‖²`. -/
theorem contract {B : Matrix X X ℝ} {a : X → ℝ} (hBT : Bᵀ = B) (hBa : B *ᵥ a = a)
    (ha : ∑ x, a x ^ 2 = 1) {r : ℝ} (hr1 : r ^ 2 ≤ 1)
    (hr : ∀ f : X → ℝ, ∑ x, a x * f x = 0 → ∑ x, (B *ᵥ f) x ^ 2 ≤ r ^ 2 * ∑ x, f x ^ 2)
    {M : Finset X} {ε : ℝ} (hmass : ∑ x ∈ Finset.univ.filter (· ∉ M), a x ^ 2 ≤ 1 - ε)
    {ψ : X → ℝ} (hψ : ∀ x ∈ M, ψ x = 0) :
    ∑ x, (B *ᵥ ψ) x ^ 2 ≤ (1 - ε * (1 - r ^ 2)) * ∑ x, ψ x ^ 2 := by
  classical
  set α : ℝ := ∑ x, a x * ψ x with hα
  set g : X → ℝ := fun x => ψ x - α * a x with hg
  have hag : ∑ x, a x * g x = 0 := by
    have : ∀ x, a x * g x = a x * ψ x - α * a x ^ 2 := fun x => by simp only [hg]; ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ha, ← hα]
    ring
  have hBψ : ∀ x, (B *ᵥ ψ) x = (B *ᵥ g) x + α * a x := by
    intro x
    have h1 : ψ = g + α • a := by
      funext y
      simp [hg]
    have h2 : B *ᵥ ψ = B *ᵥ g + α • a := by
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hBa]
    rw [h2]
    simp
  have hsum : ∑ x, (B *ᵥ ψ) x ^ 2 = ∑ x, (B *ᵥ g) x ^ 2 + α ^ 2 := by
    have : ∀ x, (B *ᵥ ψ) x ^ 2
        = (B *ᵥ g) x ^ 2 + 2 * α * (a x * (B *ᵥ g) x) + α ^ 2 * a x ^ 2 := fun x => by
      rw [hBψ]
      ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha,
      dot_mulVec_symm hBT hBa, hag]
    ring
  have hgsq : ∑ x, g x ^ 2 = ∑ x, ψ x ^ 2 - α ^ 2 := by
    have : ∀ x, g x ^ 2 = ψ x ^ 2 - 2 * α * (a x * ψ x) + α ^ 2 * a x ^ 2 := fun x => by
      simp only [hg]
      ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, ← hα]
    ring
  -- Cauchy–Schwarz off `M`
  have hcs : α ^ 2 ≤ (1 - ε) * ∑ x, ψ x ^ 2 := by
    have h1 : α = ∑ x ∈ Finset.univ.filter (· ∉ M), a x * ψ x := by
      rw [hα, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ M
      · simp [hx, hψ x hx]
      · simp [hx]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter (· ∉ M)) a ψ
    have h3 : ∑ x ∈ Finset.univ.filter (· ∉ M), ψ x ^ 2 ≤ ∑ x, ψ x ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    have h4 : 0 ≤ ∑ x ∈ Finset.univ.filter (· ∉ M), ψ x ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    have h5 : 0 ≤ ∑ x ∈ Finset.univ.filter (· ∉ M), a x ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    rw [h1]
    calc _ ≤ _ := h2
      _ ≤ (1 - ε) * ∑ x ∈ Finset.univ.filter (· ∉ M), ψ x ^ 2 :=
          mul_le_mul_of_nonneg_right hmass h4
      _ ≤ (1 - ε) * ∑ x, ψ x ^ 2 := mul_le_mul_of_nonneg_left h3 (h5.trans hmass)
  have hrg := hr g hag
  rw [hsum]
  rw [hgsq] at hrg
  have h6 : (1 - r ^ 2) * α ^ 2 ≤ (1 - r ^ 2) * ((1 - ε) * ∑ x, ψ x ^ 2) :=
    mul_le_mul_of_nonneg_left hcs (by linarith)
  nlinarith [h6, hrg]

end

end QCertBench.MARKOV
