import QCertBench.DISCADIAB.Statement

/-!
# DISCADIAB: checks of the hypotheses, written before the freeze

These show that the hypotheses of `Statement.lean` can hold together, with no result of the proof:
* `spectrum_subset_of_involution`, `separates_of_involution`: a matrix with `M * M = 1` has its
  spectrum in `{1, −1}`, and the rays at `±π/2` separate `σ_P = {1}` from `−1` with gap `π`.
* `hyp15_const`, `hyp3_const`: a constant walk `W(n) = Z = diag(1, −1)` satisfies the hypotheses of
  Theorems 15 and 3 with `c₁ = c₂ = 0`, `Δ = π`, for every `T ≥ 1`.
* `bound15_const`: for it the bound (80) is `0` at every step, so Theorem 15 says `U = U^A` there
  (CAS22 p. 6: "we have three single terms … and three sums", all vanishing when `W` is constant).
* `hyp15_two`, `hyp3_two`: a nonconstant walk with `T = 1`, `W(0) = Z`, `W(1) = R` (the reflection
  `[[4/5, 3/5], [3/5, −4/5]]`), `c₁ = 7/10`, `Δ = π`, satisfies the hypotheses of both theorems;
  `two_ne`: the two steps differ.
-/

namespace QCertBench.DISCADIAB

open scoped Matrix.Norms.L2Operator

/-- `Z = diag(1, −1)`. -/
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The reflection `R = [[4/5, 3/5], [3/5, −4/5]]`. -/
noncomputable def R : Matrix (Fin 2) (Fin 2) ℂ := !![4 / 5, 3 / 5; 3 / 5, -4 / 5]

theorem Z_mul_Z : Z * Z = 1 := by
  rw [Z, Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

theorem R_mul_R : R * R = 1 := by
  rw [R, Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

theorem star_Z : star Z = Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Z]

theorem star_R : star R = R := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [R]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectrum of an involution lies in `{1, −1}`. -/
theorem spectrum_subset_of_involution {M : Matrix ι ι ℂ} (h : M * M = 1) :
    spectrum ℂ M ⊆ {1, -1} := by
  intro z hz
  by_contra hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  apply hz
  change IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z - M)
  have h2 : (1 - z ^ 2 : ℂ) ≠ 0 := by
    intro h0
    have : (z - 1) * (z + 1) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hne.1 (by linear_combination h1)
    · exact hne.2 (by linear_combination h1)
  set a := algebraMap ℂ (Matrix ι ι ℂ) z
  have hc : M * a = a * M := (Algebra.commutes z M).symm
  have key : (a - M) * -(a + M) = algebraMap ℂ (Matrix ι ι ℂ) (1 - z ^ 2) := by
    have : (a - M) * -(a + M) = M * M - a * a := by
      simp only [sub_mul, mul_neg, mul_add, hc]; abel
    rw [this, h, map_sub, map_one, map_pow, pow_two]
  have hmul : (a - M) * (algebraMap ℂ (Matrix ι ι ℂ) (1 - z ^ 2)⁻¹ * -(a + M)) = 1 := by
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, key, ← map_mul, inv_mul_cancel₀ h2, map_one]
  exact ⟨⟨_, _, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- The rays at `−π/2` and `π/2` separate `σ_P = {1}` from `−1` at angular distance `π/2`. -/
theorem separates_of_involution {M : Matrix ι ι ℂ} (h : M * M = 1) :
    Separates (-(Real.pi / 2)) (Real.pi / 2) (Real.pi / 2) {1} M := by
  refine ⟨by linarith, by linarith, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.mem_singleton_iff.mp h1]; simp
  · have := spectrum_subset_of_involution h hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this h1
    rcases this with h2 | h2
    · exact absurd h2 h1
    · refine ⟨Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      rw [h2, Complex.exp_pi_mul_I]

/-- A walk of involutions has gaps `π` of every order, with `σ_P = {1}`. -/
theorem isGap_of_involution {W : ℕ → Matrix ι ι ℂ} (h : ∀ n, W n * W n = 1) (k n : ℕ) :
    IsGap W (fun _ => {1}) k n Real.pi := by
  refine ⟨Real.pi_pos, -(Real.pi / 2), Real.pi / 2, fun l _ => ?_⟩
  exact separates_of_involution (h (n + l))

theorem mem_unitary_of_involution {M : Matrix ι ι ℂ} (hs : star M = M) (h : M * M = 1) :
    M ∈ unitary (Matrix ι ι ℂ) :=
  Unitary.mem_iff.mpr ⟨by rw [hs, h], by rw [hs, h]⟩

/-! ### The constant walk -/

theorem hyp15_const (T : ℕ) (hT : 0 < T) :
    Hyp15 T (fun _ => Z) (fun _ => {1}) 0 0 (fun _ _ => Real.pi) where
  T_pos := hT
  unitary _ _ := mem_unitary_of_involution star_Z Z_mul_Z
  diff₁ _ _ := by simp
  diff₂ _ _ := by simp
  gap k _ n _ := isGap_of_involution (fun _ => Z_mul_Z) k n
  large _ _ := by simp only [Pi.zero_apply, mul_zero]; positivity

/-- For the constant walk every term of (80) vanishes. -/
theorem bound15_const (T m : ℕ) : bound15 T 0 0 (fun _ _ => Real.pi) m = 0 := by
  simp [bound15, zArg, D₂, G₃, G₄, G₂, G₁, D₁, D₃]

theorem hatc_zero (T k n : ℕ) : hatc T k 0 n ≤ 0 :=
  Real.sSup_nonpos fun _ ⟨_, _, hx⟩ => hx ▸ le_rfl

theorem checkΔ_const (T n : ℕ) (hn : n ≤ T) : checkΔ T (fun _ => Real.pi) n = Real.pi := by
  have hne : ({j | n ≤ j + 1 ∧ j ≤ n + 1 ∧ j ≤ T} : Set ℕ).Nonempty :=
    ⟨n, show n ≤ n + 1 ∧ n ≤ n + 1 ∧ n ≤ T by omega⟩
  rw [checkΔ, hne.image_const, csInf_singleton]

theorem hyp3_const (T : ℕ) (hT : 0 < T) :
    Hyp3 T (fun _ => Z) (fun _ => {1}) 0 0 (fun _ => Real.pi) where
  T_pos := hT
  unitary _ _ := mem_unitary_of_involution star_Z Z_mul_Z
  diff₁ _ _ := by simp
  diff₂ _ _ := by simp
  gap n _ := isGap_of_involution (fun _ => Z_mul_Z) _ n
  large n hn := by
    rw [checkΔ_const T n hn]
    have := hatc_zero T 1 n
    have : (0 : ℝ) ≤ T * Real.pi := by positivity
    linarith

/-! ### A nonconstant walk with `T = 1` -/

/-- `W(0) = Z`, `W(n) = R` for `n ≥ 1`. -/
noncomputable def W₂ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := if n = 0 then Z else R

theorem W₂_mul_self (n : ℕ) : W₂ n * W₂ n = 1 := by
  unfold W₂; split_ifs; exacts [Z_mul_Z, R_mul_R]

theorem star_W₂ (n : ℕ) : star (W₂ n) = W₂ n := by
  unfold W₂; split_ifs; exacts [star_Z, star_R]

theorem two_ne : W₂ 0 ≠ W₂ 1 := by
  simp only [W₂, ite_true, one_ne_zero, ite_false, Z, R]
  intro h
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num at this

/-- `‖R − Z‖ ≤ 7/10`: `(R − Z)†(R − Z) = (2/5)·1`, so `‖R − Z‖² = 2/5`. -/
theorem norm_R_sub_Z : ‖R - Z‖ ≤ 7 / 10 := by
  have hM : star (R - Z) * (R - Z) = (2 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [star_sub, star_R, star_Z]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Z, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h1 : ‖R - Z‖ * ‖R - Z‖ = 2 / 5 := by
    rw [← CStarRing.norm_star_mul_self, hM, norm_smul, norm_one]; norm_num
  nlinarith [norm_nonneg (R - Z)]

theorem hyp15_two :
    Hyp15 1 W₂ (fun _ => {1}) (fun _ => 7 / 10) 0 (fun _ _ => Real.pi) where
  T_pos := one_pos
  unitary n _ := mem_unitary_of_involution (star_W₂ n) (W₂_mul_self n)
  diff₁ n hn := by
    obtain rfl : n = 0 := by omega
    simpa [W₂] using norm_R_sub_Z
  diff₂ n hn := by omega
  gap k _ n _ := isGap_of_involution W₂_mul_self k n
  large _ _ := by have := Real.pi_gt_three; push_cast; linarith

theorem hatc_two (n : ℕ) : hatc 1 1 (fun _ => 7 / 10) n ≤ 7 / 10 :=
  Real.sSup_le (fun _ ⟨_, _, hx⟩ => hx ▸ le_rfl) (by norm_num)

theorem hyp3_two : Hyp3 1 W₂ (fun _ => {1}) (fun _ => 7 / 10) 0 (fun _ => Real.pi) where
  T_pos := one_pos
  unitary n _ := mem_unitary_of_involution (star_W₂ n) (W₂_mul_self n)
  diff₁ n hn := by
    obtain rfl : n = 0 := by omega
    simpa [W₂] using norm_R_sub_Z
  diff₂ n hn := by omega
  gap n _ := isGap_of_involution W₂_mul_self _ n
  large n hn := by
    rw [checkΔ_const 1 n hn]
    have := hatc_two n
    have := Real.pi_gt_three
    push_cast; linarith

end QCertBench.DISCADIAB
