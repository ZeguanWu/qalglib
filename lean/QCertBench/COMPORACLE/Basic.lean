import QCertBench.COMPORACLE.Model

/-!
# COMPORACLE: characters and one register (proofs)

Facts about the characters of the finite Abelian group `Y` (`CFHL20` §3.2) and the matrices of
`Comp_x`, `O_{xŷ}` and `cO_{xŷ}` on one register `ℂ[𝒴 ∪ {⊥}]` in the computational basis: Lemma 4.3
(`cOreg_eq_gamma`, `cOreg_zero`) and inequality (8) (`ineq8`).
-/

namespace QCertBench.COMPORACLE

open Matrix Finset
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

section Char

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- `√M` as a complex number. -/
abbrev sq (Y : Type*) [Fintype Y] : ℂ :=
  ((Real.sqrt (Fintype.card Y) : ℝ) : ℂ)

lemma card_pos_Y : 0 < Fintype.card Y :=
  Fintype.card_pos

lemma cardC_ne : (Fintype.card Y : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 card_pos_Y.ne'

lemma sq_ne : sq Y ≠ 0 := by
  have : 0 < Real.sqrt (Fintype.card Y) := Real.sqrt_pos.2 (by exact_mod_cast card_pos_Y)
  rw [sq, Ne, Complex.ofReal_eq_zero]
  exact this.ne'

lemma sq_mul_sq : sq Y * sq Y = (Fintype.card Y : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma conj_sq : conj (sq Y) = sq Y :=
  Complex.conj_ofReal _

lemma inv_sq_mul_inv_sq : (sq Y)⁻¹ * (sq Y)⁻¹ = (Fintype.card Y : ℂ)⁻¹ := by
  rw [← mul_inv, sq_mul_sq]

lemma char_pow_card (ψ : AddChar Y ℂ) (y : Y) : ψ y ^ Fintype.card Y = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

lemma char_norm (ψ : AddChar Y ℂ) (y : Y) : ‖ψ y‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (char_pow_card ψ y) card_pos_Y.ne'

lemma char_mul_conj (ψ : AddChar Y ℂ) (y : Y) : ψ y * conj (ψ y) = 1 := by
  rw [Complex.mul_conj', char_norm]
  simp

lemma char_ne_zero (ψ : AddChar Y ℂ) (y : Y) : ψ y ≠ 0 := by
  intro h
  have := char_norm ψ y
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma char_conj (ψ : AddChar Y ℂ) (y : Y) : conj (ψ y) = ψ (-y) := by
  rw [AddChar.map_neg_eq_inv]
  exact (eq_inv_of_mul_eq_one_right (char_mul_conj ψ y))

lemma sum_char (ψ : AddChar Y ℂ) : ∑ y, ψ y = if ψ = 0 then (Fintype.card Y : ℂ) else 0 :=
  AddChar.sum_eq_ite ψ

lemma sum_char_of_ne {ψ : AddChar Y ℂ} (h : ψ ≠ 0) : ∑ y, ψ y = 0 := by
  rw [sum_char]
  simp [h]

/-- Orthogonality of characters: `∑_y ψ(y)* φ(y) = M [ψ = φ]`. -/
lemma sum_conj_mul (ψ φ : AddChar Y ℂ) :
    ∑ y, conj (ψ y) * φ y = if ψ = φ then (Fintype.card Y : ℂ) else 0 := by
  have h : ∀ y, conj (ψ y) * φ y = (φ - ψ) y := by
    intro y
    rw [AddChar.sub_apply, char_conj, mul_comm]
  simp only [h, sum_char, sub_eq_zero, eq_comm]

/-- Completeness of characters: `∑_ψ ψ(u)* ψ(r) = M [u = r]`. -/
lemma sum_chars_conj_mul (u r : Y) :
    ∑ ψ : AddChar Y ℂ, conj (ψ u) * ψ r = if u = r then (Fintype.card Y : ℂ) else 0 := by
  have h : ∀ ψ : AddChar Y ℂ, conj (ψ u) * ψ r = ψ (r - u) := by
    intro ψ
    rw [char_conj, ← AddChar.map_add_eq_mul, sub_eq_neg_add]
  simp only [h, AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm]

end Char

/-! ## The register matrices in the computational basis -/

section Register

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The computational-basis matrix of `Comp_x`: `0` at `(⊥, ⊥)`, `1/√M` between `⊥` and `y`, and
`[u = r] − 1/M` on `𝒴`. -/
def compEntry : Option Y → Option Y → ℂ
  | none, none => 0
  | none, some _ => (sq Y)⁻¹
  | some _, none => (sq Y)⁻¹
  | some u, some r => (if u = r then 1 else 0) - (Fintype.card Y : ℂ)⁻¹

@[simp] lemma fourierVec_none (ψ : AddChar Y ℂ) : fourierVec ψ none = 0 := rfl

@[simp] lemma fourierVec_some (ψ : AddChar Y ℂ) (y : Y) :
    fourierVec ψ (some y) = conj (ψ y) / sq Y := rfl

@[simp] lemma botVec_none : (botVec : Option Y → ℂ) none = 1 := by simp [botVec]

@[simp] lemma botVec_some (y : Y) : (botVec : Option Y → ℂ) (some y) = 0 := by simp [botVec]

lemma conj_fourierVec_some (ψ : AddChar Y ℂ) (y : Y) :
    conj (fourierVec ψ (some y)) = ψ y / sq Y := by
  rw [fourierVec_some, map_div₀, Complex.conj_conj, conj_sq]

lemma ketBra_apply (a b : Option Y → ℂ) (u r : Option Y) : ketBra a b u r = a u * conj (b r) :=
  rfl

lemma fv_mul_conj_fv (ψ φ : AddChar Y ℂ) (u r : Y) :
    fourierVec ψ (some u) * conj (fourierVec φ (some r)) =
      (Fintype.card Y : ℂ)⁻¹ * (conj (ψ u) * φ r) := by
  rw [conj_fourierVec_some, fourierVec_some, ← inv_sq_mul_inv_sq]
  ring

lemma compReg_apply (u r : Option Y) :
    (compReg : Matrix (Option Y) (Option Y) ℂ) u r = compEntry u r := by
  simp only [compReg, Matrix.add_apply, Matrix.sum_apply, ketBra_apply]
  rcases u with _ | u <;> rcases r with _ | r
  · simp [compEntry]
  · simp [compEntry]
  · simp [compEntry]
  · simp only [botVec_some, zero_mul, map_zero, mul_zero, add_zero, zero_add, fv_mul_conj_fv,
      ← Finset.mul_sum, compEntry]
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), sum_chars_conj_mul]
    simp only [AddChar.zero_apply, map_one, one_mul]
    have h := cardC_ne (Y := Y)
    split_ifs <;> field_simp
    ring

/-- `1/M`. -/
abbrev mi (Y : Type*) [Fintype Y] : ℂ :=
  (Fintype.card Y : ℂ)⁻¹

/-- `1/√M`. -/
abbrev si (Y : Type*) [Fintype Y] : ℂ :=
  (sq Y)⁻¹

lemma si_mul_si : si Y * si Y = mi Y :=
  inv_sq_mul_inv_sq

lemma card_mul_mi : (Fintype.card Y : ℂ) * mi Y = 1 :=
  mul_inv_cancel₀ cardC_ne

lemma sum_const_Y (c : ℂ) : ∑ _y : Y, c = (Fintype.card Y : ℂ) * c := by
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_ind_left (f : Y → ℂ) (u : Y) : ∑ h, (if u = h then (1 : ℂ) else 0) * f h = f u := by
  simp [ite_mul]

lemma sum_ind_right (f : Y → ℂ) (r : Y) : ∑ h, f h * (if h = r then (1 : ℂ) else 0) = f r := by
  simp [mul_ite]

lemma conj_compEntry (u r : Option Y) : conj (compEntry u r) = compEntry u r := by
  rcases u with _ | u <;> rcases r with _ | r <;>
    simp [compEntry, map_sub, map_inv₀, conj_sq, apply_ite conj]

lemma compEntry_symm (u r : Option Y) : compEntry u r = compEntry r u := by
  rcases u with _ | u <;> rcases r with _ | r <;> simp [compEntry, eq_comm]

/-- `Comp_x` is Hermitian: its computational matrix is real and symmetric. -/
lemma compReg_conjTranspose : (compReg : Matrix (Option Y) (Option Y) ℂ)ᴴ = compReg := by
  ext u r
  rw [Matrix.conjTranspose_apply, compReg_apply, compReg_apply, compEntry_symm]
  exact conj_compEntry _ _

/-- The general entry of `Comp_x · diag(d) · Comp_x`. -/
lemma comp_diag_comp_apply (d : Option Y → ℂ) (u r : Option Y) :
    (compReg * Matrix.diagonal d * compReg : Matrix (Option Y) (Option Y) ℂ) u r =
      compEntry u none * d none * compEntry none r +
        ∑ h : Y, compEntry u (some h) * d (some h) * compEntry (some h) r := by
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.mul_diagonal, compReg_apply]

lemma cdc_none_none (d : Option Y → ℂ) :
    (compReg * Matrix.diagonal d * compReg : Matrix (Option Y) (Option Y) ℂ) none none =
      mi Y * ∑ h, d (some h) := by
  rw [comp_diag_comp_apply]
  simp only [compEntry, mul_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  linear_combination d (some h) * si_mul_si (Y := Y)

lemma cdc_none_some (d : Option Y → ℂ) (r : Y) :
    (compReg * Matrix.diagonal d * compReg : Matrix (Option Y) (Option Y) ℂ) none (some r) =
      si Y * (d (some r) - mi Y * ∑ h, d (some h)) := by
  rw [comp_diag_comp_apply]
  simp only [compEntry, zero_mul, zero_add]
  have e : ∀ h : Y, si Y * d (some h) * ((if h = r then 1 else 0) - mi Y) =
      si Y * (d (some h) * (if h = r then 1 else 0)) - si Y * mi Y * d (some h) := by
    intro h; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind_right]
  ring

lemma cdc_some_none (d : Option Y → ℂ) (u : Y) :
    (compReg * Matrix.diagonal d * compReg : Matrix (Option Y) (Option Y) ℂ) (some u) none =
      si Y * (d (some u) - mi Y * ∑ h, d (some h)) := by
  rw [comp_diag_comp_apply]
  simp only [compEntry, mul_zero, zero_add]
  have e : ∀ h : Y, ((if u = h then 1 else 0) - mi Y) * d (some h) * si Y =
      si Y * ((if u = h then 1 else 0) * d (some h)) - si Y * mi Y * d (some h) := by
    intro h; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind_left]
  ring

lemma cdc_some_some (d : Option Y → ℂ) (u r : Y) :
    (compReg * Matrix.diagonal d * compReg : Matrix (Option Y) (Option Y) ℂ) (some u) (some r) =
      mi Y * d none + (if u = r then d (some u) else 0) - mi Y * d (some u) -
        mi Y * d (some r) + mi Y * mi Y * ∑ h, d (some h) := by
  rw [comp_diag_comp_apply]
  simp only [compEntry]
  have e : ∀ h : Y, ((if u = h then (1 : ℂ) else 0) - mi Y) * d (some h) *
      ((if h = r then 1 else 0) - mi Y) =
      (if u = h then (1 : ℂ) else 0) * (d (some h) * (if h = r then 1 else 0)) -
        mi Y * ((if u = h then (1 : ℂ) else 0) * d (some h)) -
        mi Y * (d (some h) * (if h = r then 1 else 0)) + mi Y * mi Y * d (some h) := by
    intro h; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind_left,
    sum_ind_right]
  have h1 : d (some u) * (if u = r then (1 : ℂ) else 0) = if u = r then d (some u) else 0 := by
    split_ifs <;> simp
  rw [h1]
  linear_combination d none * si_mul_si (Y := Y)

/-- `Comp_x` is unitary and its own inverse (`CFHL20` §4.3). -/
lemma compReg_mul_compReg : (compReg * compReg : Matrix (Option Y) (Option Y) ℂ) = 1 := by
  have hd : (compReg * Matrix.diagonal (fun _ => (1 : ℂ)) * compReg :
      Matrix (Option Y) (Option Y) ℂ) = compReg * compReg := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
  have hc := card_mul_mi (Y := Y)
  ext u r
  rw [← hd]
  rcases u with _ | u <;> rcases r with _ | r
  · rw [cdc_none_none, sum_const_Y, mul_one, mul_comm, hc]
    simp
  · rw [cdc_none_some, sum_const_Y, mul_one, mul_comm (mi Y), hc]
    simp
  · rw [cdc_some_none, sum_const_Y, mul_one, mul_comm (mi Y), hc]
    simp
  · rw [cdc_some_some, sum_const_Y, mul_one, Matrix.one_apply]
    by_cases hur : u = r
    · subst hur
      simp only [if_true]
      linear_combination mi Y * hc
    · simp only [hur, if_false, Option.some.injEq]
      linear_combination mi Y * hc

lemma compReg_mem_unitaryGroup :
    (compReg : Matrix (Option Y) (Option Y) ℂ) ∈ Matrix.unitaryGroup (Option Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, compReg_conjTranspose,
    compReg_mul_compReg]

/-- `O_{xŷ}` in the computational basis: the diagonal `ŷ(r)` on `𝒴`, `1` at `⊥`. -/
def shiftDiag (ψ : AddChar Y ℂ) : Option Y → ℂ :=
  fun d => ψ (d.getD 0)

lemma shiftReg_eq_diagonal (ψ : AddChar Y ℂ) :
    (shiftReg ψ : Matrix (Option Y) (Option Y) ℂ) = Matrix.diagonal (shiftDiag ψ) := by
  ext u r
  simp only [shiftReg, Matrix.add_apply, Matrix.sum_apply, ketBra_apply, Matrix.diagonal_apply,
    shiftDiag]
  rcases u with _ | u <;> rcases r with _ | r
  · simp
  · simp
  · simp
  · simp only [botVec_some, zero_mul, zero_add, fv_mul_conj_fv, Option.some.injEq,
      Option.getD_some]
    have e : ∀ rh : AddChar Y ℂ, mi Y * (conj ((rh - ψ) u) * rh r) =
        mi Y * ψ u * (conj (rh u) * rh r) := by
      intro rh
      rw [AddChar.sub_apply, map_mul, char_conj ψ (-u), neg_neg]
      ring
    simp only [e, ← Finset.mul_sum, sum_chars_conj_mul]
    have hc := card_mul_mi (Y := Y)
    split_ifs with h
    · subst h
      linear_combination ψ u * hc
    · simp

lemma cOreg_eq (ψ : AddChar Y ℂ) :
    (cOreg ψ : Matrix (Option Y) (Option Y) ℂ) =
      compReg * Matrix.diagonal (shiftDiag ψ) * compReg := by
  rw [cOreg, shiftReg_eq_diagonal, compReg_conjTranspose]

lemma shiftDiag_zero : shiftDiag (0 : AddChar Y ℂ) = fun _ => 1 := by
  funext d
  simp [shiftDiag]

/-- **`CFHL20` Lemma 4.3, second part**: `cO_{x,0̂} = I`. -/
lemma cOreg_zero : (cOreg (0 : AddChar Y ℂ) : Matrix (Option Y) (Option Y) ℂ) = 1 := by
  rw [cOreg_eq, shiftDiag_zero, Matrix.diagonal_one, Matrix.mul_one, compReg_mul_compReg]

/-- **`CFHL20` Lemma 4.3, first part**, with `γ_{⊥,r} = ŷ(r)/√M` (issue COMPORACLE-2). -/
lemma cOreg_eq_gamma {ψ : AddChar Y ℂ} (hψ : ψ ≠ 0) (u r : Option Y) :
    cOreg ψ u r = gamma ψ u r := by
  have hs : ∑ h : Y, shiftDiag ψ (some h) = 0 := by
    simp only [shiftDiag, Option.getD_some]
    exact sum_char_of_ne hψ
  have h0 : shiftDiag ψ none = 1 := by simp [shiftDiag]
  rw [cOreg_eq]
  rcases u with _ | u <;> rcases r with _ | r
  · rw [cdc_none_none, hs, mul_zero]
    rfl
  · rw [cdc_none_some, hs]
    simp only [gamma, shiftDiag, Option.getD_some, mul_zero, sub_zero, si]
    rw [div_eq_mul_inv, mul_comm]
  · rw [cdc_some_none, hs]
    simp only [gamma, shiftDiag, Option.getD_some, mul_zero, sub_zero, si]
    rw [div_eq_mul_inv, mul_comm]
  · rw [cdc_some_some, hs, h0]
    simp only [gamma, shiftDiag, Option.getD_some, mul_zero, add_zero, mi]
    split_ifs with h
    · subst h
      ring
    · ring

lemma norm_gamma_some_none (ψ : AddChar Y ℂ) (u : Y) :
    ‖gamma ψ (some u) none‖ ^ 2 = (Fintype.card Y : ℝ)⁻¹ := by
  simp only [gamma, norm_div, char_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow,
    one_div]

lemma norm_gamma_off_le (ψ : AddChar Y ℂ) (u r : Y) (h : u ≠ r) :
    ‖gamma ψ (some u) (some r)‖ ^ 2 ≤ 9 / (Fintype.card Y : ℝ) ^ 2 := by
  simp only [gamma, h, if_false, norm_div, Complex.norm_natCast]
  have hn : ‖(1 : ℂ) - ψ r - ψ u‖ ≤ 3 := by
    calc ‖(1 : ℂ) - ψ r - ψ u‖ ≤ ‖(1 : ℂ) - ψ r‖ + ‖ψ u‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖ψ r‖) + ‖ψ u‖ := by gcongr; exact norm_sub_le _ _
      _ = 3 := by rw [norm_one, char_norm, char_norm]; norm_num
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]
  calc ‖(1 : ℂ) - ψ r - ψ u‖ ^ 2 ≤ 3 ^ 2 := by gcongr
    _ = 9 := by norm_num

/-- **`CFHL20` (8)**: `∑_r P̃[r ≠ U ∈ L | r, ŷ] ≤ 10|L|/M` for every `ŷ` and every `L ⊆ 𝒴`. -/
lemma ineq8 (ψ : AddChar Y ℂ) (L : Finset Y) :
    ∑ r : Option Y, ∑ u ∈ L, (if some u ≠ r then ‖cOreg ψ (some u) r‖ ^ 2 else 0) ≤
      10 * #L / Fintype.card Y := by
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast card_pos_Y
  by_cases hψ : ψ = 0
  · subst hψ
    have : ∀ r : Option Y, ∀ u ∈ L,
        (if some u ≠ r then ‖(cOreg (0 : AddChar Y ℂ)) (some u) r‖ ^ 2 else 0) = 0 := by
      intro r u _
      split_ifs with h
      · rw [cOreg_zero, Matrix.one_apply_ne h]
        simp
      · rfl
    rw [Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero (this r)]
    positivity
  · rw [Fintype.sum_option]
    have h1 : ∑ u ∈ L, (if some u ≠ (none : Option Y) then ‖cOreg ψ (some u) none‖ ^ 2 else 0) =
        #L * (Fintype.card Y : ℝ)⁻¹ := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true, cOreg_eq_gamma hψ,
        norm_gamma_some_none, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∀ r : Y, ∑ u ∈ L,
        (if some u ≠ some r then ‖cOreg ψ (some u) (some r)‖ ^ 2 else 0) ≤
          #L * (9 / (Fintype.card Y : ℝ) ^ 2) := by
      intro r
      calc _ ≤ ∑ _u ∈ L, 9 / (Fintype.card Y : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun u _ => ?_
            split_ifs with h
            · rw [cOreg_eq_gamma hψ]
              exact norm_gamma_off_le ψ u r fun e => h (by rw [e])
            · positivity
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ #L * (Fintype.card Y : ℝ)⁻¹ + ∑ _r : Y, #L * (9 / (Fintype.card Y : ℝ) ^ 2) := by
          rw [h1]; gcongr with r; exact h2 r
      _ = 10 * #L / Fintype.card Y := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
          ring

end Register

end

end QCertBench.COMPORACLE
