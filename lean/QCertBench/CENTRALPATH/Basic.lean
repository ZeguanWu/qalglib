import QCertBench.CENTRALPATH.Defs

/-!
# CENTRALPATH: basic facts

Vector-norm facts, the consequences of `rank A = m`, the invertibility of the NES matrix, and the
identities of the Newton step: the NES, `Ax(s, µ) = b`, RTV (6.2), and the orthogonality behind
(6.3).
-/

namespace QCertBench.CENTRALPATH

open Matrix Finset

noncomputable section

variable {m n : ℕ}

/-! ## The Euclidean norm -/

theorem sum_sq_nonneg (v : Fin n → ℝ) : 0 ≤ ∑ j, v j ^ 2 :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm2_nonneg (v : Fin n → ℝ) : 0 ≤ norm2 v := Real.sqrt_nonneg _

theorem norm2_sq (v : Fin n → ℝ) : norm2 v ^ 2 = ∑ j, v j ^ 2 :=
  Real.sq_sqrt (sum_sq_nonneg v)

theorem norm2_eq_zero_iff (v : Fin n → ℝ) : norm2 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h2 : ∑ j, v j ^ 2 = 0 := by rw [← norm2_sq, h]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).1 h2
    funext j
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hz j (Finset.mem_univ j))
  · rintro rfl
    simp [norm2]

theorem sq_le_sum_sq (v : Fin n → ℝ) (j : Fin n) : v j ^ 2 ≤ ∑ k, v k ^ 2 :=
  Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)

theorem abs_le_norm2 (v : Fin n → ℝ) (j : Fin n) : |v j| ≤ norm2 v := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_sum_sq v j)

theorem norm2_le_norm2 {v w : Fin n → ℝ} (h : ∑ j, v j ^ 2 ≤ ∑ j, w j ^ 2) :
    norm2 v ≤ norm2 w :=
  Real.sqrt_le_sqrt h

theorem norm2_le_of_sq_le {v : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∑ j, v j ^ 2 ≤ a ^ 2) :
    norm2 v ≤ a := by
  unfold norm2
  calc Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt h
    _ = a := Real.sqrt_sq ha

theorem norm2_const_mul (a : ℝ) (v : Fin n → ℝ) :
    norm2 (fun j => a * v j) = |a| * norm2 v := by
  unfold norm2
  have : ∑ j, (a * v j) ^ 2 = a ^ 2 * ∑ j, v j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-- `∑ⱼ vⱼ⁴ ≤ (∑ⱼ vⱼ²)²`. -/
theorem sum_pow_four_le (v : Fin n → ℝ) : ∑ j, v j ^ 4 ≤ (∑ j, v j ^ 2) ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)), v j ^ 4 ≤ v j ^ 2 * ∑ k, v k ^ 2 := by
    intro j _
    have := sq_le_sum_sq v j
    have h2 : 0 ≤ v j ^ 2 := sq_nonneg _
    calc v j ^ 4 = v j ^ 2 * v j ^ 2 := by ring
      _ ≤ v j ^ 2 * ∑ k, v k ^ 2 := mul_le_mul_of_nonneg_left this h2
  calc ∑ j, v j ^ 4 ≤ ∑ j, v j ^ 2 * ∑ k, v k ^ 2 := Finset.sum_le_sum h
    _ = (∑ j, v j ^ 2) ^ 2 := by rw [← Finset.sum_mul]; ring

/-- `‖v²‖ ≤ ‖v‖²`, with `v²` entrywise. -/
theorem norm2_sq_entry_le (v : Fin n → ℝ) : norm2 (fun j => v j ^ 2) ≤ norm2 v ^ 2 := by
  apply norm2_le_of_sq_le (sq_nonneg _)
  rw [norm2_sq]
  calc ∑ j, (v j ^ 2) ^ 2 = ∑ j, v j ^ 4 := Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, v j ^ 2) ^ 2 := sum_pow_four_le v

/-- Cauchy–Schwarz with the all-one vector: `|∑ⱼ vⱼ| ≤ √n ‖v‖`. -/
theorem abs_sum_le_sqrt_mul_norm2 (v : Fin n → ℝ) :
    |∑ j, v j| ≤ Real.sqrt n * norm2 v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_sq_eq_abs, norm2, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact Real.sqrt_le_sqrt hcs

/-! ## Matrices -/

/-- `(Ax)ᵀz = xᵀ(Aᵀz)`. -/
theorem mulVec_dotProduct (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (z : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Aᵀ *ᵥ z) := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- `rank A = m` makes `z ↦ Aᵀz` injective. -/
theorem transpose_mulVec_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m)
    {z : Fin m → ℝ} (hz : Aᵀ *ᵥ z = 0) : z = 0 := by
  have hrank : Aᵀ.rank = m := by rw [Matrix.rank_transpose, hA]
  have hsum := LinearMap.finrank_range_add_finrank_ker (Aᵀ.mulVecLin)
  rw [Module.finrank_fin_fun] at hsum
  have hr : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = m := hrank
  have hk : Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = 0 := by omega
  have hbot : LinearMap.ker Aᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hk
  exact Matrix.ker_mulVecLin_eq_bot_iff.1 hbot z hz

theorem transpose_mulVec_injective {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m)
    {z w : Fin m → ℝ} (h : Aᵀ *ᵥ z = Aᵀ *ᵥ w) : z = w := by
  have : Aᵀ *ᵥ (z - w) = 0 := by rw [mulVec_sub, h, sub_self]
  exact sub_eq_zero.1 (transpose_mulVec_eq_zero hA this)

/-- `AS⁻²Aᵀz = A(S⁻²Aᵀz)`. -/
theorem nesMatrix_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ) (z : Fin m → ℝ) :
    nesMatrix A s *ᵥ z = A *ᵥ fun j => (Aᵀ *ᵥ z) j / s j ^ 2 := by
  unfold nesMatrix
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext j
  rw [mulVec_diagonal]
  ring

/-- `zᵀ(AS⁻²Aᵀ)z = ∑ⱼ (Aᵀz)ⱼ²/sⱼ²`. -/
theorem dotProduct_nesMatrix_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (s : Fin n → ℝ)
    (z : Fin m → ℝ) :
    z ⬝ᵥ (nesMatrix A s *ᵥ z) = ∑ j, (Aᵀ *ᵥ z) j ^ 2 / s j ^ 2 := by
  rw [nesMatrix_mulVec, dotProduct_comm, mulVec_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The NES matrix `AS⁻²Aᵀ` is invertible when `rank A = m` and `s > 0`. -/
theorem nesMatrix_isUnit {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) {s : Fin n → ℝ}
    (hs : EntrywisePos s) : IsUnit (nesMatrix A s) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro z w hzw
  have h0 : nesMatrix A s *ᵥ (z - w) = 0 := by rw [mulVec_sub, hzw, sub_self]
  have hq : ∑ j, (Aᵀ *ᵥ (z - w)) j ^ 2 / s j ^ 2 = 0 := by
    rw [← dotProduct_nesMatrix_mulVec, h0, dotProduct_zero]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    div_nonneg (sq_nonneg ((Aᵀ *ᵥ (z - w)) j)) (sq_nonneg (s j))).1 hq
  have hAt : Aᵀ *ᵥ (z - w) = 0 := by
    funext j
    have hj := hterm j (Finset.mem_univ j)
    have hsj : s j ^ 2 ≠ 0 := pow_ne_zero 2 (hs j).ne'
    rw [div_eq_zero_iff] at hj
    rcases hj with hj | hj
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hj
    · exact absurd hj hsj
  exact sub_eq_zero.1 (transpose_mulVec_eq_zero hA hAt)

theorem nesMatrix_mul_inv {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) {s : Fin n → ℝ}
    (hs : EntrywisePos s) : nesMatrix A s * (nesMatrix A s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (nesMatrix_isUnit hA hs))

theorem nesMatrix_inv_mul {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) {s : Fin n → ℝ}
    (hs : EntrywisePos s) : (nesMatrix A s)⁻¹ * nesMatrix A s = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (nesMatrix_isUnit hA hs))

/-! ## The Newton step -/

section Newton

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {μ : ℝ} {s : Fin n → ℝ}

/-- `Δy` solves the NES. -/
theorem nes_newtonDy (hA : A.rank = m) (hs : EntrywisePos s) :
    nesMatrix A s *ᵥ newtonDy A b μ s = (1 / μ) • rp A b μ s := by
  unfold newtonDy
  rw [mulVec_smul, mulVec_mulVec, nesMatrix_mul_inv hA hs, one_mulVec]

/-- `Δy` is the only solution of the NES. -/
theorem nes_iff (hA : A.rank = m) (hs : EntrywisePos s) (dy : Fin m → ℝ) :
    nesMatrix A s *ᵥ dy = (1 / μ) • rp A b μ s ↔ dy = newtonDy A b μ s := by
  constructor
  · intro h
    have hu := nesMatrix_isUnit hA hs
    rw [← Matrix.mulVec_injective_iff_isUnit] at hu
    exact hu (h.trans (nes_newtonDy hA hs).symm)
  · rintro rfl
    exact nes_newtonDy hA hs

theorem newtonDs_eq : newtonDs A b μ s = -(Aᵀ *ᵥ newtonDy A b μ s) := rfl

theorem dual_direction : Aᵀ *ᵥ newtonDy A b μ s + newtonDs A b μ s = 0 := by
  rw [newtonDs, add_neg_cancel]

theorem scaledStep_apply (j : Fin n) : scaledStep A b μ s j = newtonDs A b μ s j / s j := rfl

theorem xOf_apply (j : Fin n) :
    xOf A b μ s j = μ / s j * (1 - scaledStep A b μ s j) := rfl

/-- `A(S⁻²Δs) = −(1/µ) r_p`, from the NES. -/
theorem A_mulVec_ds_div_sq (hA : A.rank = m) (hs : EntrywisePos s) :
    (A *ᵥ fun j => newtonDs A b μ s j / s j ^ 2) = -((1 / μ) • rp A b μ s) := by
  rw [← nes_newtonDy hA hs, nesMatrix_mulVec, ← mulVec_neg]
  congr 1
  funext j
  simp only [newtonDs, Pi.neg_apply]
  ring

/-- `x(s, µ)` of (6.5) satisfies `Ax = b`. -/
theorem A_mulVec_xOf (hA : A.rank = m) (hμ : μ ≠ 0) (hs : EntrywisePos s) :
    A *ᵥ xOf A b μ s = b := by
  have hx : xOf A b μ s =
      μ • (fun j => (s j)⁻¹) - μ • (fun j => newtonDs A b μ s j / s j ^ 2) := by
    funext j
    have hsj : s j ≠ 0 := (hs j).ne'
    simp only [xOf, scaledStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hx, mulVec_sub, mulVec_smul, mulVec_smul, A_mulVec_ds_div_sq hA hs, rp]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  field_simp
  ring

/-- RTV (6.2): `µs⁻¹Δs = µe − sx(s, µ)`. -/
theorem six_two (hs : EntrywisePos s) (j : Fin n) :
    μ * scaledStep A b μ s j = μ - s j * xOf A b μ s j := by
  have hsj : s j ≠ 0 := (hs j).ne'
  simp only [xOf]
  field_simp
  ring

/-- `Δsᵀd = 0` for every `d` with `Ad = 0`. -/
theorem newtonDs_dot_ker {d : Fin n → ℝ} (hd : A *ᵥ d = 0) : newtonDs A b μ s ⬝ᵥ d = 0 := by
  rw [newtonDs, neg_dotProduct, dotProduct_comm, ← mulVec_dotProduct, hd, zero_dotProduct,
    neg_zero]

/-- Pythagoras behind (6.3): for `Ax = b`,
`‖µe − sx‖² = ‖µe − sx(s, µ)‖² + ‖s(x − x(s, µ))‖²`. -/
theorem pythagoras (hA : A.rank = m) (hμ : μ ≠ 0) (hs : EntrywisePos s) {x : Fin n → ℝ}
    (hx : A *ᵥ x = b) :
    ∑ j, (μ - s j * x j) ^ 2 =
      ∑ j, (μ - s j * xOf A b μ s j) ^ 2 + ∑ j, (s j * (x j - xOf A b μ s j)) ^ 2 := by
  have hd : A *ᵥ (x - xOf A b μ s) = 0 := by
    rw [mulVec_sub, hx, A_mulVec_xOf hA hμ hs, sub_self]
  have horth := newtonDs_dot_ker (b := b) (μ := μ) (s := s) hd
  have hcross : ∑ j, (μ - s j * xOf A b μ s j) * (s j * (x j - xOf A b μ s j)) = 0 := by
    have : ∀ j, (μ - s j * xOf A b μ s j) * (s j * (x j - xOf A b μ s j)) =
        μ * (newtonDs A b μ s j * (x - xOf A b μ s) j) := by
      intro j
      rw [← six_two hs j, scaledStep_apply, Pi.sub_apply]
      have hsj : s j ≠ 0 := (hs j).ne'
      field_simp
    simp_rw [this, ← Finset.mul_sum]
    rw [show ∑ j, newtonDs A b μ s j * (x - xOf A b μ s) j =
      newtonDs A b μ s ⬝ᵥ (x - xOf A b μ s) from rfl, horth, mul_zero]
  have hsplit : ∀ j, (μ - s j * x j) ^ 2 = (μ - s j * xOf A b μ s j) ^ 2 +
      (s j * (x j - xOf A b μ s j)) ^ 2 -
      2 * ((μ - s j * xOf A b μ s j) * (s j * (x j - xOf A b μ s j))) := fun j => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  ring

/-- `‖µe − sx(s, µ)‖ = µ δ(s, µ)`. -/
theorem norm2_center_residual (hμ : 0 < μ) (hs : EntrywisePos s) :
    norm2 (fun j => μ - s j * xOf A b μ s j) = μ * proximity A b μ s := by
  have : (fun j => μ - s j * xOf A b μ s j) = fun j => μ * scaledStep A b μ s j := by
    funext j; rw [six_two hs j]
  rw [this, norm2_const_mul, abs_of_pos hμ, proximity]

theorem bddBelow_image_of_nonneg {g : (Fin n → ℝ) → ℝ} (hg : ∀ x, 0 ≤ g x)
    (S : Set (Fin n → ℝ)) : BddBelow (g '' S) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hg y⟩

/-- `(1/µ)‖µe − sx‖` bounds `proximityInf` from above, for each `Ax = b`. -/
theorem proximityInf_le {s' : Fin n → ℝ} {μ' : ℝ} (hμ' : 0 < μ') {x : Fin n → ℝ}
    (hx : A *ᵥ x = b) :
    proximityInf A b μ' s' ≤ (1 / μ') * norm2 (fun j => μ' - s' j * x j) := by
  unfold proximityInf
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact csInf_le (bddBelow_image_of_nonneg (fun _ => norm2_nonneg _) _) ⟨x, hx, rfl⟩

theorem proximityInf_nonneg {s' : Fin n → ℝ} {μ' : ℝ} (hμ' : 0 < μ')
    (hne : ∃ x : Fin n → ℝ, A *ᵥ x = b) : 0 ≤ proximityInf A b μ' s' := by
  unfold proximityInf
  apply mul_nonneg (by positivity)
  obtain ⟨x, hx⟩ := hne
  refine le_csInf (Set.Nonempty.image _ ⟨x, hx⟩) ?_
  rintro _ ⟨y, _, rfl⟩
  exact norm2_nonneg _

/-- `x(s, µ)` minimizes `‖µe − sx‖` over `Ax = b`. -/
theorem norm2_center_le (hA : A.rank = m) (hμ : μ ≠ 0) (hs : EntrywisePos s) {x : Fin n → ℝ}
    (hx : A *ᵥ x = b) :
    norm2 (fun j => μ - s j * xOf A b μ s j) ≤ norm2 (fun j => μ - s j * x j) := by
  apply norm2_le_norm2
  rw [pythagoras hA hμ hs hx]
  exact le_add_of_nonneg_right (sum_sq_nonneg fun j => s j * (x j - xOf A b μ s j))

/-- RTV (6.8): `δ(s, µ) = (1/µ) min {‖µe − sx‖ : Ax = b}`. -/
theorem proximity_eq_proximityInf (hA : A.rank = m) (hμ : 0 < μ) (hs : EntrywisePos s) :
    proximity A b μ s = proximityInf A b μ s := by
  have hinf : sInf ((fun x : Fin n → ℝ => norm2 (fun j => μ - s j * x j)) '' {x | A *ᵥ x = b}) =
      μ * proximity A b μ s := by
    rw [← norm2_center_residual hμ hs]
    apply le_antisymm
    · exact csInf_le (bddBelow_image_of_nonneg (fun _ => norm2_nonneg _) _)
        ⟨xOf A b μ s, A_mulVec_xOf hA hμ.ne' hs, rfl⟩
    · refine le_csInf (Set.Nonempty.image _ ⟨xOf A b μ s, A_mulVec_xOf hA hμ.ne' hs⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact norm2_center_le hA hμ.ne' hs hx
  unfold proximityInf
  rw [hinf, one_div, inv_mul_cancel_left₀ hμ.ne']

end Newton

end

end QCertBench.CENTRALPATH
