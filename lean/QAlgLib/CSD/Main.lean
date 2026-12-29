import QAlgLib.CSD.General

/-!
# CSD: main theorem

`statement : Statement` (`QAlgLib.CSD.Statement`):
* `theoremOne`: TT23 (arXiv:2302.14324v2) Theorem 1 over `Fin d`, from `csd_general` with the
  unitaries made square by the order-preserving splits `split3`;
* `equalBlocks`: the equal-blocks form, from `csd_general` at `R₁ = R₂ = C₁ = C₂ = ι`. The sizes
  give `a = b` and `m = e`; with `θ = π/2` on the `a`-part, `arccos C_j` on the `k`-part and `0` on
  the `m`-part, Eq. (1) is `(C S; S −C)` (`sin(arccos C_j) = √(1 − C_j²) = S_j`); `W_j` is
  renamed `W_j†` (the block's local derivation, issue USYN-3);
* `tanTheorem32`: Tan25 (arXiv:2509.25702v1) Theorem 3.2, `equalBlocks` at
  `ι = Fin 2^{n−1}` with `U` read in the blocks of `halves`.
-/

namespace QAlgLib.CSD

open Matrix Real

noncomputable section

/-- The blocks of a unitary over `Fin d` form a unitary on `(Fin r₁ ⊕ Fin r₂) × (Fin c₁ ⊕ Fin c₂)`. -/
lemma isUnitaryR_submatrix {d : ℕ} {ρ κ : Type*} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
    [DecidableEq κ] {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (f : ρ ≃ Fin d) (g : κ ≃ Fin d) : IsUnitaryR (U.submatrix f g) := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  constructor
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hU, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hU', submatrix_one_equiv]

/-- **TT23 Theorem 1** (the claim `TheoremOne`). -/
theorem theoremOne : TheoremOne := by
  intro d r₁ r₂ c₁ c₂ hr hc U hU
  obtain ⟨a, b, k, m, e, C, S, V₁, V₂, W₁, W₂, hC, hS, hCS, hV₁, hV₂, hW₁, hW₂, hEq⟩ :=
    csd_general _ (isUnitaryR_submatrix hU (split2 hr) (split2 hc))
  have c₁' := hV₁.card_eq
  have c₂' := hV₂.card_eq
  have c₃' := hW₁.card_eq
  have c₄' := hW₂.card_eq
  simp only [Fintype.card_sum, Fintype.card_fin] at c₁' c₂' c₃' c₄'
  have h₁ : a + (k + m) = r₁ := c₁'.symm
  have h₂ : b + (k + e) = r₂ := c₂'.symm
  have h₃ : b + (k + m) = c₁ := c₃'.symm
  have h₄ : a + (k + e) = c₂ := c₄'.symm
  refine ⟨V₁.submatrix id (split3 h₁), (hV₁.submatrix_right _).mem_unitaryGroup,
    V₂.submatrix id (split3 h₂), (hV₂.submatrix_right _).mem_unitaryGroup,
    W₁.submatrix id (split3 h₃), (hW₁.submatrix_right _).mem_unitaryGroup,
    W₂.submatrix id (split3 h₄), (hW₂.submatrix_right _).mem_unitaryGroup,
    a, b, k, m, e, h₁, h₂, h₃, h₄, C, S, hC, hS, hCS, ?_⟩
  have hX : fromBlocks (V₁.submatrix id (split3 h₁)) 0 0 (V₂.submatrix id (split3 h₂)) =
      (fromBlocks V₁ 0 0 V₂).submatrix id (Equiv.sumCongr (split3 h₁) (split3 h₂)) := by
    ext (i|i) (j|j) <;> simp
  have hY : fromBlocks (W₁.submatrix id (split3 h₃)) 0 0 (W₂.submatrix id (split3 h₄)) =
      (fromBlocks W₁ 0 0 W₂).submatrix id (Equiv.sumCongr (split3 h₃) (split3 h₄)) := by
    ext (i|i) (j|j) <;> simp
  rw [hEq, ← submatrix_map, hX, hY,
    show (Sum.map ⇑(split3 h₁) ⇑(split3 h₂)) = ⇑(Equiv.sumCongr (split3 h₁) (split3 h₂)) from rfl,
    show (Sum.map ⇑(split3 h₃) ⇑(split3 h₄)) = ⇑(Equiv.sumCongr (split3 h₃) (split3 h₄)) from rfl,
    triple_submatrix]

/-- **The equal-blocks form** (the claim `EqualBlocks`). -/
theorem equalBlocks : EqualBlocks := by
  intro ι _ _ U hU
  have hUu : IsUnitaryR U := by
    rw [IsUnitaryR, ← star_eq_conjTranspose]
    exact ⟨Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU⟩
  obtain ⟨a, b, k, m, e, C, S, V₁, V₂, W₁, W₂, hC, hS, hCS, hV₁, hV₂, hW₁, hW₂, hEq⟩ :=
    csd_general U hUu
  have c₁' := hV₁.card_eq
  have c₂' := hV₂.card_eq
  have c₃' := hW₁.card_eq
  have c₄' := hW₂.card_eq
  simp only [Fintype.card_sum, Fintype.card_fin] at c₁' c₂' c₃' c₄'
  have hab : b = a := by omega
  subst b
  have hme : e = m := by omega
  subst e
  -- Tan's angles
  let θ : Fin a ⊕ Fin k ⊕ Fin m → ℝ :=
    Sum.elim (fun _ => π / 2) (Sum.elim (fun j => arccos (C j)) fun _ => 0)
  have hcos : ∀ j, cos (arccos (C j)) = C j := fun j =>
    cos_arccos (by linarith [(hC j).1]) (hC j).2.le
  have hsin : ∀ j, sin (arccos (C j)) = S j := fun j => by
    rw [sin_arccos]
    have h : 1 - C j ^ 2 = S j ^ 2 := by linarith [hCS j]
    rw [h, sqrt_sq (hS j).1.le]
  have hθ : ∀ x, 0 ≤ θ x ∧ θ x ≤ π / 2 := by
    rintro (i|j|l)
    · simp [θ]
      positivity
    · exact ⟨arccos_nonneg _, arccos_le_pi_div_two.mpr (hC j).1.le⟩
    · simp [θ]
      positivity
  have hD : (csdForm (Fin a) (Fin a) (Fin m) (Fin m) C S).map (fun x : ℝ => (x : ℂ)) =
      cosSinForm θ := by
    rw [csdForm_map]
    ext ((i|j|l)|(i|j|l)) ((i'|j'|l')|(i'|j'|l')) <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, cosSinForm, blk3, θ, diagonal_apply,
        one_apply, hcos, hsin] <;>
      split_ifs <;> simp
  rw [hD] at hEq
  -- square unitaries over `ι`
  let φ : Fin a ⊕ Fin k ⊕ Fin m ≃ ι :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine ⟨V₁.submatrix id φ.symm, (hV₁.submatrix_right _).mem_unitaryGroup,
    V₂.submatrix id φ.symm, (hV₂.submatrix_right _).mem_unitaryGroup,
    (W₁.submatrix id φ.symm)ᴴ, (hW₁.submatrix_right _).conjTranspose.mem_unitaryGroup,
    (W₂.submatrix id φ.symm)ᴴ, (hW₂.submatrix_right _).conjTranspose.mem_unitaryGroup,
    θ ∘ φ.symm, fun x => hθ _, ?_⟩
  have hX : ∀ (X₁ X₂ : Matrix ι (Fin a ⊕ Fin k ⊕ Fin m) ℂ),
      fromBlocks (X₁.submatrix id φ.symm) 0 0 (X₂.submatrix id φ.symm) =
        (fromBlocks X₁ 0 0 X₂).submatrix id (Equiv.sumCongr φ.symm φ.symm) := by
    intro X₁ X₂
    ext (i|i) (j|j) <;> simp
  have hM : cosSinForm (θ ∘ φ.symm) =
      (cosSinForm θ).submatrix (Equiv.sumCongr φ.symm φ.symm) (Equiv.sumCongr φ.symm φ.symm) := by
    ext (i|i) (j|j) <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, cosSinForm, diagonal_apply]
  have hW : fromBlocks (W₁.submatrix id φ.symm)ᴴ 0 0 (W₂.submatrix id φ.symm)ᴴ =
      (fromBlocks (W₁.submatrix id φ.symm) 0 0 (W₂.submatrix id φ.symm))ᴴ := by
    simp [fromBlocks_conjTranspose]
  rw [hW, hX, hX, hM, triple_submatrix]
  exact hEq

/-- **Tan25 Theorem 3.2** (the claim `TanTheorem32`). -/
theorem tanTheorem32 : TanTheorem32 := by
  intro n hn U hU
  have hU' : U.submatrix (halves n hn) (halves n hn) ∈
      unitaryGroup (Fin (2 ^ (n - 1)) ⊕ Fin (2 ^ (n - 1))) ℂ :=
    (isUnitaryR_submatrix hU (halves n hn) (halves n hn)).mem_unitaryGroup
  exact equalBlocks (Fin (2 ^ (n - 1))) _ hU'

/-- **The statement of item `CSD`**: TT23 Theorem 1, the equal-blocks form, and Tan25
Theorem 3.2. -/
theorem statement : Statement :=
  ⟨theoremOne, equalBlocks, tanTheorem32⟩

end

end QAlgLib.CSD
