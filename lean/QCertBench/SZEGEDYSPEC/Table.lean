import QCertBench.SZEGEDYSPEC.Rows

/-!
# SZEGEDYSPEC: the table of Theorem 1 as subspace equalities, and completeness

* `eigOn_one`: row 1, `eigOn 1 = A ∩ B` (Lemma 8, with the converse by the relations).
* `eigOn_row`, `eigOn_row2`, `eigOn_row3`: rows 2 and 3.
* `eigOn_neg_one`, `eigOn_neg_one_perp`: row 4, `eigOn (−1) = {(a, b)~ : (a, b) ∈ S₀}
  = (A ∩ B^⊥) ⊔ (A^⊥ ∩ B)`.
* `leftPart_mem`, `rightPart_mem`: row 4's parenthetical.
* `eigenvalue_shape`: an eigenvalue `z ∉ {1, −1}` of `μ` is `2λ² − 1 ∓ 2iλ√(1 − λ²)` with
  `λ ∈ (0, 1)`, from `‖Rp‖² = ((z + 1)²/(4z))‖p‖²` for `p = Cy`.
* `noOther`: no other eigenvalues on `A + B` (Sze04 p. 24; reading choice R11).
* `eigenspace_le_sup`, `walkOp_idle`: Definition 3 and the sentence after it.
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {v : ι → H} {w : κ → H}

theorem mem_eigOn {z : ℂ} {y : H} :
    y ∈ eigOn v w z ↔ walkOp v w y = z • y ∧ y ∈ spanOf v ⊔ spanOf w := by
  rw [eigOn, Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  rfl

/-- `μ` is the identity on the idle subspace `A^⊥ ∩ B^⊥` (Definition 3). -/
theorem walkOp_idle (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {x : H}
    (hx : x ∈ (spanOf v)ᗮ ⊓ (spanOf w)ᗮ) : walkOp v w x = x := by
  rw [walkOp_eq, proj_of_mem_orthogonal hv hx.1, proj_of_mem_orthogonal hw hx.2, map_zero]
  simp

/-- An eigenvector of `μ` for an eigenvalue `≠ 1` lies in `A + B`. -/
theorem eigenspace_le_sup (z : ℂ) (hz : z ≠ 1) :
    Module.End.eigenspace ((walkOp v w : H →L[ℂ] H) : H →ₗ[ℂ] H) z ≤ spanOf v ⊔ spanOf w := by
  intro y hy
  rw [Module.End.mem_eigenspace_iff] at hy
  change walkOp v w y = z • y at hy
  have e1 : (z - 1) • y =
      (4 : ℂ) • proj w (proj v y) - (2 : ℂ) • proj w y - (2 : ℂ) • proj v y := by
    rw [sub_smul, one_smul, ← hy, walkOp_eq]
    abel
  have hmem : (z - 1) • y ∈ spanOf v ⊔ spanOf w := by
    rw [e1]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (proj_mem w _))
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (proj_mem w _))
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (proj_mem v _))
  have h := Submodule.smul_mem _ (z - 1)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hz), one_smul] at h

/-- `x ∈ A ⊔ B` with `Cx = 0` and `Rx = 0` is `0`. -/
theorem eq_zero_of_proj (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {x : H}
    (hx : x ∈ spanOf v ⊔ spanOf w) (hC : proj v x = 0) (hR : proj w x = 0) : x = 0 := by
  have h : x ∈ (spanOf v ⊔ spanOf w)ᗮ := by
    rw [← Submodule.inf_orthogonal]
    exact ⟨(proj_eq_zero_iff hv).1 hC, (proj_eq_zero_iff hw).1 hR⟩
  have := (Submodule.inf_orthogonal_eq_bot (spanOf v ⊔ spanOf w)).le ⟨hx, h⟩
  exact (Submodule.mem_bot ℂ).1 this

/-- **Row 1**: the eigenvectors of `μ` in `A + B` with eigenvalue `1` are `A ∩ B`. -/
theorem eigOn_one (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    eigOn v w 1 = spanOf v ⊓ spanOf w := by
  ext y
  rw [mem_eigOn, one_smul, Submodule.mem_inf]
  constructor
  · rintro ⟨hy, hyAB⟩
    have h1 : refl (proj v) y = refl (proj w) y := by
      have h := congrArg (refl (proj w)) hy
      change refl (proj w) (refl (proj w) (refl (proj v) y)) = refl (proj w) y at h
      rwa [refl_refl hw] at h
    have hCR : proj v y = proj w y := by
      rw [refl_proj_eq, refl_proj_eq, sub_left_inj] at h1
      exact smul_right_injective H two_ne_zero h1
    have hd : y - proj v y = 0 := by
      refine eq_zero_of_proj hv hw ?_ ?_ ?_
      · exact Submodule.sub_mem _ hyAB (Submodule.mem_sup_left (proj_mem v y))
      · rw [map_sub, proj_proj hv, sub_self]
      · rw [map_sub, hCR, proj_proj hw, sub_self]
    have hy' : y = proj v y := sub_eq_zero.1 hd
    refine ⟨hy' ▸ proj_mem v y, ?_⟩
    rw [hy', hCR]
    exact proj_mem w y
  · rintro ⟨hA, hB⟩
    refine ⟨?_, Submodule.mem_sup_left hA⟩
    rw [walkOp_eq, proj_of_mem hv hA, proj_of_mem hw hB]
    module

variable [DecidableEq ι] [DecidableEq κ]

/-- **Rows 2 and 3**, for any root `β` of `β² + 2λβ + 1` with `1 + βλ ≠ 0` and `β ≠ 0`. -/
theorem eigOn_row (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} {β : ℂ}
    (hβ : β ^ 2 + 2 * l * β + 1 = 0) (h1 : 1 + β * l ≠ 0) (hβ0 : β ≠ 0)
    (τ : (ι ⊕ κ → ℂ) →ₗ[ℂ] H) (hτ : ∀ c, τ c = tildeA v w c + β • tildeB v w c) :
    eigOn v w (-(1 + 2 * β * l)) = (eigM v w l).map τ := by
  ext y
  rw [mem_eigOn, Submodule.mem_map]
  constructor
  · rintro ⟨hy, -⟩
    obtain ⟨c, hc, rfl⟩ := reverse_row hv hw hβ h1 hβ0 hy
    exact ⟨c, hc, hτ c⟩
  · rintro ⟨c, hc, rfl⟩
    rw [hτ]
    exact ⟨walk_tilde hv hw hc (by rw [hβ, mul_zero]), tildeA_add_mem v w β c⟩

theorem one_add_ne_zero {l s : ℝ} (hl : l ^ 2 < 1) (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    1 + (-(l : ℂ) + σ * s) * l ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rcases hσ with rfl | rfl <;> simp at h' <;> nlinarith

theorem beta_ne_zero {l s : ℝ} (hl : 0 < l) (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    -(l : ℂ) + σ * s ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rcases hσ with rfl | rfl <;> simp at h' <;> linarith

/-- **Row 2.** -/
theorem eigOn_row2 (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) : eigOn v w (eigRow2 l) = (eigM v w l).map (tauPlus v w l) := by
  have hl2 : l ^ 2 < 1 := by nlinarith
  obtain ⟨hβ, hz⟩ := beta_plus hl2.le
  rw [← hz]
  refine eigOn_row hv hw hβ ?_ ?_ _ (tauPlus_eq v w l)
  · simpa using one_add_ne_zero (s := Real.sqrt (1 - l ^ 2)) hl2 Complex.I (Or.inl rfl)
  · simpa using beta_ne_zero (s := Real.sqrt (1 - l ^ 2)) hl0 Complex.I (Or.inl rfl)

/-- **Row 3.** -/
theorem eigOn_row3 (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l : ℝ} (hl0 : 0 < l)
    (hl1 : l < 1) : eigOn v w (eigRow3 l) = (eigM v w l).map (tauMinus v w l) := by
  have hl2 : l ^ 2 < 1 := by nlinarith
  obtain ⟨hβ, hz⟩ := beta_minus hl2.le
  rw [← hz]
  refine eigOn_row hv hw hβ ?_ ?_ _ (tauMinus_eq v w l)
  · have := one_add_ne_zero (s := Real.sqrt (1 - l ^ 2)) hl2 (-Complex.I) (Or.inr rfl)
    simpa [sub_eq_add_neg] using this
  · have := beta_ne_zero (s := Real.sqrt (1 - l ^ 2)) hl0 (-Complex.I) (Or.inr rfl)
    simpa [sub_eq_add_neg] using this

omit [DecidableEq ι] [DecidableEq κ] in
/-- For `μy = −y`: `y = Cy + Ry`, with `R(Cy) = 0` and `C(Ry) = 0`. -/
theorem neg_one_split (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {y : H}
    (hy : walkOp v w y = (-1 : ℂ) • y) :
    y = proj v y + proj w y ∧ proj w (proj v y) = 0 ∧ proj v (proj w y) = 0 := by
  have h1 : refl (proj v) y = -refl (proj w) y := by
    have h := congrArg (refl (proj w)) hy
    change refl (proj w) (refl (proj w) (refl (proj v) y)) = refl (proj w) ((-1 : ℂ) • y) at h
    rw [refl_refl hw, neg_one_smul, map_neg] at h
    exact h
  have hsum : y = proj v y + proj w y := by
    rw [refl_proj_eq, refl_proj_eq] at h1
    have h2 : (2 : ℂ) • y = (2 : ℂ) • (proj v y + proj w y) := by
      linear_combination (norm := module) -h1
    exact smul_right_injective H two_ne_zero h2
  refine ⟨hsum, ?_, ?_⟩
  · have h := congrArg (proj w) hsum
    rw [map_add, proj_proj hw] at h
    linear_combination (norm := module) -h
  · have h := congrArg (proj v) hsum
    rw [map_add, proj_proj hv] at h
    linear_combination (norm := module) -h

omit [DecidableEq ι] [DecidableEq κ] in
theorem tilde_eq_add (c : ι ⊕ κ → ℂ) : tilde v w c = tildeA v w c + (1 : ℂ) • tildeB v w c := by
  rw [tilde_apply, one_smul]

/-- **Row 4**: the eigenvectors of `μ` in `A + B` with eigenvalue `−1` are the `(a, b)~`,
`(a, b) ∈ S₀`. -/
theorem eigOn_neg_one (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    eigOn v w (-1) = (eigM v w 0).map (tilde v w) := by
  ext y
  rw [mem_eigOn, Submodule.mem_map]
  constructor
  · rintro ⟨hy, -⟩
    obtain ⟨hsum, hRp, hCq⟩ := neg_one_split hv hw hy
    obtain ⟨c, hc, hA, hB⟩ := exists_eigM hv hw (z := 0) (proj_mem v y) (proj_mem w y)
      (by rw [hCq, zero_smul]) (by rw [hRp, zero_smul])
    exact ⟨c, hc, by rw [tilde_apply, hA, hB, ← hsum]⟩
  · rintro ⟨c, hc, rfl⟩
    rw [tilde_eq_add]
    have h := walk_tilde hv hw (β := 1) hc (by ring)
    refine ⟨by rw [h]; congr 1; ring, tildeA_add_mem v w 1 c⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Row 4, in MNRS's form**: the `−1` part of `A + B` is `(A ∩ B^⊥) ⊔ (A^⊥ ∩ B)`. -/
theorem eigOn_neg_one_perp (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    eigOn v w (-1) = (spanOf v ⊓ (spanOf w)ᗮ) ⊔ ((spanOf v)ᗮ ⊓ spanOf w) := by
  apply le_antisymm
  · intro y hy
    rw [mem_eigOn] at hy
    obtain ⟨hsum, hRp, hCq⟩ := neg_one_split hv hw hy.1
    rw [hsum]
    exact Submodule.add_mem_sup ⟨proj_mem v y, (proj_eq_zero_iff hw).1 hRp⟩
      ⟨(proj_eq_zero_iff hv).1 hCq, proj_mem w y⟩
  · refine sup_le ?_ ?_
    · rintro x ⟨hA, hB⟩
      refine mem_eigOn.2 ⟨?_, Submodule.mem_sup_left hA⟩
      rw [walkOp_eq, proj_of_mem hv hA, proj_of_mem_orthogonal hw hB]
      simp only [smul_zero, zero_sub]
      module
    · rintro x ⟨hA, hB⟩
      refine mem_eigOn.2 ⟨?_, Submodule.mem_sup_right hB⟩
      rw [walkOp_eq, proj_of_mem_orthogonal hv hA, proj_of_mem hw hB]
      simp only [map_zero, smul_zero, zero_sub]
      module

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeA_leftPart (c : ι ⊕ κ → ℂ) : tildeA v w (leftPart c) = tildeA v w c := by
  simp [tildeA_apply, leftPart]

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeB_leftPart (c : ι ⊕ κ → ℂ) : tildeB v w (leftPart c) = 0 := by
  simp [tildeB_apply, leftPart]

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeA_rightPart (c : ι ⊕ κ → ℂ) : tildeA v w (rightPart c) = 0 := by
  simp [tildeA_apply, rightPart]

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeB_rightPart (c : ι ⊕ κ → ℂ) : tildeB v w (rightPart c) = tildeB v w c := by
  simp [tildeB_apply, rightPart]

/-- **Row 4's parenthetical**: `(a, b) ∈ S₀` implies `(a, 0), (0, b) ∈ S₀`. -/
theorem parts_mem (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {c : ι ⊕ κ → ℂ}
    (hc : c ∈ eigM v w 0) : leftPart c ∈ eigM v w 0 ∧ rightPart c ∈ eigM v w 0 := by
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc
  rw [zero_smul] at h1 h2
  refine ⟨(mem_eigM_iff hv hw).2 ⟨?_, ?_⟩, (mem_eigM_iff hv hw).2 ⟨?_, ?_⟩⟩
  · rw [tildeB_leftPart, map_zero, zero_smul]
  · rw [tildeA_leftPart, h2, zero_smul]
  · rw [tildeB_rightPart, h1, zero_smul]
  · rw [tildeA_rightPart, map_zero, zero_smul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The shape of an eigenvalue** `z ∉ {1, −1}` of `μ`. -/
theorem eigenvalue_shape (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ} {y : H}
    (hy0 : y ≠ 0) (hy : walkOp v w y = z • y) (hz1 : z ≠ 1) (hzm : z ≠ -1) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ (z = eigRow2 l ∨ z = eigRow3 l) := by
  obtain ⟨e1, e2, e3⟩ := relations hv hw hy
  set p := proj v y with hp
  set q := proj w y with hq
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hy0
    have h := congrArg (refl (proj w)) hy
    change refl (proj w) (refl (proj w) (refl (proj v) y)) = refl (proj w) ((0 : ℂ) • y) at h
    rw [refl_refl hw, zero_smul, map_zero] at h
    have h' := congrArg (refl (proj v)) h
    rwa [refl_refl hv, map_zero] at h'
  have hz1' : z + 1 ≠ 0 := fun h => hzm (by linear_combination h)
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hy0
    have hq0 : q = 0 := by
      have h : (z + 1) • q = 0 := by rw [← e2, hp0, map_zero, smul_zero]
      exact (smul_eq_zero.1 h).resolve_left hz1'
    have h : (z - 1) • y = 0 := by rw [e1, hp0, hq0]; simp
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hz1)
  have hRp : proj w p = ((z + 1) / 2) • q := by
    have h := congrArg (fun x => (2 : ℂ)⁻¹ • x) e2
    simp only [smul_smul] at h
    rw [show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul] at h
    rw [h]
    congr 1
    ring
  have hCq : proj v q = ((z + 1) / (2 * z)) • p := by
    have h := congrArg (fun x => (2 * z)⁻¹ • x) e3
    simp only [smul_smul] at h
    rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero hz0), one_smul] at h
    rw [← h]
    congr 1
    field_simp
  have hCRp : proj v (proj w p) = ((z + 1) ^ 2 / (4 * z)) • p := by
    rw [hRp, map_smul, hCq, smul_smul]
    congr 1
    field_simp
    ring
  have hCp : proj v p = p := proj_proj hv y
  have hinner : ((z + 1) ^ 2 / (4 * z)) * ⟪p, p⟫_ℂ = ⟪proj w p, proj w p⟫_ℂ := by
    rw [← inner_smul_right, ← hCRp, ← inner_proj_left, hCp]
    conv_lhs => rw [← proj_proj hw p]
    rw [← inner_proj_left]
  -- the ratio `r = ‖Rp‖²/‖p‖²`
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  set r : ℝ := ‖proj w p‖ ^ 2 / ‖p‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hRle : ‖proj w p‖ ≤ ‖p‖ := by
    have h1 : ‖proj w p‖ ^ 2 ≤ ‖p‖ * ‖proj w p‖ := by
      have h2 : ⟪proj w p, proj w p⟫_ℂ = ⟪p, proj w p⟫_ℂ := by
        rw [inner_proj_left, proj_proj hw]
      have h3 : ‖proj w p‖ ^ 2 = RCLike.re ⟪proj w p, proj w p⟫_ℂ := norm_sq_eq_re_inner _
      rw [h3, h2]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (proj w p)]
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hRle 2
  have ht : (z + 1) ^ 2 / (4 * z) = (r : ℂ) := by
    have hpp : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hqq : ⟪proj w p, proj w p⟫_ℂ = ((‖proj w p‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hpp, hqq] at hinner
    have hne : ((‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]; positivity
    rw [hr, Complex.ofReal_div, ← hinner, mul_div_assoc, div_self hne, mul_one]
  have hquad : (z + 1) ^ 2 = 4 * r * z := by
    rw [← ht]
    field_simp
  -- `λ = √r`
  set l : ℝ := Real.sqrt r with hl
  have hl2 : l ^ 2 = r := Real.sq_sqrt hr0
  have hl0 : 0 ≤ l := Real.sqrt_nonneg r
  set s : ℝ := Real.sqrt (1 - l ^ 2) with hs
  have hs2 : (s : ℂ) ^ 2 = 1 - (r : ℂ) := by
    rw [hs, sqrt_sq_complex (by rw [hl2]; exact hr1), ← Complex.ofReal_pow, hl2]
  have hlC : (l : ℂ) ^ 2 = r := by rw [← Complex.ofReal_pow, hl2]
  have hprod : (z - eigRow2 l) * (z - eigRow3 l) = 0 := by
    rw [eigRow2, eigRow3, ← hs]
    linear_combination hquad + (-4 * z + 4 * (l : ℂ) ^ 2) * hlC +
      (-4 * (l : ℂ) ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq + (4 * (l : ℂ) ^ 2) * hs2
  have hl0' : l ≠ 0 := by
    intro h
    have : r = 0 := by rw [← hl2, h]; ring
    rw [this] at hquad
    apply hzm
    have : (z + 1) ^ 2 = 0 := by rw [hquad]; push_cast; ring
    linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hl1' : l ≠ 1 := by
    intro h
    have : r = 1 := by rw [← hl2, h]; ring
    rw [this] at hquad
    apply hz1
    push_cast at hquad
    have : (z - 1) ^ 2 = 0 := by linear_combination hquad
    linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hle1 : l ≤ 1 := by
    rw [hl, Real.sqrt_le_one]
    exact hr1
  refine ⟨l, lt_of_le_of_ne hl0 (Ne.symm hl0'), lt_of_le_of_ne hle1 hl1', ?_⟩
  rcases mul_eq_zero.1 hprod with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

/-- **No other eigenvalues on `A + B`.** -/
theorem noOther (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) : NoOther v w := by
  intro z hz
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  by_cases h1 : z = 1
  · exact Or.inl h1
  by_cases hm : z = -1
  · exact Or.inr (Or.inl hm)
  refine Or.inr (Or.inr ?_)
  obtain ⟨l, hl0, hl1, hzl⟩ := eigenvalue_shape hv hw hy0 (mem_eigOn.1 hy).1 h1 hm
  refine ⟨l, hl0, hl1, ?_, hzl⟩
  have hmem : y ∈ (eigM v w l).map (tauPlus v w l) ∨ y ∈ (eigM v w l).map (tauMinus v w l) := by
    rcases hzl with rfl | rfl
    · exact Or.inl (eigOn_row2 hv hw hl0 hl1 ▸ hy)
    · exact Or.inr (eigOn_row3 hv hw hl0 hl1 ▸ hy)
  have key : ∀ τ : (ι ⊕ κ → ℂ) →ₗ[ℂ] H, y ∈ (eigM v w l).map τ →
      Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) l := by
    intro τ hτ
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hτ
    have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (map_zero τ)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hc, hc0⟩
  rcases hmem with h | h
  · exact key _ h
  · exact key _ h

end QCertBench.SZEGEDYSPEC
