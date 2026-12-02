import QCertBench.SZEGEDYSPEC.Statement

/-!
# SZEGEDYSPEC: projections, coordinates and the discriminant in vector form

Sze04 §12 (pp. 20–22), with operators on the left (issue JROT-2).
* `proj_eq_sum`, `inner_proj`, `proj_of_mem`, `proj_eq_zero_iff`, `inner_proj_left`: `C` is the
  orthogonal projection onto `A` (Lemma 4, (25)–(26)).
* `refl_refl`, `walkOp_eq`: `ref_A` is an involution and `μ = 4RC − 2R − 2C + I`.
* `inner_tildeA`, `inner_tildeB`: the coordinates of `ã` and `b̃`.
* `discr_mulVec_inl`, `discr_mulVec_inr`: `(M(a, b))_i = ⟨v_i|b̃⟩`, `(M(a, b))_j = ⟨w_j|ã⟩` (the diagonal
  blocks of `M` vanish).
* `proj_tildeB`, `proj_tildeA`: Sze04 (31) and (30), corrected as in JROT-2: `C b̃ = (M(a, b))~_A` and
  `R ã = (M(a, b))~_B`.
* `mem_eigM_iff`: `(a, b) ∈ S_z` iff `C b̃ = z ã` and `R ã = z b̃` (Lemma 6 with (34)–(35)).
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section Proj

variable {ι : Type*} [Fintype ι] {u : ι → H}

theorem proj_eq_sum (u : ι → H) (x : H) : proj u x = ∑ i, ⟪u i, x⟫_ℂ • u i := by
  simp [proj]

theorem proj_mem (u : ι → H) (x : H) : proj u x ∈ spanOf u := by
  rw [proj_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem mem_spanOf_iff {x : H} : x ∈ spanOf u ↔ ∃ c : ι → ℂ, ∑ i, c i • u i = x :=
  Submodule.mem_span_range_iff_exists_fun ℂ

theorem inner_proj (hu : Orthonormal ℂ u) (j : ι) (x : H) : ⟪u j, proj u x⟫_ℂ = ⟪u j, x⟫_ℂ := by
  rw [proj_eq_sum]
  exact hu.inner_right_fintype _ j

theorem proj_of_mem (hu : Orthonormal ℂ u) {x : H} (hx : x ∈ spanOf u) : proj u x = x := by
  obtain ⟨c, rfl⟩ := mem_spanOf_iff.1 hx
  rw [proj_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hu.inner_right_fintype]

theorem proj_proj (hu : Orthonormal ℂ u) (x : H) : proj u (proj u x) = proj u x :=
  proj_of_mem hu (proj_mem u x)

theorem mem_orthogonal_iff {x : H} : x ∈ (spanOf u)ᗮ ↔ ∀ i, ⟪u i, x⟫_ℂ = 0 := by
  constructor
  · intro hx i
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
  · intro h
    rw [Submodule.mem_orthogonal]
    intro y hy
    obtain ⟨c, rfl⟩ := mem_spanOf_iff.1 hy
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, h, mul_zero]

theorem proj_eq_zero_iff (hu : Orthonormal ℂ u) {x : H} : proj u x = 0 ↔ x ∈ (spanOf u)ᗮ := by
  rw [mem_orthogonal_iff]
  constructor
  · intro h i
    rw [← inner_proj hu, h, inner_zero_right]
  · intro h
    rw [proj_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [h, zero_smul]

theorem proj_of_mem_orthogonal (hu : Orthonormal ℂ u) {x : H} (hx : x ∈ (spanOf u)ᗮ) :
    proj u x = 0 :=
  (proj_eq_zero_iff hu).2 hx

theorem inner_proj_left (u : ι → H) (x y : H) : ⟪proj u x, y⟫_ℂ = ⟪x, proj u y⟫_ℂ := by
  rw [proj_eq_sum, proj_eq_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem refl_proj_eq (u : ι → H) (x : H) : refl (proj u) x = (2 : ℂ) • proj u x - x := by
  simp [JORDANROT.refl]

theorem refl_refl (hu : Orthonormal ℂ u) (x : H) : refl (proj u) (refl (proj u) x) = x := by
  rw [refl_proj_eq, refl_proj_eq, map_sub, map_smul, proj_proj hu]
  module

end Proj

section Walk

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem walkOp_eq (v : ι → H) (w : κ → H) (y : H) :
    walkOp v w y = (4 : ℂ) • proj w (proj v y) - (2 : ℂ) • proj w y - (2 : ℂ) • proj v y + y := by
  change refl (proj w) (refl (proj v) y) = _
  rw [refl_proj_eq, refl_proj_eq, map_sub, map_smul]
  module

end Walk

section Discr

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {v : ι → H} {w : κ → H}

theorem tildeA_apply (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) :
    tildeA v w c = ∑ i, c (Sum.inl i) • v i := by
  simp [tildeA, Fintype.linearCombination_apply, Fintype.sum_sum_type]

theorem tildeB_apply (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) :
    tildeB v w c = ∑ j, c (Sum.inr j) • w j := by
  simp [tildeB, Fintype.linearCombination_apply, Fintype.sum_sum_type]

theorem tilde_apply (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) :
    tilde v w c = tildeA v w c + tildeB v w c := by
  rw [tildeA_apply, tildeB_apply]
  simp [tilde, Fintype.linearCombination_apply, Fintype.sum_sum_type]

theorem tildeA_mem (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) : tildeA v w c ∈ spanOf v :=
  mem_spanOf_iff.2 ⟨_, (tildeA_apply v w c).symm⟩

theorem tildeB_mem (v : ι → H) (w : κ → H) (c : ι ⊕ κ → ℂ) : tildeB v w c ∈ spanOf w :=
  mem_spanOf_iff.2 ⟨_, (tildeB_apply v w c).symm⟩

theorem inner_tildeA (hv : Orthonormal ℂ v) (i : ι) (c : ι ⊕ κ → ℂ) :
    ⟪v i, tildeA v w c⟫_ℂ = c (Sum.inl i) := by
  rw [tildeA_apply]
  exact hv.inner_right_fintype (fun i => c (Sum.inl i)) i

theorem inner_tildeB (hw : Orthonormal ℂ w) (j : κ) (c : ι ⊕ κ → ℂ) :
    ⟪w j, tildeB v w c⟫_ℂ = c (Sum.inr j) := by
  rw [tildeB_apply]
  exact hw.inner_right_fintype (fun j => c (Sum.inr j)) j

variable [DecidableEq ι] [DecidableEq κ]

theorem discr_mulVec_eq (c : ι ⊕ κ → ℂ) (k : ι ⊕ κ) :
    (discr v w *ᵥ c) k = ⟪Sum.elim v w k, tilde v w c⟫_ℂ - c k := by
  rw [discr, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  congr 1
  simp only [mulVec, dotProduct, Matrix.of_apply, tilde, Fintype.linearCombination_apply,
    inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem discr_mulVec_inl (hv : Orthonormal ℂ v) (c : ι ⊕ κ → ℂ) (i : ι) :
    (discr v w *ᵥ c) (Sum.inl i) = ⟪v i, tildeB v w c⟫_ℂ := by
  rw [discr_mulVec_eq, tilde_apply, Sum.elim_inl, inner_add_right, inner_tildeA hv]
  ring

theorem discr_mulVec_inr (hw : Orthonormal ℂ w) (c : ι ⊕ κ → ℂ) (j : κ) :
    (discr v w *ᵥ c) (Sum.inr j) = ⟪w j, tildeA v w c⟫_ℂ := by
  rw [discr_mulVec_eq, tilde_apply, Sum.elim_inr, inner_add_right, inner_tildeB hw]
  ring

/-- Sze04 (31), corrected (printed `b̃R`; JROT-2): `C b̃ = ((M(a, b))_v)~`. -/
theorem proj_tildeB (hv : Orthonormal ℂ v) (c : ι ⊕ κ → ℂ) :
    proj v (tildeB v w c) = tildeA v w (discr v w *ᵥ c) := by
  rw [proj_eq_sum, tildeA_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [discr_mulVec_inl hv]

/-- Sze04 (30), corrected (printed `ãC`; JROT-2): `R ã = ((M(a, b))_w)~`. -/
theorem proj_tildeA (hw : Orthonormal ℂ w) (c : ι ⊕ κ → ℂ) :
    proj w (tildeA v w c) = tildeB v w (discr v w *ᵥ c) := by
  rw [proj_eq_sum, tildeB_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [discr_mulVec_inr hw]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Sze04 (28): `C ã = ã`. -/
theorem proj_v_tildeA (hv : Orthonormal ℂ v) (c : ι ⊕ κ → ℂ) :
    proj v (tildeA v w c) = tildeA v w c :=
  proj_of_mem hv (tildeA_mem v w c)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Sze04 (29): `R b̃ = b̃`. -/
theorem proj_w_tildeB (hw : Orthonormal ℂ w) (c : ι ⊕ κ → ℂ) :
    proj w (tildeB v w c) = tildeB v w c :=
  proj_of_mem hw (tildeB_mem v w c)

omit [DecidableEq ι] [DecidableEq κ] in
theorem eq_zero_of_tilde (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {c : ι ⊕ κ → ℂ}
    (ha : tildeA v w c = 0) (hb : tildeB v w c = 0) : c = 0 := by
  funext k
  rcases k with i | j
  · rw [← inner_tildeA hv i c, ha, inner_zero_right]
    rfl
  · rw [← inner_tildeB hw j c, hb, inner_zero_right]
    rfl

/-- **`(a, b) ∈ S_z` in vector form** (Lemma 6 with (34)–(35)): `C b̃ = z ã` and `R ã = z b̃`. -/
theorem mem_eigM_iff (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ} {c : ι ⊕ κ → ℂ} :
    c ∈ eigM v w z ↔
      proj v (tildeB v w c) = z • tildeA v w c ∧ proj w (tildeA v w c) = z • tildeB v w c := by
  rw [eigM, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  constructor
  · intro h
    rw [proj_tildeB hv, proj_tildeA hw, h, map_smul, map_smul]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    funext k
    rcases k with i | j
    · rw [discr_mulVec_inl hv, ← inner_proj hv, h1, inner_smul_right, inner_tildeA hv]
      rfl
    · rw [discr_mulVec_inr hw, ← inner_proj hw, h2, inner_smul_right, inner_tildeB hw]
      rfl

/-- The coefficients of a pair `p, q`: `(⟨v_i|p⟩)_i` and `(⟨w_j|q⟩)_j`. -/
noncomputable def coefs (v : ι → H) (w : κ → H) (p q : H) : ι ⊕ κ → ℂ :=
  Sum.elim (fun i => ⟪v i, p⟫_ℂ) (fun j => ⟪w j, q⟫_ℂ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeA_coefs (p q : H) : tildeA v w (coefs v w p q) = proj v p := by
  rw [tildeA_apply, proj_eq_sum]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeB_coefs (p q : H) : tildeB v w (coefs v w p q) = proj w q := by
  rw [tildeB_apply, proj_eq_sum]
  rfl

/-- Vectors `a ∈ A`, `b ∈ B` with `C b = z a` and `R a = z b` come from some `(a, b) ∈ S_z`. -/
theorem exists_eigM (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {z : ℂ} {a b : H}
    (ha : a ∈ spanOf v) (hb : b ∈ spanOf w) (h1 : proj v b = z • a) (h2 : proj w a = z • b) :
    ∃ c ∈ eigM v w z, tildeA v w c = a ∧ tildeB v w c = b := by
  have hA : tildeA v w (coefs v w a b) = a := by rw [tildeA_coefs, proj_of_mem hv ha]
  have hB : tildeB v w (coefs v w a b) = b := by rw [tildeB_coefs, proj_of_mem hw hb]
  refine ⟨coefs v w a b, (mem_eigM_iff hv hw).2 ?_, hA, hB⟩
  rw [hA, hB]
  exact ⟨h1, h2⟩

end Discr

end QCertBench.SZEGEDYSPEC
