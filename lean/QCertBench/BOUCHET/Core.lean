import QCertBench.BOUCHET.Statement

/-!
# BOUCHET: the proofs

* `sympl_form`: `QᵀPQ = [[0, diag(ad + bc)], [diag(ad + bc), 0]]` over `𝔽₂`, so `QᵀPQ = P` iff (5);
  `qMat_mul_swap`: `Q · [[D, B], [C, A]] = I` under (5); `not_isUnit_of_not_constraint`: a kernel
  vector of a singular `Q⁽ⁱ⁾` is one of `Q` (`LocalSymplectic`, HDERVB06 (62)–(63)).
* `form3`: `SᵀQᵀPS' = (Aθ + B)ᵀ + (Cθ + D)ᵀθ'`; with `QS = [M; N]`, (3) gives `M = θ'N`, so
  `QS = S'N`, and `N` is invertible because `QS` has full column rank (`GenEquiv`, the local route
  R5); the converse from `QᵀPQ = P` and `SᵀPS = θ + θ = 0`.
* `form3_eq`: `SᵀQᵀPS' = θA + B + θCθ' + Dθ'`, whose entries are (4), and whose transpose is the left
  side of HDERVB06 (64) with the blocks renamed (`SystemForm`).
-/

namespace QCertBench.BOUCHET

open Matrix

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

lemma add_self_z2 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-! ## `LocalSymplectic` -/

omit [Fintype V] in
lemma qMat_transpose (a b c d : V → ZMod 2) : (qMat a b c d)ᵀ = qMat a c b d := by
  rw [qMat, qMat, fromBlocks_transpose, diagonal_transpose, diagonal_transpose, diagonal_transpose,
    diagonal_transpose]

lemma sympl_form (a b c d : V → ZMod 2) :
    (qMat a b c d)ᵀ * pMat V * qMat a b c d =
      fromBlocks 0 (diagonal fun i => a i * d i + b i * c i)
        (diagonal fun i => a i * d i + b i * c i) 0 := by
  have key : ∀ x y z w : ZMod 2, z * x + x * z = 0 ∧ z * y + x * w = x * w + y * z ∧
      w * x + y * z = x * w + y * z ∧ w * y + y * w = 0 := by decide
  rw [qMat_transpose, qMat, qMat, pMat, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, diagonal_mul_diagonal,
    diagonal_add]
  ext (i | i) (j | j) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      diagonal_apply, Matrix.zero_apply] <;>
    split_ifs <;>
    first
    | rfl
    | exact (key (a i) (b i) (c i) (d i)).1
    | exact (key (a i) (b i) (c i) (d i)).2.1
    | exact (key (a i) (b i) (c i) (d i)).2.2.1
    | exact (key (a i) (b i) (c i) (d i)).2.2.2

lemma sympl_iff (a b c d : V → ZMod 2) :
    (qMat a b c d)ᵀ * pMat V * qMat a b c d = pMat V ↔ Constraint a b c d := by
  rw [sympl_form, pMat, ← diagonal_one]
  constructor
  · intro h
    have h2 := (fromBlocks_inj.1 h).2.1
    intro i
    have := congrFun (diagonal_injective h2) i
    simpa using this
  · intro h
    have e : (fun i => a i * d i + b i * c i) = fun _ => (1 : ZMod 2) := funext h
    rw [e]

lemma qMat_mul_swap (a b c d : V → ZMod 2) (h : Constraint a b c d) :
    qMat a b c d * qMat d b c a = 1 := by
  have key : ∀ x y z w : ZMod 2, x * w + y * z = 1 → x * y + y * x = 0 ∧ z * w + w * z = 0 ∧
      z * y + w * x = 1 := by decide
  rw [qMat, qMat, fromBlocks_multiply, ← fromBlocks_one]
  simp only [diagonal_mul_diagonal, diagonal_add]
  ext (i | i) (j | j) <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      diagonal_apply, Matrix.zero_apply, Matrix.one_apply] <;>
    split_ifs <;>
    first
    | rfl
    | exact h i
    | exact (key (a i) (b i) (c i) (d i) (h i)).1
    | exact (key (a i) (b i) (c i) (d i) (h i)).2.1
    | exact (key (a i) (b i) (c i) (d i) (h i)).2.2

lemma isUnit_of_constraint (a b c d : V → ZMod 2) (h : Constraint a b c d) :
    IsUnit (qMat a b c d) :=
  ⟨⟨qMat a b c d, qMat d b c a, qMat_mul_swap a b c d h,
    qMat_mul_swap d b c a fun i => by rw [mul_comm]; exact h i⟩, rfl⟩

lemma not_isUnit_of_not_constraint (a b c d : V → ZMod 2) (h : ¬ Constraint a b c d) :
    ¬ IsUnit (qMat a b c d) := by
  intro hu
  obtain ⟨i, hi⟩ := not_forall.1 h
  have z1 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  have kv : ∀ x y z w : ZMod 2, x * w + y * z = 0 → ∃ u v : ZMod 2, (u ≠ 0 ∨ v ≠ 0) ∧
      x * u + y * v = 0 ∧ z * u + w * v = 0 := by decide
  obtain ⟨u, v, hne, h1, h2⟩ := kv _ _ _ _ (z1 _ hi)
  have hinj := Matrix.mulVec_injective_iff_isUnit.2 hu
  have hx : qMat a b c d *ᵥ Sum.elim (Pi.single i u) (Pi.single i v) =
      qMat a b c d *ᵥ 0 := by
    rw [mulVec_zero]
    funext r
    rcases r with j | j
    · simp only [qMat, fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, mulVec_diagonal,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj
        simpa using h1
      · simp [hj]
    · simp only [qMat, fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, mulVec_diagonal,
        Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simp [hj]
  have h0 := hinj hx
  rcases hne with hu0 | hv0
  · have := congrFun h0 (Sum.inl i)
    simp at this
    exact hu0 this
  · have := congrFun h0 (Sum.inr i)
    simp at this
    exact hv0 this

omit [Fintype V] [DecidableEq V] in
lemma constraint_iff_factor (a b c d : V → ZMod 2) :
    Constraint a b c d ↔ ∀ i, IsUnit (qFactor a b c d i) := by
  have key : ∀ x y z w : ZMod 2, (x * w - y * z ≠ 0 ↔ x * w + y * z = 1) := by decide
  simp only [Constraint, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, qFactor,
    Matrix.det_fin_two_of, key]

/-- **The claim `LocalSymplectic`** (HDERVB06 (62)–(63)). -/
theorem localSymplectic : LocalSymplectic.{u} := by
  intro V _ _ a b c d
  refine ⟨?_, sympl_iff a b c d, constraint_iff_factor a b c d⟩
  rw [sympl_iff]
  constructor
  · intro hu
    by_contra h
    exact not_isUnit_of_not_constraint a b c d h hu
  · exact isUnit_of_constraint a b c d

/-! ## `GenEquiv` -/

lemma qs_eq (a b c d : V → ZMod 2) (θ : Matrix V V (ZMod 2)) :
    qMat a b c d * genMat θ =
      fromRows (diagonal a * θ + diagonal b) (diagonal c * θ + diagonal d) := by
  rw [qMat, genMat, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

lemma pMat_mul_genMat (θ : Matrix V V (ZMod 2)) : pMat V * genMat θ = fromRows 1 θ := by
  rw [pMat, genMat, fromBlocks_mul_fromRows]
  simp

/-- `SᵀQᵀPS' = (Aθ + B)ᵀ + (Cθ + D)ᵀθ'`. -/
lemma form3 (a b c d : V → ZMod 2) (θ θ' : Matrix V V (ZMod 2)) :
    (genMat θ)ᵀ * (qMat a b c d)ᵀ * pMat V * genMat θ' =
      (diagonal a * θ + diagonal b)ᵀ + (diagonal c * θ + diagonal d)ᵀ * θ' := by
  rw [← Matrix.transpose_mul, qs_eq, Matrix.mul_assoc, pMat_mul_genMat, transpose_fromRows,
    fromCols_mul_fromRows, Matrix.mul_one]

lemma genMat_isotropic (G : SimpleGraph V) [DecidableRel G.Adj] :
    (genMat (G.adjMatrix (ZMod 2)))ᵀ * pMat V * genMat (G.adjMatrix (ZMod 2)) = 0 := by
  rw [Matrix.mul_assoc, pMat_mul_genMat, genMat, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.mul_one, transpose_one, Matrix.one_mul, G.transpose_adjMatrix]
  ext i j
  exact add_self_z2 _

lemma isUnit_of_ker {N : Matrix V V (ZMod 2)} (h : ∀ x, N *ᵥ x = 0 → x = 0) : IsUnit N := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have := h (x - y) (by rw [mulVec_sub, hxy, sub_self])
  exact sub_eq_zero.1 this

/-- **The claim `GenEquiv`** (VDD04b (2) ⇔ (3), by the local route R5). -/
theorem genEquiv : GenEquiv.{u} := by
  intro V _ _ G G' _ _ a b c d hc
  set θ := G.adjMatrix (ZMod 2) with hθ
  set θ' := G'.adjMatrix (ZMod 2) with hθ'
  have hsym : (qMat a b c d)ᵀ * pMat V * qMat a b c d = pMat V := (sympl_iff a b c d).2 hc
  constructor
  · rintro ⟨R, -, hR⟩
    rw [← hR]
    calc (genMat θ)ᵀ * (qMat a b c d)ᵀ * pMat V * (qMat a b c d * genMat θ * R)
        = (genMat θ)ᵀ * ((qMat a b c d)ᵀ * pMat V * qMat a b c d) * genMat θ * R := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsym, genMat_isotropic, Matrix.zero_mul]
  · intro h3
    rw [form3] at h3
    set M := diagonal a * θ + diagonal b with hM
    set N := diagonal c * θ + diagonal d with hN
    -- (3): `Mᵀ + Nᵀθ' = 0`, so `M = θ'N`
    have hMN : M = θ' * N := by
      have h1 : Mᵀ = Nᵀ * θ' := by
        ext i j
        have := congrFun (congrFun h3 i) j
        simp only [Matrix.add_apply, Matrix.zero_apply] at this
        have e : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        exact e _ _ this
      have h2 := congrArg Matrix.transpose h1
      rwa [transpose_transpose, Matrix.transpose_mul, transpose_transpose,
        G'.transpose_adjMatrix] at h2
    have hQS : qMat a b c d * genMat θ = genMat θ' * N := by
      rw [qs_eq, ← hM, ← hN, hMN, genMat, fromRows_mul, Matrix.one_mul]
    -- `N` is invertible: `QS` has full column rank
    have hQu := isUnit_of_constraint a b c d hc
    have hQinj := Matrix.mulVec_injective_iff_isUnit.2 hQu
    have hNu : IsUnit N := by
      apply isUnit_of_ker
      intro x hx
      have h1 : qMat a b c d *ᵥ (genMat θ *ᵥ x) = qMat a b c d *ᵥ 0 := by
        rw [mulVec_mulVec, hQS, ← mulVec_mulVec, hx, mulVec_zero, mulVec_zero]
      have h2 := hQinj h1
      have h3 := congrFun h2
      funext v
      have := h3 (Sum.inr v)
      simpa [genMat, fromRows_mulVec] using this
    refine ⟨N⁻¹, (Matrix.isUnit_nonsing_inv_iff).2 hNu, ?_⟩
    rw [hQS, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hNu),
      Matrix.mul_one]

/-! ## `SystemForm` -/

/-- `SᵀQᵀPS' = θA + B + θCθ' + Dθ'` for a graph. -/
lemma form3_eq (G : SimpleGraph V) [DecidableRel G.Adj] (θ' : Matrix V V (ZMod 2))
    (a b c d : V → ZMod 2) :
    (genMat (G.adjMatrix (ZMod 2)))ᵀ * (qMat a b c d)ᵀ * pMat V * genMat θ' =
      G.adjMatrix (ZMod 2) * diagonal a + diagonal b +
        G.adjMatrix (ZMod 2) * diagonal c * θ' + diagonal d * θ' := by
  rw [form3, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
    diagonal_transpose, diagonal_transpose, diagonal_transpose, diagonal_transpose,
    G.transpose_adjMatrix, Matrix.add_mul]
  abel

lemma form3_apply (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (a b c d : V → ZMod 2) (j k : V) :
    ((genMat (G.adjMatrix (ZMod 2)))ᵀ * (qMat a b c d)ᵀ * pMat V * genMat (G'.adjMatrix (ZMod 2)))
        j k =
      (∑ i, G.adjMatrix (ZMod 2) i j * G'.adjMatrix (ZMod 2) i k * c i) +
        G.adjMatrix (ZMod 2) j k * a k + G'.adjMatrix (ZMod 2) j k * d j +
        (if j = k then b j else 0) := by
  rw [form3_eq]
  simp only [Matrix.add_apply, mul_diagonal, diagonal_apply, diagonal_mul]
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]
  have hs : ∀ i, G.adjMatrix (ZMod 2) j i = G.adjMatrix (ZMod 2) i j := fun i =>
    (G.isSymm_adjMatrix).apply i j
  rw [Finset.sum_congr rfl fun i _ => by rw [hs i]]
  have e : ∑ i, G.adjMatrix (ZMod 2) i j * c i * G'.adjMatrix (ZMod 2) i k =
      ∑ i, G.adjMatrix (ZMod 2) i j * G'.adjMatrix (ZMod 2) i k * c i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-- **The claim `SystemForm`** (VDD04b (3) ⇔ (4); HDERVB06 (61), (64)). -/
theorem systemForm : SystemForm.{u} := by
  intro V _ _ G G' _ _ a b c d
  set θ := G.adjMatrix (ZMod 2) with hθ
  set θ' := G'.adjMatrix (ZMod 2) with hθ'
  have h34 : (genMat θ)ᵀ * (qMat a b c d)ᵀ * pMat V * genMat θ' = 0 ↔ Eq4 θ θ' a b c d := by
    constructor
    · intro h j k
      have := congrFun (congrFun h j) k
      rwa [form3_apply, Matrix.zero_apply] at this
    · intro h
      ext j k
      rw [form3_apply, Matrix.zero_apply]
      exact h j k
  have h64 : θ' * diagonal c * θ + diagonal a * θ + θ' * diagonal d + diagonal b =
      ((genMat θ)ᵀ * (qMat a b c d)ᵀ * pMat V * genMat θ')ᵀ := by
    rw [form3_eq, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      diagonal_transpose, diagonal_transpose, diagonal_transpose, diagonal_transpose,
      G.transpose_adjMatrix, G'.transpose_adjMatrix, Matrix.mul_assoc]
    abel
  refine ⟨h34, ?_, ?_⟩
  · rw [h64, Matrix.transpose_eq_zero, h34]
  · rw [hdGen, hdGen, pMat, qMat, fromCols_mul_fromBlocks, fromCols_mul_fromBlocks,
      transpose_fromCols, transpose_one, G.transpose_adjMatrix, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, Matrix.add_mul]
    abel

/-! ## `Reduction` and `SolutionSpace` -/

/-- **The claim `Reduction`.** -/
theorem reduction : Reduction.{u} := by
  intro V _ _ G G' _ _
  constructor
  · rintro ⟨a, b, c, d, hc, hR⟩
    exact ⟨a, b, c, d, ((systemForm V G G' a b c d).1).1 ((genEquiv V G G' a b c d hc).1 hR), hc⟩
  · rintro ⟨a, b, c, d, h4, hc⟩
    exact ⟨a, b, c, d, hc, (genEquiv V G G' a b c d hc).2 (((systemForm V G G' a b c d).1).2 h4)⟩

/-- The solutions of (4) form a submodule. -/
def solSubmodule (θ θ' : Matrix V V (ZMod 2)) : Submodule (ZMod 2) (Unk V) where
  carrier := solSet θ θ'
  zero_mem' := by
    intro j k
    simp
  add_mem' := by
    intro x y hx hy j k
    have h1 := hx j k
    have h2 := hy j k
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have e : ∑ i, θ i j * θ' i k * (x.2.2.1 i + y.2.2.1 i) =
        (∑ i, θ i j * θ' i k * x.2.2.1 i) + ∑ i, θ i j * θ' i k * y.2.2.1 i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    split_ifs at h1 h2 ⊢ <;> linear_combination h1 + h2
  smul_mem' := by
    intro r x hx j k
    have h1 := hx j k
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have e : ∑ i, θ i j * θ' i k * (r * x.2.2.1 i) = r * ∑ i, θ i j * θ' i k * x.2.2.1 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    split_ifs at h1 ⊢ <;> linear_combination r * h1

/-- **The claim `SolutionSpace`.** -/
theorem solutionSpace : SolutionSpace.{u} := by
  intro V _ _ G G' _ _
  refine ⟨solSubmodule (G.adjMatrix (ZMod 2)) (G'.adjMatrix (ZMod 2)), rfl, ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  · intro hd
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    calc 2 ^ Module.finrank (ZMod 2) _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hd
      _ = 16 := by norm_num

end QCertBench.BOUCHET
