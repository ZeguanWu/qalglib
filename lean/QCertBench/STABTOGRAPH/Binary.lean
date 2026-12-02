import QCertBench.STABTOGRAPH.Statement

/-!
# STABTOGRAPH: the binary picture (proof)

`LocalSymplectic` and `BinaryReduction`: VDD04's proof of Theorem 1 (§III, p. 3) on generator
matrices over `ℤ₂`.

* `C^l` and the symplectic form: for diagonal blocks, `QᵀPQ = [[0, AD + BC], [AD + BC, 0]]`.
* `SᵀPS = Xᵀ Z + Zᵀ X` for `S = [Z; X]`, and it is preserved by every `Q ∈ C^l`.
* The rows: a set `K` of qubits on which the column space of `X` restricts bijectively (the
  source's invertible `k × k` block `R_x¹` of `R_x`, "without loss of generality the first `k`
  rows"), found as a largest `K` on which the restriction is onto.
* Hadamards on the qubits outside `K` make the lower block `X'` injective: a kernel vector `c` has
  `Xc = 0` (injectivity on `K`), then `Zc` is orthogonal to the column space of `X` (from
  `SᵀPS = 0`) and vanishes off `K`, so it vanishes; full rank gives `c = 0`. This is the source's
  "It is now easy to verify that this operation indeed yields an invertible lower `n × n`-block",
  written without reordering the qubits.
* `Z'X'⁻¹` is symmetric (from `S'ᵀPS' = 0`), and phase gates `[[1, 1], [0, 1]]` on the qubits with
  a `1` on the diagonal clear it.

The local operation is described by a set `K` (no Hadamard on `K`) and a vector `δ` (a phase gate
where `δ = 1`): `qa`, `qb`, `qc`, `qd` are its diagonal blocks. The state-level proof
(`QCertBench.STABTOGRAPH.Reduce`) uses this description.
-/

namespace QCertBench.STABTOGRAPH

open Matrix

noncomputable section

universe u

/-! ## Arithmetic in `ℤ₂` -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

lemma isUnit_zmod2 (x : ZMod 2) : IsUnit x ↔ x = 1 := by
  rcases zmod2_cases x with rfl | rfl
  · simp
  · simp

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> first
    | rfl
    | exact absurd h (by decide)

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma matrix_eq_of_add_eq_zero {A B : Matrix V V (ZMod 2)} (h : A + B = 0) : A = B := by
  ext i j
  exact zmod2_eq_of_add_eq_zero (by simpa using congrFun (congrFun h i) j)

/-! ## `C^l` and the symplectic form -/

omit [Fintype V] [DecidableEq V] in
lemma isLocalBinary_iff (a b c d : V → ZMod 2) :
    IsLocalBinary a b c d ↔ ∀ v, a v * d v + b v * c v = 1 := by
  refine forall_congr' fun v => ?_
  rw [Matrix.isUnit_iff_isUnit_det, det_fin_two_of, isUnit_zmod2, sub_eq_add_neg,
    ZMod.neg_eq_self_mod_two]

lemma localQ_symp (a b c d : V → ZMod 2) :
    (localQ a b c d)ᵀ * sympP V * localQ a b c d =
      fromBlocks 0 (diagonal fun v => a v * d v + b v * c v)
        (diagonal fun v => a v * d v + b v * c v) 0 := by
  have h0 : ∀ x y : ZMod 2, x * y + y * x = 0 := by decide
  simp only [localQ, sympP, fromBlocks_transpose, diagonal_transpose, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, diagonal_mul_diagonal, diagonal_add]
  congr 1
  · rw [← diagonal_zero]
    exact congrArg diagonal (funext fun v => h0 _ _)
  · exact congrArg diagonal (funext fun v => by ring)
  · exact congrArg diagonal (funext fun v => by ring)
  · rw [← diagonal_zero]
    exact congrArg diagonal (funext fun v => h0 _ _)

/-- **`C^l` is the set of symplectic local operations** (VDD04 p. 3). -/
theorem localSymplectic_aux (a b c d : V → ZMod 2) :
    IsLocalBinary a b c d ↔ (localQ a b c d)ᵀ * sympP V * localQ a b c d = sympP V := by
  rw [isLocalBinary_iff, localQ_symp, sympP, fromBlocks_inj]
  simp only [true_and, and_true, and_self]
  rw [← diagonal_one, diagonal_injective.eq_iff, funext_iff]

/-- `SᵀPS = XᵀZ + ZᵀX` for `S = [Z; X]`. -/
lemma sympForm (Z X : Matrix V V (ZMod 2)) :
    (fromRows Z X)ᵀ * sympP V * fromRows Z X = Xᵀ * Z + Zᵀ * X := by
  rw [sympP, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

lemma localQ_mul (a b c d : V → ZMod 2) (Z X : Matrix V V (ZMod 2)) :
    localQ a b c d * fromRows Z X =
      fromRows (diagonal a * Z + diagonal b * X) (diagonal c * Z + diagonal d * X) := by
  rw [localQ, fromBlocks_mul_fromRows]

/-- **`Q ∈ C^l` keeps `SᵀPS = 0`**: `(QS)ᵀP(QS) = Sᵀ(QᵀPQ)S = SᵀPS`. -/
lemma symp_localQ_mul {a b c d : V → ZMod 2} (hQ : IsLocalBinary a b c d)
    (S : Matrix (V ⊕ V) V (ZMod 2)) :
    (localQ a b c d * S)ᵀ * sympP V * (localQ a b c d * S) = Sᵀ * sympP V * S := by
  calc (localQ a b c d * S)ᵀ * sympP V * (localQ a b c d * S)
        = Sᵀ * ((localQ a b c d)ᵀ * sympP V * localQ a b c d) * S := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Sᵀ * sympP V * S := by rw [(localSymplectic_aux a b c d).1 hQ]

/-- **`Z'X'⁻¹` is symmetric** when `X'ᵀZ' + Z'ᵀX' = 0` and `X'` is invertible. -/
lemma symm_of_iso {Z' X' : Matrix V V (ZMod 2)} (hiso : X'ᵀ * Z' + Z'ᵀ * X' = 0)
    (hX : IsUnit X') : (Z' * X'⁻¹)ᵀ = Z' * X'⁻¹ := by
  have hd : IsUnit X'.det := (Matrix.isUnit_iff_isUnit_det X').1 hX
  have he : X'ᵀ * Z' = Z'ᵀ * X' := matrix_eq_of_add_eq_zero hiso
  have h1 : X' * X'⁻¹ = 1 := Matrix.mul_nonsing_inv X' hd
  calc (Z' * X'⁻¹)ᵀ = (X'⁻¹)ᵀ * Z'ᵀ * (X' * X'⁻¹) := by rw [transpose_mul, h1, Matrix.mul_one]
    _ = (X'⁻¹)ᵀ * (Z'ᵀ * X') * X'⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (X'⁻¹)ᵀ * (X'ᵀ * Z') * X'⁻¹ := by rw [he]
    _ = (X' * X'⁻¹)ᵀ * Z' * X'⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Z' * X'⁻¹ := by rw [h1, transpose_one, Matrix.one_mul]

/-! ## The rows `K` -/

/-- **A set of rows on which the column space of `X` restricts bijectively**: every target on `K`
is reached, and a column-space vector vanishing on `K` vanishes. -/
theorem exists_rows (X : Matrix V V (ZMod 2)) : ∃ K : Finset V,
    (∀ t : V → ZMod 2, ∃ c : V → ZMod 2, ∀ i ∈ K, (X *ᵥ c) i = t i) ∧
    ∀ c : V → ZMod 2, (∀ i ∈ K, (X *ᵥ c) i = 0) → X *ᵥ c = 0 := by
  classical
  let good : Finset (Finset V) := Finset.univ.filter fun K =>
    ∀ t : V → ZMod 2, ∃ c : V → ZMod 2, ∀ i ∈ K, (X *ᵥ c) i = t i
  have hne : (∅ : Finset V) ∈ good := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    exact ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  obtain ⟨K, hK, hmax⟩ := good.exists_max_image Finset.card ⟨_, hne⟩
  have hKs := (Finset.mem_filter.1 hK).2
  refine ⟨K, hKs, fun c hc => ?_⟩
  by_contra hne0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne0
  rw [Pi.zero_apply] at hj
  have hjK : j ∉ K := fun hjK => hj (hc j hjK)
  have hins : insert j K ∈ good := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun t => ?_⟩
    obtain ⟨c', hc'⟩ := hKs t
    refine ⟨c' + ((t j - (X *ᵥ c') j) * ((X *ᵥ c) j)⁻¹) • c, fun i hi => ?_⟩
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.1 hi with rfl | hiK
    · rw [inv_mul_cancel_right₀ hj, add_sub_cancel]
    · rw [hc' i hiK, hc i hiK, mul_zero, add_zero]
  have hle := hmax _ hins
  rw [Finset.card_insert_of_notMem hjK] at hle
  omega

/-! ## The local operation: Hadamards off `K`, phase gates where `δ = 1` -/

/-- Block `A`: `1` on `K`, `δ` off `K`. -/
def qa (K : Finset V) (δ : V → ZMod 2) (v : V) : ZMod 2 := if v ∈ K then 1 else δ v
/-- Block `B`: `δ` on `K`, `1` off `K`. -/
def qb (K : Finset V) (δ : V → ZMod 2) (v : V) : ZMod 2 := if v ∈ K then δ v else 1
/-- Block `C`: `0` on `K`, `1` off `K`. -/
def qc (K : Finset V) (v : V) : ZMod 2 := if v ∈ K then 0 else 1
/-- Block `D`: `1` on `K`, `0` off `K`. -/
def qd (K : Finset V) (v : V) : ZMod 2 := if v ∈ K then 1 else 0

omit [Fintype V] in
lemma isLocalBinary_q (K : Finset V) (δ : V → ZMod 2) :
    IsLocalBinary (qa K δ) (qb K δ) (qc K) (qd K) := by
  rw [isLocalBinary_iff]
  intro v
  by_cases hv : v ∈ K <;> simp [qa, qb, qc, qd, hv]

/-- The lower block `X'` of `QS`, row by row. -/
lemma lowerBlock_mulVec (K : Finset V) (Z X : Matrix V V (ZMod 2)) (c : V → ZMod 2) (v : V) :
    ((diagonal (qc K) * Z + diagonal (qd K) * X) *ᵥ c) v =
      if v ∈ K then (X *ᵥ c) v else (Z *ᵥ c) v := by
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal,
    mulVec_diagonal]
  by_cases hv : v ∈ K <;> simp [qc, qd, hv]

omit [DecidableEq V] in
/-- `(Zc) ⬝ (Xc') = (Xc) ⬝ (Zc')` when `ZᵀX = XᵀZ`. -/
lemma dot_swap {Z X : Matrix V V (ZMod 2)} (he : Zᵀ * X = Xᵀ * Z) (c c' : V → ZMod 2) :
    (Z *ᵥ c) ⬝ᵥ (X *ᵥ c') = (X *ᵥ c) ⬝ᵥ (Z *ᵥ c') := by
  have key : ∀ (A : Matrix V V (ZMod 2)) (w : V → ZMod 2), (A *ᵥ c) ⬝ᵥ w = c ⬝ᵥ (Aᵀ *ᵥ w) := by
    intro A w
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [key, key, mulVec_mulVec, mulVec_mulVec, he]

/-- **Hadamards off `K` make the lower block invertible** (VDD04 p. 3). -/
theorem isUnit_lowerBlock {Z X : Matrix V V (ZMod 2)} (hiso : Xᵀ * Z + Zᵀ * X = 0)
    (hrank : Function.Injective (fromRows Z X).mulVec) {K : Finset V}
    (hKs : ∀ t : V → ZMod 2, ∃ c : V → ZMod 2, ∀ i ∈ K, (X *ᵥ c) i = t i)
    (hKi : ∀ c : V → ZMod 2, (∀ i ∈ K, (X *ᵥ c) i = 0) → X *ᵥ c = 0) :
    IsUnit (diagonal (qc K) * Z + diagonal (qd K) * X) := by
  have he : Zᵀ * X = Xᵀ * Z := (matrix_eq_of_add_eq_zero hiso).symm
  rw [← mulVec_injective_iff_isUnit]
  have hker : ∀ c : V → ZMod 2, (diagonal (qc K) * Z + diagonal (qd K) * X) *ᵥ c = 0 → c = 0 := by
    intro c hc
    have hrow := fun v => congrFun hc v
    simp only [lowerBlock_mulVec, Pi.zero_apply] at hrow
    have hX : X *ᵥ c = 0 := hKi c fun i hi => by simpa [hi] using hrow i
    have hZoff : ∀ i ∉ K, (Z *ᵥ c) i = 0 := fun i hi => by simpa [hi] using hrow i
    have hZ : Z *ᵥ c = 0 := by
      funext j
      by_cases hj : j ∈ K
      · obtain ⟨c', hc'⟩ := hKs (Pi.single j 1)
        have horth : (Z *ᵥ c) ⬝ᵥ (X *ᵥ c') = 0 := by
          rw [dot_swap he, hX, zero_dotProduct]
        have hsingle : (Z *ᵥ c) ⬝ᵥ (X *ᵥ c') = (Z *ᵥ c) ⬝ᵥ Pi.single j 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ K
          · rw [hc' i hi]
          · rw [hZoff i hi, zero_mul, zero_mul]
        rw [hsingle, dotProduct_single, mul_one] at horth
        exact horth
      · exact hZoff j hj
    apply hrank
    rw [fromRows_mulVec, fromRows_mulVec, hZ, hX, mulVec_zero, mulVec_zero]
  intro c c' h
  have h0 := hker (c - c') (by rw [mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 h0

/-! ## The standard form -/

/-- The graph of a symmetric `ℤ₂` matrix: `i ~ j` iff `i ≠ j` and `θ_ij = 1`. -/
def graphOf (θ : Matrix V V (ZMod 2)) (hθ : θᵀ = θ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ θ i j = 1
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [← transpose_apply θ i j, hθ]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

omit [Fintype V] in
lemma adjMatrix_graphOf (θ : Matrix V V (ZMod 2)) (hθ : θᵀ = θ) (hdiag : ∀ i, θ i i = 0)
    [DecidableRel (graphOf θ hθ).Adj] : (graphOf θ hθ).adjMatrix (ZMod 2) = θ := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [hdiag, ite_eq_right]
    exact fun h => h.1 rfl
  · rcases zmod2_cases (θ i j) with h | h
    · rw [h, ite_eq_right]
      exact fun hadj => absurd (h ▸ hadj.2) (by decide)
    · rw [h, ite_eq_left]
      exact ⟨hij, h⟩

/-- **VDD04 Theorem 1 in the binary picture, in the form the state-level proof uses**: a set `K`
(Hadamards off `K`), a vector `δ` (phase gates) and a graph such that the lower block `X'` of
`QS` is invertible and `Z'X'⁻¹` is the graph's adjacency matrix. -/
theorem binary_core {Z X : Matrix V V (ZMod 2)} (hiso : Xᵀ * Z + Zᵀ * X = 0)
    (hrank : Function.Injective (fromRows Z X).mulVec) :
    ∃ (K : Finset V) (δ : V → ZMod 2) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsUnit (diagonal (qc K) * Z + diagonal (qd K) * X) ∧
      (diagonal (qa K δ) * Z + diagonal (qb K δ) * X) *
          (diagonal (qc K) * Z + diagonal (qd K) * X)⁻¹ = G.adjMatrix (ZMod 2) := by
  classical
  obtain ⟨K, hKs, hKi⟩ := exists_rows X
  have hX := isUnit_lowerBlock hiso hrank hKs hKi
  set X' := diagonal (qc K) * Z + diagonal (qd K) * X with hX'
  set Z0 := diagonal (qa K 0) * Z + diagonal (qb K 0) * X with hZ0
  have hiso0 : X'ᵀ * Z0 + Z0ᵀ * X' = 0 := by
    have h := symp_localQ_mul (isLocalBinary_q K 0) (fromRows Z X)
    rw [sympForm, hiso, localQ_mul, sympForm] at h
    exact h
  have hsym := symm_of_iso hiso0 hX
  set θ' := Z0 * X'⁻¹ with hθ'
  let δ : V → ZMod 2 := fun v => θ' v v
  have hZδ : diagonal (qa K δ) * Z + diagonal (qb K δ) * X = Z0 + diagonal δ * X' := by
    ext v j
    simp only [hZ0, hX', Matrix.add_apply, diagonal_mul, Matrix.mul_add, qa, qb, qc, qd]
    by_cases hv : v ∈ K <;> simp [hv]
    ring
  have h1 : X' * X'⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X' ((Matrix.isUnit_iff_isUnit_det X').1 hX)
  let θ : Matrix V V (ZMod 2) := θ' + diagonal δ
  have hθs : θᵀ = θ := by
    simp only [θ, transpose_add, diagonal_transpose, hsym]
  have hθd : ∀ i, θ i i = 0 := fun i => by
    simp only [θ, Matrix.add_apply, diagonal_apply_eq, δ]
    exact zmod2_add_self _
  refine ⟨K, δ, graphOf θ hθs, Classical.decRel _, hX, ?_⟩
  rw [adjMatrix_graphOf θ hθs hθd, hZδ, Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- `M X'⁻¹ = [Z'X'⁻¹; I]` for `M = [Z'; X']` with `X'` invertible. -/
lemma mul_inv_lower (M : Matrix (V ⊕ V) V (ZMod 2)) (h : IsUnit M.toRows₂) :
    M * M.toRows₂⁻¹ = fromRows (M.toRows₁ * M.toRows₂⁻¹) 1 := by
  calc M * M.toRows₂⁻¹ = fromRows M.toRows₁ M.toRows₂ * M.toRows₂⁻¹ := by rw [fromRows_toRows]
    _ = _ := by rw [fromRows_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h)]

/-- **`BinaryReduction`**. -/
theorem binaryReduction_aux (Z X : Matrix V V (ZMod 2))
    (hP : (fromRows Z X)ᵀ * sympP V * fromRows Z X = 0)
    (hrank : Function.Injective (fromRows Z X).mulVec) :
    (∃ a b c d : V → ZMod 2, IsLocalBinary a b c d ∧
        IsUnit (localQ a b c d * fromRows Z X).toRows₂) ∧
    (∀ a b c d : V → ZMod 2, IsLocalBinary a b c d →
        IsUnit (localQ a b c d * fromRows Z X).toRows₂ →
        let Z' := (localQ a b c d * fromRows Z X).toRows₁
        let X' := (localQ a b c d * fromRows Z X).toRows₂
        localQ a b c d * fromRows Z X * X'⁻¹ = fromRows (Z' * X'⁻¹) 1 ∧
          (Z' * X'⁻¹)ᵀ = Z' * X'⁻¹) ∧
    ∃ (a b c d : V → ZMod 2) (R : Matrix V V (ZMod 2)) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      IsLocalBinary a b c d ∧ IsUnit R ∧
        localQ a b c d * fromRows Z X * R = fromRows (G.adjMatrix (ZMod 2)) 1 := by
  have hiso : Xᵀ * Z + Zᵀ * X = 0 := by rw [← sympForm]; exact hP
  obtain ⟨K, δ, G, hG, hX, hθ⟩ := binary_core hiso hrank
  refine ⟨⟨qa K δ, qb K δ, qc K, qd K, isLocalBinary_q K δ, ?_⟩, ?_, ?_⟩
  · rw [localQ_mul, toRows₂_fromRows]
    exact hX
  · intro a b c d hQ hXu
    have hS : localQ a b c d * fromRows Z X =
        fromRows (localQ a b c d * fromRows Z X).toRows₁ (localQ a b c d * fromRows Z X).toRows₂ :=
      (fromRows_toRows _).symm
    have hiso' : ((localQ a b c d * fromRows Z X).toRows₂)ᵀ *
          (localQ a b c d * fromRows Z X).toRows₁ +
        ((localQ a b c d * fromRows Z X).toRows₁)ᵀ *
          (localQ a b c d * fromRows Z X).toRows₂ = 0 := by
      rw [← sympForm, ← hS, symp_localQ_mul hQ, hP]
    exact ⟨mul_inv_lower _ hXu, symm_of_iso hiso' hXu⟩
  · refine ⟨qa K δ, qb K δ, qc K, qd K, _, G, hG, isLocalBinary_q K δ,
      (Matrix.isUnit_nonsing_inv_iff).2 hX, ?_⟩
    rw [localQ_mul, fromRows_mul, hθ,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hX)]

theorem localSymplectic : LocalSymplectic.{u} := fun _ _ _ a b c d => localSymplectic_aux a b c d

theorem binaryReduction : BinaryReduction.{u} := fun _ _ _ Z X hP hrank =>
  binaryReduction_aux Z X hP hrank

end

end QCertBench.STABTOGRAPH
