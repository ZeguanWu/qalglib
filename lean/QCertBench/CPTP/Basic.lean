import QCertBench.CPTP.Statement

/-!
# CPTP: the objects, and the translation between the representations

Proves the claims `TensorIdentity`, `AdjointMap`, `ChoiOperator` and `Proposition_2_20` of
`QCertBench.CPTP.Statement`, with the helpers the theorems need:
* `choi_apply`, `linearMap_ext_single`, `choi_injective`: `J(Φ)` determines `Φ` (TQI p. 78; used for
  (2.75)–(2.76), not claimed as a target, issue CPTP-1);
* `krausMap`: the map of TQI (2.68), `isKrausRep_iff`, `choi_krausMap` (TQI (2.80));
* `traceRight_stack`, `unstack`: statements 3 and 4 of Proposition 2.20;
* `exists_kraus_of_map`: every map has a Kraus form (TQI's use of Corollary 2.21);
* `exists_sum_vecMulVec`: the decomposition (2.91) from the spectral theorem.
-/

namespace QCertBench.CPTP

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

universe a b c d e

variable {X : Type a} {Y : Type b}

section Choi

variable [Fintype X] [DecidableEq X]

/-- The entries of `J(Φ)`, from (2.65). -/
theorem choi_apply (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (y y' : Y) (a b : X) :
    choi Φ (y, a) (y', b) = Φ (Matrix.single a b 1) y y' := by
  simp [choi, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, ite_and, mul_ite,
    Finset.sum_ite_eq']

/-- `M = ∑_{a,b} M(a, b) E_{a,b}`, in the form a linear map sees. -/
theorem map_eq_sum_single {κ : Type*} [AddCommMonoid κ] [Module ℂ κ] (Φ : Matrix X X ℂ →ₗ[ℂ] κ)
    (M : Matrix X X ℂ) : Φ M = ∑ a, ∑ b, M a b • Φ (Matrix.single a b 1) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Linear maps are determined by the values at the `E_{a,b}`. -/
theorem linearMap_ext_single {κ : Type*} [AddCommMonoid κ] [Module ℂ κ]
    {Φ Ψ : Matrix X X ℂ →ₗ[ℂ] κ} (h : ∀ a b, Φ (Matrix.single a b 1) = Ψ (Matrix.single a b 1)) :
    Φ = Ψ := by
  ext1 M
  rw [map_eq_sum_single Φ M, map_eq_sum_single Ψ M]
  simp only [h]

/-- `J` is injective. -/
theorem choi_injective {Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (h : choi Φ = choi Ψ) : Φ = Ψ := by
  refine linearMap_ext_single fun a b => ?_
  ext y y'
  rw [← choi_apply, ← choi_apply, h]

/-- **TQI (2.64)**, entrywise. -/
theorem choi_eq_tensorId (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    choi Φ = tensorId Φ X (vecMulVec (vec (1 : Matrix X X ℂ)) (star (vec (1 : Matrix X X ℂ)))) := by
  ext ⟨y, a⟩ ⟨y', b⟩
  rw [choi_apply]
  have h : (Matrix.of fun x x' =>
        vecMulVec (vec (1 : Matrix X X ℂ)) (star (vec (1 : Matrix X X ℂ))) (x, a) (x', b)) =
      Matrix.single a b (1 : ℂ) := by
    ext x x'
    simp only [of_apply, vecMulVec_apply, vec, Pi.star_apply, one_apply, Matrix.single_apply]
    by_cases h1 : x = a <;> by_cases h2 : x' = b <;> simp [h1, h2, eq_comm] <;> grind
  change _ = Φ (Matrix.of fun x x' =>
    vecMulVec (vec (1 : Matrix X X ℂ)) (star (vec (1 : Matrix X X ℂ))) (x, a) (x', b)) y y'
  rw [h]

/-- The claim `ChoiOperator`. -/
theorem choiOperator : ChoiOperator.{a, b} :=
  fun _ _ _ _ Φ => ⟨choi_eq_tensorId Φ, choi_apply Φ⟩

/-- `vec(1) vec(1)*` is positive semidefinite (TQI (2.89)). -/
theorem posSemidef_vec_one :
    (vecMulVec (vec (1 : Matrix X X ℂ)) (star (vec (1 : Matrix X X ℂ)))).PosSemidef :=
  posSemidef_vecMulVec_self_star _

end Choi

section TensorIdentity

/-- **TQI (1.115)** for `tensorId`. -/
theorem tensorId_kronecker {Z : Type c} (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (A : Matrix X X ℂ)
    (B : Matrix Z Z ℂ) : tensorId Φ Z (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  have h : (Matrix.of fun x x' => (A ⊗ₖ B) (x, z) (x', z')) = B z z' • A := by
    ext x x'
    simp [mul_comm]
  change Φ (Matrix.of fun x x' => (A ⊗ₖ B) (x, z) (x', z')) y y' = _
  rw [h, map_smul]
  simp [mul_comm]

private theorem single_prod {Z : Type c} [DecidableEq X] [DecidableEq Z] (x x' : X) (w w' : Z) :
    Matrix.single (x, w) (x', w') (1 : ℂ) = Matrix.single x x' (1 : ℂ) ⊗ₖ Matrix.single w w' 1 := by
  ext ⟨u, v⟩ ⟨u', v'⟩
  simp only [Matrix.single_apply, kroneckerMap_apply, Prod.mk.injEq]
  by_cases h1 : x = u <;> by_cases h2 : w = v <;> by_cases h3 : x' = u' <;> by_cases h4 : w' = v' <;>
    simp [h1, h2, h3, h4]

/-- The claim `TensorIdentity`. -/
theorem tensorIdentity : TensorIdentity.{a, b, c} := by
  intro X Y Z _ _ _ _ _ _ Φ
  refine ⟨tensorId_kronecker Φ, fun Ψ h => ?_⟩
  refine linearMap_ext_single fun p q => ?_
  obtain ⟨x, w⟩ := p
  obtain ⟨x', w'⟩ := q
  rw [single_prod, h, tensorId_kronecker]

/-- Reindexing `Z`. -/
theorem tensorId_submatrix {Z : Type c} {Z' : Type d} (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (f : Z → Z') (P : Matrix (X × Z') (X × Z') ℂ) :
    (tensorId Φ Z' P).submatrix (Prod.map id f) (Prod.map id f) =
      tensorId Φ Z (P.submatrix (Prod.map id f) (Prod.map id f)) := by
  ext p q
  rfl

/-- Positivity of `Φ ⊗ 1_{L(Z)}` depends only on the size of `Z`. -/
theorem isPositiveMap_tensorId_of_equiv {Z : Type c} {Z' : Type d}
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (e : Z ≃ Z') (h : IsPositiveMap (tensorId Φ Z')) :
    IsPositiveMap (tensorId Φ Z) := by
  intro P hP
  have h1 : (P.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).PosSemidef := hP.submatrix _
  have h2 := (h _ h1).submatrix (Prod.map id e)
  rw [tensorId_submatrix] at h2
  have h3 : (P.submatrix (Prod.map id e.symm) (Prod.map id e.symm)).submatrix
      (Prod.map id e) (Prod.map id e) = P := by
    ext ⟨x, w⟩ ⟨x', w'⟩
    simp
  rwa [h3] at h2

end TensorIdentity

section Adjoint

variable [Fintype X] [DecidableEq X] [Fintype Y]

theorem hsAdjoint_apply (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (N : Matrix Y Y ℂ) (a b : X) :
    hsAdjoint Φ N a b = trace ((Φ (Matrix.single a b 1))ᴴ * N) :=
  rfl

/-- `⟨K, E_{a,b}⟩ = conj K(a, b)`. -/
theorem hsInner_single (K : Matrix X X ℂ) (a b : X) :
    HELSTROM.hsInner K (Matrix.single a b 1) = star (K a b) := by
  simp [HELSTROM.hsInner, trace, mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- `⟨·, ·⟩` separates operators. -/
theorem eq_of_hsInner_eq {K L : Matrix X X ℂ}
    (h : ∀ M : Matrix X X ℂ, HELSTROM.hsInner K M = HELSTROM.hsInner L M) : K = L := by
  ext a b
  have := h (Matrix.single a b 1)
  rw [hsInner_single, hsInner_single] at this
  exact star_injective this

/-- **TQI (1.112)**. -/
theorem hsInner_hsAdjoint (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (N : Matrix Y Y ℂ)
    (M : Matrix X X ℂ) :
    HELSTROM.hsInner (hsAdjoint Φ N) M = HELSTROM.hsInner N (Φ M) := by
  have hL : HELSTROM.hsInner (hsAdjoint Φ N) M =
      ∑ a, ∑ b, M a b * star (hsAdjoint Φ N a b) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [HELSTROM.hsInner, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h := hsInner_single (hsAdjoint Φ N) a b
    rw [HELSTROM.hsInner] at h
    have hs : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, Matrix.mul_smul, trace_smul, h, smul_eq_mul]
  have hR : HELSTROM.hsInner N (Φ M) = ∑ a, ∑ b, M a b * trace (Nᴴ * Φ (Matrix.single a b 1)) := by
    rw [HELSTROM.hsInner, map_eq_sum_single Φ M]
    simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [hsAdjoint_apply, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The claim `AdjointMap`. -/
theorem adjointMap : AdjointMap.{a, b} := by
  intro X Y _ _ _ Φ
  refine ⟨hsInner_hsAdjoint Φ, fun Ψ h => ?_⟩
  ext1 N
  exact eq_of_hsInner_eq fun M => by rw [h, hsInner_hsAdjoint]

end Adjoint

section Representations

variable [Fintype X] [DecidableEq X]

/-- The map of a Kraus representation (TQI (2.68)). -/
def krausMap {S : Type c} [Fintype S] (A B : S → Matrix Y X ℂ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun M := ∑ c, A c * M * (B c)ᴴ
  map_add' M N := by
    simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem isKrausRep_iff {S : Type c} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : S → Matrix Y X ℂ} : IsKrausRep Φ A B ↔ Φ = krausMap A B :=
  ⟨fun h => LinearMap.ext h, fun h M => by rw [h]; rfl⟩

/-- `(A E_{a,b} B*)(y, y') = A(y, a) conj B(y', b)`, the entries of `vec(A) vec(B)*`, TQI (2.80). -/
theorem mul_single_mul_apply (A B : Matrix Y X ℂ) (a b : X) (y y' : Y) :
    (A * Matrix.single a b (1 : ℂ) * Bᴴ) y y' = A y a * star (B y' b) := by
  simp [mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and, mul_ite, Finset.sum_ite_eq,
    Finset.sum_ite_eq']

/-- **TQI (2.75)–(2.76)**. -/
theorem choi_krausMap {S : Type c} [Fintype S] (A B : S → Matrix Y X ℂ) :
    choi (krausMap A B) = ∑ c, vecMulVec (vec (A c)) (star (vec (B c))) := by
  ext ⟨y, a⟩ ⟨y', b⟩
  rw [choi_apply, Matrix.sum_apply]
  change (∑ c, A c * Matrix.single a b (1 : ℂ) * (B c)ᴴ) y y' = _
  rw [Matrix.sum_apply]
  simp only [mul_single_mul_apply, vecMulVec_apply, vec, Pi.star_apply]

/-- **TQI (2.77)–(2.78)**: `Tr_Z(A M B*) = ∑_c A_c M B_c*` for `A = ∑_c A_c ⊗ e_c`. -/
theorem traceRight_stack {S : Type c} [Fintype S] (A B : S → Matrix Y X ℂ) (M : Matrix X X ℂ) :
    traceRight (krausStack A * M * (krausStack B)ᴴ) = ∑ c, A c * M * (B c)ᴴ := by
  ext y y'
  rw [Matrix.sum_apply]
  rfl

/-- `(1_Y ⊗ e_c*) A`: the operators of TQI (2.109), with `A = krausStack (unstack A)`. -/
def unstack {Z : Type c} (A : Matrix (Y × Z) X ℂ) : Z → Matrix Y X ℂ :=
  fun c => Matrix.of fun y x => A (y, c) x

theorem krausStack_unstack {Z : Type c} (A : Matrix (Y × Z) X ℂ) : krausStack (unstack A) = A := by
  ext p x
  rfl

theorem isStinespringRep_stack_iff {S : Type c} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : S → Matrix Y X ℂ} :
    IsStinespringRep Φ (krausStack A) (krausStack B) ↔ IsKrausRep Φ A B := by
  simp only [IsStinespringRep, IsKrausRep, traceRight_stack]

theorem isStinespringRep_iff_unstack {Z : Type c} [Fintype Z] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : Matrix (Y × Z) X ℂ} :
    IsStinespringRep Φ A B ↔ IsKrausRep Φ (unstack A) (unstack B) := by
  rw [← isStinespringRep_stack_iff, krausStack_unstack, krausStack_unstack]

/-- The claim `Proposition_2_20`. -/
theorem proposition_2_20 : Proposition_2_20.{a, b, c} := by
  intro X Y S _ _ _ _ Φ A B
  tfae_have 1 → 2 := fun h => isKrausRep_iff.2 (choi_injective (h.trans (choi_krausMap A B).symm))
  tfae_have 2 → 1 := fun h => by rw [isKrausRep_iff.1 h, choi_krausMap]
  tfae_have 2 ↔ 3 := isStinespringRep_stack_iff.symm
  tfae_finish

/-- `(∑_c A_c ⊗ e_c)* (∑_c B_c ⊗ e_c) = ∑_c A_c* B_c`. -/
theorem conjTranspose_stack_mul {S : Type c} [Fintype S] [Fintype Y] (A B : S → Matrix Y X ℂ) :
    (krausStack A)ᴴ * krausStack B = ∑ c, (A c)ᴴ * B c := by
  ext x x'
  rw [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

end Representations

section Universes

/-- A finite type in the universe `d` with the size of `T`. -/
def sizeCopy.{u} (T : Type u) [Fintype T] : Type d :=
  ULift.{d} (Fin (Fintype.card T))

instance sizeCopy.instFintype.{u} (T : Type u) [Fintype T] : Fintype (sizeCopy.{d} T) :=
  inferInstanceAs (Fintype (ULift (Fin (Fintype.card T))))

/-- The size-preserving bijection. -/
def sizeCopyEquiv.{u} (T : Type u) [Fintype T] : sizeCopy.{d} T ≃ T :=
  Equiv.ulift.trans (Fintype.equivFin T).symm

theorem card_sizeCopy.{u} (T : Type u) [Fintype T] :
    Fintype.card (sizeCopy.{d} T) = Fintype.card T :=
  Fintype.card_congr (sizeCopyEquiv T)

end Universes

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **TQI (2.91)**: from the spectral theorem (TQI Corollary 1.4, Mathlib's
`Matrix.IsHermitian.spectral_theorem`), a positive semidefinite `M` is `∑_k u_k u_k*` over the
nonzero eigenvalues, of which there are `rank M`. -/
theorem exists_sum_vecMulVec {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ u : {k // hM.isHermitian.eigenvalues k ≠ 0} → n → ℂ,
      M = ∑ k, vecMulVec (u k) (star (u k)) := by
  set hH := hM.isHermitian
  set lam := hH.eigenvalues
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hspec : M = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rfl
  refine ⟨fun k i => U i k * (Real.sqrt (lam k) : ℝ), ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  have h1 : ∀ k : {k // lam k ≠ 0},
      vecMulVec (fun i => U i k * ((Real.sqrt (lam k) : ℝ) : ℂ))
        (star fun i => U i k * ((Real.sqrt (lam k) : ℝ) : ℂ)) i j =
      U i k * (lam k : ℂ) * star (U j k) := by
    intro k
    have hs : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) = (lam k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg k)]
    simp only [vecMulVec_apply, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc _ = U i k * (((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ)) *
          (starRingEnd ℂ) (U j k) := by ring
      _ = _ := by rw [hs]
  simp only [h1]
  rw [hspec, mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => lam k ≠ 0) (by simp)
    (fun k => U i k * (lam k : ℂ) * star (U j k)),
    Finset.sum_filter_of_ne]
  intro k _ hk h0
  exact hk (by simp [h0])

end Spectral

section KrausExistence

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- `vec` has an inverse. -/
def unvec (u : Y × X → ℂ) : Matrix Y X ℂ := Matrix.of fun y x => u (y, x)

theorem vec_unvec (u : Y × X → ℂ) : vec (unvec u) = u :=
  rfl

/-- **TQI (2.91)–(2.93), statement 3 implies statement 5 of Theorem 2.22.** -/
theorem exists_kraus_of_posSemidef {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (h : (choi Φ).PosSemidef) :
    ∃ (S : Type d) (_ : Fintype S) (A : S → Matrix Y X ℂ),
      Fintype.card S = choiRank Φ ∧ IsKrausRep Φ A A := by
  obtain ⟨u, hu⟩ := exists_sum_vecMulVec h
  let K := {k // h.isHermitian.eigenvalues k ≠ 0}
  let e := sizeCopyEquiv.{d} K
  refine ⟨sizeCopy.{d} K, inferInstance, fun s => unvec (u (e s)), ?_, ?_⟩
  · rw [card_sizeCopy, choiRank, h.isHermitian.rank_eq_card_non_zero_eigs]
  · refine isKrausRep_iff.2 (choi_injective ?_)
    rw [choi_krausMap]
    refine hu.trans ?_
    simp only [vec_unvec]
    exact (Equiv.sum_comp e fun k => vecMulVec (u k) (star (u k))).symm

/-- Every map has a Kraus form: `J(Φ) = ∑_k e_k (J(Φ)* e_k)*` (TQI's use of Corollary 2.21 in the
proof of Theorem 2.26). -/
theorem exists_kraus_of_map (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    ∃ (S : Type d) (_ : Fintype S) (A B : S → Matrix Y X ℂ), IsKrausRep Φ A B := by
  let e := sizeCopyEquiv.{d} (Y × X)
  let u : Y × X → Y × X → ℂ := fun k p => if k = p then 1 else 0
  let v : Y × X → Y × X → ℂ := fun k q => star (choi Φ k q)
  refine ⟨sizeCopy.{d} (Y × X), inferInstance, fun s => unvec (u (e s)), fun s => unvec (v (e s)),
    isKrausRep_iff.2 (choi_injective ?_)⟩
  rw [choi_krausMap]
  simp only [vec_unvec]
  rw [Equiv.sum_comp e fun k => vecMulVec (u k) (star (v k))]
  ext p q
  rw [Matrix.sum_apply]
  simp [vecMulVec_apply, u, v, Finset.sum_ite_eq, ite_mul]

/-- `IsKrausRep` for the stacked operators is the Stinespring form with `Z` a copy of `S`. -/
theorem exists_stinespring_of_kraus {S : Type c} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : S → Matrix Y X ℂ} (h : IsKrausRep Φ A B) :
    IsStinespringRep Φ (krausStack A) (krausStack B) :=
  isStinespringRep_stack_iff.2 h

end KrausExistence

end

end QCertBench.CPTP
