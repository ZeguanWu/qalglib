import QCertBench.CPTP.Main
import QCertBench.DENSITY.Model

/-!
# CPTP: sanity checks on the statement

The hypotheses of `QCertBench.CPTP.Statement` can hold, and the conditions are not vacuous. The first
examples use no result of the main theorem (they were written before the proof); the last section uses
it:

* the partial traces agree with DENSITY's `trB`, `trA` on qubit registers, and they satisfy TQI
  (1.120)–(1.121) (`trB_eq_traceRight`, `trA_eq_traceLeft`, `traceRight_kronecker`,
  `traceLeft_kronecker`);
* `Φ = 0`: the Choi operator and its rank vanish (`choi_zero`, `choiRank_zero`), with an empty Kraus
  alphabet (`isKrausRep_zero`);
* the identity channel (`isChannel_id`, `isKrausRep_id`, `sum_kraus_id`, `choi_id_apply`);
* the completely dephasing channel (`dephase`, `isTracePreserving_dephase`, `isKrausRep_dephase`,
  `sum_kraus_dephase`, `choi_dephase`);
* the transpose map on `ℂ²`: it preserves the trace and is positive, but `T ⊗ 1` is not positive and
  `J(T)` is not positive semidefinite (`isTracePreserving_transpose`, `isPositiveMap_transpose`,
  `not_isPositiveMap_tensorId_transpose`, `not_posSemidef_choi_transpose`), so conditions 1 and 2 of
  Theorem 2.22 say more than positivity;
* a completely positive map that is no channel: `M ↦ 4 M` on `ℂ^X`, `X` nonempty (`four_kraus`,
  `not_isTracePreserving_four`);
* one-element and empty alphabets: every map on the empty alphabet is the zero map with Choi rank
  `0`; the trace map `L(X) → L(ℂ¹)` has the Kraus form with `A_a = e_a*` (`isKrausRep_trace`);
* from the main theorem: `Φ ≠ 0` gives nonempty `X`, `Y` and Choi rank at least `1`, so the book's
  nonempty alphabet exists (`nonempty_of_ne_zero`); complete positivity does not depend on the universe
  (`isCompletelyPositive_universe`); any Kraus alphabet has at least `rank J(Φ)` elements
  (`choiRank_le_card`); a channel maps states to states (`IsChannel.isDensity`); the identity channel
  has Choi rank `1` and the dephasing channel has Choi rank `|X|` (`choiRank_id`,
  `choiRank_dephase`); the transpose map is not completely positive, and `M ↦ 4 M` is completely
  positive but no channel (`not_isCompletelyPositive_transpose`, `isCompletelyPositive_four`,
  `not_isChannel_four`); the empty and one-element alphabets (`isChannel_of_isEmpty`,
  `not_isChannel_of_isEmpty_output`, `isChannel_trace`, `isChannel_prepare_iff`).
-/

namespace QCertBench.CPTP

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

universe a b c

section PartialTrace

open QCertBench.CIRCUIT

/-- `DENSITY`'s `trB` on registers is `traceRight` under the split `Fin.appendEquiv`. -/
theorem trB_eq_traceRight {m n : ℕ} (ρ : Op (m + n)) :
    DENSITY.trB ρ = traceRight (ρ.submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n)) := by
  ext x x'
  rfl

/-- `DENSITY`'s `trA` on registers is `traceLeft` under the split `Fin.appendEquiv`. -/
theorem trA_eq_traceLeft {m n : ℕ} (ρ : Op (m + n)) :
    DENSITY.trA ρ = traceLeft (ρ.submatrix (Fin.appendEquiv m n) (Fin.appendEquiv m n)) := by
  ext y y'
  rfl

end PartialTrace

variable {X : Type a} {Y : Type b} {Z : Type c}

/-- **TQI (1.121)**: `Tr_Z(A ⊗ B) = Tr(B) A`. -/
theorem traceRight_kronecker [Fintype Z] (A : Matrix Y Y ℂ) (B : Matrix Z Z ℂ) :
    traceRight (A ⊗ₖ B) = trace B • A := by
  ext y y'
  simp [traceRight, trace, Finset.mul_sum, mul_comm]

/-- **TQI (1.120)**: `Tr_Y(A ⊗ B) = Tr(A) B`. -/
theorem traceLeft_kronecker [Fintype Y] (A : Matrix Y Y ℂ) (B : Matrix X X ℂ) :
    traceLeft (A ⊗ₖ B) = trace A • B := by
  ext a b
  simp [traceLeft, trace, Finset.sum_mul]

section Examples

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The Choi operator of the zero map is `0`. -/
theorem choi_zero : choi (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) = 0 := by
  simp [choi]

/-- The Choi rank of the zero map is `0`: the alphabet of Theorem 2.22's statement 5 is empty, which
TQI's alphabets (p. 1) are not. So the printed hypothesis `Φ ≠ 0` is needed for statement 5 in the
book's terms; the book does not state this reason (Astra's N3). -/
theorem choiRank_zero : choiRank (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) = 0 := by
  simp [choiRank, choi_zero]

/-- The zero map has the Kraus form over the empty alphabet. -/
theorem isKrausRep_zero :
    IsKrausRep (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) (PEmpty.elim : PEmpty → Matrix Y X ℂ)
      PEmpty.elim := by
  intro M
  simp

/-- `id ⊗ 1_{L(Z)} = id`. -/
theorem tensorId_id (Z : Type c) :
    tensorId (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) Z = LinearMap.id := by
  ext P p q
  rfl

/-- **The identity channel** (TQI Example 2.14). -/
theorem isChannel_id : IsChannel.{c} (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) := by
  refine ⟨fun Z _ P hP => ?_, fun M => rfl⟩
  rwa [tensorId_id]

theorem isKrausRep_id :
    IsKrausRep (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (fun _ : Unit => (1 : Matrix X X ℂ))
      (fun _ => 1) := by
  intro M
  simp

theorem sum_kraus_id : ∑ _c : Unit, (1 : Matrix X X ℂ)ᴴ * 1 = 1 := by
  simp

/-- The entries of `J(id)` are those of `vec(1) vec(1)*`. -/
theorem choi_id_apply (y y' a b : X) :
    choi (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (y, a) (y', b) =
      (1 : Matrix X X ℂ) y a * (1 : Matrix X X ℂ) y' b := by
  rw [choi_apply, LinearMap.id_apply, Matrix.single_apply, one_apply, one_apply]
  by_cases h1 : a = y <;> by_cases h2 : b = y' <;> simp [h1, h2] <;> grind

/-- **The completely dephasing channel** (TQI §2.2.3, p. 94, (2.162)):
`Δ(M) = ∑_a M(a, a) E_{a,a}`. -/
def dephase : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := diagonal fun a => M a a
  map_add' M N := by
    ext a b
    by_cases h : a = b <;> simp [h]
  map_smul' c M := by
    ext a b
    by_cases h : a = b <;> simp [h]

theorem isTracePreserving_dephase : IsTracePreserving (dephase : Matrix X X ℂ →ₗ[ℂ] _) := by
  intro M
  simp [dephase, trace]

theorem isKrausRep_dephase :
    IsKrausRep (dephase : Matrix X X ℂ →ₗ[ℂ] _) (fun a : X => Matrix.single a a (1 : ℂ))
      (fun a => Matrix.single a a 1) := by
  intro M
  ext x y
  have h : ∀ a : X, (Matrix.single a a (1 : ℂ) * M * (Matrix.single a a (1 : ℂ))ᴴ) x y =
      if x = a ∧ y = a then M a a else 0 := by
    intro a
    rw [conjTranspose_single, star_one, Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.single_apply]
    simp [eq_comm, and_comm]
  rw [Matrix.sum_apply]
  simp only [h]
  by_cases hxy : x = y
  · subst hxy
    simp [dephase]
  · simp [dephase, hxy, ite_and]
    grind

theorem sum_kraus_dephase :
    ∑ a : X, (Matrix.single a a (1 : ℂ))ᴴ * Matrix.single a a 1 = 1 := by
  simp only [conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
  ext x y
  rw [Matrix.sum_apply, one_apply]
  simp only [Matrix.single_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp [h, ite_and]

/-- `J(Δ)` is `∑_a E_{a,a} ⊗ E_{a,a}`: entry `((y, a), (y', b))` is `1` exactly when
`y = y' = a = b`. -/
theorem choi_dephase (y y' a b : X) :
    choi (dephase : Matrix X X ℂ →ₗ[ℂ] _) (y, a) (y', b) =
      if y = y' ∧ a = b ∧ y = a then 1 else 0 := by
  rw [choi_apply]
  simp only [dephase, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply, Matrix.single_apply]
  by_cases h1 : y = y' <;> by_cases h2 : a = b <;> by_cases h3 : y = a <;> simp_all <;> grind

/-- **The transpose map** `T(M) = Mᵀ`. -/
def transposeMap : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun M := Mᵀ
  map_add' M N := transpose_add M N
  map_smul' c M := transpose_smul c M

theorem isTracePreserving_transpose : IsTracePreserving (transposeMap : Matrix X X ℂ →ₗ[ℂ] _) :=
  fun M => trace_transpose M

theorem isPositiveMap_transpose : IsPositiveMap (transposeMap : Matrix X X ℂ →ₗ[ℂ] _) :=
  fun _ hP => hP.transpose

/-- The test vector `e₀₁ − e₁₀` on `ℂ² ⊗ ℂ²`. -/
private def swapVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

private lemma not_posSemidef_of_swap {S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ∀ p q : Fin 2 × Fin 2, S p q = (1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.2 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.1) : ¬ S.PosSemidef := by
  intro hS
  have h0 := (posSemidef_iff_dotProduct_mulVec.1 hS).2 swapVec
  have hval : star swapVec ⬝ᵥ (S *ᵥ swapVec) = -2 := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, h, swapVec, one_apply]
    norm_num
  rw [hval] at h0
  have := (Complex.le_def.1 h0).1
  norm_num at this

/-- `J(T)` on `ℂ²` is the swap operator, which is not positive semidefinite. -/
theorem not_posSemidef_choi_transpose :
    ¬ (choi (transposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _)).PosSemidef := by
  refine not_posSemidef_of_swap fun p q => ?_
  obtain ⟨y, a⟩ := p
  obtain ⟨y', b⟩ := q
  fin_cases y <;> fin_cases a <;> fin_cases y' <;> fin_cases b <;>
    simp [choi_apply, transposeMap, Matrix.single_apply, one_apply]

/-- `T ⊗ 1_{L(ℂ²)}` is not positive: it maps `vec(1) vec(1)*` to the swap operator. So the transpose
map is positive but not completely positive. -/
theorem not_isPositiveMap_tensorId_transpose :
    ¬ IsPositiveMap (tensorId (transposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) (Fin 2)) := by
  intro h
  have hP : (vecMulVec (vec (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (star (vec (1 : Matrix (Fin 2) (Fin 2) ℂ)))).PosSemidef :=
    posSemidef_vecMulVec_self_star _
  refine not_posSemidef_of_swap (fun p q => ?_) (h _ hP)
  obtain ⟨y, a⟩ := p
  obtain ⟨y', b⟩ := q
  fin_cases y <;> fin_cases a <;> fin_cases y' <;> fin_cases b <;>
    simp [tensorId, transposeMap, vecMulVec_apply, vec, one_apply]

/-- `M ↦ 4 M` has a Kraus form with one operator `2 · 1`. -/
theorem four_kraus :
    IsKrausRep ((4 : ℂ) • LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)
      (fun _ : Unit => (2 : ℂ) • (1 : Matrix X X ℂ)) (fun _ => (2 : ℂ) • 1) := by
  intro M
  ext x y
  simp [conjTranspose_smul]
  ring

/-- `M ↦ 4 M` does not preserve the trace on a nonempty alphabet. -/
theorem not_isTracePreserving_four [Nonempty X] :
    ¬ IsTracePreserving ((4 : ℂ) • LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) := by
  intro h
  have h1 := h 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, trace_smul, trace_one, smul_eq_mul] at h1
  have hc : (Fintype.card X : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have : (4 : ℂ) = 1 := by
    apply mul_right_cancel₀ hc
    rw [h1, one_mul]
  norm_num at this

/-- Over the empty alphabet the only map is `0`, and its Choi rank is `0`. -/
theorem choiRank_of_isEmpty [IsEmpty X] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    Φ = 0 ∧ choiRank Φ = 0 := by
  have h : Φ = 0 := by
    ext M y y'
    rw [show M = 0 from Subsingleton.elim _ _]
    simp
  exact ⟨h, by rw [h, choiRank_zero]⟩

/-- **The trace map** `L(X) → L(ℂ¹)` (TQI (2.57)), with `A_a = e_a*` as a one-row matrix. -/
def traceMap : Matrix X X ℂ →ₗ[ℂ] Matrix Unit Unit ℂ where
  toFun M := Matrix.of fun _ _ => trace M
  map_add' M N := by
    ext
    simp
  map_smul' c M := by
    ext
    simp

theorem isKrausRep_trace :
    IsKrausRep (traceMap : Matrix X X ℂ →ₗ[ℂ] _)
      (fun a : X => Matrix.of fun (_ : Unit) x => if a = x then (1 : ℂ) else 0)
      (fun a => Matrix.of fun _ x => if a = x then (1 : ℂ) else 0) := by
  intro M
  ext u v
  simp [traceMap, trace, Matrix.sum_apply, mul_apply, conjTranspose_apply, ite_and, mul_ite,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

end Examples

section Theorem

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A nonzero map has nonempty `X`, `Y` and Choi rank at least `1`, so with `Φ ≠ 0` the alphabet of
Theorem 2.22's statement 5 is one of the book's, which are nonempty. -/
theorem nonempty_of_ne_zero {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (h : Φ ≠ 0) :
    Nonempty X ∧ Nonempty Y ∧ 0 < choiRank Φ := by
  have hX : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    exact h (choiRank_of_isEmpty Φ).1
  have hY : Nonempty Y := by
    by_contra hY
    rw [not_nonempty_iff] at hY
    exact h (LinearMap.ext fun M => Subsingleton.elim _ _)
  refine ⟨hX, hY, Nat.pos_of_ne_zero fun h0 => h ?_⟩
  have hJ : choi Φ = 0 := by
    rw [choiRank, Matrix.rank] at h0
    have h1 : (choi Φ).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
    ext p q
    have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single q 1)) p
    simpa using h2
  exact choi_injective (hJ.trans choi_zero.symm)

/-- `IsCompletelyPositive` does not depend on the universe of `Z` (reading R4). -/
theorem isCompletelyPositive_universe (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsCompletelyPositive.{c} Φ ↔ IsCompletelyPositive.{0} Φ := by
  refine ⟨fun h Z _ => isPositiveMap_tensorId_of_equiv Φ (sizeCopyEquiv.{c} Z).symm
    (h (sizeCopy.{c} Z)), fun h Z _ => isPositiveMap_tensorId_of_equiv Φ (sizeCopyEquiv.{0} Z).symm
    (h (sizeCopy.{0} Z))⟩

/-- Any Kraus alphabet has at least `rank J(Φ)` elements, so statement 5 of Theorem 2.22 has the
smallest size. The book does not claim this; it is a check of `choiRank`. -/
theorem choiRank_le_card {S : Type c} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A : S → Matrix Y X ℂ} (h : IsKrausRep Φ A A) : choiRank Φ ≤ Fintype.card S := by
  let B : Matrix (Y × X) S ℂ := Matrix.of fun p c => A c p.1 p.2
  have hJ : choi Φ = B * Bᴴ := by
    rw [isKrausRep_iff.1 h, choi_krausMap]
    ext p q
    simp [Matrix.sum_apply, mul_apply, vecMulVec_apply, vec, B]
  rw [choiRank, hJ, rank_self_mul_conjTranspose]
  exact rank_le_card_width B

/-- A channel maps density operators to density operators (TQI p. 73). -/
theorem IsChannel.isDensity {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} (h : IsChannel.{c} Φ)
    {ρ : Matrix X X ℂ} (hρ : DENSITY.IsDensity ρ) : DENSITY.IsDensity (Φ ρ) := by
  obtain ⟨S, i, A, -, hr⟩ := exists_kraus_of_posSemidef.{a, b, 0}
    (posSemidef_choi_of_isCompletelyPositive h.1)
  refine ⟨?_, (h.2 ρ).trans hρ.2⟩
  rw [hr ρ]
  exact posSemidef_sum _ fun c _ => hρ.1.mul_mul_conjTranspose_same _

theorem choiRank_id [Nonempty X] :
    choiRank (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) = 1 := by
  have h0 : (LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (1 : Matrix X X ℂ)
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx := congrFun (congrFun this x) x
    simp at hx
  have hle := choiRank_le_card (isKrausRep_id (X := X))
  have hpos := (nonempty_of_ne_zero h0).2.2
  simp only [Fintype.card_unit] at hle
  omega

/-- The dephasing channel is a channel, with Choi rank `|X|`. -/
theorem isChannel_dephase : IsChannel.{c} (dephase : Matrix X X ℂ →ₗ[ℂ] _) :=
  ⟨isCompletelyPositive_of_kraus isKrausRep_dephase, isTracePreserving_dephase⟩

theorem choiRank_dephase : choiRank (dephase : Matrix X X ℂ →ₗ[ℂ] _) = Fintype.card X := by
  have hJ : choi (dephase : Matrix X X ℂ →ₗ[ℂ] _) =
      diagonal fun p : X × X => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨y, a⟩ ⟨y', b⟩
    rw [choi_dephase, diagonal_apply]
    by_cases h1 : y = a <;> by_cases h2 : y' = b <;> by_cases h3 : y = y' <;> simp_all <;> grind
  rw [choiRank, hJ, rank_diagonal]
  let f : {p : X × X // (if p.1 = p.2 then (1 : ℂ) else 0) ≠ 0} ≃ X :=
    { toFun := fun p => p.1.1
      invFun := fun a => ⟨(a, a), by simp⟩
      left_inv := fun p => by
        obtain ⟨⟨y, a⟩, hp⟩ := p
        have : y = a := by
          by_contra hne
          simp [hne] at hp
        subst this
        rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr f

/-- **The transpose map is positive but not completely positive** (TQI Theorem 2.22 is not vacuous;
statements 1 and 2 are strictly stronger than positivity). -/
theorem not_isCompletelyPositive_transpose :
    ¬ IsCompletelyPositive.{c} (transposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _) :=
  fun h => not_posSemidef_choi_transpose (posSemidef_choi_of_isCompletelyPositive h)

theorem isCompletelyPositive_four :
    IsCompletelyPositive.{c} ((4 : ℂ) • LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :=
  isCompletelyPositive_of_kraus four_kraus

theorem not_isChannel_four [Nonempty X] :
    ¬ IsChannel.{c} ((4 : ℂ) • LinearMap.id : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :=
  fun h => not_isTracePreserving_four h.2

/-- On the empty alphabet the zero map is a channel, a local derivation (reading R2). -/
theorem isChannel_of_isEmpty [IsEmpty X] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsChannel.{c} Φ := by
  have h0 : Φ = 0 := (choiRank_of_isEmpty Φ).1
  subst h0
  refine ⟨fun Z _ P _ => ?_, fun M => ?_⟩
  · have : tensorId (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) Z P = 0 := by
      ext p q
      rfl
    rw [this]
    exact PosSemidef.zero
  · simp [trace]

/-- A nonempty `X` has no channel into the empty `Y` (reading R2). -/
theorem not_isChannel_of_isEmpty_output [Nonempty X] [IsEmpty Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : ¬ IsChannel.{c} Φ := by
  intro h
  have h1 := h.2 1
  have h2 : trace (Φ 1) = 0 := by simp [trace]
  rw [h2, trace_one] at h1
  exact Fintype.card_ne_zero (α := X) (by exact_mod_cast h1.symm)

/-- **The trace map is a channel** (TQI Corollary 2.19), `Y` a one-element alphabet. -/
theorem isChannel_trace : IsChannel.{c} (traceMap : Matrix X X ℂ →ₗ[ℂ] _) := by
  refine ⟨isCompletelyPositive_of_kraus isKrausRep_trace, fun M => ?_⟩
  simp [traceMap, trace]

/-- **State preparation** (TQI (2.55)), `X` a one-element alphabet: `α ↦ αρ`. -/
def prepare (ρ : Matrix Y Y ℂ) : Matrix Unit Unit ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun M := M () () • ρ
  map_add' M N := by
    simp [add_smul]
  map_smul' c M := by
    simp [mul_smul]

/-- `α ↦ αρ` is a channel exactly when `ρ` is a density operator (TQI p. 75, with Corollary 2.27). -/
theorem isChannel_prepare_iff (ρ : Matrix Y Y ℂ) :
    IsChannel.{c} (prepare ρ) ↔ DENSITY.IsDensity ρ := by
  have hJ : ∀ y y', choi (prepare ρ) (y, ()) (y', ()) = ρ y y' := by
    intro y y'
    rw [choi_apply]
    simp [prepare, Matrix.single_apply]
  have htr : traceLeft (choi (prepare ρ)) = 1 ↔ trace ρ = 1 := by
    constructor
    · intro h
      have := congrFun (congrFun h ()) ()
      simpa [traceLeft, hJ, trace] using this
    · intro h
      ext ⟨⟩ ⟨⟩
      simp only [traceLeft, of_apply, hJ, one_apply_eq]
      simpa [trace] using h
  have hpsd : (choi (prepare ρ)).PosSemidef ↔ ρ.PosSemidef := by
    have hsub : choi (prepare ρ) = ρ.submatrix Prod.fst Prod.fst := by
      ext ⟨y, ⟨⟩⟩ ⟨y', ⟨⟩⟩
      exact hJ y y'
    have hsub' : ρ = (choi (prepare ρ)).submatrix (fun y => (y, ())) (fun y => (y, ())) := by
      ext y y'
      exact (hJ y y').symm
    constructor
    · intro h
      rw [hsub']
      exact h.submatrix _
    · intro h
      rw [hsub]
      exact h.submatrix _
  rw [isChannel_iff_choi, hpsd, htr]
  rfl

end Theorem

end

end QCertBench.CPTP
