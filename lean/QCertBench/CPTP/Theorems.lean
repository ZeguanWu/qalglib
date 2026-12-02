import QCertBench.CPTP.Basic

/-!
# CPTP: TQI Theorem 2.22, Theorem 2.26 and Corollary 2.27

* `tfae_cp`: the cycle of TQI p. 83 for every `Φ`, `Φ = 0` included:
  `(1) ⇒ (2) ⇒ (3) ⇒ (5) ⇒ (4) ⇒ (1)`, `(3) ⇒ (7) ⇒ (6) ⇒ (1)`. Two local differences from the book
  (`ITEM.md`, R14, "Proof route"): `(5) ⇒ (7)` goes through `(3)`, to change the universe of
  the alphabet, and `(6) ⇒ (1)` goes through `(4)` by Proposition 2.20, not Corollary 2.19.
* `tfae_tp`: the cycle of TQI pp. 88–89.
* `tfae_channel`: "Theorems 2.22 and 2.26 can be combined" (TQI p. 89).
-/

namespace QCertBench.CPTP

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

universe a b c d e

variable {X : Type a} {Y : Type b}

section CP

variable [Fintype X] [DecidableEq X]

/-- The entry of `(A ⊗ 1) P (B ⊗ 1)*` at `((y, z), (y', z'))` is the entry `(y, y')` of `A` times
the block `(z, z')` of `P` times `B*`. -/
theorem kronecker_one_mul_mul_apply {Z : Type c} [Fintype Z] [DecidableEq Z] (A B : Matrix Y X ℂ)
    (P : Matrix (X × Z) (X × Z) ℂ) (y y' : Y) (z z' : Z) :
    ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * P * (B ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ) (y, z) (y', z') =
      (A * (Matrix.of fun x x' => P (x, z) (x', z')) * Bᴴ) y y' := by
  simp [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite, ite_mul, apply_ite (star : ℂ → ℂ), Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **TQI (2.95)–(2.96)**: `(Φ ⊗ 1)(P) = ∑_c (A_c ⊗ 1) P (B_c ⊗ 1)*`. -/
theorem tensorId_krausMap_eq {S : Type d} [Fintype S] {Z : Type c} [Fintype Z] [DecidableEq Z]
    (A B : S → Matrix Y X ℂ) (P : Matrix (X × Z) (X × Z) ℂ) :
    tensorId (krausMap A B) Z P =
      ∑ c, (A c ⊗ₖ (1 : Matrix Z Z ℂ)) * P * (B c ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  rw [Matrix.sum_apply]
  simp only [kronecker_one_mul_mul_apply]
  rw [← Matrix.sum_apply]
  rfl

/-- **Statement 4 implies statement 1 of Theorem 2.22**: TQI (2.95)–(2.96). -/
theorem isCompletelyPositive_of_kraus [Fintype Y] {S : Type d} [Fintype S]
    {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {A : S → Matrix Y X ℂ} (h : IsKrausRep Φ A A) :
    IsCompletelyPositive.{c} Φ := by
  intro Z _ P hP
  classical
  rw [isKrausRep_iff.1 h]
  change (tensorId (krausMap A A) Z P).PosSemidef
  rw [tensorId_krausMap_eq]
  exact posSemidef_sum _ fun c _ => hP.mul_mul_conjTranspose_same _

/-- **Statements 1, 2, 3 of Theorem 2.22**: (2.89)–(2.90), with `Z` a copy of `X`. -/
theorem posSemidef_choi_of_isPositiveMap {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (h : IsPositiveMap (tensorId Φ X)) : (choi Φ).PosSemidef := by
  rw [choi_eq_tensorId]
  exact h _ posSemidef_vec_one

theorem posSemidef_choi_of_isCompletelyPositive {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    (h : IsCompletelyPositive.{c} Φ) : (choi Φ).PosSemidef :=
  posSemidef_choi_of_isPositiveMap
    (isPositiveMap_tensorId_of_equiv Φ (sizeCopyEquiv.{c} X).symm (h (sizeCopy.{c} X)))

variable [Fintype Y] [DecidableEq Y]

/-- The seven statements of TQI Theorem 2.22 are equivalent for every `Φ`. -/
theorem tfae_cp (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : (cpConditions.{c, d, e} Φ).TFAE := by
  unfold cpConditions
  tfae_have 1 → 2 := fun h =>
    isPositiveMap_tensorId_of_equiv Φ (sizeCopyEquiv.{c} X).symm (h (sizeCopy.{c} X))
  tfae_have 2 → 3 := posSemidef_choi_of_isPositiveMap
  tfae_have 3 → 5 := fun h => by
    obtain ⟨S, i, A, hc, hr⟩ := exists_kraus_of_posSemidef.{a, b, d} h
    exact ⟨S, i, A, hc, hr⟩
  tfae_have 5 → 4 := fun ⟨S, i, A, _, h⟩ => ⟨S, i, A, h⟩
  tfae_have 4 → 1 := fun ⟨S, i, A, h⟩ => isCompletelyPositive_of_kraus h
  tfae_have 3 → 7 := fun h => by
    obtain ⟨S, i, A, hc, hr⟩ := exists_kraus_of_posSemidef.{a, b, e} h
    exact ⟨S, i, krausStack A, hc, exists_stinespring_of_kraus hr⟩
  tfae_have 7 → 6 := fun ⟨Z, i, A, _, h⟩ => ⟨Z, i, A, h⟩
  tfae_have 6 → 1 := fun ⟨Z, i, A, h⟩ => isCompletelyPositive_of_kraus (isStinespringRep_iff_unstack.1 h)
  tfae_finish

end CP

/-- The claim `Theorem_2_22`. The hypothesis `Φ ≠ 0` is printed, and not used. -/
theorem theorem_2_22 : Theorem_2_22.{a, b, c, d, e} :=
  fun _ _ _ _ _ _ Φ _ => tfae_cp Φ

/-- The claim `ZeroMapCase`. -/
theorem zeroMapCase : ZeroMapCase.{a, b, c, d, e} := by
  intro X Y _ _ _ _ p hp
  have h3 : (choi (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)).PosSemidef := by
    have : choi (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) = 0 := by simp [choi]
    rw [this]
    exact PosSemidef.zero
  refine (tfae_cp.{a, b, c, d, e} (0 : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) p hp _ ?_).2 h3
  simp [cpConditions]

section TP

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **TQI (2.122)–(2.123)** at `1_Y`: `Φ*(1_Y) = ∑_c A_c* B_c`. -/
theorem hsAdjoint_one_of_kraus {S : Type d} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : S → Matrix Y X ℂ} (h : IsKrausRep Φ A B) :
    hsAdjoint Φ 1 = ∑ c, (A c)ᴴ * B c := by
  ext a b
  have hentry : ∀ y y', Φ (Matrix.single a b 1) y y' = ∑ c, A c y a * star (B c y' b) := by
    intro y y'
    rw [h, Matrix.sum_apply]
    simp only [mul_single_mul_apply]
  rw [hsAdjoint_apply, Matrix.sum_apply, Matrix.mul_one]
  simp only [trace, diag_apply, conjTranspose_apply, hentry, mul_apply, star_sum, star_mul',
    star_star]
  rw [Finset.sum_comm]

/-- **TQI (2.125)** at `1_Y`: `Φ*(1_Y) = A* B`. -/
theorem hsAdjoint_one_of_stinespring {Z : Type e} [Fintype Z] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A B : Matrix (Y × Z) X ℂ} (h : IsStinespringRep Φ A B) :
    hsAdjoint Φ 1 = Aᴴ * B := by
  rw [hsAdjoint_one_of_kraus (isStinespringRep_iff_unstack.1 h), ← conjTranspose_stack_mul,
    krausStack_unstack, krausStack_unstack]

theorem hsInner_one {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) :
    HELSTROM.hsInner 1 M = trace M := by
  simp [HELSTROM.hsInner]

/-- **TQI (2.118)–(2.120)**. -/
theorem isTracePreserving_iff_isUnital (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsTracePreserving Φ ↔ IsUnital (hsAdjoint Φ) := by
  constructor
  · intro h
    refine eq_of_hsInner_eq fun M => ?_
    rw [hsInner_hsAdjoint, hsInner_one, hsInner_one, h]
  · intro h M
    have h2 := hsInner_hsAdjoint Φ 1 M
    rw [h, hsInner_one, hsInner_one] at h2
    exact h2.symm

/-- **TQI (2.126)–(2.128)**. -/
theorem isTracePreserving_iff_traceLeft (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsTracePreserving Φ ↔ traceLeft (choi Φ) = 1 := by
  have hentry : ∀ a b, traceLeft (choi Φ) a b = trace (Φ (Matrix.single a b 1)) := by
    intro a b
    simp only [traceLeft, of_apply, choi_apply, trace, diag_apply]
  have htr : ∀ a b : X, trace (Matrix.single a b (1 : ℂ)) = (1 : Matrix X X ℂ) a b := by
    intro a b
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Matrix.trace_single_eq_of_ne]
  constructor
  · intro h
    ext a b
    rw [hentry, h, htr]
  · intro h
    have heq : (traceLinearMap Y ℂ ℂ).comp Φ = traceLinearMap X ℂ ℂ := by
      refine linearMap_ext_single fun a b => ?_
      change trace (Φ (Matrix.single a b 1)) = trace (Matrix.single a b 1)
      rw [← hentry, h, htr]
    exact fun M => LinearMap.congr_fun heq M

/-- The seven statements of TQI Theorem 2.26 are equivalent. -/
theorem tfae_tp (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) : (tpConditions.{d, e} Φ).TFAE := by
  unfold tpConditions
  tfae_have 1 ↔ 2 := isTracePreserving_iff_isUnital Φ
  tfae_have 1 ↔ 3 := isTracePreserving_iff_traceLeft Φ
  tfae_have 2 → 5 := fun h S _ A B hr => by
    rw [← hsAdjoint_one_of_kraus hr]
    exact h
  tfae_have 5 → 4 := fun h => by
    obtain ⟨S, i, A, B, hr⟩ := exists_kraus_of_map.{a, b, d} Φ
    exact ⟨S, i, A, B, hr, h S A B hr⟩
  tfae_have 4 → 2 := fun ⟨S, i, A, B, hr, h⟩ => by
    rw [IsUnital, hsAdjoint_one_of_kraus hr, h]
  tfae_have 2 → 7 := fun h Z _ A B hr => by
    rw [← hsAdjoint_one_of_stinespring hr]
    exact h
  tfae_have 7 → 6 := fun h => by
    obtain ⟨S, i, A, B, hr⟩ := exists_kraus_of_map.{a, b, e} Φ
    exact ⟨S, i, krausStack A, krausStack B, exists_stinespring_of_kraus hr,
      h S _ _ (exists_stinespring_of_kraus hr)⟩
  tfae_have 6 → 2 := fun ⟨Z, i, A, B, hr, h⟩ => by
    rw [IsUnital, hsAdjoint_one_of_stinespring hr, h]
  tfae_finish

/-- A channel in Kraus form has `∑ A_c* A_c = 1`. -/
theorem sum_kraus_eq_one_of_tp {S : Type d} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A : S → Matrix Y X ℂ} (ht : IsTracePreserving Φ) (hr : IsKrausRep Φ A A) :
    ∑ c, (A c)ᴴ * A c = 1 := by
  rw [← hsAdjoint_one_of_kraus hr]
  exact (isTracePreserving_iff_isUnital Φ).1 ht

theorem isTracePreserving_of_kraus {S : Type d} [Fintype S] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {A : S → Matrix Y X ℂ} (hs : ∑ c, (A c)ᴴ * A c = 1) (hr : IsKrausRep Φ A A) :
    IsTracePreserving Φ := by
  rw [isTracePreserving_iff_isUnital, IsUnital, hsAdjoint_one_of_kraus hr, hs]

/-- The six statements of TQI Corollary 2.27 are equivalent: "Theorems 2.22 and 2.26 can be
combined". -/
theorem tfae_channel (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    (channelConditions.{c, d, e} Φ).TFAE := by
  unfold channelConditions
  tfae_have 1 → 2 := fun h =>
    ⟨posSemidef_choi_of_isCompletelyPositive h.1, (isTracePreserving_iff_traceLeft Φ).1 h.2⟩
  tfae_have 2 → 4 := fun ⟨hp, ht⟩ => by
    obtain ⟨S, i, A, hc, hr⟩ := exists_kraus_of_posSemidef.{a, b, d} hp
    exact ⟨S, i, A, hc, sum_kraus_eq_one_of_tp ((isTracePreserving_iff_traceLeft Φ).2 ht) hr, hr⟩
  tfae_have 4 → 3 := fun ⟨S, i, A, _, hs, hr⟩ => ⟨S, i, A, hs, hr⟩
  tfae_have 3 → 1 := fun ⟨S, i, A, hs, hr⟩ =>
    ⟨isCompletelyPositive_of_kraus hr, isTracePreserving_of_kraus hs hr⟩
  tfae_have 2 → 6 := fun ⟨hp, ht⟩ => by
    obtain ⟨S, i, A, hc, hr⟩ := exists_kraus_of_posSemidef.{a, b, e} hp
    refine ⟨S, i, krausStack A, hc, ?_, exists_stinespring_of_kraus hr⟩
    rw [IsIsometry, conjTranspose_stack_mul]
    exact sum_kraus_eq_one_of_tp ((isTracePreserving_iff_traceLeft Φ).2 ht) hr
  tfae_have 6 → 5 := fun ⟨Z, i, A, _, hs, hr⟩ => ⟨Z, i, A, hs, hr⟩
  tfae_have 5 → 1 := fun ⟨Z, i, A, hs, hr⟩ => by
    refine ⟨isCompletelyPositive_of_kraus (isStinespringRep_iff_unstack.1 hr), ?_⟩
    rw [isTracePreserving_iff_isUnital, IsUnital, hsAdjoint_one_of_stinespring hr]
    exact hs
  tfae_finish

/-- Statements 1 and 2 of TQI Corollary 2.27, for direct use. -/
theorem isChannel_iff_choi (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ) :
    IsChannel.{c} Φ ↔ (choi Φ).PosSemidef ∧ traceLeft (choi Φ) = 1 := by
  refine ⟨fun h => ⟨posSemidef_choi_of_isCompletelyPositive h.1,
    (isTracePreserving_iff_traceLeft Φ).1 h.2⟩, fun ⟨hp, ht⟩ => ?_⟩
  obtain ⟨S, i, A, -, hr⟩ := exists_kraus_of_posSemidef.{a, b, 0} hp
  exact ⟨isCompletelyPositive_of_kraus hr, (isTracePreserving_iff_traceLeft Φ).2 ht⟩

end TP

/-- The claim `Theorem_2_26`. -/
theorem theorem_2_26 : Theorem_2_26.{a, b, d, e} :=
  fun _ _ _ _ _ _ Φ => tfae_tp Φ

/-- The claim `Corollary_2_27`. -/
theorem corollary_2_27 : Corollary_2_27.{a, b, c, d, e} :=
  fun _ _ _ _ _ _ Φ => tfae_channel Φ

end

end QCertBench.CPTP
