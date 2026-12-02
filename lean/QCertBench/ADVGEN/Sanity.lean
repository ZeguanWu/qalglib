import QCertBench.ADVGEN.Main
import QCertBench.ADVPOS.Sanity

/-!
# ADVGEN: non-vacuity and definition checks

Not part of the proof. This file shows the following, before the proof.

* **The query.** `rootPhaseQuery_two`: for `q = 2`, the source's phase query is `ADVPOS.phaseQuery`.
* **All hypotheses at once, with a negative weight.** `one_letter`: for one variable over `Fin q`, every
  `q ≥ 1`, an exact one-query algorithm with `ε = 0`, a projective measurement, and the adversary matrix
  with all off-diagonal entries `-1` between different values. For `q ≥ 2` that matrix is not `0`
  (`negGamma_ne_zero`) and has a negative entry. `q = 3` is an example with three output values, and
  `q = 2` a Boolean one (`one_bit_phase` also has the phase query).

Written after the proof (they use it, or its route lemmas):

* **The progress function.** `reducedInput_eq_sum`: `reducedInput` is the reduced density matrix of the
  source's `|Ψ^t⟩`. `hsInner_im_eq_zero`: `W^t` is real, as the source notes.
* **The constants.** `advGenConstant_pos_iff`: the general constant is positive exactly for
  `ε < (2 - √2)/4` on `0 ≤ ε ≤ 1/2`. `advConstant_pos` of `ADVPOS` is the Boolean case.
* **One variable.** `advRatio_one_letter`, `advPM_one_letter`: every `Γ ≠ 0` has ratio `1`, so `ADV^± = 1`;
  `one_letter_bound`: Theorem 2 gives `1/2 ≤ T`, for the exact algorithm with `T = 1`.
* **`ε ≤ 1/2` cannot be dropped in the Boolean form.** `boolean_false_at_one`.
* **A real example with mixed signs.** OR on `n + 1` bits, on the inputs `{0} ∪ {weight one}`, with a `Γ`
  that has both signs (`starGamma_neg`, `starGamma_pos`): `sqrt_le_advPM`, so `√(n + 1) ≤ ADV^±`, and
  `or_bound`, the bound of order `√(n + 1)`. `scan_computesOn`: an exact algorithm in the model satisfies
  all hypotheses for every `n`.
-/

namespace QCertBench.ADVGEN

open Matrix Finset QCertBench.HELSTROM QCertBench.ADVPOS
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

/-! ## The query for `q = 2` -/

/-- For `q = 2` the source's query is the phase query of `ADVPOS`. -/
lemma rootPhaseQuery_two {P Z : Type*} [DecidableEq P] [DecidableEq Z] (x : P → Fin 2) :
    rootPhaseQuery Z x = phaseQuery Z x := by
  simp only [rootPhaseQuery, phaseQuery]
  congr 1
  funext w
  have h : (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) * (((w.2.1 : ℕ) : ℂ) * ((x w.1 : ℕ) : ℂ))) =
      (((w.2.1 : ℕ) * (x w.1 : ℕ) : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-! ## The progress function -/

section Progress

variable {W I : Type*} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

omit [DecidableEq W] [Fintype I] [DecidableEq I] in
/-- `reducedInput` is the reduced density matrix of the source's `|Ψ^t⟩ = ∑_x δ_x|x⟩|ψ_x^t⟩`: the entry at
`(x, y)` is the sum over the accessible memory of the amplitudes at `|x⟩|w⟩` and `|y⟩|w⟩`. -/
lemma reducedInput_eq_sum [DecidableEq W] (A : Algorithm W) (Q : I → Matrix W W ℂ) (δ : I → ℂ) (t : ℕ)
    (x y : I) :
    reducedInput A Q δ t x y =
      ∑ w, (δ x * A.stateAfter (Q x) t w) * star (δ y * A.stateAfter (Q y) t w) := by
  rw [reducedInput, Matrix.of_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [RCLike.inner_apply, star_mul', Complex.star_def]
  ring

omit [DecidableEq I] in
/-- **`HLS07` §3, p. 7**: "Note that `W^t` is real, as both `Γ` and `ρ^{(t)}` are Hermitian." -/
lemma hsInner_im_eq_zero (A : Algorithm W) (Q : I → Matrix W W ℂ) {Γ : Matrix I I ℂ}
    (hΓ : Γ.IsHermitian) (δ : I → ℂ) (t : ℕ) :
    (hsInner Γ (reducedInput A Q δ t)).im = 0 := by
  rw [hsInner_reducedInput, Complex.conj_im, neg_eq_zero, ← Complex.conj_eq_iff_im]
  simp only [pairing, map_sum, map_mul, inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← Complex.star_def, hΓ.apply]

end Progress

/-! ## The constants -/

lemma advGenConstant_zero : advGenConstant 0 = 1 / 2 := by
  simp [advGenConstant]

lemma advConstant_zero : advConstant 0 = 1 / 2 := by
  simp [advConstant]

/-- **The range where the general form says something.** On the source's range of `ε`, the general constant
is positive exactly when `ε < (2 - √2)/4 ≈ 0.146`. -/
theorem advGenConstant_pos_iff {ε : ℝ} (h1 : ε ≤ 1 / 2) :
    0 < advGenConstant ε ↔ ε < (2 - √2) / 4 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hfac : (ε - (2 - √2) / 4) * (ε - (2 + √2) / 4) * 8 = 8 * ε ^ 2 - 8 * ε + 1 := by
    nlinarith
  have hright : ε - (2 + √2) / 4 < 0 := by linarith
  rw [advGenConstant]
  constructor
  · intro h
    have hB : 0 < (1 - 2 * ε) / 2 := by
      have := Real.sqrt_nonneg (ε * (1 - ε))
      linarith
    have hlt : √(ε * (1 - ε)) < (1 - 2 * ε) / 2 := by linarith
    have hsq := (Real.sqrt_lt' hB).1 hlt
    by_contra hge
    push Not at hge
    have := mul_nonneg (sub_nonneg.2 hge) (neg_nonneg.2 hright.le)
    nlinarith
  · intro h
    have hB : 0 < (1 - 2 * ε) / 2 := by
      have : (2 - √2) / 4 < 1 / 2 := by linarith
      linarith
    have hprod : 0 < (ε - (2 - √2) / 4) * (ε - (2 + √2) / 4) :=
      mul_pos_of_neg_of_neg (by linarith) hright
    have hlt : √(ε * (1 - ε)) < (1 - 2 * ε) / 2 := by
      refine (Real.sqrt_lt' hB).2 ?_
      nlinarith
    linarith

/-! ## One variable: all hypotheses at once -/

section OneLetter

variable (q : ℕ)

/-- The inputs: all values of one variable over `Fin q`. -/
abbrev oneInputs : Finset (Unit → Fin q) := Finset.univ

/-- The function: the value of the variable. -/
def oneF : oneInputs q → Fin q := fun x => x.1 ()

/-- The adversary matrix with `-1` between inputs with different values, and `0` elsewhere. -/
def negGamma : Matrix (oneInputs q) (oneInputs q) ℂ :=
  Matrix.of fun x y => if oneF q x = oneF q y then 0 else -1

lemma negGamma_isAdversary : IsAdversaryMatrix (oneF q) (negGamma q) := by
  refine ⟨?_, fun x y h => ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, negGamma, Matrix.of_apply, eq_comm (a := oneF q y)]
    split_ifs <;> simp
  · simp [negGamma, h]

/-- For two different values, the entry of `negGamma` is negative. -/
lemma negGamma_entry {x y : oneInputs q} (h : oneF q x ≠ oneF q y) : negGamma q x y = -1 := by
  simp [negGamma, h]

/-- With at least two values, `negGamma` is not `0`. -/
lemma negGamma_ne_zero [NeZero q] (hq : 2 ≤ q) : negGamma q ≠ 0 := by
  intro h
  have h0 : (0 : Fin q) ≠ ⟨1, hq⟩ := by
    intro he
    have := congrArg Fin.val he
    simp at this
  let x : oneInputs q := ⟨fun _ => 0, Finset.mem_univ _⟩
  let y : oneInputs q := ⟨fun _ => ⟨1, hq⟩, Finset.mem_univ _⟩
  have hxy : oneF q x ≠ oneF q y := h0
  have := negGamma_entry q hxy
  rw [h] at this
  simp at this

/-- `readOne` reads the variable exactly, for inputs restricted to `S`, with the register query. -/
lemma readOne_computesOn [NeZero q] :
    ComputesOn (readOne (A := Fin q)) (fun x : oneInputs q => xorQuery Unit x.1)
      (labelMeasurement fun w : Unit × Fin q × Unit => w.2.1) (oneF q) Set.univ 0 :=
  fun x _ => readOne_computes (A := Fin q) x.1 (Set.mem_univ _)

/-- **All hypotheses of `PointwiseBound` and `Theorem2` at once**, for every `q`, with `ε = 0`. For
`q ≥ 2`, `Γ` is not `0` and has a negative entry. -/
lemma one_letter [NeZero q] :
    IsAdversaryMatrix (oneF q) (negGamma q) ∧
      IsProjective (labelMeasurement fun w : Unit × Fin q × Unit => w.2.1) ∧
      ComputesOn (readOne (A := Fin q)) (fun x : oneInputs q => xorQuery Unit x.1)
        (labelMeasurement fun w : Unit × Fin q × Unit => w.2.1) (oneF q) Set.univ 0 ∧
      (readOne (A := Fin q)).queries = 1 :=
  ⟨negGamma_isAdversary q, isProjective_labelMeasurement _, readOne_computesOn q, rfl⟩

/-- The Boolean case with the source's own phase query: all hypotheses at once, with `ε = 0`. -/
lemma one_bit_phase :
    IsAdversaryMatrix (oneF 2) (negGamma 2) ∧ negGamma 2 ≠ 0 ∧ Fintype.card (Fin 2) = 2 ∧
      IsProjective (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1) ∧
      ComputesOn readOnePhase (fun x : oneInputs 2 => rootPhaseQuery Unit x.1)
        (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1) (oneF 2) Set.univ 0 ∧
      readOnePhase.queries = 1 := by
  refine ⟨negGamma_isAdversary 2, negGamma_ne_zero 2 le_rfl, by simp,
    isProjective_labelMeasurement _, fun x _ => ?_, rfl⟩
  have h := readOnePhase_computes x.1 (Set.mem_univ _)
  rwa [← rootPhaseQuery_two] at h

end OneLetter

/-! ## One variable: the values -/

section OneLetterValues

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- With one variable, an adversary matrix has `Γ ∘ D = Γ`, so its ratio is `1`. -/
lemma advRatio_one_letter {Γ : Matrix (oneInputs q) (oneInputs q) ℂ}
    (hΓ : IsAdversaryMatrix (oneF q) Γ) (h : Γ ≠ 0) : advRatio Γ = 1 := by
  have hm : Γ ⊙ diffMask (oneInputs q) () = Γ := by
    ext x y
    rw [Matrix.hadamard_apply]
    by_cases hxy : x.1 () = y.1 ()
    · rw [hΓ.2 x y hxy, zero_mul]
    · simp [diffMask, hxy]
  have hmax : maskedMax Γ = ‖Γ‖ := by
    rw [maskedMax, ciSup_unique]
    simp only [default]
    rw [hm]
  rw [advRatio, hmax, div_self (norm_ne_zero_iff.2 h)]

lemma advPM_one_letter (hq : 2 ≤ q) : advPM (oneF q) = 1 := by
  have hne : ∃ x y, oneF q x ≠ oneF q y :=
    exists_ne_of_adversary (negGamma_isAdversary q) (negGamma_ne_zero q hq)
  obtain ⟨⟨Γ, hΓ, h, hr⟩, -⟩ := (advIsMax (oneF q) hne).1
  rw [hr, advRatio_one_letter hΓ h]

/-- **Theorem 2 on the example `one_letter`**, with `ε = 0`: `1/2 ≤ T`, for an exact algorithm with `T = 1`. -/
theorem one_letter_bound (hq : 2 ≤ q) :
    advGenConstant 0 * advPM (oneF q) = 1 / 2 ∧
      advGenConstant 0 * advPM (oneF q) ≤ (readOne (A := Fin q)).queries := by
  obtain ⟨-, h2, h3, -⟩ := one_letter q
  refine ⟨by rw [advPM_one_letter hq, advGenConstant_zero, mul_one], ?_⟩
  exact (theorem2_claim Unit Unit (Fin q) q (oneInputs q) (oneF q) readOne _ 0 h2 le_rfl
    (by norm_num) (Or.inr h3)).1

end OneLetterValues

/-- The algorithm with no query, which measures the start state. -/
def noQuery : Algorithm (Unit × Fin 2 × Unit) where
  zero := ((), 0, ())
  first := 1
  rest := []

/-- **`ε ≤ 1/2` cannot be dropped in the Boolean form.** At `ε = 1` every algorithm satisfies the error
bound, the Boolean constant is `1/2`, and a zero-query algorithm would have `1/2 ≤ 0`. -/
theorem boolean_false_at_one :
    ComputesOn noQuery (fun x : oneInputs 2 => rootPhaseQuery Unit x.1)
        (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1) (oneF 2) Set.univ 1 ∧
      noQuery.queries = 0 ∧ ¬ (advConstant 1 * advPM (oneF 2) ≤ noQuery.queries) := by
  refine ⟨fun x _ => ?_, rfl, ?_⟩
  · rw [outcomeProb_labelMeasurement, sub_self]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · rw [advPM_one_letter le_rfl]
    simp [advConstant, noQuery, Algorithm.queries]

/-! ## A matrix with two symmetric entries has norm at most one -/

lemma norm_two_entry_le {I : Type*} [Fintype I] [DecidableEq I] {a b : I} (hab : a ≠ b) {g : ℂ}
    (hg : ‖g‖ ≤ 1) {M : Matrix I I ℂ}
    (hM : ∀ x y, M x y = if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then g else 0) : ‖M‖ ≤ 1 := by
  have : Nonempty I := ⟨a⟩
  set π := Equiv.swap a b with hπ
  set P : Matrix I I ℂ := Matrix.of fun u w => if u = π w then (1 : ℂ) else 0 with hP
  have hPu : P ∈ Matrix.unitaryGroup I ℂ := perm_mem_unitaryGroup π.injective
  set c : I → ℂ := fun x => if x = a ∨ x = b then g else 0 with hc
  have hkey : ∀ x y, x = π y ↔ y = π x := by
    intro x y
    constructor
    · rintro rfl
      simp [hπ]
    · rintro rfl
      simp [hπ]
  have hMeq : M = Matrix.diagonal c * P := by
    ext x y
    rw [hM, Matrix.diagonal_mul]
    simp only [hP, Matrix.of_apply, hkey x y, hc]
    by_cases hxa : x = a
    · subst hxa
      simp [hπ, hab]
    · by_cases hxb : x = b
      · subst hxb
        simp [hπ, hxa]
      · simp [hxa, hxb]
  have hP1 : ‖P‖ = 1 := CStarRing.norm_of_mem_unitary hPu
  have hc1 : ‖Matrix.diagonal c‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
    simp only [hc]
    split_ifs
    · exact hg
    · simp
  rw [hMeq]
  calc ‖Matrix.diagonal c * P‖ ≤ ‖Matrix.diagonal c‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ 1 := by rw [hP1, mul_one]; exact hc1

/-! ## OR with mixed signs -/

section Star

variable {n : ℕ}

/-- The inputs `{0} ∪ {weight one}` on `n + 1` bits. -/
def orInputs (n : ℕ) : Finset (Fin (n + 1) → Fin 2) :=
  insert 0 (orY (n + 1))

/-- OR on these inputs. -/
def orF : orInputs n → Fin 2 := fun x => orFn x.1

/-- The input `0`. -/
def zeroInput : orInputs n :=
  ⟨0, Finset.mem_insert_self _ _⟩

/-- The input of weight one at `i`. -/
def oneInput (i : Fin (n + 1)) : orInputs n :=
  ⟨unitInput i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- A sign: `-1` on inputs with first bit `1`. -/
def sgn (x : orInputs n) : ℂ :=
  if x.1 0 = 1 then -1 else 1

/-- The adversary matrix: `sgn x · sgn y` between inputs with different values of OR. -/
def starGamma : Matrix (orInputs n) (orInputs n) ℂ :=
  Matrix.of fun x y => if orF x = orF y then 0 else sgn x * sgn y

lemma mem_orInputs (x : orInputs n) : x = zeroInput ∨ ∃ i, x = oneInput i := by
  obtain ⟨x, hx⟩ := x
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Or.inl rfl
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Or.inr ⟨i, rfl⟩

lemma orF_zero : orF (zeroInput (n := n)) = 0 := by
  simp [orF, zeroInput, orFn]

lemma orF_one (i : Fin (n + 1)) : orF (oneInput i) = 1 := by
  have h : ∃ j, unitInput i j = 1 := ⟨i, by simp [unitInput]⟩
  simp [orF, oneInput, orFn, h]

lemma sgn_zero : sgn (zeroInput (n := n)) = 1 := by
  simp [sgn, zeroInput]

lemma norm_sgn (x : orInputs n) : ‖sgn x‖ = 1 := by
  rw [sgn]
  split_ifs <;> simp

lemma conj_sgn (x : orInputs n) : star (sgn x) = sgn x := by
  rw [sgn]
  split_ifs <;> simp

lemma starGamma_isAdversary : IsAdversaryMatrix (orF (n := n)) starGamma := by
  refine ⟨?_, fun x y h => by simp [starGamma, h]⟩
  ext x y
  simp only [Matrix.conjTranspose_apply, starGamma, Matrix.of_apply, eq_comm (a := orF y)]
  split_ifs
  · simp
  · rw [star_mul', conj_sgn, conj_sgn, mul_comm]

/-- **A negative entry**: between `0` and the input of weight one at the first position. -/
lemma starGamma_neg : starGamma (oneInput 0) (zeroInput (n := n)) = -1 := by
  have h1 : (unitInput (n := n + 1) 0) 0 = 1 := by simp [unitInput]
  have hf : orF (oneInput (n := n) 0) ≠ orF (zeroInput (n := n)) := by
    rw [orF_one, orF_zero]
    decide
  simp only [starGamma, Matrix.of_apply, hf, ↓reduceIte]
  simp [sgn, oneInput, zeroInput, h1]

/-- **A positive entry**, when there is a second position. -/
lemma starGamma_pos (i : Fin (n + 1)) (hi : i ≠ 0) :
    starGamma (oneInput i) (zeroInput (n := n)) = 1 := by
  have h1 : (unitInput (n := n + 1) i) 0 = 0 := by simp [unitInput, hi.symm]
  have hf : orF (oneInput i) ≠ orF (zeroInput (n := n)) := by
    rw [orF_one, orF_zero]
    decide
  simp only [starGamma, Matrix.of_apply, hf, ↓reduceIte]
  simp [sgn, oneInput, zeroInput, h1]

lemma oneInput_injective : Function.Injective (oneInput (n := n)) := by
  intro i j h
  exact unitInput_injective (congrArg Subtype.val h)

lemma oneInput_ne_zero (i : Fin (n + 1)) : oneInput i ≠ zeroInput (n := n) := by
  intro h
  have := congrArg orF h
  simp [orF_one, orF_zero] at this

/-- `‖Γ‖² ≥ n + 1`: the column of the input `0` has `n + 1` entries of modulus one. -/
lemma sqrt_le_norm_starGamma : √(n + 1 : ℝ) ≤ ‖(starGamma : Matrix (orInputs n) (orInputs n) ℂ)‖ := by
  set Γ : Matrix (orInputs n) (orInputs n) ℂ := starGamma with hΓ
  set z := zeroInput (n := n) with hz
  have h := Matrix.l2_opNorm_mulVec Γ (EuclideanSpace.single z (1 : ℂ))
  have hs : WithLp.ofLp (EuclideanSpace.single z (1 : ℂ)) = Pi.single z 1 := by
    ext v
    simp [Pi.single_apply]
  have h4 : ‖(EuclideanSpace.single z (1 : ℂ) : EuclideanSpace ℂ (orInputs n))‖ = 1 := by simp
  rw [h4, mul_one] at h
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  have hsq : ‖WithLp.toLp 2 (Γ *ᵥ WithLp.ofLp (EuclideanSpace.single z (1 : ℂ)))‖ ^ 2 ≤ ‖Γ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  refine le_trans ?_ hsq
  rw [EuclideanSpace.norm_sq_eq, hs, Matrix.mulVec_single_one]
  have hentry : ∀ i, ‖Γ (oneInput i) z‖ ^ 2 = 1 := by
    intro i
    have : Γ (oneInput i) z = sgn (oneInput i) * sgn z := by
      have hf : orF (oneInput i) ≠ orF z := by
        rw [hz, orF_one, orF_zero]
        decide
      simp only [hΓ, starGamma, Matrix.of_apply, hf, ↓reduceIte]
    rw [this, norm_mul, norm_sgn, norm_sgn]
    norm_num
  have hgoal : (n + 1 : ℝ) ≤ ∑ x, ‖Γ x z‖ ^ 2 := by
    calc (n + 1 : ℝ) = ∑ i : Fin (n + 1), ‖Γ (oneInput i) z‖ ^ 2 := by
          simp only [hentry]
          simp
      _ = ∑ x ∈ Finset.univ.image oneInput, ‖Γ x z‖ ^ 2 := by
          rw [Finset.sum_image fun a _ b _ h => oneInput_injective h]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => by positivity
  exact hgoal

/-- `Γ ∘ D_i` has only the two entries between `0` and the input of weight one at `i`. -/
lemma norm_masked_starGamma_le (i : Fin (n + 1)) :
    ‖(starGamma : Matrix (orInputs n) (orInputs n) ℂ) ⊙ diffMask (orInputs n) i‖ ≤ 1 := by
  refine norm_two_entry_le (a := zeroInput) (b := oneInput i) (oneInput_ne_zero i).symm
    (g := sgn (oneInput i)) (norm_sgn _).le fun x y => ?_
  have hunit : ∀ j, (oneInput j : orInputs n).1 i = if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      simp [oneInput, unitInput]
    · simp [oneInput, unitInput, h, Ne.symm h]
  have hz : (zeroInput (n := n)).1 i = 0 := rfl
  have hne : zeroInput (n := n) ≠ oneInput i := (oneInput_ne_zero i).symm
  rw [Matrix.hadamard_apply]
  rcases mem_orInputs x with rfl | ⟨j, rfl⟩ <;> rcases mem_orInputs y with rfl | ⟨k, rfl⟩
  · simp [starGamma, hne]
  · by_cases hk : k = i
    · subst hk
      simp [starGamma, orF_one, orF_zero, diffMask, hz, hunit, sgn_zero]
    · have h2 : oneInput k ≠ oneInput i := fun h => hk (oneInput_injective h)
      simp [diffMask, hz, hunit, hk, h2, hne]
  · by_cases hj : j = i
    · subst hj
      simp [starGamma, orF_one, orF_zero, diffMask, hz, hunit, sgn_zero, hne.symm, hne]
    · have h2 : oneInput j ≠ oneInput i := fun h => hj (oneInput_injective h)
      have h3 := oneInput_ne_zero j
      simp [diffMask, hz, hunit, hj, h2, h3]
  · have h3 := oneInput_ne_zero j
    have h4 := oneInput_ne_zero k
    simp [starGamma, orF_one, h3, h4]

/-- **`√(n + 1) ≤ ADV^±`**, witnessed by a matrix with both signs. -/
theorem sqrt_le_advPM : √(n + 1 : ℝ) ≤ advPM (orF (n := n)) := by
  have hΓ := starGamma_isAdversary (n := n)
  have hnorm := sqrt_le_norm_starGamma (n := n)
  have hpos : 0 < √(n + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hne : (starGamma : Matrix (orInputs n) (orInputs n) ℂ) ≠ 0 :=
    norm_pos_iff.1 (hpos.trans_le hnorm)
  have hm := denominatorPos hΓ hne
  have hm1 : maskedMax (starGamma : Matrix (orInputs n) (orInputs n) ℂ) ≤ 1 :=
    Real.iSup_le norm_masked_starGamma_le zero_le_one
  have hr : √(n + 1 : ℝ) ≤ advRatio (starGamma : Matrix (orInputs n) (orInputs n) ℂ) := by
    rw [advRatio, le_div_iff₀ hm]
    calc √(n + 1 : ℝ) * maskedMax (starGamma : Matrix (orInputs n) (orInputs n) ℂ)
        ≤ √(n + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hm1 hpos.le
      _ ≤ _ := by rw [mul_one]; exact hnorm
  exact hr.trans ((advIsMax orF (exists_ne_of_adversary hΓ hne)).1.2 ⟨_, hΓ, hne, rfl⟩)

/-- **Theorem 2 on OR**: every algorithm that computes OR with error `ε < 1/2`, on these inputs, makes at
least `(1 - 2√(ε(1-ε)))/2 · √(n + 1)` queries. -/
theorem or_bound {Z : Type} [Fintype Z] [DecidableEq Z] (A : Algorithm (Fin (n + 1) × Fin 2 × Z))
    (μ : Fin 2 → Matrix (Fin (n + 1) × Fin 2 × Z) (Fin (n + 1) × Fin 2 × Z) ℂ) {ε : ℝ}
    (hμ : IsProjective μ) (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hA : ComputesOn A (fun x : orInputs n => rootPhaseQuery Z x.1) μ orF Set.univ ε ∨
      ComputesOn A (fun x : orInputs n => xorQuery Z x.1) μ orF Set.univ ε) :
    advConstant ε * √(n + 1 : ℝ) ≤ A.queries := by
  have h := (theorem2_claim (Fin (n + 1)) Z (Fin 2) 2 (orInputs n) orF A μ ε hμ h0 hε.le hA).2 (by simp)
  exact (mul_le_mul_of_nonneg_left sqrt_le_advPM (advConstant_pos hε).le).trans h

/-- **All hypotheses at once, for every `n`**: ADVPOS's exact scan of the bits, with `ε = 0` and
`T = n + 1`. -/
lemma scan_computesOn :
    ComputesOn (scan n) (fun x : orInputs n => xorQuery (Fin (n + 1) → Fin 2) x.1)
      (labelMeasurement fun w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) => orFn w.2.2)
      orF Set.univ 0 :=
  fun x _ => scan_computes x.1 (Set.mem_univ _)

end Star

end

end QCertBench.ADVGEN
