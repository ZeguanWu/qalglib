import QCertBench.ADVPOS.Main
import QCertBench.AA.PhaseFromBit
import QCertBench.CIRCUIT.Gates
import QCertBench.DENSITY.Basic

/-!
# ADVPOS: non-vacuity and definition checks

Not part of the proof. This file shows the following.

* **The output.** `labelMeasurement` is a projective measurement of item `HELSTROM`, and its outcome
  probability is the Born rule `∑_{w : g w = a} |ψ_w|²`. The source's "rightmost bit" is the instance
  `rightmostBit`.
* **The density matrix.** `rho` is an entry of the reduced density matrix of the source's bipartite
  system on the input register.
* **All hypotheses at once.** `one_letter_bit` and `one_letter_xor`: for one variable, a one-query
  algorithm computes `f x = x₀` exactly, and the hypotheses of `Theorem2` and `Theorem6` hold with all
  degrees positive.
* **A real example.** `or_relation`: OR on `n ≥ 1` bits, with `X = {0}`, `Y` the inputs of weight one,
  `m = n` and `m' = l = l' = 1`.
* **No junk from division by zero.** `pos_of_pos`: `m > 0` and `m' > 0` force `l > 0` and `l' > 0`.
* **Why `X` and `Y` must be non-empty.** `empty_relation`: for `X = Y = ∅`, the other hypotheses hold for
  all degrees, and a zero-query algorithm satisfies the error bound, so the bound would be false.

Written after the proof (they use it, or the model lemmas of `Basic.lean` and `Step.lean`):

* **The phase query.** `bitQuery_eq_hadamard_phase_hadamard`, and an exact one-query algorithm
  `readOnePhase_computes`.
* **OR on every number of bits.** `scan_computes`: an exact algorithm in the model for every `n`, so all
  hypotheses of `Theorem2` hold at once for every `n`; and `or_lower_bound`, the bound itself.
* **The false printed item.** `printed_item1_false`, issue ADVPOS-1.
* **Relation to item `AA`.** `bitOracle_eq_bitQuery`.
-/

namespace QCertBench.ADVPOS

open Matrix Finset QCertBench.DENSITY QCertBench.HELSTROM QCertBench.CIRCUIT
open scoped InnerProductSpace ComplexOrder

noncomputable section

/-! ## The output -/

section Output

variable {W α : Type*} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]

/-- The source's way of reading the output is a projective measurement of item `HELSTROM`. -/
lemma isProjective_labelMeasurement (g : W → α) : IsProjective (labelMeasurement g) := by
  refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩
  · refine Matrix.posSemidef_diagonal_iff.2 fun w => ?_
    split_ifs <;> simp
  · ext w v
    by_cases h : w = v
    · subst h
      simp [labelMeasurement, Matrix.sum_apply, Matrix.diagonal_apply_eq]
    · simp [labelMeasurement, Matrix.sum_apply, Matrix.diagonal_apply_ne, h]
  · simp only [labelMeasurement, Matrix.diagonal_mul_diagonal]
    congr 1
    funext w
    split_ifs <;> simp

omit [Fintype α] in
/-- The Born rule of the source's measurement. -/
lemma outcomeProb_labelMeasurement (g : W → α) (ψ : EuclideanSpace ℂ W) (a : α) :
    outcomeProb (labelMeasurement g) (ketbra ψ) a = ∑ w with g w = a, ‖ψ w‖ ^ 2 := by
  have key : ∀ w, ((labelMeasurement g a)ᴴ * ketbra ψ) w w =
      if g w = a then ((‖ψ w‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro w
    rw [labelMeasurement, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, ketbra_apply]
    by_cases h : g w = a
    · simp [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [h]
  simp only [outcomeProb, hsInner, Matrix.trace, Matrix.diag_apply, key]
  rw [Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · exact Complex.ofReal_re _
  · simp

/-- The source's measurement when `Z` holds at least one bit: "The result of the computation is the
rightmost bit of the state obtained by the measurement". -/
lemma rightmostBit {P A : Type*} [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] (k : ℕ) :
    IsProjective (labelMeasurement fun w : P × A × (Fin (k + 1) → Fin 2) => w.2.2 (Fin.last k)) :=
  isProjective_labelMeasurement _

end Output

/-! ## The density matrix -/

section Density

variable {W I : Type*} [Fintype W] [DecidableEq W]

/-- The density matrix of the input register after `t` queries: the source's bipartite state
`∑_x α_x |ψ^t_x⟩ ⊗ |x⟩`, with the workspace traced out (`Amb02` §3). Entry `(y, x)` is
`∑_w α_y ψ^t_y(w) conj(α_x ψ^t_x(w))`. -/
def reducedInput (A : Algorithm W) (Q : I → Matrix W W ℂ) (a : I → ℝ) (t : ℕ) : Matrix I I ℂ :=
  Matrix.of fun y x => ∑ w, ((a y : ℂ) * A.stateAfter (Q y) t w) *
    star ((a x : ℂ) * A.stateAfter (Q x) t w)

/-- `rho` is an entry of the reduced density matrix. The source's formula in the proof of Lemma 1,
`α_x α_y ∑ a*b`, is its entry `(y, x)` in the convention `(M)_{yx} = ⟨y|M|x⟩`. Only its absolute value
enters `progress`, and that is the same for `(x, y)` and `(y, x)`. -/
lemma rho_eq_reducedInput (A : Algorithm W) (Q : I → Matrix W W ℂ) (a : I → ℝ) (t : ℕ) (x y : I) :
    rho A Q a t x y = reducedInput A Q a t y x := by
  rw [rho, reducedInput, Matrix.of_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [RCLike.inner_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

end Density

/-! ## A one-query algorithm that reads one variable -/

section OneLetter

variable {A : Type*} [AddMonoid A] [Fintype A] [DecidableEq A]

lemma opAct_single {W : Type*} [Fintype W] [DecidableEq W] (U : Matrix W W ℂ) (w : W) :
    opAct U (EuclideanSpace.single w (1 : ℂ)) = WithLp.toLp 2 fun v => U v w := by
  have hs : (EuclideanSpace.single w (1 : ℂ)) = WithLp.toLp 2 (Pi.single w 1) := by
    ext v
    simp [Pi.single_apply]
  rw [hs, opAct, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  rfl

/-- A query on the basis state `|i, a, z⟩`. -/
lemma xorQuery_single {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]
    (x : P → A) (w : P × A × Z) :
    opAct (xorQuery Z x) (EuclideanSpace.single w (1 : ℂ)) =
      EuclideanSpace.single (w.1, w.2.1 + x w.1, w.2.2) (1 : ℂ) := by
  rw [opAct_single]
  ext v
  simp [xorQuery]

lemma opAct_one_apply {W : Type*} [Fintype W] [DecidableEq W] (φ : EuclideanSpace ℂ W) :
    opAct (1 : Matrix W W ℂ) φ = φ := by
  simp [opAct]

/-- Query position `()` with an empty register, and do nothing else. -/
def readOne : Algorithm (Unit × A × Unit) where
  zero := ((), 0, ())
  first := 1
  rest := [1]

lemma readOne_queries : (readOne (A := A)).queries = 1 := rfl

lemma readOne_final (x : Unit → A) :
    (readOne (A := A)).finalState (xorQuery Unit x) =
      EuclideanSpace.single ((), x (), ()) (1 : ℂ) := by
  simp [readOne, Algorithm.finalState, Algorithm.stateAfter, Algorithm.queries, opAct_one_apply,
    xorQuery_single]

/-- The algorithm `readOne` is exact: measuring the register gives `x₀`. -/
lemma readOne_computes :
    ComputesOn (readOne (A := A)) (xorQuery Unit)
      (labelMeasurement fun w : Unit × A × Unit => w.2.1) (fun x : Unit → A => x ()) Set.univ 0 := by
  intro x _
  rw [readOne_final, outcomeProb_labelMeasurement]
  have hmem : ((), x (), ()) ∈ ({w | w.2.1 = x ()} : Finset (Unit × A × Unit)) := by simp
  have hle := Finset.single_le_sum (f := fun w : Unit × A × Unit =>
    ‖(EuclideanSpace.single ((), x (), ()) (1 : ℂ) : EuclideanSpace ℂ (Unit × A × Unit)) w‖ ^ 2)
    (fun _ _ => by positivity) hmem
  simpa using hle

omit [AddMonoid A] [Fintype A] in
/-- The relation for one variable and two different values `a ≠ b`: all degrees are `1`. -/
lemma one_letter_relation {a b : A} (hab : a ≠ b) :
    let x₀ : Unit → A := fun _ => a
    let y₀ : Unit → A := fun _ => b
    IsAdversaryRelation (fun x : Unit → A => x ()) {x₀} {y₀} {(x₀, y₀)} 1 1 ∧
      LocalBounds {x₀} {y₀} {(x₀, y₀)} 1 1 ∧
      lmax {x₀} {y₀} {(x₀, y₀)} = 1 := by
  intro x₀ y₀
  have hne : x₀ () ≠ y₀ () := hab
  refine ⟨⟨by simp, by simp, ?_, by simp, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx hy
    exact hne
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.card_pos.2 ⟨y₀, by simp⟩
  · intro y hy
    simp only [Finset.mem_singleton] at hy
    subst hy
    exact Finset.card_pos.2 ⟨x₀, by simp⟩
  · intro x _ i
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · intro y _ i
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · have hlx : lx {y₀} {(x₀, y₀)} x₀ () = 1 := by
      simp [lx, Finset.filter_singleton, hne]
    have hly : ly {x₀} {(x₀, y₀)} y₀ () = 1 := by
      simp [ly, Finset.filter_singleton, hne]
    have hset : ({p ∈ ({(x₀, y₀)} : Finset _) ×ˢ (Finset.univ : Finset Unit) |
        p.1.1 p.2 ≠ p.1.2 p.2}) = {((x₀, y₀), ())} := by
      ext p
      rcases p with ⟨⟨x, y⟩, i⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
        and_true, Prod.mk.injEq]
      constructor
      · rintro ⟨h, _⟩
        exact h
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hne⟩
    simp [lmax, hset, hlx, hly]

end OneLetter

/-- **All hypotheses of `Theorem2` at once**: `readOne` with the bit query, `ε = 0`, one variable,
`m = m' = l = l' = 1`. -/
lemma one_letter_bit :
    let x₀ : Unit → Fin 2 := fun _ => 0
    let y₀ : Unit → Fin 2 := fun _ => 1
    IsAdversaryRelation (fun x : Unit → Fin 2 => x ()) {x₀} {y₀} {(x₀, y₀)} 1 1 ∧
      LocalBounds {x₀} {y₀} {(x₀, y₀)} 1 1 ∧
      IsMeasurement (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1) ∧
      ComputesOn readOne (bitQuery Unit) (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1)
        (fun x : Unit → Fin 2 => x ()) Set.univ 0 := by
  obtain ⟨h₁, h₂, -⟩ := one_letter_relation (A := Fin 2) (a := 0) (b := 1) (by decide)
  exact ⟨h₁, h₂, (isProjective_labelMeasurement _).1, readOne_computes⟩

/-- **All hypotheses of `Theorem6` at once**: `readOne` on a variable with values in the `k₀`-bit
strings, `k₀ ≥ 1`, `ε = 0`, `m = m' = l_max = 1`. -/
lemma one_letter_xor (k₀ : ℕ) :
    let x₀ : Unit → Fin (k₀ + 1) → Fin 2 := fun _ _ => 0
    let y₀ : Unit → Fin (k₀ + 1) → Fin 2 := fun _ _ => 1
    IsAdversaryRelation (fun x : Unit → Fin (k₀ + 1) → Fin 2 => x ()) {x₀} {y₀} {(x₀, y₀)} 1 1 ∧
      lmax {x₀} {y₀} {(x₀, y₀)} = 1 ∧
      IsMeasurement (labelMeasurement fun w : Unit × (Fin (k₀ + 1) → Fin 2) × Unit => w.2.1) ∧
      ComputesOn readOne (xorQuery Unit)
        (labelMeasurement fun w : Unit × (Fin (k₀ + 1) → Fin 2) × Unit => w.2.1)
        (fun x : Unit → Fin (k₀ + 1) → Fin 2 => x ()) Set.univ 0 := by
  have hne : (fun _ => 0 : Fin (k₀ + 1) → Fin 2) ≠ fun _ => 1 := by
    intro h
    exact absurd (congrFun h 0) (by decide)
  obtain ⟨h₁, -, h₃⟩ := one_letter_relation (A := Fin (k₀ + 1) → Fin 2) hne
  exact ⟨h₁, h₃, (isProjective_labelMeasurement _).1, readOne_computes⟩

/-! ## A real example: OR on `n` bits -/

section OR

variable {n : ℕ}

/-- `OR(x₁, …, x_n)`. -/
def orFn (x : Fin n → Fin 2) : Fin 2 :=
  if ∃ i, x i = 1 then 1 else 0

/-- The input with `x_i = 1` and all other bits `0`. -/
def unitInput (i : Fin n) : Fin n → Fin 2 :=
  Pi.single i 1

lemma unitInput_injective : Function.Injective (unitInput (n := n)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [unitInput, hij] at this

/-- The inputs of weight one. -/
def orY (n : ℕ) : Finset (Fin n → Fin 2) :=
  Finset.univ.image unitInput

/-- The relation of OR: `{0} × {inputs of weight one}`. -/
def orR (n : ℕ) : Finset ((Fin n → Fin 2) × (Fin n → Fin 2)) :=
  {0} ×ˢ orY n

lemma card_orY : #(orY n) = n := by
  rw [orY, Finset.card_image_of_injective _ unitInput_injective]
  simp

/-- **OR on `n` bits** satisfies the hypotheses of `Theorem2`, with `m = n` and `m' = l = l' = 1`. -/
lemma or_relation (hn : 0 < n) :
    IsAdversaryRelation orFn {0} (orY n) (orR n) n 1 ∧ LocalBounds {0} (orY n) (orR n) 1 1 := by
  refine ⟨⟨by simp, ?_, ?_, by simp [orR], ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Finset.card_pos.1 (by rw [card_orY]; exact hn)
  · intro x hx y hy
    simp only [Finset.mem_singleton] at hx
    subst hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    have h1 : orFn (0 : Fin n → Fin 2) = 0 := by simp [orFn]
    have h2 : orFn (unitInput i) = 1 := by
      have : ∃ j, unitInput i j = 1 := ⟨i, by simp [unitInput]⟩
      simp [orFn, this]
    rw [h1, h2]
    decide
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    have : ({y ∈ orY n | ((0 : Fin n → Fin 2), y) ∈ orR n}) = orY n := by
      apply Finset.filter_true_of_mem
      intro y hy
      simp [orR, hy]
    rw [this, card_orY]
  · intro y hy
    have : ({x ∈ ({0} : Finset (Fin n → Fin 2)) | (x, y) ∈ orR n}) = {0} := by
      apply Finset.filter_true_of_mem
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      simp [orR, hy]
    rw [this]
    simp
  · intro x hx i
    simp only [Finset.mem_singleton] at hx
    subst hx
    have : ({y ∈ orY n | ((0 : Fin n → Fin 2), y) ∈ orR n ∧ (0 : Fin n → Fin 2) i ≠ y i}) ⊆
        {unitInput i} := by
      intro y hy
      obtain ⟨hyY, -, hne⟩ := Finset.mem_filter.1 hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hyY
      have : j = i := by
        by_contra hji
        apply hne
        simp [unitInput, Ne.symm hji]
      simp [this]
    exact (Finset.card_le_card this).trans (by simp)
  · intro y _ i
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

end OR

/-! ## No junk from division by zero -/

/-- **`l` and `l'` are positive** whenever `m` and `m'` are: a related pair differs somewhere, because
`f` differs on it. So the quotient `m m' / (l l')` divides by zero only if `m m' = 0`, and then the
bound is `0` in any reading. -/
lemma pos_of_pos {P L α : Type*} [Fintype P] [DecidableEq L]
    {f : (P → L) → α} {X Y : Finset (P → L)} {R : Finset ((P → L) × (P → L))} {m m' l l' : ℕ}
    (h : IsAdversaryRelation f X Y R m m') (hl : LocalBounds X Y R l l') (hm : 0 < m) :
    0 < l ∧ 0 < l' := by
  obtain ⟨⟨x, hx⟩, -, hf, hR, h₁, -⟩ := h
  have hcard : 0 < #{y ∈ Y | (x, y) ∈ R} := hm.trans_le (h₁ x hx)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hcard
  obtain ⟨hyY, hxy⟩ := Finset.mem_filter.1 hy
  have hne : x ≠ y := fun e => hf x hx y hyY (by rw [← e])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  constructor
  · refine lt_of_lt_of_le (Finset.card_pos.2 ⟨y, ?_⟩) (hl.1 x hx i)
    exact Finset.mem_filter.2 ⟨hyY, hxy, hi⟩
  · refine lt_of_lt_of_le (Finset.card_pos.2 ⟨x, ?_⟩) (hl.2 y hyY i)
    exact Finset.mem_filter.2 ⟨hx, hxy, hi⟩

/-! ## Why `X` and `Y` must be non-empty -/

/-- **The non-emptiness of `X` and `Y` cannot be dropped.** For `X = Y = R = ∅`, all other hypotheses of
`Theorem2` hold for all `m`, `m'`, a zero-query algorithm has no input to get wrong, and `0 ≥ C√(mm')`
fails. -/
lemma empty_relation {P L α : Type*} [Fintype P] [DecidableEq L] (f : (P → L) → α) (m m' l l' : ℕ) :
    (∀ x ∈ (∅ : Finset (P → L)), ∀ y ∈ (∅ : Finset (P → L)), f x ≠ f y) ∧
    (∅ : Finset ((P → L) × (P → L))) ⊆ ∅ ×ˢ ∅ ∧
    (∀ x ∈ (∅ : Finset (P → L)), m ≤ #{y ∈ (∅ : Finset (P → L)) | (x, y) ∈ (∅ : Finset ((P → L) × (P → L)))}) ∧
    (∀ y ∈ (∅ : Finset (P → L)), m' ≤ #{x ∈ (∅ : Finset (P → L)) | (x, y) ∈ (∅ : Finset ((P → L) × (P → L)))}) ∧
    LocalBounds (∅ : Finset (P → L)) ∅ ∅ l l' := by
  simp [LocalBounds]

/-! ## Exact algorithms from basis states -/

/-- An algorithm whose final state on input `x` is the basis state `|l x⟩`, with `g (l x) = f x`, is
exact. -/
lemma computes_of_basis {W I α : Type*} [Fintype W] [DecidableEq W] [DecidableEq α]
    (B : Algorithm W) (Q : I → Matrix W W ℂ) (g : W → α) (f : I → α) (l : I → W)
    (h : ∀ x, B.finalState (Q x) = EuclideanSpace.single (l x) (1 : ℂ)) (hg : ∀ x, g (l x) = f x) :
    ComputesOn B Q (labelMeasurement g) f Set.univ 0 := by
  intro x _
  rw [h, outcomeProb_labelMeasurement]
  have hmem : l x ∈ ({w | g w = f x} : Finset W) := by simp [hg]
  have hle := Finset.single_le_sum (f := fun w : W =>
    ‖(EuclideanSpace.single (l x) (1 : ℂ) : EuclideanSpace ℂ W) w‖ ^ 2)
    (fun _ _ => by positivity) hmem
  simpa using hle

/-! ## The phase query: the first half of the source's simulation, and an exact algorithm -/

section Phase

variable {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

/-- The Hadamard on the bit `b` of `|i, b, z⟩`. -/
def hadamardOnB (P Z : Type*) [DecidableEq P] [DecidableEq Z] :
    Matrix (P × Fin 2 × Z) (P × Fin 2 × Z) ℂ :=
  blockQuery Z (fun _ : Unit => hadamardMat) (fun _ : P => ())

/-- `H Z^c H = X^c` on one qubit. -/
lemma hadamard_phase_hadamard (c : Fin 2) :
    hadamardMat * phaseBlock c * hadamardMat = xorBlock c := by
  have h := inv_sqrt_two_mul_self
  have h0 : phaseBlock 0 = !![1, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseBlock]
  have h1 : phaseBlock 1 = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseBlock]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by
    fin_cases c <;> simp
  · rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, xorBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * h
  · rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardMat, xorBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * h

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
lemma eq_of_slice_eq {ψ φ : EuclideanSpace ℂ (P × Fin 2 × Z)}
    (h : ∀ i z, slice ψ i z = slice φ i z) : ψ = φ := by
  ext ⟨i, a, z⟩
  exact congrArg (fun s : EuclideanSpace ℂ (Fin 2) => s a) (h i z)

/-- **`Amb02` §2, p. 2**, the first half of "one query of the 1st type can be simulated with a one query
of the 2nd type" (issue ADVPOS-5): the bit query is the phase query between two Hadamards on `b`. This
is a check here; the statement does not rest on it. -/
lemma bitQuery_eq_hadamard_phase_hadamard (x : P → Fin 2) (ψ : EuclideanSpace ℂ (P × Fin 2 × Z)) :
    opAct (hadamardOnB P Z) (opAct (phaseQuery Z x) (opAct (hadamardOnB P Z) ψ)) =
      opAct (bitQuery Z x) ψ := by
  refine eq_of_slice_eq fun i z => ?_
  rw [hadamardOnB, phaseQuery_eq_blockQuery, bitQuery, xorQuery_eq_blockQuery, slice_blockQuery,
    slice_blockQuery, slice_blockQuery, slice_blockQuery, ← hadamard_phase_hadamard]
  have key : ∀ (U V : Matrix (Fin 2) (Fin 2) ℂ) (s : EuclideanSpace ℂ (Fin 2)),
      opAct (U * V) s = opAct U (opAct V s) := fun U V s => by
    have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) U V
    exact congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) => T s) h
  rw [key, key]

lemma hadamardOnB_mem_unitaryGroup :
    hadamardOnB P Z ∈ Matrix.unitaryGroup (P × Fin 2 × Z) ℂ := by
  have hH : (hadamardOnB P Z)ᴴ = hadamardOnB P Z := by
    ext ⟨i', a', z'⟩ ⟨i, a, z⟩
    have hent := congrFun (congrFun hadamardMat_conjTranspose a') a
    simp only [Matrix.conjTranspose_apply] at hent
    simp only [hadamardOnB, blockQuery, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hi : i' = i <;> by_cases hz : z' = z <;> simp [hi, hz, Ne.symm, hent]
  have hact : ∀ ψ, opAct (hadamardOnB P Z) (opAct (hadamardOnB P Z) ψ) = ψ := by
    intro ψ
    refine eq_of_slice_eq fun i z => ?_
    rw [hadamardOnB, slice_blockQuery, slice_blockQuery]
    have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) hadamardMat hadamardMat
    rw [hadamardMat_mul_self, map_one] at h
    have := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      T (slice ψ i z)) h
    simpa [opAct] using this.symm
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH]
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := P × Fin 2 × Z)).injective
  rw [map_mul, map_one]
  ext1 ψ
  exact hact ψ

/-- Read the bit at position `()` with the phase query: `H O H` on `|(), 0, ()⟩`. -/
def readOnePhase : Algorithm (Unit × Fin 2 × Unit) where
  zero := ((), 0, ())
  first := ⟨hadamardOnB Unit Unit, hadamardOnB_mem_unitaryGroup⟩
  rest := [⟨hadamardOnB Unit Unit, hadamardOnB_mem_unitaryGroup⟩]

lemma readOnePhase_queries : readOnePhase.queries = 1 := rfl

/-- **All hypotheses of `Theorem2` at once for the phase query**: `ε = 0`, one query. -/
lemma readOnePhase_computes :
    ComputesOn readOnePhase (phaseQuery Unit)
      (labelMeasurement fun w : Unit × Fin 2 × Unit => w.2.1) (fun x : Unit → Fin 2 => x ())
      Set.univ 0 := by
  refine computes_of_basis _ _ _ _ (fun x => ((), x (), ())) (fun x => ?_) fun _ => rfl
  have h := bitQuery_eq_hadamard_phase_hadamard (Z := Unit) x
    (EuclideanSpace.single ((), 0, ()) (1 : ℂ))
  rw [xorQuery_single] at h
  simpa [readOnePhase, Algorithm.finalState, Algorithm.queries, Algorithm.stateAfter_eq] using h

end Phase

/-! ## An exact algorithm for OR on every number of bits -/

section Scan

variable {n : ℕ}

/-- One classical step of a scan: move to the next position and swap `b` into the record `z_i`. -/
def scanStep (w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2)) :
    Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) :=
  (w.1 + 1, w.2.2 w.1, Function.update w.2.2 w.1 w.2.1)

lemma scanStep_injective : Function.Injective (scanStep (n := n)) := by
  rintro ⟨i, b, z⟩ ⟨j, c, y⟩ h
  simp only [scanStep, Prod.mk.injEq] at h
  obtain ⟨hij, hzy, hup⟩ := h
  obtain rfl : i = j := add_right_cancel hij
  have hbc : b = c := by simpa using congrFun hup i
  have hz : z = y := by
    funext j
    by_cases hj : j = i
    · rw [hj]
      exact hzy
    · simpa [Function.update_of_ne hj] using congrFun hup j
  rw [hbc, hz]

/-- The permutation matrix of `scanStep`. -/
def scanOp (n : ℕ) : Matrix.unitaryGroup (Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2)) ℂ :=
  ⟨Matrix.of fun u w => if u = scanStep w then (1 : ℂ) else 0,
    perm_mem_unitaryGroup scanStep_injective⟩

/-- Read all bits, one query each. -/
def scan (n : ℕ) : Algorithm (Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2)) where
  zero := (0, 0, fun _ => 0)
  first := 1
  rest := List.replicate (n + 1) (scanOp n)

lemma scan_queries : (scan n).queries = n + 1 := by
  simp [scan, Algorithm.queries]

/-- The label after `t` queries: position `t`, `b = 0`, and a record of the bits before `t`. -/
def scanLabel (x : Fin (n + 1) → Fin 2) (t : ℕ) : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) :=
  (Fin.ofNat (n + 1) t, 0, fun j => if (j : ℕ) < t then x j else 0)

lemma scanStep_query (x : Fin (n + 1) → Fin 2) {t : ℕ} (ht : t < n + 1) :
    scanStep ((scanLabel x t).1, (scanLabel x t).2.1 + x (scanLabel x t).1, (scanLabel x t).2.2) =
      scanLabel x (t + 1) := by
  have hval : ((Fin.ofNat (n + 1) t : Fin (n + 1)) : ℕ) = t := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht]
  simp only [scanStep, scanLabel, Prod.mk.injEq]
  have hmod := Nat.mod_eq_of_lt ht
  refine ⟨Fin.ext ?_, by simp [hmod], ?_⟩
  · rw [Fin.val_add, hval, Fin.val_ofNat, Fin.val_one']
    simp
  funext j
  by_cases hj : j = Fin.ofNat (n + 1) t
  · subst hj
    simp [hmod]
  · have hne : (j : ℕ) ≠ t := fun e => hj (Fin.ext (by rw [hval, e]))
    rw [Function.update_of_ne hj]
    simp only [Nat.lt_succ_iff_lt_or_eq, hne, or_false]

lemma scanOp_single (w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2)) :
    opAct ((scanOp n : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) (EuclideanSpace.single w (1 : ℂ)) =
      EuclideanSpace.single (scanStep w) (1 : ℂ) := by
  rw [opAct_single]
  ext v
  simp [scanOp]

lemma scan_foldl (x : Fin (n + 1) → Fin 2) {t : ℕ} (ht : t ≤ n + 1) :
    (List.replicate t (scanOp n)).foldl
      (fun ψ (U : Matrix.unitaryGroup _ ℂ) =>
        opAct (U : Matrix _ _ ℂ) (opAct (bitQuery (Fin (n + 1) → Fin 2) x) ψ))
      (EuclideanSpace.single (scanLabel x 0) (1 : ℂ)) =
    EuclideanSpace.single (scanLabel x t) (1 : ℂ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ', List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [bitQuery, xorQuery_single, scanOp_single, scanStep_query x (by omega)]

/-- **OR on every number of bits has an exact algorithm in the model**: `n + 1` queries, one per bit,
then measure the record. With `or_relation`, all hypotheses of `Theorem2` hold at once for every `n`. -/
lemma scan_computes :
    ComputesOn (scan n) (bitQuery (Fin (n + 1) → Fin 2))
      (labelMeasurement fun w : Fin (n + 1) × Fin 2 × (Fin (n + 1) → Fin 2) => orFn w.2.2)
      orFn Set.univ 0 := by
  refine computes_of_basis _ _ _ _ (fun x => scanLabel x (n + 1)) (fun x => ?_) fun x => ?_
  · have hz : scanLabel x 0 = (scan n).zero := by
      simp only [scanLabel, scan, Prod.mk.injEq, true_and]
      exact ⟨rfl, by simp⟩
    have h := scan_foldl x (le_refl (n + 1))
    rw [Algorithm.finalState, Algorithm.stateAfter_eq, scan_queries]
    simp only [scan, List.take_replicate, min_self]
    simpa [opAct_one_apply, hz, scan] using h
  · have : (fun j : Fin (n + 1) => if (j : ℕ) < n + 1 then x j else 0) = x := by
      funext j
      simp only [j.isLt, ↓reduceIte]
    change orFn (fun j : Fin (n + 1) => if (j : ℕ) < n + 1 then x j else 0) = orFn x
    rw [this]

end Scan

/-! ## OR: the bound -/

/-- **`Amb02` Theorem 2 for OR**, the example the brief asks for: every algorithm that computes OR on
`n` bits with error `ε` uses at least `(1 - 2√(ε(1-ε)))/2 · √n` queries (in the source, Theorem 1 by
another route). -/
theorem or_lower_bound {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2) {n : ℕ} (hn : 0 < n)
    {Z : Type} [Fintype Z] [DecidableEq Z] (B : Algorithm (Fin n × Fin 2 × Z))
    (μ : Fin 2 → Matrix (Fin n × Fin 2 × Z) (Fin n × Fin 2 × Z) ℂ) (hμ : IsMeasurement μ)
    (hB : ComputesOn B (phaseQuery Z) μ orFn Set.univ ε ∨
      ComputesOn B (bitQuery Z) μ orFn Set.univ ε) :
    advConstant ε * √n ≤ B.queries := by
  obtain ⟨C, -, rfl, hC⟩ := theorem2_claim ε h0 hε
  obtain ⟨h1, h2⟩ := or_relation hn
  have := hC (Fin n) Z (Fin 2) orFn Set.univ {0} (orY n) (orR n) n 1 1 1 h1 h2
    (Set.subset_univ _) (Set.subset_univ _) B μ hμ hB
  simpa using this

/-! ## The printed item 1 is false -/

/-- **Issue ADVPOS-1, as a Lean check.** The printed item 1 of the proof of Theorem 2,
`S₀ − S_T ≥ (1 − 2√(ε(1−ε)))√(mm')`, fails for `readOne`: all hypotheses hold with `ε = 0` and
`m = m' = 1` (`one_letter_bit`), the printed right side is `1`, and `S₀ − S_T ≤ 1/2`. -/
theorem printed_item1_false :
    let x₀ : Unit → Fin 2 := fun _ => 0
    let y₀ : Unit → Fin 2 := fun _ => 1
    progress (readOne (A := Fin 2)) (bitQuery Unit) ({x₀} : Finset _) {y₀} {(x₀, y₀)} 0 -
        progress (readOne (A := Fin 2)) (bitQuery Unit) ({x₀} : Finset _) {y₀} {(x₀, y₀)}
          (readOne (A := Fin 2)).queries <
      (1 - 2 * √((0 : ℝ) * (1 - 0))) * √((1 : ℝ) * 1) := by
  intro x₀ y₀
  have hne : x₀ ≠ y₀ := fun h => absurd (congrFun h ()) (by decide)
  have hd : Disjoint ({x₀} : Finset (Unit → Fin 2)) {y₀} := Finset.disjoint_singleton.2 hne
  have h0 := progress_zero (readOne (A := Fin 2)) (bitQuery Unit) hd
    (R := {(x₀, y₀)}) (by simp)
  have hT : 0 ≤ progress (readOne (A := Fin 2)) (bitQuery Unit) ({x₀} : Finset _) {y₀} {(x₀, y₀)}
      (readOne (A := Fin 2)).queries :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [h0]
  norm_num
  linarith

/-! ## The relation to item `AA`'s oracle -/

section AA

variable {n : ℕ}

/-- The labels of `n + 1` qubits as the source's `|i, b, z⟩`, with `z` empty. -/
def splitLabel (y : Qubits (n + 1)) : Qubits n × Fin 2 × Unit :=
  (Query.addr y, Query.target y, ())

lemma splitLabel_injective : Function.Injective (splitLabel (n := n)) := by
  intro u v h
  simp only [splitLabel, Prod.mk.injEq, and_true] at h
  rw [← QCertBench.AA.append_addr_target u, ← QCertBench.AA.append_addr_target v, h.1, h.2]

/-- **Item `AA`'s bit oracle is the bit query of this item** (`ITEM.md`, R2): with positions
`P = Qubits n` and `Z = Unit`, `Query.bitOracle f` has the entries of `bitQuery Unit f`, for the input
`x = f`. -/
lemma bitOracle_eq_bitQuery (f : Qubits n → Fin 2) (u v : Qubits (n + 1)) :
    Query.bitOracle f u v = bitQuery Unit f (splitLabel u) (splitLabel v) := by
  rw [QCertBench.AA.bitOracle_apply]
  simp only [xorQuery, splitLabel, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro rfl
    simp [Query.bitFlip, QCertBench.AA.addr_append, QCertBench.AA.target_append]
  · intro h
    simp only [Prod.mk.injEq, and_true] at h
    rw [← QCertBench.AA.append_addr_target u, h.1, h.2]
    rfl

end AA

end

end QCertBench.ADVPOS
