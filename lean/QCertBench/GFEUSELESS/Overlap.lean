import QCertBench.GFEUSELESS.Model
import QCertBench.QFT.Product

/-!
# GFEUSELESS: the supremum of product-state overlaps

Facts about `maxOverlap Ψ = sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²` and `E_g` (GFE09 p. 1):
* a product of one-qubit states is a unit vector (`norm_prodState`), so every overlap is at most
  `‖Ψ‖²` and the supremum is finite (`le_maxOverlap`);
* for a unit `Ψ` the supremum is positive (a basis state is a product state), so
  `2^{-E_g(Ψ)} = sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²` (`two_rpow_neg_geomMeasure`);
* `E_g(Ψ) > n - δ` gives `sup_{α ∈ 𝒫} |⟨α|Ψ⟩|² < 2^{δ-n}` (`maxOverlap_lt`, GFE09 p. 2:
  `|⟨α|Ψ⟩|² ≤ 2^{-E_g(|Ψ⟩)} ≤ 2^{-n+δ}`, strict because `E_g > n - δ`).
-/

namespace QCertBench.GFEUSELESS

open Matrix QCertBench.CIRCUIT QCertBench.QFT
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {n : ℕ}

lemma inner_eq_sum (v w : State n) : ⟪v, w⟫_ℂ = ∑ x, star (v x) * w x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma norm_sq_prodState (v : Fin n → Fin 2 → ℂ) : ‖prodState v‖ ^ 2 = ∏ q, ∑ c, ‖v q c‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_pow, ← norm_prod]
  rfl

/-- A product of one-qubit states is a unit vector. -/
lemma norm_prodState (v : Fin n → Fin 2 → ℂ) (hv : ∀ q, IsQubitState (v q)) :
    ‖prodState v‖ = 1 := by
  have h : ‖prodState v‖ ^ 2 = 1 := by
    rw [norm_sq_prodState]
    exact Finset.prod_eq_one fun q _ => hv q
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma overlap_le {α Ψ : State n} (hα : α ∈ productStates n) : ‖⟪α, Ψ⟫_ℂ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := hα
  have h := norm_inner_le_norm (𝕜 := ℂ) (prodState v) Ψ
  rw [norm_prodState v hv, one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma bddAbove_overlaps (Ψ : State n) :
    BddAbove ((fun α : State n => ‖⟪α, Ψ⟫_ℂ‖ ^ 2) '' productStates n) :=
  ⟨‖Ψ‖ ^ 2, by rintro r ⟨α, hα, rfl⟩; exact overlap_le hα⟩

/-- Every product state's overlap is at most the supremum. -/
lemma le_maxOverlap {α Ψ : State n} (hα : α ∈ productStates n) :
    ‖⟪α, Ψ⟫_ℂ‖ ^ 2 ≤ maxOverlap Ψ :=
  le_csSup (bddAbove_overlaps Ψ) (Set.mem_image_of_mem _ hα)

lemma isQubitState_basisVec (b : Fin 2) : IsQubitState (basisVec b) := by
  rw [IsQubitState, Fin.sum_univ_two]
  fin_cases b <;> simp [basisVec]

/-- A basis state is a product state. -/
lemma ket_mem_productStates (x : Qubits n) : ket x ∈ productStates n :=
  ⟨fun ℓ => basisVec (x ℓ), fun _ => isQubitState_basisVec _, ket_eq_prodState x⟩

/-- For a unit vector the supremum is positive. -/
lemma maxOverlap_pos {Ψ : State n} (hΨ : ‖Ψ‖ = 1) : 0 < maxOverlap Ψ := by
  by_contra h0
  have h := not_lt.1 h0
  have hx : ∀ x : Qubits n, ‖Ψ x‖ ^ 2 ≤ 0 := fun x => by
    have h1 := le_maxOverlap (Ψ := Ψ) (ket_mem_productStates x)
    rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul] at h1
    exact h1.trans h
  have hsum := EuclideanSpace.norm_sq_eq Ψ
  rw [hΨ, one_pow] at hsum
  have : ∑ x, ‖Ψ x‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun x _ => hx x
  linarith

/-- `2^{-E_g(Ψ)} = sup_{α ∈ 𝒫} |⟨α|Ψ⟩|²` for a unit vector `Ψ`. -/
lemma two_rpow_neg_geomMeasure {Ψ : State n} (hΨ : ‖Ψ‖ = 1) :
    (2 : ℝ) ^ (-geomMeasure Ψ) = maxOverlap Ψ := by
  rw [geomMeasure, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) (maxOverlap_pos hΨ)]

/-- `E_g(Ψ) > n - δ` gives `sup_{α ∈ 𝒫} |⟨α|Ψ⟩|² < 2^{δ-n}`. -/
lemma maxOverlap_lt {Ψ : State n} (hΨ : ‖Ψ‖ = 1) {δ : ℝ} (h : (n : ℝ) - δ < geomMeasure Ψ) :
    maxOverlap Ψ < (2 : ℝ) ^ (δ - n) := by
  rw [← two_rpow_neg_geomMeasure hΨ]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

end

end QCertBench.GFEUSELESS
