import QCertBench.SHADOWS.Lemma4

/-!
# SHADOWS: locality of the shadow norm (HKP Proposition 2, second part)

For `O = embed v Õ` (`Õ` Hermitian on the `k` wires `v`):
* `Õ = ∑_r c_r P_r` with real `c_r`, and `O = ∑_r c_r P_{v(r)}`, where `v(r)` puts `r` on the wires
  `v` and `I` elsewhere (`extP`). Lemma 4's `f` does not see the identity factors, so through
  `snFun_expand` the functional of `O` at an `n`-qubit state `σ` is `Re tr(σ embed(B))` and that of
  `Õ` at a `k`-qubit state `τ` is `Re tr(τ B)`, with the same `B`.
* The reduced state `reduce v σ` (the partial trace over the other wires, written through the
  Pauli expansion) is a state with `tr(reduce(σ) Y) = tr(σ embed(Y))`; HKP's proof uses this
  partial trace ("the partial trace over the inactive qubits", p. 25).
* Conversely `τ ⊗ I/2^{n−k}`, here `(2^k/2^n) embed(τ)`, is a state with the same values.
* So both suprema run over the same set of values: `‖O‖_shadow = ‖Õ‖_shadow`.
-/

namespace QCertBench.SHADOWS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI
open scoped ComplexOrder

noncomputable section

/-! ## Hermitian operators and traces -/

lemma trace_mul_star {m : ℕ} {A B : Op m} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (A * B).trace = (A * B).trace := by
  rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- The real Pauli coefficients `tr(XP_r)/2^m`. -/
def pcoef {m : ℕ} (X : Op m) (r : PauliIndex m) : ℝ :=
  ((X * pauliString r).trace / 2 ^ m).re

lemma pauli_expansion_real {m : ℕ} {X : Op m} (hX : X.IsHermitian) :
    X = ∑ r, ((pcoef X r : ℝ) : ℂ) • pauliString r := by
  conv_lhs => rw [pauli_expansion X]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_smul, pcoef]
  congr 1
  have hz : (starRingEnd ℂ) ((X * pauliString r).trace / 2 ^ m) =
      (X * pauliString r).trace / 2 ^ m := by
    rw [map_div₀, map_pow, ← Complex.star_def, trace_mul_star hX (pauliString_isHermitian r)]
    simp
  rw [Complex.conj_eq_iff_re.1 hz]
  ring

lemma isHermitian_real_sum {m : ℕ} {A : Type*} [Fintype A] (β : A → ℝ) (π : A → PauliIndex m) :
    (∑ a, ((β a : ℝ) : ℂ) • pauliString (π a)).IsHermitian := by
  show (∑ a, ((β a : ℝ) : ℂ) • pauliString (π a))ᴴ = _
  simp only [conjTranspose_sum, conjTranspose_smul, pauliString_conjTranspose, Complex.star_def,
    Complex.conj_ofReal]

lemma trace_pauliString {m : ℕ} (p : PauliIndex m) :
    (pauliString p).trace = if p = 0 then (2 : ℂ) ^ m else 0 := by
  have h := pauliString_trace_mul p 0
  rwa [show pauliString (0 : PauliIndex m) = 1 from pauliString_zero', Matrix.mul_one] at h

variable {n k : ℕ} (v : Fin k ↪ Fin n)

/-! ## Pauli strings on the wires `v` -/

/-- `r` on the wires `v`, `I` elsewhere. -/
def extP (r : PauliIndex k) : PauliIndex n :=
  Function.extend v r fun _ => 0

lemma extP_apply (r : PauliIndex k) (i : Fin k) : extP v r (v i) = r i :=
  v.injective.extend_apply _ _ i

lemma extP_apply_of_not (r : PauliIndex k) {j : Fin n} (hj : ¬ ∃ i, v i = j) : extP v r j = 0 :=
  Function.extend_apply' _ _ _ hj

lemma embed_pauli (r : PauliIndex k) : embed v (pauliString r) = pauliString (extP v r) :=
  embed_pauliString v r

lemma embed_isHermitian {X : Op k} (hX : X.IsHermitian) : (embed v X).IsHermitian := by
  show (embed v X)ᴴ = embed v X
  rw [← embed_conjTranspose, hX.eq]

lemma embed_sub (A B : Op k) : embed v (A - B) = embed v A - embed v B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, embed_add, embed_smul, neg_one_smul, ← sub_eq_add_neg]

lemma prod_extP {M : Type*} [CommMonoid M] (g : Fin 4 → Fin 4 → M) (hg : g 0 0 = 1)
    (r r' : PauliIndex k) : ∏ j, g (extP v r j) (extP v r' j) = ∏ i, g (r i) (r' i) := by
  classical
  rw [← Finset.prod_compl_mul_prod (Finset.univ.image v),
    Finset.prod_image fun a _ b _ h => v.injective h]
  have h1 : ∏ j ∈ (Finset.univ.image v)ᶜ, g (extP v r j) (extP v r' j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hj' : ¬ ∃ i, v i = j := by simpa using hj
    rw [extP_apply_of_not v r hj', extP_apply_of_not v r' hj', hg]
  rw [h1, one_mul]
  exact Finset.prod_congr rfl fun i _ => by rw [extP_apply, extP_apply]

lemma lemma4Coeff_extP (r r' : PauliIndex k) :
    lemma4Coeff (extP v r) (extP v r') = lemma4Coeff r r' := by
  rw [← prod_f1, ← prod_f1, prod_extP v f1 (by simp [f1])]

lemma extP_eq_zero_iff (r : PauliIndex k) : extP v r = 0 ↔ r = 0 := by
  constructor
  · intro h
    funext i
    have := congrFun h (v i)
    rwa [extP_apply] at this
  · rintro rfl
    funext j
    by_cases hj : ∃ i, v i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [extP_apply]
      rfl
    · exact extP_apply_of_not v 0 hj

lemma trace_pauli_extP (r : PauliIndex k) :
    (pauliString (extP v r)).trace = ((2 : ℂ) ^ n / 2 ^ k) * (pauliString r).trace := by
  rw [trace_pauliString, trace_pauliString]
  by_cases hr : r = 0
  · rw [ite_eq_left ((extP_eq_zero_iff v r).2 hr), ite_eq_left hr]
    field_simp
  · rw [ite_eq_right (mt (extP_eq_zero_iff v r).1 hr), ite_eq_right hr, mul_zero]

/-- `tr(embed X) = 2^{n−k} tr X`. -/
lemma trace_embed (X : Op k) : (embed v X).trace = ((2 : ℂ) ^ n / 2 ^ k) * X.trace := by
  conv_lhs => rw [pauli_expansion X]
  conv_rhs => rw [pauli_expansion X]
  simp only [embed_smul, embed_sum, embed_pauli, Matrix.trace_smul, Matrix.trace_sum,
    trace_pauli_extP, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma embed_expansion {X : Op k} (hX : X.IsHermitian) :
    embed v X = ∑ r, ((pcoef X r : ℝ) : ℂ) • pauliString (extP v r) := by
  conv_lhs => rw [pauli_expansion_real hX]
  simp only [embed_sum, embed_smul, embed_pauli]

/-! ## The reduced state -/

/-- The reduced state on the wires `v` (the partial trace over the other wires). -/
def reduce (σ : Op n) : Op k :=
  ((1 : ℂ) / 2 ^ k) • ∑ r, (σ * embed v (pauliString r)).trace • pauliString r

lemma trace_reduce_mul (σ : Op n) (Y : Op k) :
    (reduce v σ * Y).trace = (σ * embed v Y).trace := by
  conv_rhs => rw [pauli_expansion Y]
  simp only [reduce, embed_smul, embed_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.trace_mul_comm (pauliString r) Y]
  ring

lemma embed_pauli_isHermitian (r : PauliIndex k) : (embed v (pauliString r)).IsHermitian :=
  embed_isHermitian v (pauliString_isHermitian r)

lemma reduce_isHermitian {σ : Op n} (hσ : σ.IsHermitian) : (reduce v σ).IsHermitian := by
  show (reduce v σ)ᴴ = reduce v σ
  simp only [reduce, conjTranspose_smul, conjTranspose_sum, pauliString_conjTranspose,
    trace_mul_star hσ (embed_pauli_isHermitian v _)]
  congr 1
  simp

lemma dot_mulVec_eq_trace {m : ℕ} (R : Op m) (x : Qubits m → ℂ) :
    star x ⬝ᵥ (R *ᵥ x) = (R * vecMulVec x (star x)).trace := by
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, mul_apply, vecMulVec_apply,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma vecMulVec_self_eq {m : ℕ} (x : Qubits m → ℂ) :
    vecMulVec x (star x) =
      (vecMulVec (Pi.single 0 1) (star x))ᴴ * vecMulVec (Pi.single 0 1) (star x) := by
  ext a b
  simp [mul_apply, vecMulVec_apply, Pi.single_apply]

lemma trace_mul_conj_nonneg {m : ℕ} {σ : Op m} (hσ : σ.PosSemidef) (G : Op m) :
    0 ≤ (σ * (Gᴴ * G)).trace := by
  have h : (σ * (Gᴴ * G)).trace = (G * σ * Gᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  exact (hσ.mul_mul_conjTranspose_same G).trace_nonneg

lemma posSemidef_reduce {σ : Op n} (hσ : σ.PosSemidef) : (reduce v σ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (reduce_isHermitian v hσ.isHermitian) fun x => ?_
  rw [dot_mulVec_eq_trace, trace_reduce_mul, vecMulVec_self_eq, embed_mul, embed_conjTranspose]
  exact trace_mul_conj_nonneg hσ _

lemma isDensity_reduce {σ : Op n} (hσ : IsDensity σ) : IsDensity (reduce v σ) := by
  refine ⟨posSemidef_reduce v hσ.1, ?_⟩
  rw [← Matrix.mul_one (reduce v σ), trace_reduce_mul, embed_one, Matrix.mul_one, hσ.2]

/-! ## The extended state `τ ⊗ I/2^{n−k}` -/

/-- `τ ⊗ I/2^{n−k}`. -/
def extendSt (τ : Op k) : Op n :=
  (((2 : ℝ) ^ k / 2 ^ n : ℝ) : ℂ) • embed v τ

lemma trace_extendSt_mul (τ Y : Op k) : (extendSt v τ * embed v Y).trace = (τ * Y).trace := by
  rw [extendSt, Matrix.smul_mul, ← embed_mul, Matrix.trace_smul, trace_embed, smul_eq_mul]
  push_cast
  field_simp

lemma posSemidef_embed {τ : Op k} (hτ : IsDensity τ) : (embed v τ).PosSemidef := by
  obtain ⟨hnn, -, heq⟩ := hτ.eq_sum_ketbra
  rw [heq, embed_sum]
  refine posSemidef_sum _ fun m _ => ?_
  rw [embed_smul, ketbra_eq_vecMulVec, vecMulVec_self_eq, embed_mul, embed_conjTranspose]
  exact (posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.2 (hnn m))

lemma isDensity_extendSt {τ : Op k} (hτ : IsDensity τ) : IsDensity (extendSt v τ) := by
  refine ⟨(posSemidef_embed v hτ).smul (Complex.zero_le_real.2 (by positivity)), ?_⟩
  rw [← Matrix.mul_one (extendSt v τ), ← embed_one v, trace_extendSt_mul, Matrix.mul_one, hτ.2]

/-! ## Proposition 2: locality -/

/-- The common operator `B` of the two functionals. -/
def locB (X : Op k) : Op k :=
  ∑ r, ∑ r', (((pcoef X r : ℝ) : ℂ) * ((pcoef X r' : ℝ) : ℂ) * (lemma4Coeff r r' : ℂ)) •
    (pauliString r * pauliString r')

lemma snFun_local_k {X τ : Op k} (hX : X.IsHermitian) (hτ : IsDensity τ) :
    snFun pauliU pauliW X τ = (τ * locB X).trace.re := by
  have hXe := pauli_expansion_real hX
  have hH : (∑ r, ((pcoef X r : ℝ) : ℂ) • pauliString (id r)).IsHermitian :=
    isHermitian_real_sum _ _
  have h := snFun_expand (fun r => ((pcoef X r : ℝ) : ℂ)) id hH hτ
  simp only [id] at h
  rw [← hXe] at h
  exact h

lemma snFun_local_n {X : Op k} {σ : Op n} (hX : X.IsHermitian) (hσ : IsDensity σ) :
    snFun pauliU pauliW (embed v X) σ = (σ * embed v (locB X)).trace.re := by
  have hEe := embed_expansion v hX
  have hH : (∑ r, ((pcoef X r : ℝ) : ℂ) • pauliString (extP v r)).IsHermitian :=
    isHermitian_real_sum _ _
  have h := snFun_expand (fun r => ((pcoef X r : ℝ) : ℂ)) (extP v) hH hσ
  rw [← hEe] at h
  rw [h, locB]
  simp only [embed_sum, embed_smul, embed_mul, embed_pauli, lemma4Coeff_extP]

/-- **HKP Proposition 2**, locality. -/
theorem prop2Local : Prop2Local := by
  intro n k v X hX
  rw [shadowSq_eq, shadowSq_eq]
  congr 1
  ext t
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨reduce v σ, isDensity_reduce v hσ, ?_⟩
    rw [snFun_local_k hX (isDensity_reduce v hσ), snFun_local_n v hX hσ, trace_reduce_mul]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨extendSt v τ, isDensity_extendSt v hτ, ?_⟩
    rw [snFun_local_n v hX (isDensity_extendSt v hτ), snFun_local_k hX hτ, trace_extendSt_mul]

end

end QCertBench.SHADOWS
