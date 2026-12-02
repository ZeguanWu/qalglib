import QCertBench.DENSITY.Statement
import QCertBench.CIRCUIT.Measure

/-!
# DENSITY: states, unitary evolution, the Born rule and the partial trace

Lemmas about the definitions of `QCertBench.DENSITY.Model` that later items can reuse, and the
proofs of the claims `States`, `Evolution`, `Born`, `PartialTrace` and `Subsystem` of
`QCertBench.DENSITY.Statement`:
* `ketbra ψ` in coordinates, its trace `‖ψ‖²`, positivity, and the spectral decomposition of a
  density operator into pure states (`IsDensity.eq_sum_ketbra`, with orthonormal vectors);
* sums over two joined registers (`sum_qubits_add`), `kron` in coordinates, and the matrix units
  of the joined register as `kron`s of matrix units;
* `trB` and `trA` as linear maps (`trBₗ`, `trAₗ`), their Kraus forms
  `Tr_B ρ = ∑_y (I ⊗ ⟨y|) ρ (I ⊗ |y⟩)` (`trB_eq_sum`, `trA_eq_sum`), and the identity
  `Tr[(P ⊗ I)ρ] = Tr[P Tr_B ρ]`.
-/

namespace QCertBench.DENSITY

open Matrix QCertBench.CIRCUIT
open scoped Kronecker ComplexOrder InnerProductSpace

noncomputable section

/-! ## Pure states and density operators -/

section States

variable {ι : Type*}

lemma ketbra_apply (ψ : EuclideanSpace ℂ ι) (x y : ι) : ketbra ψ x y = ψ x * star (ψ y) :=
  rfl

lemma ketbra_eq_vecMulVec (ψ : EuclideanSpace ℂ ι) :
    ketbra ψ = vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
  ext x y
  rfl

variable [Fintype ι]

lemma posSemidef_ketbra (ψ : EuclideanSpace ℂ ι) : (ketbra ψ).PosSemidef := by
  rw [ketbra_eq_vecMulVec]
  exact posSemidef_vecMulVec_self_star _

/-- `Tr |ψ⟩⟨ψ| = ‖ψ‖²`. -/
lemma trace_ketbra (ψ : EuclideanSpace ℂ ι) : (ketbra ψ).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply, ketbra_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma isDensity_ketbra {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) : IsDensity (ketbra ψ) :=
  ⟨posSemidef_ketbra ψ, by rw [trace_ketbra, hψ]; norm_num⟩

/-- A density operator has rank at least `1`. -/
lemma IsDensity.one_le_rank {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) : 1 ≤ ρ.rank := by
  classical
  have hH := hρ.1.isHermitian
  rw [hH.rank_eq_card_non_zero_eigs, Nat.one_le_iff_ne_zero, Ne, Fintype.card_eq_zero_iff]
  intro hE
  have h := hρ.2
  rw [hH.trace_eq_sum_eigenvalues, Finset.sum_eq_zero fun i _ => ?_] at h
  · exact zero_ne_one h
  · by_contra hi
    exact hE.false ⟨i, fun h0 => hi (by rw [h0]; simp)⟩

lemma rank_ketbra {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) : (ketbra ψ).rank = 1 :=
  le_antisymm (by rw [ketbra_eq_vecMulVec]; exact rank_vecMulVec_le _ _)
    (isDensity_ketbra hψ).one_le_rank

/-- A mixture of density operators by a probability vector is a density operator (TQI (2.8)). -/
lemma isDensity_sum {Γ : Type*} [Fintype Γ] {p : Γ → ℝ} {ρ : Γ → Matrix ι ι ℂ}
    (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) (hρ : ∀ a, IsDensity (ρ a)) :
    IsDensity (∑ a, (p a : ℂ) • ρ a) := by
  refine ⟨posSemidef_sum _ fun a _ => (hρ a).1.smul (Complex.zero_le_real.2 (hp a)), ?_⟩
  rw [trace_sum, Finset.sum_congr rfl fun a _ => by rw [trace_smul, (hρ a).2, smul_eq_mul, mul_one]]
  exact_mod_cast hsum

/-- **The spectral decomposition of a density operator** (TQI p. 64, from Corollary 1.4):
`ρ = ∑_k λ_k |x_k⟩⟨x_k|` with eigenvalues `λ_k ≥ 0` summing to `1` and an orthonormal basis of
eigenvectors `x_k`. -/
lemma IsDensity.eq_sum_ketbra [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    (∀ k, 0 ≤ hρ.1.isHermitian.eigenvalues k) ∧ ∑ k, hρ.1.isHermitian.eigenvalues k = 1 ∧
      ρ = ∑ k, (hρ.1.isHermitian.eigenvalues k : ℂ) •
        ketbra (hρ.1.isHermitian.eigenvectorBasis k) := by
  set hH := hρ.1.isHermitian
  refine ⟨hρ.1.eigenvalues_nonneg, ?_, ?_⟩
  · have h := hρ.2
    rw [hH.trace_eq_sum_eigenvalues] at h
    have h' := congrArg RCLike.re h
    simpa using h'
  · conv_lhs => rw [hH.spectral_theorem]
    ext x y
    simp only [Unitary.conjStarAlgAut_apply, mul_apply, star_apply, diagonal_apply,
      Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ketbra, of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (RCLike.ofReal (hH.eigenvalues k) : ℂ) = (hH.eigenvalues k : ℂ) from rfl]
    ring

lemma isDensity_mixture_of_ketbra {ρ : Matrix ι ι ℂ} (hρ : IsDensity ρ) :
    ∃ (p : ι → ℝ) (ψ : ι → EuclideanSpace ℂ ι), (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ k, ‖ψ k‖ = 1) ∧ ρ = ∑ k, (p k : ℂ) • ketbra (ψ k) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hρ.eq_sum_ketbra
  exact ⟨_, _, h1, h2, fun k => hρ.1.isHermitian.eigenvectorBasis.orthonormal.1 k, h3⟩

theorem states : States := fun _ _ =>
  ⟨fun _ hψ => ⟨isDensity_ketbra hψ, rank_ketbra hψ⟩,
    fun _ _ _ _ hp hsum hρ => isDensity_sum hp hsum hρ,
    fun _ hρ => isDensity_mixture_of_ketbra hρ⟩

end States

/-! ## Unitary evolution and the Born rule -/

section Evolution

variable {n : ℕ}

/-- `|Uψ⟩⟨Uψ| = U|ψ⟩⟨ψ|U†` (LL (1.40)). -/
lemma ketbra_act (U : Op n) (ψ : State n) : ketbra (act U ψ) = U * ketbra ψ * Uᴴ := by
  ext x y
  simp only [ketbra, of_apply, act_apply, mul_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma IsDensity.unitary_conj {U ρ : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hρ : IsDensity ρ) : IsDensity (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff').1 hU, Matrix.one_mul, hρ.2]

theorem evolution : Evolution := fun _ U =>
  ⟨fun ψ => ketbra_act U ψ, fun hU _ hρ => hρ.unitary_conj hU⟩

/-- `⟨ψ|M|ψ⟩ = Tr[M |ψ⟩⟨ψ|]` (LL (1.39)). -/
lemma inner_act_eq_trace (M : Op n) (ψ : State n) :
    ⟪ψ, act M ψ⟫_ℂ = trace (M * ketbra ψ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, act_apply, trace, diag_apply, mul_apply,
    ketbra, of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [RCLike.star_def]
  ring

lemma isStarProjection_act {P : Op n} (hP : IsStarProjection P) : IsStarProjection (act P) := by
  rw [isStarProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← act_mul, hP.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, star_act, ← star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]

/-- CIRCUIT's probability of an outcome with an orthogonal projection `P` is `Tr[P |ψ⟩⟨ψ|]`
(LL (1.39)). -/
lemma prob_eq_trace {K : Type*} (P : K → Op n) (k : K) (hP : IsStarProjection (P k))
    (ψ : State n) : (prob (fun j => act (P j)) ψ k : ℂ) = trace (P k * ketbra ψ) := by
  rw [← inner_act_eq_trace, starProj_inner_apply_self (isStarProjection_act hP),
    inner_self_eq_norm_sq_to_K, prob]
  push_cast
  rfl

theorem born : Born := fun _ ψ =>
  ⟨fun M => inner_act_eq_trace M ψ, fun _ P k hP => prob_eq_trace P k hP ψ⟩

end Evolution

/-! ## Two joined registers -/

section Registers

variable {m n : ℕ}

/-- A sum over the labels of two joined registers is a double sum. -/
lemma sum_qubits_add {M : Type*} [AddCommMonoid M] (f : Qubits (m + n) → M) :
    ∑ z, f z = ∑ x : Qubits m, ∑ y : Qubits n, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun _ => rfl).symm

lemma append_split (z : Qubits (m + n)) :
    Fin.append (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j)) = z :=
  Fin.append_castAdd_natAdd

lemma append_inj {x x' : Qubits m} {y y' : Qubits n} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  rw [eq_append_iff]
  simp

/-- Two operators on joined registers are equal if they agree on all pairs of joined labels. -/
lemma op_ext_append {M N : Op (m + n)}
    (h : ∀ (x x' : Qubits m) (y y' : Qubits n),
      M (Fin.append x y) (Fin.append x' y') = N (Fin.append x y) (Fin.append x' y')) :
    M = N := by
  ext z z'
  rw [← append_split z, ← append_split z']
  exact h _ _ _ _

lemma kron_apply (A : Op m) (B : Op n) (x x' : Qubits m) (y y' : Qubits n) :
    kron A B (Fin.append x y) (Fin.append x' y') = A x x' * B y y' := by
  simp [kron, Fin.appendEquiv_symm_apply, kroneckerMap_apply]

lemma kron_mul_kron (A A' : Op m) (B B' : Op n) :
    kron A B * kron A' B' = kron (A * A') (B * B') := by
  rw [kron, kron, reindex_mul_reindex, ← mul_kronecker_mul, kron]

lemma kron_conjTranspose (A : Op m) (B : Op n) : (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  rw [kron, kron, conjTranspose_reindex, conjTranspose_kronecker]

lemma kron_one_one : kron (1 : Op m) (1 : Op n) = 1 := by
  rw [kron, one_kronecker_one, reindex_apply, submatrix_one_equiv]

/-- An operator on the whole first register is `A ⊗ I` (CIRCUIT's `Tensor`). -/
lemma embed_castAddEmb_eq_kron (A : Op m) : embed (Fin.castAddEmb n) A = kron A (1 : Op n) :=
  embed_castAddEmb A

/-- An operator on the whole second register is `I ⊗ B` (CIRCUIT's `Tensor`). -/
lemma embed_natAddEmb_eq_kron (B : Op n) : embed (Fin.natAddEmb m) B = kron (1 : Op m) B :=
  embed_natAddEmb B

/-- A matrix unit of the joined register is the `kron` of matrix units. -/
lemma single_append (x x' : Qubits m) (y y' : Qubits n) (c d : ℂ) :
    single (Fin.append x y) (Fin.append x' y') (c * d) = kron (single x x' c) (single y y' d) := by
  refine op_ext_append fun a a' b b' => ?_
  simp only [kron_apply, single_apply, append_inj]
  by_cases h1 : x = a <;> by_cases h2 : y = b <;> by_cases h3 : x' = a' <;>
    by_cases h4 : y' = b' <;> simp [h1, h2, h3, h4]

/-- Two linear maps on operators of the joined register that agree on every `A ⊗ B` agree. -/
lemma linearMap_ext_kron {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {Φ Ψ : Op (m + n) →ₗ[ℂ] M} (h : ∀ (A : Op m) (B : Op n), Φ (kron A B) = Ψ (kron A B)) :
    Φ = Ψ := by
  ext ρ
  rw [matrix_eq_sum_single ρ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [← append_split z, ← append_split z', ← mul_one (ρ _ _), single_append]
  exact h _ _

end Registers

/-! ## The partial traces -/

section PartialTrace

variable {m n : ℕ}

lemma trB_apply (ρ : Op (m + n)) (x x' : Qubits m) :
    trB ρ x x' = ∑ y : Qubits n, ρ (Fin.append x y) (Fin.append x' y) :=
  rfl

lemma trA_apply (ρ : Op (m + n)) (y y' : Qubits n) :
    trA ρ y y' = ∑ x : Qubits m, ρ (Fin.append x y) (Fin.append x y') :=
  rfl

/-- `trB` as a linear map. -/
def trBₗ : Op (m + n) →ₗ[ℂ] Op m where
  toFun := trB
  map_add' ρ σ := by
    ext x x'
    simp [trB_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext x x'
    simp [trB_apply, Finset.mul_sum]

/-- `trA` as a linear map. -/
def trAₗ : Op (m + n) →ₗ[ℂ] Op n where
  toFun := trA
  map_add' ρ σ := by
    ext y y'
    simp [trA_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext y y'
    simp [trA_apply, Finset.mul_sum]

lemma trBₗ_apply (ρ : Op (m + n)) : trBₗ ρ = trB ρ :=
  rfl

lemma trAₗ_apply (ρ : Op (m + n)) : trAₗ ρ = trA ρ :=
  rfl

/-- `Tr_B(A ⊗ B) = Tr(B) A` (TQI (1.121), (2.32); LL (1.41)). -/
lemma trB_kron (A : Op m) (B : Op n) : trB (kron A B) = trace B • A := by
  ext x x'
  simp only [trB_apply, kron_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply,
    ← Finset.mul_sum]
  ring

/-- `Tr_A(A ⊗ B) = Tr(A) B` (TQI (1.120), (2.32)). -/
lemma trA_kron (A : Op m) (B : Op n) : trA (kron A B) = trace A • B := by
  ext y y'
  simp only [trA_apply, kron_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply,
    ← Finset.sum_mul]

lemma trace_trB (ρ : Op (m + n)) : trace (trB ρ) = trace ρ := by
  simp only [trace, diag_apply, trB_apply]
  exact (sum_qubits_add fun z => ρ z z).symm

lemma trace_trA (ρ : Op (m + n)) : trace (trA ρ) = trace ρ := by
  simp only [trace, diag_apply, trA_apply]
  rw [Finset.sum_comm]
  exact (sum_qubits_add fun z => ρ z z).symm

/-- `I ⊗ |y⟩`: the `2^{m+n} × 2^m` matrix whose column `x` is `|x⟩|y⟩`. -/
def inB (y : Qubits n) : Matrix (Qubits (m + n)) (Qubits m) ℂ :=
  Matrix.of fun z x => if z = Fin.append x y then 1 else 0

/-- `|x⟩ ⊗ I`: the `2^{m+n} × 2^n` matrix whose column `y` is `|x⟩|y⟩`. -/
def inA (x : Qubits m) : Matrix (Qubits (m + n)) (Qubits n) ℂ :=
  Matrix.of fun z y => if z = Fin.append x y then 1 else 0

lemma conjTranspose_inB_mul_mul_inB (ρ : Op (m + n)) (y : Qubits n) (x x' : Qubits m) :
    ((inB (m := m) y)ᴴ * ρ * inB (m := m) y) x x' = ρ (Fin.append x y) (Fin.append x' y) := by
  simp [inB, mul_apply, conjTranspose_apply]

lemma conjTranspose_inA_mul_mul_inA (ρ : Op (m + n)) (x : Qubits m) (y y' : Qubits n) :
    ((inA (n := n) x)ᴴ * ρ * inA (n := n) x) y y' = ρ (Fin.append x y) (Fin.append x y') := by
  simp [inA, mul_apply, conjTranspose_apply]

/-- The Kraus form of `Tr_B`: `Tr_B ρ = ∑_y (I ⊗ ⟨y|) ρ (I ⊗ |y⟩)`. -/
lemma trB_eq_sum (ρ : Op (m + n)) :
    trB ρ = ∑ y : Qubits n, (inB (m := m) y)ᴴ * ρ * inB (m := m) y := by
  ext x x'
  rw [trB_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun y _ => (conjTranspose_inB_mul_mul_inB ρ y x x').symm

/-- The Kraus form of `Tr_A`: `Tr_A ρ = ∑_x (⟨x| ⊗ I) ρ (|x⟩ ⊗ I)`. -/
lemma trA_eq_sum (ρ : Op (m + n)) :
    trA ρ = ∑ x : Qubits m, (inA (n := n) x)ᴴ * ρ * inA (n := n) x := by
  ext y y'
  rw [trA_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun x _ => (conjTranspose_inA_mul_mul_inA ρ x y y').symm

lemma PosSemidef.trB {ρ : Op (m + n)} (hρ : ρ.PosSemidef) : (trB ρ).PosSemidef := by
  rw [trB_eq_sum]
  exact posSemidef_sum _ fun y _ => hρ.conjTranspose_mul_mul_same (inB (m := m) y)

lemma PosSemidef.trA {ρ : Op (m + n)} (hρ : ρ.PosSemidef) : (trA ρ).PosSemidef := by
  rw [trA_eq_sum]
  exact posSemidef_sum _ fun x _ => hρ.conjTranspose_mul_mul_same (inA (n := n) x)

lemma IsDensity.trB {ρ : Op (m + n)} (hρ : IsDensity ρ) : IsDensity (trB ρ) :=
  ⟨PosSemidef.trB hρ.1, by rw [trace_trB, hρ.2]⟩

lemma IsDensity.trA {ρ : Op (m + n)} (hρ : IsDensity ρ) : IsDensity (trA ρ) :=
  ⟨PosSemidef.trA hρ.1, by rw [trace_trA, hρ.2]⟩

theorem partialTrace : PartialTrace := by
  intro m n
  refine ⟨trBₗ.isLinear, trAₗ.isLinear, fun A B => ⟨trB_kron A B, trA_kron A B⟩,
    fun Φ hΦ ρ => ?_, fun Φ hΦ ρ => ?_, fun ρ => ⟨trace_trB ρ, trace_trA ρ⟩,
    fun ρ hρ => ⟨PosSemidef.trB hρ, PosSemidef.trA hρ⟩, fun ρ hρ => ⟨hρ.trB, hρ.trA⟩,
    fun ρ₁ ρ₂ h₁ h₂ => ⟨?_, ?_⟩⟩
  · have h : Φ = trBₗ := linearMap_ext_kron fun A B => by rw [hΦ, trBₗ_apply, trB_kron]
    rw [h, trBₗ_apply]
  · have h : Φ = trAₗ := linearMap_ext_kron fun A B => by rw [hΦ, trAₗ_apply, trA_kron]
    rw [h, trAₗ_apply]
  · rw [trB_kron, h₂.2, one_smul]
  · rw [trA_kron, h₁.2, one_smul]

end PartialTrace

/-! ## The reduced state describes the subsystem -/

section Subsystem

variable {m n : ℕ}

lemma kron_one_mul_apply (P : Op m) (ρ : Op (m + n)) (x x'' : Qubits m) (y y'' : Qubits n) :
    (kron P (1 : Op n) * ρ) (Fin.append x y) (Fin.append x'' y'') =
      ∑ x', P x x' * ρ (Fin.append x' y) (Fin.append x'' y'') := by
  rw [mul_apply, sum_qubits_add]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [kron_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma one_kron_mul_apply (Q : Op n) (ρ : Op (m + n)) (x x'' : Qubits m) (y y'' : Qubits n) :
    (kron (1 : Op m) Q * ρ) (Fin.append x y) (Fin.append x'' y'') =
      ∑ y', Q y y' * ρ (Fin.append x y') (Fin.append x'' y'') := by
  rw [mul_apply, sum_qubits_add, Finset.sum_eq_single x]
  · simp only [kron_apply, one_apply_eq, one_mul]
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y' _ => by
      rw [kron_apply, one_apply_ne (Ne.symm hx'), zero_mul, zero_mul]
  · exact fun h => absurd (Finset.mem_univ x) h

/-- `Tr[(P ⊗ I)ρ] = Tr[P Tr_B ρ]` (LL (1.44)). -/
lemma trace_kron_one_mul (P : Op m) (ρ : Op (m + n)) :
    trace (kron P (1 : Op n) * ρ) = trace (P * trB ρ) := by
  rw [trace, sum_qubits_add]
  simp only [diag_apply, kron_one_mul_apply]
  simp only [trace, diag_apply, mul_apply, trB_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `Tr[(I ⊗ Q)ρ] = Tr[Q Tr_A ρ]` (LL (1.44) for `B`). -/
lemma trace_one_kron_mul (Q : Op n) (ρ : Op (m + n)) :
    trace (kron (1 : Op m) Q * ρ) = trace (Q * trA ρ) := by
  rw [trace, sum_qubits_add]
  simp only [diag_apply, one_kron_mul_apply]
  simp only [trace, diag_apply, mul_apply, trA_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

lemma trace_single_mul' {k : ℕ} (a : Qubits k) (M : Op k) : trace (single a a 1 * M) = M a a := by
  rw [trace_single_mul, one_smul]

/-- For an orthogonal projection `P` on states, `‖Pψ‖² = ⟨ψ|P|ψ⟩` as complex numbers. -/
lemma norm_sq_eq_inner {k : ℕ} {P : State k →L[ℂ] State k} (hP : IsStarProjection P)
    (ψ : State k) : ((‖P ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, P ψ⟫_ℂ := by
  rw [starProj_inner_apply_self hP, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Measuring the first `m` wires of `ψ` gives `a` with probability `⟨a|Tr_B |ψ⟩⟨ψ||a⟩`. -/
lemma prob_measProj_castAdd (ψ : State (m + n)) (a : Qubits m) :
    (prob (measProj (Fin.castAddEmb n)) ψ a : ℂ) = trB (ketbra ψ) a a := by
  rw [prob, norm_sq_eq_inner (measProj_isStarProjection _ a), measProj_eq, inner_act_eq_trace,
    embed_castAddEmb_eq_kron, trace_kron_one_mul, proj, trace_single_mul']

/-- Measuring the last `n` wires of `ψ` gives `b` with probability `⟨b|Tr_A |ψ⟩⟨ψ||b⟩`. -/
lemma prob_measProj_natAdd (ψ : State (m + n)) (b : Qubits n) :
    (prob (measProj (Fin.natAddEmb m)) ψ b : ℂ) = trA (ketbra ψ) b b := by
  rw [prob, norm_sq_eq_inner (measProj_isStarProjection _ b), measProj_eq, inner_act_eq_trace,
    embed_natAddEmb_eq_kron, trace_one_kron_mul, proj, trace_single_mul']

theorem subsystem : Subsystem := fun _ _ =>
  ⟨trace_kron_one_mul, trace_one_kron_mul, prob_measProj_castAdd, prob_measProj_natAdd⟩

end Subsystem

end

end QCertBench.DENSITY
