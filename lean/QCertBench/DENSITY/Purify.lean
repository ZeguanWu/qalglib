import QCertBench.DENSITY.Basic

/-!
# DENSITY: purifications (TQI Theorem 2.10 and Corollary 2.11)

Proves the claim `Purification` of `QCertBench.DENSITY.Statement` by TQI's own route:
* the operator-vector correspondence `vec : L(Y, X) → X ⊗ Y` (TQI (1.127)–(1.128)) on registers,
  `vec A` with entries `A_{x y}` at the joined label `(x, y)`, and its inverse `unvec`;
* TQI (1.133) and (2.42): `Tr_Y(vec(A) vec(A)*) = A A*` (`trB_ketbra_vec`), so a purification
  of `P` is the same as a factorization `P = A A*` with `A ∈ L(Y, X)`;
* "only if": `rank P = rank A ≤ dim Y` (`rank_le_of_isPurification`);
* "if": with the spectral decomposition `P = U diag(λ) U*` and an injection `e` of the
  `rank P` nonzero eigenvalues into the labels of `Y`, `A = U diag(√λ) E` with `E` the partial
  isometry of `e` (TQI (2.43)–(2.44): `A = ∑_k √λ_k x_k y_k*`);
* a purification of a density operator is a unit vector, by trace preservation.
-/

namespace QCertBench.DENSITY

open Matrix QCertBench.CIRCUIT
open scoped Kronecker ComplexOrder

noncomputable section

variable {m n : ℕ}

/-- TQI's `vec` on registers (TQI (1.127)–(1.128), `vec(E_{a,b}) = e_a ⊗ e_b`): the vector of
`A : 2^m × 2^n` on `m + n` qubits, with entry `A_{x y}` at the joined label `(x, y)`. -/
def vec (A : Matrix (Qubits m) (Qubits n) ℂ) : State (m + n) :=
  WithLp.toLp 2 fun z => A (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j))

/-- The operator of a vector on `m + n` qubits: `unvec ψ x y = ψ (x, y)`. -/
def unvec (ψ : State (m + n)) : Matrix (Qubits m) (Qubits n) ℂ :=
  Matrix.of fun x y => ψ (Fin.append x y)

lemma vec_append (A : Matrix (Qubits m) (Qubits n) ℂ) (x : Qubits m) (y : Qubits n) :
    vec A (Fin.append x y) = A x y := by
  simp [vec]

lemma vec_unvec (ψ : State (m + n)) : vec (unvec ψ) = ψ := by
  ext z
  simp only [vec, unvec, of_apply]
  rw [append_split]

/-- **TQI (1.133), (2.42)**: `Tr_Y(vec(A) vec(A)*) = A A*`. -/
lemma trB_ketbra_vec (A : Matrix (Qubits m) (Qubits n) ℂ) : trB (ketbra (vec A)) = A * Aᴴ := by
  ext x x'
  simp only [trB_apply, ketbra_apply, mul_apply, conjTranspose_apply]
  exact Finset.sum_congr rfl fun y _ => by rw [vec_append, vec_append]

lemma trB_ketbra_eq (ψ : State (m + n)) : trB (ketbra ψ) = unvec ψ * (unvec ψ)ᴴ := by
  conv_lhs => rw [← vec_unvec ψ]
  exact trB_ketbra_vec _

lemma card_qubits (n : ℕ) : Fintype.card (Qubits n) = 2 ^ n := by
  simp

/-- **TQI Theorem 2.10, "only if"**: if `P` has a purification on `n` extra qubits, then
`rank P ≤ 2^n`. -/
lemma rank_le_of_isPurification {P : Op m} {ψ : State (m + n)} (h : IsPurification P ψ) :
    P.rank ≤ 2 ^ n := by
  rw [← h, trB_ketbra_eq, rank_self_mul_conjTranspose, ← card_qubits n]
  exact rank_le_card_width _

/-- **TQI Theorem 2.10, "if"**, its matrix form: a positive semidefinite `P` with
`rank P ≤ 2^n` is `A A*` for some `A : 2^m × 2^n` (TQI (2.43)–(2.44)). -/
lemma exists_mul_conjTranspose_eq {P : Op m} (hP : P.PosSemidef) (h : P.rank ≤ 2 ^ n) :
    ∃ A : Matrix (Qubits m) (Qubits n) ℂ, A * Aᴴ = P := by
  set hH := hP.isHermitian
  set lam := hH.eigenvalues
  set U : Op m := (hH.eigenvectorUnitary : Op m)
  have hcard : Fintype.card {i // lam i ≠ 0} ≤ Fintype.card (Qubits n) := by
    rw [← hH.rank_eq_card_non_zero_eigs, card_qubits]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let E : Matrix (Qubits m) (Qubits n) ℂ := Matrix.of fun i y =>
    if hi : lam i ≠ 0 then (if e ⟨i, hi⟩ = y then 1 else 0) else 0
  let D : Op m := diagonal fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
  have hE : E * Eᴴ = diagonal fun i => if lam i ≠ 0 then 1 else 0 := by
    ext i i'
    by_cases hi : lam i ≠ 0 <;> by_cases hi' : lam i' ≠ 0
    · have h1 : ∀ y, E i y = if e ⟨i, hi⟩ = y then 1 else 0 := fun y => dite_eq_left hi
      have h2 : ∀ y, E i' y = if e ⟨i', hi'⟩ = y then 1 else 0 := fun y => dite_eq_left hi'
      rw [mul_apply, diagonal_apply]
      simp only [conjTranspose_apply, h1, h2]
      rw [Finset.sum_eq_single (e ⟨i, hi⟩) (fun y _ hy => by
        rw [ite_eq_right fun h => hy h.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hii : i = i'
      · subst hii
        simp [hi]
      · have hne : e ⟨i', hi'⟩ ≠ e ⟨i, hi⟩ := fun h => hii (Subtype.ext_iff.1 (e.injective h)).symm
        simp [hne, hii]
    · simp only [E, mul_apply, conjTranspose_apply, of_apply, diagonal_apply]
      simp only [hi', dite_false, star_zero, mul_zero, Finset.sum_const_zero]
      rw [ite_eq_right fun hii : i = i' => hi' (hii ▸ hi)]
    all_goals
      have h1 : ∀ y, E i y = 0 := fun y => dite_eq_right hi
      rw [mul_apply, diagonal_apply, Finset.sum_eq_zero fun y _ => by rw [h1, zero_mul],
        ite_eq_right hi, ite_self]
  have hD : Dᴴ = D := by
    simp [D, diagonal_conjTranspose]
  have hDD : D * diagonal (fun i => if lam i ≠ 0 then (1 : ℂ) else 0) * D =
      diagonal fun i => (lam i : ℂ) := by
    simp only [D, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : lam i = 0
    · simp [hi]
    · simp only [Ne, hi, not_false_eq_true, ite_true, mul_one]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_nonneg i)]
  refine ⟨U * D * E, ?_⟩
  rw [conjTranspose_mul, conjTranspose_mul, hD]
  calc U * D * E * (Eᴴ * (D * Uᴴ)) = U * (D * (E * Eᴴ) * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = P := by
        rw [hE, hDD]
        conv_rhs => rw [hH.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
        rfl

/-- **TQI Theorem 2.10**: a positive semidefinite `P` on `m` qubits has a purification on `n`
extra qubits if and only if `rank P ≤ 2^n`. -/
theorem exists_isPurification_iff {P : Op m} (hP : P.PosSemidef) :
    (∃ ψ : State (m + n), IsPurification P ψ) ↔ P.rank ≤ 2 ^ n := by
  refine ⟨fun ⟨_, h⟩ => rank_le_of_isPurification h, fun h => ?_⟩
  obtain ⟨A, hA⟩ := exists_mul_conjTranspose_eq hP h
  exact ⟨vec A, by rw [IsPurification, trB_ketbra_vec, hA]⟩

/-- **TQI Corollary 2.11**: if `m ≤ n`, every positive semidefinite `P` on `m` qubits has a
purification on `n` extra qubits. -/
theorem exists_isPurification {P : Op m} (hP : P.PosSemidef) (hmn : m ≤ n) :
    ∃ ψ : State (m + n), IsPurification P ψ := by
  refine (exists_isPurification_iff hP).2 ((rank_le_card_width P).trans ?_)
  rw [card_qubits]
  exact Nat.pow_le_pow_right (by norm_num) hmn

/-- A purification of a density operator is a unit vector: `‖ψ‖² = Tr(Tr_B |ψ⟩⟨ψ|) = Tr ρ = 1`. -/
lemma norm_eq_one_of_isPurification {ρ : Op m} {ψ : State (m + n)} (hρ : IsDensity ρ)
    (h : IsPurification ρ ψ) : ‖ψ‖ = 1 := by
  have htr := trace_trB (ketbra ψ)
  rw [h, hρ.2, trace_ketbra] at htr
  have h2 : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast htr.symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ψ) two_ne_zero).1 h2

theorem purification : Purification := fun _ _ =>
  ⟨fun _ hP => exists_isPurification_iff hP, fun hmn _ hP => exists_isPurification hP hmn,
    fun _ _ hρ h => norm_eq_one_of_isPurification hρ h⟩

end

end QCertBench.DENSITY
