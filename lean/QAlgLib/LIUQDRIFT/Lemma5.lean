import QAlgLib.LIUQDRIFT.Statement2
import QAlgLib.BLOCKFLAT.Sanity
import QAlgLib.BOOLORCL.Main
import QAlgLib.CTMODEL.Compose

/-!
# LIUQDRIFT, part 2: Lemma 5, the algebra and the circuits

`Liu26` (arXiv:2610.18589v1), proof of Lemma 5 (App. B1, p. 15): "`P` is real orthogonal, so
`e^{iPHPᵀ} = Pe^{iH}Pᵀ`. The applications of `F = H^{⊗n}` use only Clifford gates, and the two sign
layers cost `O(√N)` `T` gates by Lemma 1, for either `P` or `Pᵀ`."

* `F` is real and symmetric with `F² = 1` (item BLOCKFLAT's `walsh_apply` and `walsh_mul_self`), and
  `S_σ` is real and diagonal with `S_σ² = 1`. So `Pᵀ = F S_σ F S_τ F` (`flatP_transpose`),
  `PᵀP = 1` (`flatP_transpose_mul`), and `P` is the complex form of the real matrix
  `F_ℝ S_τ F_ℝ S_σ F_ℝ` (`flatQ`), which is orthogonal (`flatQ_transpose_mul`).
* `Pᵀ = P⁻¹`, and Mathlib's `Matrix.exp_conj` gives `e^{iPHPᵀ} = P e^{iH} Pᵀ` (`expI_conj`).
* `F` is a Hadamard gate on every wire, a Clifford+T program without `T` gates
  (`hasExactImpl_walsh`); each sign layer has an exact implementation with at most `c√N` `T` gates
  and `c√N` ancillas (item BOOLORCL's `signOracle_claim`, `Liu26` Lemma 1); item CTMODEL's composition
  rule (`programComposition_claim`: T-counts add, ancillas take the maximum) joins the five factors
  (`hasExactImpl_flatP`, which also keeps the ancilla bound for later items).

Eq. (12) is not proved here: its proof needs Facts 1 and 3 of `Liu26`, which item MATCONC2 states
but has not proved (`ITEM.md`, "What Eq. (12) needs").
-/

namespace QAlgLib.LIUQDRIFT

open Matrix QAlgLib.CIRCUIT

noncomputable section

variable {n : ℕ}

/-! ## `F`, `S_σ` and `P` -/

/-- `F = H^{⊗n}` is symmetric. -/
lemma walsh_transpose (n : ℕ) : (COUNT.walsh n)ᵀ = COUNT.walsh n := by
  ext x y
  rw [transpose_apply, BLOCKFLAT.walsh_apply, BLOCKFLAT.walsh_apply]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

lemma signLayer_transpose (σ : Qubits n → ℝ) : (signLayer σ)ᵀ = signLayer σ :=
  diagonal_transpose _

/-- `S_σ² = 1` for a sign vector `σ`. -/
lemma signLayer_mul_self {σ : Qubits n → ℝ} (hσ : IsSignVector σ) :
    signLayer σ * signLayer σ = 1 := by
  rw [signLayer, BOOLORCL.signOracle, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rcases hσ x with h | h <;> simp [h]

/-- `Pᵀ = F S_σ F S_τ F`. -/
lemma flatP_transpose (σ τ : Qubits n → ℝ) : (flatP σ τ)ᵀ = flatP τ σ := by
  simp only [flatP, transpose_mul, walsh_transpose, signLayer_transpose, Matrix.mul_assoc]

/-- `PᵀP = 1`. -/
lemma flatP_transpose_mul {σ τ : Qubits n → ℝ} (hσ : IsSignVector σ) (hτ : IsSignVector τ) :
    (flatP σ τ)ᵀ * flatP σ τ = 1 := by
  have hF : ∀ X : Op n, COUNT.walsh n * (COUNT.walsh n * X) = X := fun X => by
    rw [← Matrix.mul_assoc, BLOCKFLAT.walsh_mul_self, Matrix.one_mul]
  have hS : ∀ {ρ : Qubits n → ℝ}, IsSignVector ρ → ∀ X : Op n,
      signLayer ρ * (signLayer ρ * X) = X := fun hρ X => by
    rw [← Matrix.mul_assoc, signLayer_mul_self hρ, Matrix.one_mul]
  rw [flatP_transpose]
  simp only [flatP, Matrix.mul_assoc, hF, hS hσ, hS hτ, BLOCKFLAT.walsh_mul_self]

/-! ## `P` is real orthogonal -/

/-- `F` as a real matrix: entries `N^{−1/2}(−1)^{x·y}`. -/
def walshR (n : ℕ) : Matrix (Qubits n) (Qubits n) ℝ :=
  Matrix.of fun x y => (√((2 : ℝ) ^ n))⁻¹ * (-1) ^ ∑ i, (x i : ℕ) * (y i : ℕ)

lemma walshR_map (n : ℕ) : (walshR n).map ⇑Complex.ofRealHom = COUNT.walsh n := by
  ext x y
  rw [map_apply, BLOCKFLAT.walsh_apply, walshR, of_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]

lemma signLayer_eq_map (σ : Qubits n → ℝ) :
    signLayer σ = (diagonal σ).map ⇑Complex.ofRealHom := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [signLayer, BOOLORCL.signOracle]
  · simp [signLayer, BOOLORCL.signOracle, h]

/-- `P` as a real matrix: `F_ℝ S_τ F_ℝ S_σ F_ℝ`. -/
def flatQ (σ τ : Qubits n → ℝ) : Matrix (Qubits n) (Qubits n) ℝ :=
  walshR n * diagonal τ * walshR n * diagonal σ * walshR n

lemma flatQ_map (σ τ : Qubits n → ℝ) : (flatQ σ τ).map ⇑Complex.ofRealHom = flatP σ τ := by
  rw [flatQ, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, walshR_map,
    ← signLayer_eq_map, ← signLayer_eq_map, flatP]

/-- The real matrix `F_ℝ S_τ F_ℝ S_σ F_ℝ` is orthogonal. -/
lemma flatQ_transpose_mul {σ τ : Qubits n → ℝ} (hσ : IsSignVector σ) (hτ : IsSignVector τ) :
    (flatQ σ τ)ᵀ * flatQ σ τ = 1 := by
  have h : ((flatQ σ τ)ᵀ * flatQ σ τ).map ⇑Complex.ofRealHom =
      (1 : Matrix (Qubits n) (Qubits n) ℝ).map ⇑Complex.ofRealHom := by
    rw [Matrix.map_mul, transpose_map, flatQ_map, flatP_transpose_mul hσ hτ,
      Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.map_injective Complex.ofReal_injective h

/-! ## `e^{iPHPᵀ} = P e^{iH} Pᵀ` -/

lemma expI_conj {σ τ : Qubits n → ℝ} (hσ : IsSignVector σ) (hτ : IsSignVector τ) (H : Op n) :
    QDRIFT.expI (flatP σ τ * H * (flatP σ τ)ᵀ) 1 = flatP σ τ * QDRIFT.expI H 1 * (flatP σ τ)ᵀ := by
  have hinv : (flatP σ τ)⁻¹ = (flatP σ τ)ᵀ := inv_eq_left_inv (flatP_transpose_mul hσ hτ)
  have hunit : IsUnit (flatP σ τ) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (flatP_transpose_mul hσ hτ))
  rw [QDRIFT.expI, QDRIFT.expI, ← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul,
    Matrix.exp_conj _ _ hunit]

/-! ## The circuits -/

/-- `F = H^{⊗n}` as a Clifford+T program: a Hadamard gate on every wire, wire `0` first. -/
def hadamardsCT (n : ℕ) : CTMODEL.Program n :=
  (List.finRange n).map fun t => ⟨CTMODEL.CTGate.H, QFT.wire1 t⟩

lemma progOp_hadamardsCT (n : ℕ) : CTMODEL.progOp (hadamardsCT n) = COUNT.walsh n := by
  have key : ∀ l : List (Fin n), Circuit.eval CTMODEL.ctMat
      (l.map fun t => (⟨CTMODEL.CTGate.H, QFT.wire1 t⟩ : Instr CTMODEL.CTGate n)) =
      Circuit.eval (fun _ g => g.mat) (l.map QFT.hInstr) := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih =>
      simp only [List.map_cons, Circuit.eval]
      rw [ih]
      rfl
  exact key (List.finRange n)

lemma tCount_hadamardsCT (n : ℕ) : CTMODEL.tCount (hadamardsCT n) = 0 := by
  simp [CTMODEL.tCount, Circuit.count, hadamardsCT, CTMODEL.isT]

/-- `F` has an exact Clifford+T implementation without `T` gates, with any number of ancillas. -/
lemma hasExactImpl_walsh (n a : ℕ) : CTMODEL.HasExactImpl (COUNT.walsh n) 0 a := by
  refine ⟨Circuit.mapWires (Fin.castAddEmb a) (hadamardsCT n), ?_, ?_⟩
  · rw [CTMODEL.tCount_mapWires, tCount_hadamardsCT]
  · rw [← progOp_hadamardsCT, CTMODEL.progOp, CTMODEL.ExactImpl, MCGATE.cleanImpl_iff_J,
      AE.eval_mapWires, CTMODEL.embed_castAdd_mul_J]

/-- **`Liu26` Lemma 1** for the sign layers (item BOOLORCL's `signOracle_claim`). -/
lemma hasExactImpl_signLayer : ∃ c : ℝ, ∀ (n : ℕ) (σ : Qubits n → ℝ), IsSignVector σ →
    ∃ ℓ a : ℕ, (ℓ : ℝ) ≤ c * √(2 ^ n) ∧ (a : ℝ) ≤ c * √(2 ^ n) ∧
      CTMODEL.HasExactImpl (signLayer σ) ℓ a := by
  obtain ⟨c, hc⟩ := BOOLORCL.signOracle_claim
  refine ⟨c, fun n σ hσ => hc n _ fun x => ?_⟩
  rcases hσ x with h | h <;> simp [h]

/-- `P = F S_τ F S_σ F` has an exact Clifford+T implementation with at most `2c√N` `T` gates and at
most `c√N` ancillas (`c` from Lemma 1). -/
lemma hasExactImpl_flatP : ∃ c : ℝ, ∀ (n : ℕ) (σ τ : Qubits n → ℝ), IsSignVector σ →
    IsSignVector τ → ∃ ℓ a : ℕ, (ℓ : ℝ) ≤ 2 * c * √(2 ^ n) ∧ (a : ℝ) ≤ c * √(2 ^ n) ∧
      CTMODEL.HasExactImpl (flatP σ τ) ℓ a := by
  obtain ⟨c, hc⟩ := hasExactImpl_signLayer
  refine ⟨c, fun n σ τ hσ hτ => ?_⟩
  obtain ⟨ℓσ, aσ, hℓσ, haσ, hσc⟩ := hc n σ hσ
  obtain ⟨ℓτ, aτ, hℓτ, haτ, hτc⟩ := hc n τ hτ
  have hM : ∀ i, (![0, aτ, 0, aσ, 0] : Fin 5 → ℕ) i ≤ max aτ aσ := by
    intro i
    fin_cases i <;> simp
  have hU : ∀ i, CTMODEL.HasExactImpl
      ((![COUNT.walsh n, signLayer τ, COUNT.walsh n, signLayer σ, COUNT.walsh n] : Fin 5 → Op n) i)
      ((![0, ℓτ, 0, ℓσ, 0] : Fin 5 → ℕ) i) ((![0, aτ, 0, aσ, 0] : Fin 5 → ℕ) i) := by
    intro i
    fin_cases i
    · exact hasExactImpl_walsh n 0
    · exact hτc
    · exact hasExactImpl_walsh n 0
    · exact hσc
    · exact hasExactImpl_walsh n 0
  have h := (CTMODEL.programComposition_claim n 5 (max aτ aσ) _ _ _ (fun _ => 0) hM).2 hU
  have hprod : (List.ofFn (![COUNT.walsh n, signLayer τ, COUNT.walsh n, signLayer σ,
      COUNT.walsh n] : Fin 5 → Op n)).prod = flatP σ τ := by
    simp [List.ofFn_succ, flatP, Matrix.mul_assoc]
  have hsum : ∑ i, (![0, ℓτ, 0, ℓσ, 0] : Fin 5 → ℕ) i = ℓτ + ℓσ := by
    simp [Fin.sum_univ_five]
  rw [hprod, hsum] at h
  refine ⟨ℓτ + ℓσ, max aτ aσ, ?_, ?_, h⟩
  · push_cast
    linarith
  · rw [Nat.cast_max]
    exact max_le haτ haσ

/-! ## Lemma 5: the algebra and the circuits -/

/-- **Lemma 5, first sentence** (`Liu26` p. 7, proof p. 15). -/
theorem lemma5Algebra : Lemma5Algebra := by
  intro n H _ _ σ τ hσ hτ
  exact ⟨⟨flatQ σ τ, flatQ_transpose_mul hσ hτ, (flatQ_map σ τ).symm⟩, expI_conj hσ hτ H⟩

/-- **Lemma 5, last sentence** (`Liu26` p. 7, proof p. 15), with the constant `2c` of Lemma 1. -/
theorem lemma5Circuits : Lemma5Circuits := by
  obtain ⟨c, hc⟩ := hasExactImpl_flatP
  refine ⟨2 * c, fun n σ τ hσ hτ => ⟨?_, ?_⟩⟩
  · obtain ⟨ℓ, a, hℓ, -, h⟩ := hc n σ τ hσ hτ
    exact ⟨ℓ, a, hℓ, h⟩
  · obtain ⟨ℓ, a, hℓ, -, h⟩ := hc n τ σ hτ hσ
    refine ⟨ℓ, a, hℓ, ?_⟩
    rw [flatP_transpose]
    exact h

end

end QAlgLib.LIUQDRIFT
