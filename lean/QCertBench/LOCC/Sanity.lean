import QCertBench.LOCC.Forward

/-!
# LOCC: sanity checks

* The hypotheses of every claim hold together: the Bell state `(|00⟩ + |11⟩)/√2` is a state, its reduced state is
  `I/2` (invertible), and it is transformed into itself by the empty protocol; `x ≺ x`; `1 ≺ 1` with one unitary.
* The success conditions are not trivial: `(1, 0) ⊀ (1, 1)` (different sums).
* **NC's example (12.154)** (p. 573) is a deterministic LOCC protocol in the model: Alice measures `M₁ = diag(cos θ,
  sin θ)`, `M₂ = diag(sin θ, cos θ)`; on outcome 2 she applies NOT, and Bob applies NOT. Every branch ends at a multiple
  of `cos θ|00⟩ + sin θ|11⟩` (NC prints the final state as `cos θ|11⟩ + sin θ|00⟩` once, issue LOCC-1).
* **LOCC is not trivial**: the product state `|00⟩` cannot be transformed to the Bell state (`not_transforms_product_bell`,
  from the cone lemma of the proof: `ρ_{00}` would be a multiple of `I`).
-/

namespace QCertBench.LOCC

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- The Bell state `(|00⟩ + |11⟩)/√2` on two qubits. -/
def bell : Fin 2 × Fin 2 → ℂ := fun x => if x.1 = x.2 then ((Real.sqrt 2)⁻¹ : ℝ) else 0

/-- `cos θ|00⟩ + sin θ|11⟩`. -/
def target (θ : ℝ) : Fin 2 × Fin 2 → ℂ := fun x =>
  if x.1 = x.2 then (if x.1 = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) else 0

lemma sqrt_two_inv_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem isState_bell : IsState bell := by
  simp only [IsState, bell, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, norm_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sqrt_two_inv_sq]
  norm_num

theorem isState_target (θ : ℝ) : IsState (target θ) := by
  simp only [IsState, target, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, norm_zero,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.cos_sq_add_sin_sq θ]

theorem reducedA_bell : reducedA bell = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, sqrt_two_inv_sq]
    norm_num
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [reducedA, bell, h]

theorem isUnit_reducedA_bell : IsUnit (reducedA bell) := by
  rw [reducedA_bell, Matrix.isUnit_iff_isUnit_det]
  simp

lemma majorized_refl {d : ℕ} (x : Fin d → ℝ) : Majorized x x :=
  ⟨fun _ _ _ => le_rfl, rfl⟩

lemma isHermitian_reducedA {ιA ιB : Type*} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
    (ψ : ιA × ιB → ℂ) : (reducedA ψ).IsHermitian := by
  ext a a'
  simp only [reducedA, conjTranspose_apply, of_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The hypotheses of `Theorem15`, `Theorem15Converse` and `Proposition14` hold together** for `ψ = φ` the Bell
state (the empty protocol, `λ_ψ ≺ λ_ψ`, `ρ_ψ = I/2` invertible). -/
theorem hyps_theorem15 :
    IsState bell ∧ LOCCTransforms bell bell ∧ HMajorized (reducedA bell) (reducedA bell) ∧
      IsUnit (reducedA bell) :=
  ⟨isState_bell, ⟨.done, trivial, 1, by simp⟩,
    ⟨isHermitian_reducedA bell, isHermitian_reducedA bell, majorized_refl _⟩, isUnit_reducedA_bell⟩

/-- **The hypotheses of `Theorem13` hold together**, with both sides of the equivalence: `1 ≺ 1`, and
`1 = 1 · U 1 U†` for `U = 1`. -/
theorem hyps_theorem13 :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian ∧ HMajorized (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 ∧
      ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, U j ∈ unitaryGroup (Fin 2) ℂ) ∧
          (1 : Matrix (Fin 2) (Fin 2) ℂ) = ∑ j, (p j : ℂ) • (U j * 1 * (U j)ᴴ) :=
  ⟨isHermitian_one, ⟨isHermitian_one, isHermitian_one, majorized_refl _⟩, 1, fun _ => 1, fun _ => 1,
    fun _ => zero_le_one, by simp, fun _ => one_mem _, by simp⟩

/-- **The right side of `Proposition11` holds** for `x = y` (one identity permutation). -/
theorem hyps_proposition11 {d : ℕ} (y : Fin d → ℝ) :
    Majorized y y ∧ ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin d)),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ y = ∑ j, p j • ((σ j).permMatrix ℝ *ᵥ y) :=
  ⟨majorized_refl y, 1, fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp, by simp⟩

lemma sum_sortDesc' {d : ℕ} (x : Fin d → ℝ) : ∑ j, sortDesc x j = ∑ j, x j := by
  calc ∑ j, sortDesc x j = ∑ j, x (Tuple.sort x j) :=
        Equiv.sum_comp Fin.revPerm (fun j => x (Tuple.sort x j))
    _ = ∑ j, x j := Equiv.sum_comp (Tuple.sort x) x

lemma topSum_card' {d : ℕ} (x : Fin d → ℝ) : topSum x d = ∑ j, x j := by
  rw [topSum, Finset.filter_true_of_mem fun j _ => j.isLt, sum_sortDesc']

/-- **Majorization is not trivial**: `(1, 0) ⊀ (1, 1)`, since the sums differ. -/
theorem not_majorized_example : ¬ Majorized ![(1 : ℝ), 0] ![1, 1] := by
  rintro ⟨-, h⟩
  rw [topSum_card', topSum_card'] at h
  simp [Fin.sum_univ_two] at h

/-! ## NC's example (12.154) -/

/-- `M₁ = diag(cos θ, sin θ)` (12.154). -/
def M₁ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.cos θ : ℂ), 0; 0, (Real.sin θ : ℂ)]

/-- `M₂ = diag(sin θ, cos θ)` (12.154). -/
def M₂ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(Real.sin θ : ℂ), 0; 0, (Real.cos θ : ℂ)]

/-- The NOT gate. -/
def notGate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- **NC's protocol** (p. 573): Alice measures `{M₁, M₂}` and sends the result; on result 2 she applies NOT, and Bob
applies NOT. -/
def ncExample (θ : ℝ) : Protocol (Fin 2) (Fin 2) :=
  .alice 2 ![M₁ θ, M₂ θ]
    ![.done, .alice 1 (fun _ => notGate) fun _ => .bob 1 (fun _ => notGate) fun _ => .done]

lemma cos_sq_add_sin_sq_complex (θ : ℝ) :
    (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
    Real.cos_sq_add_sin_sq, Complex.ofReal_one]

lemma sin_sq_add_cos_sq_complex (θ : ℝ) :
    (Real.sin θ : ℂ) * (Real.sin θ : ℂ) + (Real.cos θ : ℂ) * (Real.cos θ : ℂ) = 1 := by
  rw [add_comm, cos_sq_add_sin_sq_complex]

theorem ncExample_valid (θ : ℝ) : (ncExample θ).Valid := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [IsMeasurement, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin,
        cos_sq_add_sin_sq_complex, sin_sq_add_cos_sq_complex]
  · fin_cases j
    · trivial
    · refine ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩ <;>
      · simp only [IsMeasurement, Finset.univ_unique, Finset.sum_singleton]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [notGate, Matrix.mul_apply, Fin.sum_univ_two]

theorem ncExample_ends (θ : ℝ) : (ncExample θ).Ends bell (target θ) := by
  intro j
  fin_cases j
  · refine ⟨((Real.sqrt 2)⁻¹ : ℝ), ?_⟩
    funext x
    obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b <;>
      simp [onA, bell, target, M₁, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        kroneckerMap_apply, mul_comm]
  · intro _ _
    refine ⟨((Real.sqrt 2)⁻¹ : ℝ), ?_⟩
    funext x
    obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b <;>
      simp [onA, onB, bell, target, M₂, notGate, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, kroneckerMap_apply, mul_comm]

/-- **NC's example is an LOCC transformation**: the Bell state can be transformed to `cos θ|00⟩ + sin θ|11⟩`. -/
theorem ncExample_transforms (θ : ℝ) : LOCCTransforms bell (target θ) :=
  ⟨ncExample θ, ncExample_valid θ, ncExample_ends θ⟩

/-! ## LOCC does not create entanglement -/

/-- The product state `|00⟩`. -/
def prod00 : Fin 2 × Fin 2 → ℂ := fun x => if x.1 = 0 ∧ x.2 = 0 then 1 else 0

/-- **`|00⟩` cannot be transformed to the Bell state by LOCC**: by the proof's cone lemma, `ρ_{00}` would be
`Σ_t q_t W_t (I/2) W_t† = (Σ_t q_t/2) I`, but `ρ_{00} = diag(1, 0)`. -/
theorem not_transforms_product_bell : ¬ LOCCTransforms prod00 bell := by
  rintro ⟨P, hP, hends⟩
  obtain ⟨k, q, W, -, hW, hρ⟩ := inCone_of_ends bell P prod00 hP hends
  rw [reducedA_bell] at hρ
  have hdiag : ∀ i, (∑ t, (q t : ℂ) • (W t * ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (W t)ᴴ)) i i =
      ∑ t, (q t : ℂ) * (1 / 2) := by
    intro i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      mul_conjTranspose_self_of_mem (hW _), Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have e0 := congrFun (congrFun hρ 0) 0
  have e1 := congrFun (congrFun hρ 1) 1
  rw [hdiag] at e0 e1
  have h := e0.trans e1.symm
  simp [reducedA, prod00, Fin.sum_univ_two] at h

end

end QCertBench.LOCC
