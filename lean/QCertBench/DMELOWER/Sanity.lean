import QCertBench.DMELOWER.Statement
import QCertBench.DME.Sanity
import QCertBench.CPTP.Theorems

/-!
# DMELOWER: sanity checks

1. **The states exist**: `ρ(x)` is a state for every `x ∈ [0, 1]` (`isDensity_rhoX`), and so is
   `|+⟩⟨+|` (`isDensity_plus`).
2. **The hypotheses can hold together**, for every parameter range the source covers:
   * Lemma 4 and `BinomialTV`: for every `η ∈ (0, ½)` there are `x ∈ (η, 1 − η)` and `ε ∈ (0, η)`,
     and then `ρ(x)` and `ρ(x + ε)` are states (`lemma4_hyps`);
   * Theorem 5: for every `δ ∈ (0, 1/6]` every `t ≥ 6πδ` is admissible (`theorem5_hyps`);
   * (29)–(31): `t_ε > 0` for every `ε > 0` (`tEps_pos`).
3. **The model is not vacuous**: the procedure `idProc`, which uses no copy and outputs `σ`, is a
   channel and implements `e^{−iρ·0}` with error `0` (`achieves_zero`). Whether `n` copies suffice
   for larger `t` is the content of the upper half of Theorem 5 (proved with the statement).
4. **The target is not met by doing nothing** (`not_implements_idProc`): for `t = π` and `δ < ½`,
   `idProc` does not implement `e^{−iρπ}`: for `ρ = |0⟩⟨0|` and `σ = |+⟩⟨+|` the ideal output is
   `|−⟩⟨−|`, at trace distance at least `½` from `σ`.
-/

namespace QCertBench.DMELOWER

open Matrix Complex QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.QDRIFT
  QCertBench.HELSTROM QCertBench.DIAMOND
open scoped Kronecker ComplexOrder

noncomputable section

/-- `ρ(x)` is a state for `x ∈ [0, 1]`. -/
theorem isDensity_rhoX {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : IsDensity (rhoX x) := by
  refine ⟨?_, ?_⟩
  · rw [rhoX, posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · simpa using h0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact Complex.zero_le_real.2 (by linarith)
  · simp [rhoX, trace_diagonal, Fin.sum_univ_two]

/-- `|+⟩⟨+|` is a state. -/
theorem isDensity_plus : IsDensity plus := by
  have h : plus = vecMulVec (fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ))
      (star fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
    ext p q
    simp only [plus, of_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h]
    exact posSemidef_vecMulVec_self_star _
  · simp [plus, trace]

/-- **Lemma 4's hypotheses**: for every `η ∈ (0, ½)`, `x = ½` and `ε = η/2` satisfy them, and the
two promised states are states. -/
theorem lemma4_hyps {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) :
    ∃ x ε : ℝ, η < x ∧ x < 1 - η ∧ 0 < ε ∧ ε < η ∧ IsDensity (rhoX x) ∧
      IsDensity (rhoX (x + ε)) :=
  ⟨1 / 2, η / 2, by linarith, by linarith, by linarith, by linarith,
    isDensity_rhoX (by norm_num) (by norm_num), isDensity_rhoX (by linarith) (by linarith)⟩

/-- **Theorem 5's hypotheses**: for every `δ ∈ (0, 1/6]`, every `t ≥ 6πδ` satisfies `t > 0` and
`δ/t ≤ 1/(6π)`. -/
theorem theorem5_hyps {δ t : ℝ} (h0 : 0 < δ) (ht : 6 * Real.pi * δ ≤ t) :
    0 < t ∧ δ / t ≤ 1 / (6 * Real.pi) := by
  have hp := Real.pi_pos
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine ⟨htp, ?_⟩
  rw [div_le_div_iff₀ htp (by positivity)]
  linarith

/-- `t_ε > 0` for `ε > 0`. -/
theorem tEps_pos {ε : ℝ} (h : 0 < ε) : 0 < tEps ε := by
  unfold tEps
  have := Real.pi_pos
  positivity

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The isometry `A × (Fin 0 → A) → A` that forgets the empty sequence. -/
def dropK : Matrix A (A × (Fin 0 → A)) ℂ := Matrix.of fun a p => if p.1 = a then 1 else 0

/-- **The procedure with no copies that outputs `σ`**. -/
def idProc : Matrix (A × (Fin 0 → A)) (A × (Fin 0 → A)) ℂ →ₗ[ℂ] Matrix A A ℂ :=
  krausMap (fun _ : Unit => dropK) (fun _ => dropK)

theorem sum_dropK : ∑ _c : Unit, (dropK (A := A))ᴴ * dropK = 1 := by
  rw [Fintype.sum_unique]
  ext p q
  have hpq : p = q ↔ p.1 = q.1 := ⟨fun h => h ▸ rfl, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  show ∑ x, (dropK (A := A))ᴴ p x * dropK x q = (1 : Matrix _ _ ℂ) p q
  simp only [dropK, conjTranspose_apply, of_apply, one_apply, hpq]
  by_cases hab : p.1 = q.1
  · simp [hab, apply_ite (star : ℂ → ℂ), ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hab, apply_ite (star : ℂ → ℂ), ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem isChannel_idProc : IsChannel.{0} (idProc (A := A)) :=
  ⟨isCompletelyPositive_of_kraus (isKrausRep_iff.2 rfl),
    isTracePreserving_of_kraus sum_dropK (isKrausRep_iff.2 rfl)⟩

theorem idProc_apply (σ ρ : Matrix A A ℂ) : idProc (σ ⊗ₖ tensorPower ρ 0) = σ := by
  show ∑ _c : Unit, dropK * (σ ⊗ₖ tensorPower ρ 0) * dropKᴴ = σ
  rw [Fintype.sum_unique]
  ext a b
  have h0 : tensorPower ρ 0 = 1 := rfl
  simp [h0, dropK, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    apply_ite (star : ℂ → ℂ), ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The model is not vacuous**: no copies suffice for `t = 0` with error `0`. -/
theorem achieves_zero : Achieves A 0 0 0 := by
  refine ⟨idProc, isChannel_idProc, fun ρ σ _ _ => ?_⟩
  rw [idProc_apply]
  simp [expI, traceDist, traceNorm_zero]

/-- **The target is not met by doing nothing**: for `t = π` and `δ < ½`, `idProc` does not
implement `e^{−iρπ}` on a qubit. -/
theorem not_implements_idProc {δ : ℝ} (hδ : δ < 1 / 2) :
    ¬ Implements (idProc (A := Fin 2)) Real.pi δ := by
  intro h
  have h1 := h DME.ket0 plus DME.isDensity_ket0 isDensity_plus
  rw [idProc_apply, DME.expI_ket0, DME.expI_ket0', traceDist] at h1
  have h2 := norm_apply_le_traceNorm
    (diagonal ![(-1 : ℂ), 1] * plus * diagonal ![(-1 : ℂ), 1] - plus) 0 1
  have he : (diagonal ![(-1 : ℂ), 1] * plus * diagonal ![(-1 : ℂ), 1] - plus) 0 1 = -1 := by
    simp [plus, mul_apply, Fin.sum_univ_two, diagonal_apply]
    norm_num
  rw [he, norm_neg, norm_one] at h2
  linarith

end

end QCertBench.DMELOWER
