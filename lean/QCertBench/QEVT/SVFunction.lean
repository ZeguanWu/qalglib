import QCertBench.QEVT.Statement
import QCertBench.QSVT.Theorem17

/-!
# QEVT: `P^{(SV)}(A) = P(A)` for self-adjoint `A` (`ITEM.md`, D1)

* `pow_apply`: for `k ≥ 1`, `A^k x = ∑_{i<d_min} ς_i^k ⟨ψ_i|x⟩ v_i` with `v_i = ψ_i` for even `k` and
  `ψ̃_i` for odd `k`, since `Aψ_i = ς_iψ̃_i` and, `A` being self-adjoint, `Aψ̃_i = A†ψ̃_i = ς_iψ_i`.
* `svFunction`: summing over the coefficients, `P(A) = ∑ P(ς_i)|ψ̃_i⟩⟨ψ_i|` for odd `P`, and
  `P(A)Π = ∑_{i<d} P(ς_i)|ψ_i⟩⟨ψ_i|` for even `P` (`Π = ∑_{i<d}|ψ_i⟩⟨ψ_i|` for `k = 0`).
-/

namespace QCertBench.QEVT

open Polynomial QCertBench.QSVT
open QCertBench.QSPCHAR (IsEvenPoly IsOddPoly)
open scoped InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {Pi Pit A : E →L[ℂ] E} {d dt : ℕ} {ς : ℕ → ℝ} {ψ ψt : ℕ → E}

/-- The vector of term `i` in `A^k`: `ψ_i` for even `k`, `ψ̃_i` for odd `k`. -/
def vec (ψ ψt : ℕ → E) (k i : ℕ) : E :=
  if Even k then ψ i else ψt i

theorem A_vec (h : IsSVD Pi Pit A d dt ς ψ ψt) (hA : IsSelfAdjoint A) {i : ℕ} (hi : i < min d dt)
    (k : ℕ) : A (vec ψ ψt k i) = (ς i : ℂ) • vec ψ ψt (k + 1) i := by
  by_cases hk : Even k
  · have hk' : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
    rw [vec, vec, ite_eq_left hk, ite_eq_right hk', h.A_ψ (lt_of_lt_of_le hi (min_le_left _ _))]
  · have hk' : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
    rw [vec, vec, ite_eq_right hk, ite_eq_left hk', ← hA.star_eq,
      h.Astar_ψt (lt_of_lt_of_le hi (min_le_right _ _))]

/-- **The powers.** For `k ≥ 1`, `A^k x = ∑_{i<d_min} ς_i^k ⟨ψ_i|x⟩ v_i`. -/
theorem pow_apply (h : IsSVD Pi Pit A d dt ς ψ ψt) (hA : IsSelfAdjoint A) (x : E) :
    ∀ k : ℕ, 1 ≤ k →
      (A ^ k) x = ∑ i ∈ Finset.range (min d dt), ((ς i : ℂ) ^ k * ⟪ψ i, x⟫_ℂ) • vec ψ ψt k i := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [zero_add, pow_one, h.A_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vec, ite_eq_right (by decide), pow_one, smul_smul]
    · rw [pow_succ', mul_apply_eq_comp, ih hk0, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, A_vec h hA (Finset.mem_range.mp hi), smul_smul, pow_succ]
      ring_nf

/-- `P(x) = ∑_k p_k x^k` at a real point. -/
theorem polyFun_eq_sum (P : ℂ[X]) (x : ℝ) :
    polyFun P x = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (x : ℂ) ^ k := by
  rw [polyFun, eval_eq_sum_range]

/-- `P(A)x = ∑_k p_k A^k x`. -/
theorem aeval_apply_eq_sum (P : ℂ[X]) (T : E →L[ℂ] E) (x : E) :
    aeval T P x = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (T ^ k) x := by
  rw [aeval_eq_sum_range, _root_.sum_apply]
  rfl

/-- **The proof's first sentence, odd `P`.** -/
theorem svOdd_eq_aeval (h : IsSVD Pi Pit A d dt ς ψ ψt) (hA : IsSelfAdjoint A) {P : ℂ[X]}
    (hP : IsOddPoly P) : svOdd (polyFun P) d dt ς ψ ψt = aeval A P := by
  ext1 x
  rw [aeval_apply_eq_sum, svOdd_apply]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (A ^ k) x =
      ∑ i ∈ Finset.range (min d dt), (P.coeff k * (ς i : ℂ) ^ k * ⟪ψ i, x⟫_ℂ) • ψt i := by
    intro k _
    by_cases hk : Even k
    · rw [hP k hk]
      simp
    · have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact absurd (by decide) hk
        · exact hk0
      rw [pow_apply h hA x k hk1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vec, ite_eq_right hk, smul_smul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyFun_eq_sum, ← Finset.sum_smul, smul_smul, Finset.sum_mul]

/-- **The proof's first sentence, even `P`**, on `img Π`. -/
theorem svEven_eq_aeval (h : IsSVD Pi Pit A d dt ς ψ ψt) (hA : IsSelfAdjoint A)
    (hPi : IsStarProjection Pi) {P : ℂ[X]} (hP : IsEvenPoly P) :
    svEven (polyFun P) d ς ψ = aeval A P * Pi := by
  ext1 x
  rw [mul_apply_eq_comp, aeval_apply_eq_sum, svEven_apply]
  have hinner : ∀ i < d, ⟪ψ i, Pi x⟫_ℂ = ⟪ψ i, x⟫_ℂ := by
    intro i hi
    rw [← proj_inner hPi, h.fix hPi hi]
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (A ^ k) (Pi x) =
      ∑ i ∈ Finset.range d, (P.coeff k * (ς i : ℂ) ^ k * ⟪ψ i, x⟫_ℂ) • ψ i := by
    intro k _
    by_cases hk : Even k
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [pow_zero, one_apply_eq_self, h.pi_apply hPi, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, pow_zero, mul_one]
      · rw [pow_apply h hA (Pi x) k hk0, Finset.smul_sum]
        symm
        refine Finset.sum_subset (Finset.range_mono (min_le_left d dt)) ?_ |>.symm.trans ?_
        · intro i hi hni
          have hz : ς i = 0 := h.zero_of_ge (not_lt.mp fun hlt => hni (Finset.mem_range.mpr hlt))
          rw [hz, Complex.ofReal_zero, zero_pow hk0.ne', mul_zero, zero_mul, zero_smul]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hid : i < d := lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)
          rw [vec, ite_eq_left hk, hinner i hid, smul_smul, mul_assoc]
    · rw [hP k (Nat.not_even_iff_odd.mp hk)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyFun_eq_sum, ← Finset.sum_smul, smul_smul, Finset.sum_mul]

/-- **`SVFunction`**, on every space. -/
theorem svFunction (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    SVFunction E :=
  fun _ _ _ hPi _ hA _ _ _ _ _ h _ =>
    ⟨fun hP => svOdd_eq_aeval h hA hP, fun hP => svEven_eq_aeval h hA hPi hP⟩

end

end QCertBench.QEVT
