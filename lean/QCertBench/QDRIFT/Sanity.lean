import QCertBench.QDRIFT.Statement
import QCertBench.DIAMOND.Channel

/-!
# QDRIFT: sanity checks

Written with the statement, before any proof module (AGENTS.md §3 step 2).

* `hyps`: the hypotheses of the claims hold together, for two non-commuting terms on a qubit (Pauli
  `X` and `Z`, weights `1` and `1/2`); so `IsDecomposition` is not vacuous.
* `single_term_exact`: with a single term qDRIFT is exact, `ℰ = 𝒰_N`, so `d_⋄(𝒰_N, ℰ) = 0`.
* `time_zero`: at `t = 0` all three channels are the identity.
* `b13_equality_false`: the "`=`" of (B13), `N d_⋄(𝒰_N, ℰ) = (2λ²t²/N) e^{2λt/N}`, is false as printed:
  one term (Pauli `Z`, `h = 1`), `t = 1`, `N = 1` give `0` on the left and `2e²` on the right
  (issue QD-3). The statement reads it as "`≤`".
-/

namespace QCertBench.QDRIFT.Sanity

open Matrix QCertBench.DIAMOND QCertBench.QDRIFT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Pauli `X`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma norm_eq_one_of_unitary {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {U : Matrix X X ℂ} (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU, CStarRing.norm_one] at h
  have h0 := norm_nonneg U
  nlinarith

lemma σx_hermitian : σx.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx]

lemma σz_hermitian : σz.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz]

lemma σx_unitary : σxᴴ * σx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]

lemma σz_unitary : σzᴴ * σz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The hypotheses hold together**: `H = X + Z/2` on a qubit. -/
theorem hyps : IsDecomposition (![1, 1 / 2] : Fin 2 → ℝ) ![σx, σz] := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · fin_cases j <;> norm_num
  · fin_cases j
    · exact ⟨σx_hermitian, norm_eq_one_of_unitary σx_unitary⟩
    · exact ⟨σz_hermitian, norm_eq_one_of_unitary σz_unitary⟩

/-- `d_⋄(Φ, Φ) = 0`. -/
lemma diamondDist_self {X : Type} [Fintype X] [DecidableEq X]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : diamondDist Φ Φ = 0 := by
  rw [diamondDist, sub_self, diamondNorm_zero, zero_div]

lemma lam_unit (c : ℝ) : lam (fun _ : Unit => c) = c := by
  simp [lam]

/-- **A single term**: qDRIFT is exact, `ℰ = 𝒰_N`. -/
theorem single_term_exact {X : Type} [Fintype X] [DecidableEq X] {c : ℝ} (hc : 0 < c)
    (K : Matrix X X ℂ) (t : ℝ) (N : ℕ) :
    qdriftChannel (fun _ : Unit => c) (fun _ => K) t N =
      stepChannel (fun _ : Unit => c) (fun _ => K) t N := by
  have hK : expI K (tau (fun _ : Unit => c) t N) = expI (ham (fun _ : Unit => c) fun _ => K) (t / N) := by
    simp only [expI, tau, ham, lam_unit, Finset.univ_unique, Finset.sum_singleton, smul_smul]
    congr 2
    push_cast
    ring
  simp only [qdriftChannel, stepChannel, lam_unit, Finset.univ_unique, Finset.sum_singleton,
    div_self hc.ne', Complex.ofReal_one, one_smul, hK]

theorem single_term_dist {X : Type} [Fintype X] [DecidableEq X] {c : ℝ} (hc : 0 < c)
    (K : Matrix X X ℂ) (t : ℝ) (N : ℕ) :
    diamondDist (stepChannel (fun _ : Unit => c) (fun _ => K) t N)
      (qdriftChannel (fun _ : Unit => c) (fun _ => K) t N) = 0 := by
  rw [single_term_exact hc, diamondDist_self]

lemma expI_zero {X : Type} [Fintype X] [DecidableEq X] (K : Matrix X X ℂ) : expI K 0 = 1 := by
  simp [expI]

lemma conjMap_one {X : Type} [Fintype X] [DecidableEq X] :
    conjMap (1 : Matrix X X ℂ) = LinearMap.id := by
  ext ρ : 1
  simp [conjMap]

/-- **`t = 0`**: all three channels are the identity. -/
theorem time_zero {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] {h : ι → ℝ}
    {Hs : ι → Matrix X X ℂ} (hd : IsDecomposition h Hs) (N : ℕ) :
    qdriftChannel h Hs 0 N = LinearMap.id ∧ stepChannel h Hs 0 N = LinearMap.id ∧
      targetChannel h Hs 0 = LinearMap.id := by
  have hlam : lam h ≠ 0 :=
    (Finset.sum_pos (fun j _ => hd.1 j) Finset.univ_nonempty).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [qdriftChannel, tau, zero_mul, zero_div, expI_zero, conjMap_one, ← Finset.sum_smul]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, ← lam, div_self hlam, Complex.ofReal_one, one_smul]
  · simp [stepChannel, expI_zero, conjMap_one]
  · simp [targetChannel, expI_zero, conjMap_one]

/-- **(B13)'s "`=`" is false as printed** (issue QD-3): for one term `H = Z` on a qubit, `t = 1`,
`N = 1`, the left side `N d_⋄(𝒰_N, ℰ)` is `0` and the right side `(2λ²t²/N) e^{2λt/N}` is `2e²`. -/
theorem b13_equality_false :
    IsDecomposition (fun _ : Unit => (1 : ℝ)) (fun _ => σz) ∧
      ((1 : ℕ) : ℝ) * diamondDist (stepChannel (fun _ : Unit => (1 : ℝ)) (fun _ => σz) 1 1)
          (qdriftChannel (fun _ : Unit => (1 : ℝ)) (fun _ => σz) 1 1) ≠
        2 * lam (fun _ : Unit => (1 : ℝ)) ^ 2 * 1 ^ 2 / ((1 : ℕ) : ℝ) *
          Real.exp (2 * lam (fun _ : Unit => (1 : ℝ)) * 1 / ((1 : ℕ) : ℝ)) := by
  refine ⟨⟨fun _ => one_pos, fun _ => ⟨σz_hermitian, norm_eq_one_of_unitary σz_unitary⟩⟩, ?_⟩
  rw [single_term_dist one_pos, mul_zero, lam_unit]
  have := Real.exp_pos (2 * 1 * 1 / ((1 : ℕ) : ℝ))
  norm_num

end

end QCertBench.QDRIFT.Sanity
