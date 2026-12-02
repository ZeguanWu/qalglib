import QCertBench.DME.Statement
import QCertBench.QDRIFT.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# DME: the swap and the partial swap (claim `PartialSwap`, KLLR17 (95), (11))

* `perm f`, the matrix of an involution `f` of the index set; `swap A` and `swapAB A B` are such
  matrices, so they are Hermitian, square to `1`, and act on rows and columns by `f`.
* `expI_of_sq_eq_one`: if `S² = 1`, then `e^{iSΔ} = cos Δ 𝟙 + i sin Δ S`, from the exponential
  series split into even and odd powers (Mathlib's `Complex.hasSum_cos'`, `Complex.hasSum_sin'`).
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.QDRIFT
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

section Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a map `f` of the index set: column `q` has its `1` in row `f q`. -/
def perm (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun p q => if p = f q then 1 else 0

theorem perm_mul_apply {f : ι → ι} (hf : Function.Involutive f) (M : Matrix ι ι ℂ) (p q : ι) :
    (perm f * M) p q = M (f p) q := by
  rw [mul_apply, Finset.sum_eq_single (f p)]
  · simp [perm, hf (p)]
  · intro r _ hr
    have : p ≠ f r := fun h => hr (by rw [h, hf r])
    simp [perm, this]
  · simp

theorem mul_perm_apply (f : ι → ι) (M : Matrix ι ι ℂ) (p q : ι) :
    (M * perm f) p q = M p (f q) := by
  rw [mul_apply, Finset.sum_eq_single (f q)]
  · simp [perm]
  · intro r _ hr
    simp [perm, hr]
  · simp

omit [Fintype ι] in
theorem perm_conjTranspose {f : ι → ι} (hf : Function.Involutive f) : (perm f)ᴴ = perm f := by
  ext p q
  simp only [conjTranspose_apply, perm, of_apply]
  have : (q = f p) ↔ (p = f q) := ⟨fun h => by rw [h, hf p], fun h => by rw [h, hf q]⟩
  by_cases h : p = f q
  · simp [h, hf q]
  · simp [h, this.not.2 h]

theorem perm_mul_self {f : ι → ι} (hf : Function.Involutive f) : perm f * perm f = 1 := by
  ext p q
  rw [perm_mul_apply hf, one_apply]
  simp only [perm, of_apply]
  by_cases h : p = q
  · simp [h]
  · have : f p ≠ f q := fun h' => h (hf.injective h')
    simp [h, this]

end Perm

theorem swap_eq_perm (A : Type) [DecidableEq A] :
    swap A = perm (fun p : A × A => (p.2, p.1)) := by
  ext p q
  simp only [swap, perm, of_apply, Prod.ext_iff]

theorem swapAB_eq_perm (A B : Type) [DecidableEq A] [DecidableEq B] :
    swapAB A B = perm (fun p : (A × B) × A => ((p.2, p.1.2), p.1.1)) := by
  ext p q
  simp only [swapAB, perm, of_apply, Prod.ext_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨⟨h1.1, h1.2.2⟩, h1.2.1⟩ h2
  · exact absurd ⟨h2.1.1, h2.2, h2.1.2⟩ h1
  · rfl

theorem swap_involutive (A : Type) : Function.Involutive (fun p : A × A => (p.2, p.1)) :=
  fun _ => rfl

theorem swapAB_involutive (A B : Type) :
    Function.Involutive (fun p : (A × B) × A => ((p.2, p.1.2), p.1.1)) :=
  fun _ => rfl

/-- `e^{iSΔ} = cos Δ 𝟙 + i sin Δ S` when `S² = 1` (KLLR17 (95)). -/
theorem expI_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S * S = 1) (Δ : ℝ) :
    expI S Δ = ((Real.cos Δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (I * ((Real.sin Δ : ℝ) : ℂ)) • S := by
  have hpow : ∀ k : ℕ, S ^ (2 * k) = 1 ∧ S ^ (2 * k + 1) = S := by
    intro k
    have h0 : S ^ (2 * k) = 1 := by rw [pow_mul, sq, hS, one_pow]
    exact ⟨h0, by rw [pow_succ, h0, one_mul]⟩
  set z : ℂ := I * (Δ : ℂ) with hz
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • S)
  have he : HasSum (fun k : ℕ => (((2 * k).factorial : ℂ)⁻¹) • (z • S) ^ (2 * k))
      (Complex.cos Δ • (1 : Matrix ι ι ℂ)) := by
    have hc := (Complex.hasSum_cos' (Δ : ℂ)).smul_const (1 : Matrix ι ι ℂ)
    refine hc.congr_fun fun k => ?_
    rw [smul_pow, (hpow k).1, smul_smul, hz]
    congr 1
    ring
  have ho : HasSum (fun k : ℕ => (((2 * k + 1).factorial : ℂ)⁻¹) • (z • S) ^ (2 * k + 1))
      ((I * Complex.sin Δ) • S) := by
    have hs := ((Complex.hasSum_sin' (Δ : ℂ)).mul_left I).smul_const S
    refine hs.congr_fun fun k => ?_
    rw [smul_pow, (hpow k).2, smul_smul, hz]
    congr 1
    field_simp
  have hsum := HasSum.even_add_odd
    (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (z • S) ^ n) he ho
  have hexp : expI S Δ = NormedSpace.exp (z • S) := rfl
  rw [hexp, h.unique hsum, Complex.ofReal_cos, Complex.ofReal_sin]

/-- **The claim `PartialSwap`**. -/
theorem partialSwap : PartialSwap := by
  intro A _ _
  have hH : (swap A)ᴴ = swap A := by
    rw [swap_eq_perm]; exact perm_conjTranspose (swap_involutive A)
  have hS : swap A * swap A = 1 := by
    rw [swap_eq_perm]; exact perm_mul_self (swap_involutive A)
  refine ⟨hH, hS, fun Δ => ⟨expI_of_sq_eq_one hS Δ, expI_unitary hH Δ⟩⟩

theorem swap_isHermitian (A : Type) [Fintype A] [DecidableEq A] : (swap A).IsHermitian := by
  rw [IsHermitian, swap_eq_perm]; exact perm_conjTranspose (swap_involutive A)

theorem swapAB_mul_self (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    swapAB A B * swapAB A B = 1 := by
  rw [swapAB_eq_perm]; exact perm_mul_self (swapAB_involutive A B)

end

end QCertBench.DME
