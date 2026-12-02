import QCertBench.DME.Step
import QCertBench.QDRIFT.Channels
import QCertBench.CPTP.Sanity
import Mathlib.Analysis.Matrix.Order

/-!
# DME: the step and the protocol are channels (claim `Channels`)

One step is `discard ∘ (e^{−iSΔ} · e^{iSΔ}) ∘ (· ⊗ ρ)`:
* appending a state, `X ↦ X ⊗ ρ`, is completely positive because `(X ⊗ ρ) ⊗ 1_Z` is a reordering of
  `(X ⊗ 1_Z) ⊗ ρ`, and the Kronecker product of positive semidefinite matrices is positive
  semidefinite (Mathlib's `PosSemidef.kronecker`); it preserves the trace since `Tr ρ = 1`;
* the unitary channel is QDRIFT's `isChannel_conjMap`;
* discarding the copy, `traceRight`, is a sum of compressions, so it is completely positive; it
  preserves the trace.
Channels compose, so the step is a channel, and so is the chain of `n` steps.
The replacement map `R_ρ(X) = Tr(X) ρ` is a channel too (used for the error bound).
-/

namespace QCertBench.DME

open Matrix Complex QCertBench.CPTP QCertBench.DIAMOND QCertBench.DENSITY QCertBench.QDRIFT
open scoped Kronecker ComplexOrder

noncomputable section

section Compose

universe c

variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

omit [Fintype X] [Fintype Y] [Fintype W] in
theorem isCompletelyPositive_comp {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ} (hΨ : IsCompletelyPositive.{c} Ψ)
    (hΦ : IsCompletelyPositive.{c} Φ) : IsCompletelyPositive.{c} (Ψ ∘ₗ Φ) := by
  intro Z _ M hM
  rw [tensorId_comp]
  exact hΨ Z _ (hΦ Z M hM)

theorem isChannel_comp {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ} (hΨ : IsChannel.{c} Ψ) (hΦ : IsChannel.{c} Φ) :
    IsChannel.{c} (Ψ ∘ₗ Φ) :=
  ⟨isCompletelyPositive_comp hΨ.1 hΦ.1, fun M => by
    rw [LinearMap.comp_apply, hΨ.2, hΦ.2]⟩

theorem isChannel_chain [DecidableEq X] :
    ∀ {N : ℕ} (Φ : Fin N → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ)), (∀ i, IsChannel.{c} (Φ i)) →
      IsChannel.{c} (chain Φ)
  | 0, _, _ => isChannel_id
  | N + 1, _, h => isChannel_comp (h (Fin.last N)) (isChannel_chain _ fun i => h i.castSucc)

end Compose

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem isChannel_appendCopy {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) :
    IsChannel.{0} (appendCopy ρ) := by
  refine ⟨fun Z _ M hM => ?_, fun X => ?_⟩
  · have e : tensorId (appendCopy ρ) Z M =
        (M ⊗ₖ ρ).submatrix (fun p : (A × A) × Z => ((p.1.1, p.2), p.1.2))
          (fun p : (A × A) × Z => ((p.1.1, p.2), p.1.2)) := by
      ext p q
      rfl
    rw [e]
    exact (hM.kronecker hρ.1).submatrix _
  · change trace (X ⊗ₖ ρ) = trace X
    rw [trace_kronecker, hρ.2, mul_one]

/-- Discarding the second register: CPTP's `traceRight` as a linear map. -/
def discard : Matrix (A × A) (A × A) ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun := traceRight
  map_add' := traceRight_add
  map_smul' := traceRight_smul

omit [DecidableEq A] in
theorem isChannel_discard : IsChannel.{0} (discard (A := A)) := by
  refine ⟨fun Z _ M hM => ?_, fun N => ?_⟩
  · have e : tensorId discard Z M =
        ∑ c : A, M.submatrix (fun p : A × Z => ((p.1, c), p.2)) (fun p : A × Z => ((p.1, c), p.2)) := by
      ext p q
      simp only [tensorId_apply, discard, LinearMap.coe_mk, AddHom.coe_mk, traceRight, of_apply,
        Matrix.sum_apply, submatrix_apply]
    rw [e]
    exact posSemidef_sum _ fun c _ => hM.submatrix _
  · change trace (traceRight N) = trace N
    simp only [trace, diag_apply, traceRight, of_apply, Fintype.sum_prod_type]

theorem lmrStep_eq_comp (ρ : Matrix A A ℂ) (Δ : ℝ) :
    lmrStep ρ Δ = discard ∘ₗ conjMap (expI (swap A) (-Δ)) ∘ₗ appendCopy ρ := by
  refine LinearMap.ext fun X => ?_
  change traceRight (expI (swap A) (-Δ) * (X ⊗ₖ ρ) * expI (swap A) Δ) =
    traceRight (expI (swap A) (-Δ) * (X ⊗ₖ ρ) * (expI (swap A) (-Δ))ᴴ)
  rw [expI_conjTranspose (swap_isHermitian A), neg_neg]

theorem isChannel_lmrStep {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) (Δ : ℝ) :
    IsChannel.{0} (lmrStep ρ Δ) := by
  rw [lmrStep_eq_comp]
  exact isChannel_comp isChannel_discard
    (isChannel_comp (isChannel_conjMap (expI_unitary (swap_isHermitian A) _))
      (isChannel_appendCopy hρ))

theorem isChannel_lmr {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) (t : ℝ) (n : ℕ) :
    IsChannel.{0} (lmr ρ t n) :=
  isChannel_chain _ fun _ => isChannel_lmrStep hρ _

/-- **The claim `Channels`**. -/
theorem channels : Channels := fun _ _ _ _ hρ =>
  ⟨isChannel_lmrStep hρ, isChannel_lmr hρ⟩

omit [DecidableEq A] in
/-- The replacement map `R_ρ(X) = Tr(X) ρ` is a channel. -/
theorem isChannel_repl {ρ : Matrix A A ℂ} (hρ : IsDensity ρ) : IsChannel.{0} (repl ρ) := by
  refine ⟨fun Z _ M hM => ?_, fun X => ?_⟩
  · classical
    have hL : (traceLeft M).PosSemidef := by
      have e : traceLeft M = ∑ x : A, M.submatrix (fun z : Z => (x, z)) (fun z : Z => (x, z)) := by
        ext z z'
        simp only [traceLeft, of_apply, Matrix.sum_apply, submatrix_apply]
      rw [e]
      exact posSemidef_sum _ fun x _ => hM.submatrix _
    rw [tensorId_repl]
    exact hρ.1.kronecker hL
  · rw [repl_apply, trace_smul, hρ.2, smul_eq_mul, mul_one]

end

end QCertBench.DME
