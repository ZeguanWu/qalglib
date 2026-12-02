import QCertBench.DMELOWER.Channels
import QCertBench.DME.Statement

/-!
# DMELOWER: the upper half of Theorem 5, from DME's Theorem 1

KLLR17 (arXiv:1608.00281v1), p. 7: "The upper bound holds by the LMR protocol, Theorem 1".

DME's protocol `lmr ρ t n` is a channel on the register `A` that takes a fresh copy of `ρ` at each
step. Written as a procedure in the model of this item (reading R2), it is `lmrProc (t/n) n`, a
channel on `A ⊗ A^{⊗n}` that does not depend on `ρ`: step `k` applies DME's `partialSwapStep` to `A`
and copy `k`, which it then discards. On `σ ⊗ ρ^{⊗n}` its output is `lmr ρ t n σ`
(`lmrProc_apply`, `chain_const`). DME's `Theorem1` (diamond form) and DIAMOND's
`traceDist_apply_le` give the error bound in trace distance (`achieves_of_theorem1`).
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.DIAMOND
  QCertBench.HELSTROM QCertBench.QDRIFT
open scoped Kronecker ComplexOrder

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `A × (Fin (n + 1) → A) ≃ (A × A) × (Fin n → A)`: the first copy joins the register `A`. -/
def consE (n : ℕ) : A × (Fin (n + 1) → A) ≃ (A × A) × (Fin n → A) where
  toFun p := ((p.1, p.2 0), Fin.tail p.2)
  invFun q := (q.1.1, Fin.cons q.1.2 q.2)
  left_inv p := by
    rcases p with ⟨x, w⟩
    simp [Fin.cons_self_tail]
  right_inv q := by
    rcases q with ⟨⟨x, a⟩, v⟩
    simp [Fin.tail_cons]

omit [Fintype A] in
theorem reindex_cons (σ ρ : Matrix A A ℂ) (n : ℕ) :
    reindex (consE n) (consE n) (σ ⊗ₖ tensorPower ρ (n + 1)) = (σ ⊗ₖ ρ) ⊗ₖ tensorPower ρ n := by
  ext ⟨⟨x, a⟩, v⟩ ⟨⟨x', a'⟩, v'⟩
  show σ x x' * tensorPower ρ (n + 1) (Fin.cons a v) (Fin.cons a' v') =
    σ x x' * ρ a a' * tensorPower ρ n v v'
  rw [tensorPower_cons, mul_assoc]

omit [Fintype A] in
theorem swap_conjTranspose : (DME.swap A)ᴴ = DME.swap A := by
  ext p q
  simp only [DME.swap, conjTranspose_apply, of_apply]
  by_cases h : p.1 = q.2 ∧ p.2 = q.1
  · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩, star_one]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩, star_zero]

/-- DME's step without its copy is the partial trace after the unitary `e^{−iSΔ}`. -/
theorem partialSwapStep_eq (Δ : ℝ) :
    DME.partialSwapStep (A := A) Δ = traceRightMap ∘ₗ conjMap (expI (DME.swap A) (-Δ)) := by
  refine LinearMap.ext fun N => ?_
  rw [LinearMap.comp_apply, traceRightMap_apply, conjMap_apply,
    expI_conjTranspose swap_conjTranspose, neg_neg]
  rfl

theorem isChannel_partialSwapStep (Δ : ℝ) : IsChannel.{0} (DME.partialSwapStep (A := A) Δ) := by
  rw [partialSwapStep_eq]
  exact isChannel_comp' (isChannel_conjMap (expI_unitary swap_conjTranspose (-Δ)))
    isChannel_traceRightMap

/-- **The LMR protocol as a procedure with `n` copies**: step `k + 1` acts on `A` and copy `k + 1`. -/
def lmrProc (Δ : ℝ) :
    (n : ℕ) → (Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ)
  | 0 => idProc
  | n + 1 => lmrProc Δ n ∘ₗ tensorId (DME.partialSwapStep Δ) (Fin n → A) ∘ₗ reindexMap (consE n)

theorem isChannel_lmrProc (Δ : ℝ) : ∀ n, IsChannel.{0} (lmrProc (A := A) Δ n)
  | 0 => isChannel_idProc
  | n + 1 => isChannel_comp' (isChannel_comp' (isChannel_reindexMap _)
      (isChannel_tensorId (isChannel_partialSwapStep Δ) _)) (isChannel_lmrProc Δ n)

/-- On `σ ⊗ ρ^{⊗n}`, `lmrProc Δ n` applies DME's step `lmrStep ρ Δ` `n` times. -/
theorem lmrProc_apply (Δ : ℝ) (ρ : Matrix A A ℂ) :
    ∀ (n : ℕ) (σ : Matrix A A ℂ), lmrProc Δ n (σ ⊗ₖ tensorPower ρ n) = (DME.lmrStep ρ Δ ^ n) σ
  | 0, σ => by
      show idProc (σ ⊗ₖ tensorPower ρ 0) = _
      rw [idProc_apply, pow_zero, Module.End.one_apply]
  | n + 1, σ => by
      show lmrProc Δ n (tensorId (DME.partialSwapStep Δ) (Fin n → A)
        (reindexMap (consE n) (σ ⊗ₖ tensorPower ρ (n + 1)))) = _
      rw [reindexMap_apply, reindex_cons, tensorId_kronecker,
        show DME.partialSwapStep Δ (σ ⊗ₖ ρ) = DME.lmrStep ρ Δ σ from rfl, lmrProc_apply Δ ρ n,
        pow_succ, Module.End.mul_apply]

/-- DIAMOND's chain of `n` copies of one map is its `n`-th power. -/
theorem chain_const (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) :
    ∀ n, chain (fun _ : Fin n => Φ) = Φ ^ n
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
      show Φ ∘ₗ chain (fun _ : Fin n => Φ) = Φ ^ (n + 1)
      rw [chain_const Φ n, pow_succ']
      rfl

/-- **The upper half of Theorem 5**: from DME's `Theorem1`, there is `C` such that on every register
`n ≥ Ct²/δ` copies suffice for `(t, δ)`. -/
theorem achieves_of_theorem1 (h1 : DME.Theorem1) :
    ∃ C : ℝ, ∀ (A : Type) [Fintype A] [DecidableEq A] (t δ : ℝ), 0 < δ → ∀ n : ℕ,
      C * t ^ 2 / δ ≤ n → Achieves A n t δ := by
  obtain ⟨C, hC⟩ := h1
  refine ⟨C, fun A _ _ t δ hδ n hn => ⟨lmrProc (t / n) n, isChannel_lmrProc _ n,
    fun ρ σ hρ hσ => ?_⟩⟩
  have hd := (hC A t δ hδ n hn ρ hρ).1
  have h2 := traceDist_apply_le (DME.lmr ρ t n) (conjMap (expI ρ (-t))) hσ
  rw [conjMap_apply, expI_conjTranspose hρ.1.isHermitian, neg_neg] at h2
  rw [lmrProc_apply, ← chain_const, traceDist_comm]
  exact h2.trans hd

end

end QCertBench.DMELOWER
