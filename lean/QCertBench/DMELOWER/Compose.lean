import QCertBench.DMELOWER.Channels

/-!
# DMELOWER: (32), `mf(t, δ) ≥ f(mt, mδ)`

KLLR17 (arXiv:1608.00281v1), proof of Theorem 5 (p. 7): (32) "holds because one way of simulating
`exp(−iρmt)` up to error `mδ` is to run `m` times a simulation of `exp(−iρt)` up to error `δ`".

`repeatProc Φ m` runs a procedure `Φ` with `n` copies `m` times, run `k + 1` on the copies
`nk + 1, …, nk + n` (reading R15); it is a channel on `A ⊗ A^{⊗nm}`. On `σ ⊗ ρ^{⊗nm}` its output is
within `mδ` of `e^{−iρmt}σe^{iρmt}`: the error of the last run is at most `δ` because the
procedure is correct on every input state, and the earlier error is not increased by the channel
`τ ↦ Φ(τ ⊗ ρ^{⊗n})` (`traceDist_map_le`).
-/

namespace QCertBench.DMELOWER

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY QCertBench.DIAMOND
  QCertBench.HELSTROM QCertBench.QDRIFT
open scoped Kronecker

noncomputable section

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `A × (Fin (a + b) → A) ≃ (A × (Fin a → A)) × (Fin b → A)`: the first `a` copies stay with `A`,
the last `b` copies go to a new register. -/
def splitE (a b : ℕ) : A × (Fin (a + b) → A) ≃ (A × (Fin a → A)) × (Fin b → A) where
  toFun p := ((p.1, fun i => p.2 (Fin.castAdd b i)), fun j => p.2 (Fin.natAdd a j))
  invFun q := (q.1.1, Fin.append q.1.2 q.2)
  left_inv p := by
    rcases p with ⟨x, w⟩
    simp [Fin.append_castAdd_natAdd]
  right_inv q := by
    rcases q with ⟨⟨x, u⟩, v⟩
    simp [Fin.append_left, Fin.append_right]

omit [Fintype A] in
theorem reindex_split (σ ρ : Matrix A A ℂ) (a b : ℕ) :
    reindex (splitE a b) (splitE a b) (σ ⊗ₖ tensorPower ρ (a + b)) =
      (σ ⊗ₖ tensorPower ρ a) ⊗ₖ tensorPower ρ b := by
  ext ⟨⟨x, u⟩, v⟩ ⟨⟨x', u'⟩, v'⟩
  show σ x x' * tensorPower ρ (a + b) (Fin.append u v) (Fin.append u' v') =
    σ x x' * tensorPower ρ a u u' * tensorPower ρ b v v'
  rw [tensorPower_append, mul_assoc]

/-- **`m` runs of a procedure with `n` copies**, on consecutive blocks of `n` copies. -/
def repeatProc {n : ℕ} (Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ) :
    (m : ℕ) → (Matrix (A × (Fin (n * m) → A)) (A × (Fin (n * m) → A)) ℂ →ₗ[ℂ] Matrix A A ℂ)
  | 0 => idProc
  | m + 1 => Φ ∘ₗ tensorId (repeatProc Φ m) (Fin n → A) ∘ₗ reindexMap (splitE (n * m) n)

theorem isChannel_repeatProc {n : ℕ}
    {Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ}
    (hΦ : IsChannel.{0} Φ) : ∀ m, IsChannel.{0} (repeatProc Φ m)
  | 0 => isChannel_idProc
  | m + 1 => isChannel_comp' (isChannel_comp' (isChannel_reindexMap _)
      (isChannel_tensorId (isChannel_repeatProc hΦ m) _)) hΦ

theorem repeatProc_succ_apply {n : ℕ}
    (Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ) (m : ℕ)
    (σ ρ : Matrix A A ℂ) :
    repeatProc Φ (m + 1) (σ ⊗ₖ tensorPower ρ (n * (m + 1))) =
      Φ (repeatProc Φ m (σ ⊗ₖ tensorPower ρ (n * m)) ⊗ₖ tensorPower ρ n) := by
  show Φ (tensorId (repeatProc Φ m) (Fin n → A)
    (reindexMap (splitE (n * m) n) (σ ⊗ₖ tensorPower ρ (n * m + n)))) = _
  rw [reindexMap_apply, reindex_split, tensorId_kronecker]

/-- **The errors of the `m` runs add up**: `m` runs are within `mδ` of `e^{−iρmt}`. -/
theorem repeatProc_error {n : ℕ}
    {Φ : Matrix (A × (Fin n → A)) (A × (Fin n → A)) ℂ →ₗ[ℂ] Matrix A A ℂ}
    (hΦ : IsChannel.{0} Φ) {t δ : ℝ} (himp : Implements Φ t δ) {ρ : Matrix A A ℂ}
    (hρ : IsDensity ρ) :
    ∀ (m : ℕ) (σ : Matrix A A ℂ), IsDensity σ →
      traceDist (expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t))
        (repeatProc Φ m (σ ⊗ₖ tensorPower ρ (n * m))) ≤ (m : ℝ) * δ
  | 0, σ, _ => by
      show traceDist _ (idProc (σ ⊗ₖ tensorPower ρ 0)) ≤ _
      rw [idProc_apply]
      simp [expI, traceDist, traceNorm_zero]
  | m + 1, σ, hσ => by
      rw [repeatProc_succ_apply]
      have hτ : IsDensity (expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t)) :=
        isDensity_conj hρ hσ _
      have ih := repeatProc_error hΦ himp hρ m σ hσ
      have h1 := himp ρ _ hρ hτ
      have h2 := traceDist_map_le
        (isChannel_comp' (isChannel_appendMap (X := A) (isDensity_tensorPower hρ n)) hΦ)
        (expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t))
        (repeatProc Φ m (σ ⊗ₖ tensorPower ρ (n * m)))
      have e : expI ρ (-(((m + 1 : ℕ) : ℝ) * t)) * σ * expI ρ (((m + 1 : ℕ) : ℝ) * t) =
          expI ρ (-t) * (expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t)) * expI ρ t := by
        rw [show -(((m + 1 : ℕ) : ℝ) * t) = -t + -((m : ℝ) * t) by push_cast; ring,
          show ((m + 1 : ℕ) : ℝ) * t = (m : ℝ) * t + t by push_cast; ring, expI_add, expI_add]
        simp only [Matrix.mul_assoc]
      rw [e]
      calc _ ≤ traceDist (expI ρ (-t) * (expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t)) *
              expI ρ t)
            (Φ ((expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t)) ⊗ₖ tensorPower ρ n)) +
            traceDist (Φ ((expI ρ (-((m : ℝ) * t)) * σ * expI ρ ((m : ℝ) * t)) ⊗ₖ
              tensorPower ρ n))
              (Φ (repeatProc Φ m (σ ⊗ₖ tensorPower ρ (n * m)) ⊗ₖ tensorPower ρ n)) :=
            traceDist_triangle _ _ _
        _ ≤ δ + (m : ℝ) * δ := add_le_add h1 (h2.trans ih)
        _ = ((m + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-- **The claim `Eq32`.** -/
theorem eq32 : Eq32 := by
  intro A _ _ n m t δ ⟨Φ, hΦ, himp⟩
  exact ⟨repeatProc Φ m, isChannel_repeatProc hΦ m,
    fun ρ σ hρ hσ => repeatProc_error hΦ himp hρ m σ hσ⟩

end

end QCertBench.DMELOWER
