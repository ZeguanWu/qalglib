import QCertBench.GRAPHCERT.Model

/-!
# GRAPHCERT: the statement (MK18 Eqs. (2)–(9) and the Appendix)

Frozen statement of item `GRAPHCERT` (`items/GRAPHCERT/ITEM.md`), library block `graphcert`. The
definitions are in `QCertBench.GRAPHCERT.Model`, also frozen, and in the accepted items it uses
(CIRCUIT, PAULI, VREG, GRAPHSTATE, GRAPHBASIS, DENSITY).

**Source.** MK18 (arXiv:1801.05057v1), pp. 1–2 and the Appendix (p. 6).

**Claims.**
* `MeasProjector`: Eq. (4)'s factors `(S + I)/2`, `S ∈ 𝒮`, are orthogonal projectors (the `+1`
  outcome of measuring `S`), and `S|G⟩ = |G⟩`.
* `Completeness`: Eq. (2): on `|G⟩⟨G|^{⊗M}`, `ρ^k = |G⟩⟨G| ⊗ |ACC⟩⟨ACC|` for every key `k`.
* `FailTrace`: Eq. (7), `Tr(P_fail ρ_out) = (1/M) Tr(Qρ)` for every `ρ`, and Eq. (8)'s two forms of
  `Q`. Here `ρ_out` is Eq. (3)'s average of the flagged outputs with the accept branch
  unnormalized. The printed Eqs. (5)–(6) average the *normalized* accepted outputs and call that the
  output conditioned on accept, which is false (GS-10; `Sanity.lean`).
* `Spectrum`: the Appendix: `Q = ∑_b (k_b/2^{k_b−1}) E_b` over the product eigenprojectors `E_b`
  (`k_b` copies of `|G'⟩`), which are orthogonal projectors summing to `I`, and
  `0 ≤ k/2^{k−1} ≤ 1`. The printed "always below one" fails at `k = 1, 2` (GS-10), so "at most
  one" is stated.
* `Soundness`: Eq. (9): `Tr(P_fail ρ_out) ≤ 1/M` for every density operator `ρ` on the `M`
  systems; the trace is real and nonnegative.

**Not claimed:** the applications (§ Applications, pp. 2–5; not in the block); the variants
(noisy thresholds, `d`-level graph states).
-/

namespace QCertBench.GRAPHCERT

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.DENSITY
open scoped Kronecker

noncomputable section

universe u

/-- **Eq. (4)'s factors.** For `S ∈ 𝒮`, `(S + I)/2` is Hermitian and idempotent, the projector of
the `+1` outcome of measuring `S`, and `S|G⟩ = |G⟩`. -/
def MeasProjector : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n), ∀ S ∈ stabFin G e,
      ((1 / 2 : ℂ) • ((S : Op n) + 1)).IsHermitian ∧
      (1 / 2 : ℂ) • ((S : Op n) + 1) * ((1 / 2 : ℂ) • ((S : Op n) + 1)) =
        (1 / 2 : ℂ) • ((S : Op n) + 1) ∧
      act (S : Op n) (gState G e) = gState G e

/-- **Completeness, Eq. (2).** If the players receive `M` copies of `|G⟩`, then for every key `k`,
`ρ^k = |G⟩⟨G| ⊗ |ACC⟩⟨ACC|`. -/
def Completeness : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n) (M : ℕ) (r : Fin M) (t : {i // i ≠ r} → stabFin G e),
    outKey G e (piTensor fun _ => gProj G e) r t = gProj G e ⊗ₖ accProj

/-- **Eqs. (7)–(8).** For every `ρ` on the `M` systems, `Tr(P_fail ρ_out) = (1/M) Tr(Qρ)`, and
`Q = ∑_r ∑_t |𝒮|^{−(M−1)} ⊗_{i≠r} (S_{t_i} + I)/2 ⊗ (I_r − |G⟩⟨G|)`. -/
def FailTrace : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n) (M : ℕ) (ρ : ROp n M),
    trace (pFail G e * outAvg G e ρ) = (M : ℂ)⁻¹ * trace (qOp G e M * ρ) ∧
    qOp G e M =
      ∑ r : Fin M, ∑ t : {i // i ≠ r} → stabFin G e,
        (((stabFin G e).card : ℂ) ^ (M - 1))⁻¹ •
          piTensor fun i =>
            if h : i = r then 1 - gProj G e else (1 / 2 : ℂ) • (((t ⟨i, h⟩ : UOp n) : Op n) + 1)

/-- **The Appendix, Eqs. (18)–(19).** `Q = ∑_b (k_b/2^{k_b−1}) E_b`, where `E_b` projects copy `i`
onto `|G⟩` (`b i = false`) or its orthogonal complement (`b i = true`) and `k_b` counts the latter;
the `E_b` are orthogonal projectors summing to `I`; and `0 ≤ k/2^{k−1} ≤ 1` for every `k`. -/
def Spectrum : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n) (M : ℕ),
    qOp G e M = ∑ b : Fin M → Bool,
      ((eigVal (Finset.univ.filter fun i => b i = true).card : ℝ) : ℂ) • eigProj G e b ∧
    (∀ b : Fin M → Bool, (eigProj G e b).IsHermitian ∧ eigProj G e b * eigProj G e b = eigProj G e b) ∧
    (∀ b b' : Fin M → Bool, b ≠ b' → eigProj G e b * eigProj G e b' = 0) ∧
    ∑ b : Fin M → Bool, eigProj G e b = 1 ∧
    ∀ k : ℕ, 0 ≤ eigVal k ∧ eigVal k ≤ 1

/-- **Soundness, Eq. (9).** For every density operator `ρ` on the `M ≥ 1` systems,
`Tr(P_fail ρ_out)` is real, nonnegative and at most `1/M`. -/
def Soundness : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (e : V ≃ Fin n) (M : ℕ) (ρ : ROp n M), 1 ≤ M → IsDensity ρ →
      (trace (pFail G e * outAvg G e ρ)).im = 0 ∧
      0 ≤ (trace (pFail G e * outAvg G e ρ)).re ∧
      (trace (pFail G e * outAvg G e ρ)).re ≤ 1 / M

/-- The statement of item `GRAPHCERT`. -/
def Statement : Prop :=
  MeasProjector.{u} ∧ Completeness.{u} ∧ FailTrace.{u} ∧ Spectrum.{u} ∧ Soundness.{u}

end

end QCertBench.GRAPHCERT
