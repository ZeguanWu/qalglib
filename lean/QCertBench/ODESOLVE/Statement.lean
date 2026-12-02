import QCertBench.ODESOLVE.Model

/-!
# ODESOLVE: the statement (BCOW17 Theorem 9 without the cited linear-system algorithm)

Item `ODESOLVE` (`items/ODESOLVE/ITEM.md`), library block `odesolve`. The definitions are in
`QCertBench.ODESOLVE.Model`, ODETAYLORLS's `Defs` and AA's `Query`.

BCOW17 (arXiv:1701.03684v2) Theorem 9 (p. 14) solves the linear system of ODETAYLORLS with the
quantum linear-system algorithm (QLSA) of CKS17 Theorem 5, measures the block label, and amplifies
the outcomes `S = {m(k+1), …, m(k+1)+p}` with `O(g)` rounds of amplitude amplification. CKS17's
Theorem 5 is not in the library, so the item states (scope option B, `ITEM.md`):

* `Lemma8`: the state preparation of Lemma 8 (p. 13) in AA's query model, with exactly one call to
  each of `O_x`, `O_b` and the ancillas returned to `|0⟩`; its gate count `poly(log(mk))` ("by
  standard techniques") is not claimed.
* `Lemma13`, `Lemma14`, `Lemma15`: Appendix B (pp. 19–20).
* `Sparsity`: "`C_{m,k,p}(A)` … with `O(ks)` nonzero entries in any row or column" (p. 16).
* `Parameters`: "This choice of `k` ensures that `(k+1)! ≥ Ω`. Moreover, since `Ω ≥ 70`, `k ≥ 5`"
  (p. 14), with the natural logarithm.
* `Correctness`: the proof of correctness, Eqs. (117)–(127) (pp. 15–16), with ODETAYLORLS's
  `Theorem7'` (`p + 1` final-time blocks) for (120): for the parameters of the algorithm, every unit
  vector `δ`-close to `|x̃⟩` gives an outcome in `S` with probability at least `1/(121g²)`, and each
  block in `S`, normalized, is `ε`-close to `x(T)/‖x(T)‖`.

Not claimed (scope exclusion with a cited dependency, `ITEM.md`): the QLSA and its cost (128), the
`O(g)` amplitude amplification over it, the query bound (112), and every gate count.
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator

/-- **Lemma 8** (p. 13), in AA's query model: for `m ≥ 1`, a first register of `r` qubits that holds
the `d + 1 = m(k+1)+p+1` block labels, an `n`-qubit system register, and the known norms
`‖x_in‖ = ax`, `‖b‖ = ab` (with the vector (106) nonzero, `ax² + mh²ab² > 0`), there is a program, chosen
before the oracles, with `w` ancilla qubits, that calls `O_x` (box `0`) and `O_b` (box `1`) once each and
nothing else (no inverse, no control), and maps `|0…0⟩` to the normalized vector (106) with the
ancillas returned to `|0…0⟩`, for every pair of oracles of Lemma 8 for vectors `x_in`, `b` with these
norms. -/
def Lemma8 : Prop :=
  ∀ (n r m k p : ℕ) (ax ab h : ℝ), 0 < m → dim m k p ≤ 2 ^ r → 0 ≤ ax → 0 ≤ ab →
    0 < ax ^ 2 + m * h ^ 2 * ab ^ 2 →
    ∃ (w : ℕ) (P : Program (Fin 2) (fun _ => 1 + n) (fun _ => ⟨false, false⟩) ((r + n) + w)),
      P.calls 0 .fwd = 1 ∧ P.calls 1 .fwd = 1 ∧ P.queries = 2 ∧
      ∀ (Ox Ob : Op (1 + n)) (xin b : State n),
        IsPrepOracle 0 1 Ox xin → IsPrepOracle 1 0 Ob b → ‖xin‖ = ax → ‖b‖ = ab →
        P.run (fun i => ![Ox, Ob] i) (ket fun _ => 0) =
          tensor (nrm (rhsQ r m k h xin b)) (ket fun _ => 0)

/-- **Lemma 13** (p. 19): if `‖|ψ⟩‖ ≥ α > 0` and `‖|ψ⟩ − |φ⟩‖ ≤ β`, then `‖|ψ̃⟩ − |φ̃⟩‖ ≤ 2β/α`. -/
def Lemma13 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ φ : E) (α β : ℝ),
    0 < α → α ≤ ‖ψ‖ → ‖ψ - φ‖ ≤ β → ‖nrm ψ - nrm φ‖ ≤ 2 * β / α

/-- **Lemma 14** (p. 20): for `|ψ⟩ = α|0⟩|ψ₀⟩ + √(1−α²)|1⟩|ψ₁⟩` and `|φ⟩ = β|0⟩|φ₀⟩ + √(1−β²)|1⟩|φ₁⟩`
with unit vectors `|ψ₀⟩, |ψ₁⟩, |φ₀⟩, |φ₁⟩` and `α, β ∈ [0, 1]`: if `‖|ψ⟩ − |φ⟩‖ ≤ δ < α`, then
`‖|ψ₀⟩ − |φ₀⟩‖ ≤ 2δ/(α − δ)`. -/
def Lemma14 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ₀ ψ₁ φ₀ φ₁ : E) (α β δ : ℝ),
    ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 → ‖φ₀‖ = 1 → ‖φ₁‖ = 1 → α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
    ‖twoBlock α ψ₀ ψ₁ - twoBlock β φ₀ φ₁‖ ≤ δ → δ < α → ‖ψ₀ - φ₀‖ ≤ 2 * δ / (α - δ)

/-- **Lemma 15** (p. 20): under the hypotheses of Lemma 14, `β ≥ α − δ`. -/
def Lemma15 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ₀ ψ₁ φ₀ φ₁ : E) (α β δ : ℝ),
    ‖ψ₀‖ = 1 → ‖ψ₁‖ = 1 → ‖φ₀‖ = 1 → ‖φ₁‖ = 1 → α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
    ‖twoBlock α ψ₀ ψ₁ - twoBlock β φ₀ φ₁‖ ≤ δ → δ < α → α - δ ≤ β

/-- **The sparsity of `C_{m,k,p}(M)`** (p. 16, "Analysis of the Complexity"): there is a constant `C`
such that for `k, s ≥ 1` and every `N × N` matrix `M` with at most `s` nonzero entries in any row and
column, `C_{m,k,p}(M)` has at most `Cks` nonzero entries in any row and column. -/
def Sparsity : Prop :=
  ∃ C : ℕ, ∀ (N m k p s : ℕ) (M : Matrix (Fin N) (Fin N) ℂ), 1 ≤ k → 1 ≤ s →
    (∀ a, (Finset.univ.filter fun a' => M a a' ≠ 0).card ≤ s) →
    (∀ a', (Finset.univ.filter fun a => M a a' ≠ 0).card ≤ s) →
    (∀ x, (Finset.univ.filter fun y => cMat m k p M x y ≠ 0).card ≤ C * k * s) ∧
      (∀ y, (Finset.univ.filter fun x => cMat m k p M x y ≠ 0).card ≤ C * k * s)

/-- **The choice of `k`** (p. 14, after Eq. (114)): for `Ω ≥ 70` and `k = ⌊2 log Ω / log log Ω⌋` with
the natural logarithm, `k ≥ 5` and `(k+1)! ≥ Ω`. -/
def Parameters : Prop :=
  ∀ Ω : ℝ, 70 ≤ Ω → 5 ≤ kOrder Ω ∧ Ω ≤ Nat.factorial (kOrder Ω + 1)

/-- **The correctness of Theorem 9's post-processing** (pp. 14–16, Eqs. (113)–(127)), with `p = m`.
For `A = VDV⁻¹` with `Re(λ_j) ≤ 0`, `T > 0`, `0 < ε ≤ 1/2`, known bounds `Λ ≥ ‖A‖`, `κ̄ ≥ κ_V`,
`ḡ ≥ g = max_{t∈[0,T]} ‖x(t)‖/‖x(T)‖` and `0 < ν ≤ ‖x(T)‖`, and the algorithm's parameters
`m = p = mSteps T Λ`, `h = T/m`, `Ω = omegaP …`, `k = kOrder Ω`, `δ = ε/(25√m ḡ)`: for every unit vector
`|x̃′⟩` with `‖|x̃′⟩ − |x̃⟩‖ ≤ δ`, where `|x⟩` solves `C_{m,k,p}(Ah)|x⟩ = |z⟩` (Eq. (115)), measuring the
first register gives an outcome in `S = {m(k+1), …, m(k+1)+p}` with probability at least `1/(121g²)`
(Eq. (127)), and for each `l ∈ S` the block `|x̃′_l⟩` is nonzero and, normalized, `ε`-close to
`x(T)/‖x(T)‖` (Eq. (125)). -/
def Correctness : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (xin b : EuclideanSpace ℂ (Fin N))
    (T ε Λ κb gb ν : ℝ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → (∀ i, (lam i).re ≤ 0) → 0 < T → 0 < ε → ε ≤ 1 / 2 →
    ‖A‖ ≤ Λ → ‖V‖ * ‖V⁻¹‖ ≤ κb → gRatio A xin b T ≤ gb → 0 < ν → ν ≤ ‖odeSol A xin b T‖ →
    let m := mSteps T Λ
    let k := kOrder (omegaP gb κb m T ‖xin‖ ‖b‖ ε ν)
    ∀ x' : EuclideanSpace ℂ (Fin (dim m k m) × Fin N),
      ‖x'‖ = 1 → ‖x' - nrm (sol m k m A (T / m) xin b)‖ ≤ deltaP ε gb m →
      1 / (121 * gRatio A xin b T ^ 2) ≤ finalProb m k m x' ∧
        ∀ j ≤ m, blk x' (m * (k + 1) + j) ≠ 0 ∧
          ‖nrm (blk x' (m * (k + 1) + j)) - nrm (odeSol A xin b T)‖ ≤ ε

/-- **The statement of item `ODESOLVE`.** -/
def Statement : Prop :=
  Lemma8 ∧ Lemma13 ∧ Lemma14 ∧ Lemma15 ∧ Sparsity ∧ Parameters ∧ Correctness

end QCertBench.ODESOLVE
