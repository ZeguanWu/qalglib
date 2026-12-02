import Mathlib

/-!
# QHDGLOBAL: the exact steps of LHLW23's proof of Theorem 2 (statement)

Item `QHDGLOBAL` (`items/QHDGLOBAL/ITEM.md`), library block `qhdglobal`, a target of family QHD.
This file defines and states; it proves nothing. `QCertBench.QHDGLOBAL.Main` proves
`statement : Statement`.

## Source

J. Leng, E. Hickman, J. Li, X. Wu, *Quantum Hamiltonian descent*, arXiv:2303.01471v1 (`LHLW23`),
App. B.2, pp. 23–27, checked on the rendered pages (2026-11-11): Assumptions 1–3, Theorem 2
(`lim_{t→∞} 𝔼[f]_{∼Ψ_t} = f(x*)` for the Hamiltonian (A.23) `Ĥ(t) = e^{φ_t}(−½∇²) + e^{χ_t}f`, in one
dimension), its proof (B.27)–(B.41), Remark 3, and Lemma 3 (B.42)–(B.44) with its proof (B.45)–(B.50).

## What is stated, and what is not

**Theorem 2 is not stated** (`ITEM.md`, R1; an owner look). Its proof replaces the Schrödinger dynamics
by two steps it only approximates: the adiabatic approximation, which drops Part II of (B.28) (library
issue QHD-2), and the semiclassical approximation (B.34) "`≈`" followed by "`f = e^{−χ}V` in the
semi-classical limit" (B.35). Taken as exact, the adiabatic step is incompatible with the dynamics:
for a quadratic `f`, the case in which the semiclassical step is exact, it forces `Ψ = 0` on any
interval where `φ̇ ≠ χ̇`, and `e^{φ−χ} → 0` forces such an interval (issue QHDG-1).

What is stated are the exact steps of the proof, each as a claim about the objects it concerns, in
an abstract complex inner product space `E` (standing for `L²(ℝ)` or a common domain of the
operators; R2):
* `Lemma3`: (B.43)–(B.44) for the harmonic oscillator `K̂ + V̂`, from the ladder operators (B.45) and
  the facts the proof takes from Griffiths [55, §2.3] (`LadderFacts`, a hypothesis; R3);
* `EqB29to31`: for the equation `ċ_m = −c_m⟨m;t|∂_t m;t⟩` of (B.28) without Part II, `⟨m;t|∂_t m;t⟩`
  is purely imaginary (B.29), `|c_m(t)| = |c_m(0)|`, and the closed form (B.31) (R4);
* `EqB33`: the expectation value of a finite superposition (B.33);
* `EqB38`: the Cauchy–Schwarz bound (B.36)–(B.38) for the oscillator's potential;
* `EqB41`: (B.40)–(B.41) for a normalized `Ψ = Σ_{m<N} c_m|m⟩` whose matrix elements of `f` are those
  of `e^{−χ}V̂` between the oscillator states, as (B.34)–(B.35) take them (R5);
* `LimitB41`: the limit that ends the proof: expectation values obeying the bound (B.41) for large `t`
  tend to `0 = f(x*)` when `e^{φ_t−χ_t} → 0` (R5).

Auto-approved 2026-11-11 (AGENTS.md §3 step 2), owner check pending; the scope was agreed with the
coordinating session before the freeze.
-/

namespace QCertBench.QHDGLOBAL

open Complex Finset Filter
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## The harmonic oscillator of Lemma 3 -/

/-- **LHLW23 (B.45)**: the raising operator `â₊ = (−ip̂ + ωx̂)/√(2ħω)`. -/
def ladderUp (x p : Module.End ℂ E) (ħ ω : ℝ) : Module.End ℂ E :=
  (((Real.sqrt (2 * ħ * ω))⁻¹ : ℝ) : ℂ) • (-(I • p) + (ω : ℂ) • x)

/-- **LHLW23 (B.45)**: the lowering operator `â₋ = (ip̂ + ωx̂)/√(2ħω)`. -/
def ladderDown (x p : Module.End ℂ E) (ħ ω : ℝ) : Module.End ℂ E :=
  (((Real.sqrt (2 * ħ * ω))⁻¹ : ℝ) : ℂ) • (I • p + (ω : ℂ) • x)

/-- **LHLW23 (B.42), (B.48)**: the kinetic operator `K̂ = p̂²/2`. -/
def kinetic (p : Module.End ℂ E) : Module.End ℂ E :=
  (1 / 2 : ℂ) • (p * p)

/-- **LHLW23 (B.42), (B.49)**: the potential `V̂ = ω²x̂²/2`. -/
def potential (x : Module.End ℂ E) (ω : ℝ) : Module.End ℂ E :=
  ((ω ^ 2 / 2 : ℝ) : ℂ) • (x * x)

/-- The facts about the oscillator's eigenstates `|e_n⟩` that the proof of Lemma 3 uses without proof
(p. 27): `â₊|e_n⟩ ∝ |e_{n+1}⟩`, `â₋|e_{n+1}⟩ ∝ |e_n⟩` and `â₋|e_0⟩ = 0`, and (B.46),
`â₊â₋|e_n⟩ = n|e_n⟩`, `â₋â₊|e_n⟩ = (n + 1)|e_n⟩` ("c.f. [55, Section 2.3]", Griffiths–Schroeter). -/
structure LadderFacts (x p : Module.End ℂ E) (ħ ω : ℝ) (e : ℕ → E) : Prop where
  raise : ∀ n, ∃ a : ℂ, ladderUp x p ħ ω (e n) = a • e (n + 1)
  lower : ∀ n, ∃ a : ℂ, ladderDown x p ħ ω (e (n + 1)) = a • e n
  lower_zero : ladderDown x p ħ ω (e 0) = 0
  number : ∀ n, ladderUp x p ħ ω (ladderDown x p ħ ω (e n)) = (n : ℂ) • e n
  number' : ∀ n, ladderDown x p ħ ω (ladderUp x p ħ ω (e n)) = ((n : ℂ) + 1) • e n

/-- `x̂` is symmetric: `⟨x̂u, w⟩ = ⟨u, x̂w⟩`. -/
def IsSymm (x : Module.End ℂ E) : Prop :=
  ∀ u w : E, ⟪x u, w⟫_ℂ = ⟪u, x w⟫_ℂ

/-- The superposition `Σ_{m<N} c_m|v_m⟩` of (B.32); the phases `e^{iθ_m}` are absorbed into `c_m`. -/
def superpos (N : ℕ) (c : ℕ → ℂ) (v : ℕ → E) : E :=
  ∑ m ∈ range N, c m • v m

/-- The oscillator of (B.24) at time `t` in Lemma 3's form: `ħ = e^{φ/2}` (`ħ² = e^{φ}`) and
`ω = √(e^{χ}f''(x*))`, with `κ = f''(x*)`. -/
def hbarOf (φ : ℝ) : ℝ := Real.exp (φ / 2)

/-- See `hbarOf`. -/
def omegaOf (χ κ : ℝ) : ℝ := Real.sqrt (Real.exp χ * κ)

end

/-! ## The claims -/

/-- **LHLW23 Lemma 3 (B.43)–(B.44)**: for orthonormal oscillator states with the ladder facts,
`⟨e_n|K̂|e_n⟩ = ⟨e_n|V̂|e_n⟩ = ½ħω(n + ½)` and `⟨e_n|K̂|e_{n±1}⟩ = ⟨e_n|V̂|e_{n±1}⟩ = 0`. -/
def Lemma3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x p : Module.End ℂ E) (ħ ω : ℝ)
    (e : ℕ → E), 0 < ħ → 0 < ω → Orthonormal ℂ e → LadderFacts x p ħ ω e → ∀ n : ℕ,
    ⟪e n, kinetic p (e n)⟫_ℂ = ((ħ * ω / 2 * (n + 1 / 2) : ℝ) : ℂ) ∧
      ⟪e n, potential x ω (e n)⟫_ℂ = ((ħ * ω / 2 * (n + 1 / 2) : ℝ) : ℂ) ∧
      ⟪e n, kinetic p (e (n + 1))⟫_ℂ = 0 ∧ ⟪e (n + 1), kinetic p (e n)⟫_ℂ = 0 ∧
      ⟪e n, potential x ω (e (n + 1))⟫_ℂ = 0 ∧ ⟪e (n + 1), potential x ω (e n)⟫_ℂ = 0

/-- **LHLW23 (B.29)–(B.31)**: if `|u(t)⟩` (standing for `|m;t⟩`) is a unit vector for `t ≥ 0` with
derivative `u'(t)` for `t > 0`, and `c` is continuous on `[0, ∞)` with `ċ = −c⟨u|u'⟩` for `t > 0`
((B.28) without Part II), then `⟨u|u'⟩` is purely imaginary (B.29), `|c(t)| = |c(0)|`, and, if
`A(t) = Im⟨u|u'⟩` is continuous on `[0, ∞)`, `c(t) = c(0)e^{−i∫₀ᵗA}` (B.30)–(B.31). -/
def EqB29to31 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u u' : ℝ → E) (c : ℝ → ℂ),
    (∀ t, 0 ≤ t → ⟪u t, u t⟫_ℂ = 1) → (∀ t, 0 < t → HasDerivAt u (u' t) t) →
    ContinuousOn c (Set.Ici 0) → (∀ t, 0 < t → HasDerivAt c (-(c t) * ⟪u t, u' t⟫_ℂ) t) →
    (∀ t, 0 < t → (⟪u t, u' t⟫_ℂ).re = 0) ∧ (∀ t, 0 ≤ t → ‖c t‖ = ‖c 0‖) ∧
      (ContinuousOn (fun t => (⟪u t, u' t⟫_ℂ).im) (Set.Ici 0) →
        ∀ t, 0 ≤ t → c t = c 0 * Complex.exp (-I * ∫ s in (0 : ℝ)..t, (⟪u s, u' s⟫_ℂ).im))

/-- **LHLW23 (B.33)**: `⟨Ψ|f|Ψ⟩ = Σ_m |c_m|²⟨m|f|m⟩ + Σ_{m≠n} c̄_m c_n⟨m|f|n⟩` for
`Ψ = Σ_{m<N} c_m|m⟩`. -/
def EqB33 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : Module.End ℂ E) (N : ℕ)
    (c : ℕ → ℂ) (v : ℕ → E),
    ⟪superpos N c v, F (superpos N c v)⟫_ℂ =
      ∑ m ∈ range N, (Complex.normSq (c m) : ℂ) * ⟪v m, F (v m)⟫_ℂ +
        ∑ m ∈ range N, ∑ n ∈ (range N).erase m, conj (c m) * c n * ⟪v m, F (v n)⟫_ℂ

/-- **LHLW23 (B.36)–(B.38)**: with `x̂` symmetric and the ladder facts,
`|⟨e_m|V̂|e_n⟩| ≤ ½ħω√((m + ½)(n + ½))`. -/
def EqB38 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x p : Module.End ℂ E) (ħ ω : ℝ)
    (e : ℕ → E), 0 < ħ → 0 < ω → Orthonormal ℂ e → LadderFacts x p ħ ω e → IsSymm x →
    ∀ m n : ℕ, ‖⟪e m, potential x ω (e n)⟫_ℂ‖ ≤
      ħ * ω / 2 * Real.sqrt ((m + 1 / 2) * (n + 1 / 2))

/-- **LHLW23 (B.40)–(B.41)**: let `Ψ = Σ_{m<N} c_m|v_m⟩` be a unit vector, the `|v_m⟩` orthonormal, and
let the matrix elements of `F` (the observable `f`, with `f(x*) = 0`) between them be those of
`e^{−χ}V̂` between the oscillator states `|e_m⟩` of `ħ = e^{φ/2}`, `ω = √(e^{χ}κ)`, `κ = f''(x*) > 0`
((B.34)–(B.35) taken as given, R5). Then
`|⟨Ψ|F|Ψ⟩| ≤ ½√(e^{φ−χ}κ)(Σ_{m<N}(m + ½) + Σ_{m≠n}√((m + ½)(n + ½))) ≤ (N³/4)√(e^{φ−χ}κ)`. -/
def EqB41 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x p F : Module.End ℂ E)
    (φ χ κ : ℝ) (e v : ℕ → E) (N : ℕ) (c : ℕ → ℂ),
    0 < κ → Orthonormal ℂ e → LadderFacts x p (hbarOf φ) (omegaOf χ κ) e → IsSymm x →
    Orthonormal ℂ v → ‖superpos N c v‖ = 1 →
    (∀ m < N, ∀ n < N,
      ⟪v m, F (v n)⟫_ℂ = (Real.exp (-χ) : ℂ) * ⟪e m, potential x (omegaOf χ κ) (e n)⟫_ℂ) →
    ‖⟪superpos N c v, F (superpos N c v)⟫_ℂ‖ ≤
        1 / 2 * Real.sqrt (Real.exp (φ - χ) * κ) *
          (∑ m ∈ range N, ((m : ℝ) + 1 / 2) +
            ∑ m ∈ range N, ∑ n ∈ (range N).erase m, Real.sqrt (((m : ℝ) + 1 / 2) * (n + 1 / 2))) ∧
      ‖⟪superpos N c v, F (superpos N c v)⟫_ℂ‖ ≤ (N : ℝ) ^ 3 / 4 * Real.sqrt (Real.exp (φ - χ) * κ)

/-- **LHLW23, the last line of the proof of Theorem 2**: if the expectation values `g(t) = ⟨f⟩_{Ψ_t}`
satisfy the bound (B.41), `|g(t)| ≤ (N³/4)√(e^{φ_t−χ_t}κ)`, for `t ≥ t₀`, and `e^{φ_t−χ_t} → 0`, then
`g(t) → 0 = f(x*)`. -/
def LimitB41 : Prop :=
  ∀ (g : ℝ → ℂ) (φ χ : ℝ → ℝ) (κ : ℝ) (N : ℕ) (t₀ : ℝ),
    (∀ t, t₀ ≤ t → ‖g t‖ ≤ (N : ℝ) ^ 3 / 4 * Real.sqrt (Real.exp (φ t - χ t) * κ)) →
    Tendsto (fun t => Real.exp (φ t - χ t)) atTop (nhds 0) → Tendsto g atTop (nhds 0)

/-- The item's statement: the exact steps of LHLW23's proof of Theorem 2 (not Theorem 2 itself). -/
def Statement : Prop :=
  Lemma3 ∧ EqB29to31 ∧ EqB33 ∧ EqB38 ∧ EqB41 ∧ LimitB41

end QCertBench.QHDGLOBAL
