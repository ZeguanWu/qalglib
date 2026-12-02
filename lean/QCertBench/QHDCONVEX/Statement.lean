import Mathlib

/-!
# QHDCONVEX: quantum Hamiltonian descent for convex objectives (LHLW23 Theorem 1)

Item `QHDCONVEX` (`items/QHDCONVEX/ITEM.md`), library block `qhdconvex`, a target of family QHD.
Source: J. Leng, E. Hickman, J. Li, X. Wu, *Quantum Hamiltonian descent*, arXiv:2303.01471v1
(`LHLW23`), checked against rendered pages on 2026-11-10:

* p. 18, (A.24): `Ĥ(t) = e^{α_t−γ_t}(−½∇²) + e^{α_t+β_t+γ_t} f(x)`;
* p. 19, (A.25): the ideal scaling condition `β̇_t ≤ e^{α_t}`, `γ̇_t = e^{α_t}`;
* p. 21: (B.1)–(B.3), Theorem 1 with (B.4)–(B.8), Lemma 1 (B.9);
* p. 22: the proof of Lemma 1 (B.10)–(B.13), Lemma 2 (B.14a)–(B.14c) with proof, Proposition 2
  with (B.15)–(B.17);
* p. 23: (B.18)–(B.23).

## What is stated: Proposition 2 and Theorem 1 given the Ehrenfest identities

LHLW23's proof of Theorem 1 works with expectation values. It differentiates them by Lemma 1, the
Heisenberg-picture derivative, and simplifies the commutators by Lemma 2, the canonical commutation
relations. Both are formal computations with the unbounded operators `x̂`, `p̂ = −i∇` and `f(x̂)` on
`L²(ℝ^d)`. The source never shows that the solution exists, that the moments `⟨p̂²⟩`, `⟨|x̂|²⟩`,
`⟨x̂·p̂⟩` and `⟨f⟩` stay finite and differentiable along it, or that the Heisenberg equations hold with
the domains they need (library issue QHD-1). These analytic steps are asserted, not proved (rule 5),
so they are **explicit hypotheses** here, each named for what it stands for (reading choice R1):

* (H1) `SolvesQHD`: `Ψ` is a classical solution of `i∂_tΨ = Ĥ(t)Ψ`;
* (H2) `FiniteMoments`: the moments the proof uses are finite (`W(0)` finite, R5);
* (H3) `EhrenfestIdentities`: the expectation values of `1`, `|x − x*|²`, `(x − x*)·p̂`, `p̂²` and
  `f` are continuous for `t ≥ 0`, differentiable for `t > 0`, and their derivatives are the ones
  Lemma 1 with Lemma 2 gives for this flow.

Everything else is proved: Lemma 1 in an abstract inner product space with its domain condition
explicit (`Lemma1`), Lemma 2 as printed (`Lemma2`, one-dimensional) and in `ℝ^d` (`Lemma2Dim`,
issue QHDCONVEX-1), (B.14c) for differentiable functions (`Lemma2c`), the derivative (B.22) of the
Lyapunov function (`EqB22`), Proposition 2 and Theorem 1 with its explicit bound (B.7)–(B.8).

## Model (each point is a reading choice listed in `ITEM.md`)

* `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure; a wave function is `Ψ : ℝ → ℝ^d → ℂ`;
  `∂_jφ(x)` is `fderiv ℝ φ x (e_j)`, `∇²φ = ∑_j ∂_j∂_jφ`.
* Expectations (B.2) are integrals. `⟨p̂²⟩` is read as `‖p̂Ψ‖² = ∑_j ∫|∂_jΨ|²` and `⟨Ĵ²⟩` as
  `‖ĴΨ‖²` (form readings, R4); `⟨x̂p̂ − i/2⟩` is the real part `∑_j ∫ x_j Im(Ψ̄ ∂_jΨ)` of
  `⟨x̂·p̂⟩` (R4); `K = ⟨i[f, p̂²]⟩ = −2∑_j ∫ ∂_jf Im(Ψ̄ ∂_jΨ)`.
* "Without loss of generality `x* = 0`, `f(x*) = 0`" is replaced by the shifted operators
  `x̂ − x*` and `f − f(x*)` (R3).
* (A.25) is required for `t ≥ 0`, with `β`, `γ` differentiable there (R2).

Auto-approved 2026-11-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QHDCONVEX

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- The configuration space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-! ## Operators on wave functions (B.1) -/

/-- `∂_jφ(x)`: the derivative of `φ` at `x` along the `j`-th unit vector. -/
def pd (φ : Rd d → ℂ) (x : Rd d) (j : Fin d) : ℂ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- `∂_jf(x)` for a real function. -/
def pdR (f : Rd d → ℝ) (x : Rd d) (j : Fin d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- The Laplacian `∇²φ(x) = ∑_j ∂_j∂_jφ(x)`. -/
def lap (φ : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∑ j, fderiv ℝ (fun y => pd φ y j) x (EuclideanSpace.single j 1)

/-- The kinetic coefficient `e^{α_t−γ_t}` of (A.24). -/
def kin (α γ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (α t - γ t)

/-- The potential coefficient `e^{α_t+β_t+γ_t}` of (A.24). -/
def pot (α β γ : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (α t + β t + γ t)

/-- **LHLW23 (A.24)** applied to a wave function: `Ĥ(t)φ = e^{α_t−γ_t}(−½∇²φ) + e^{α_t+β_t+γ_t} fφ`. -/
def qhdAct (f : Rd d → ℝ) (α β γ : ℝ → ℝ) (t : ℝ) (φ : Rd d → ℂ) (x : Rd d) : ℂ :=
  (kin α γ t : ℂ) * (-(1 / 2) * lap φ x) + (pot α β γ t : ℂ) * (f x : ℂ) * φ x

/-! ## Expectation values (B.2)–(B.3), (B.6) -/

/-- `⟨1⟩_t = ∫|Ψ_t|²`. -/
def momN (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ := ∫ x, ‖Ψ t x‖ ^ 2

/-- `⟨p̂²⟩_t`, read as `‖p̂Ψ_t‖² = ∑_j ∫|∂_jΨ_t|²`. -/
def momP (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ := ∫ x, ∑ j, ‖pd (Ψ t) x j‖ ^ 2

/-- `⟨|x̂ − x*|²⟩_t`. -/
def momQ (xstar : Rd d) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ := ∫ x, ‖x - xstar‖ ^ 2 * ‖Ψ t x‖ ^ 2

/-- `⟨(x̂ − x*)·p̂ − id/2⟩_t = Re⟨(x̂ − x*)·p̂⟩_t = ∑_j ∫ (x − x*)_j Im(Ψ̄_t ∂_jΨ_t)`. -/
def momD (xstar : Rd d) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  ∫ x, ∑ j, (x - xstar) j * (conj (Ψ t x) * pd (Ψ t) x j).im

/-- `⟨f − f(x*)⟩_t`. -/
def momF (f : Rd d → ℝ) (xstar : Rd d) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  ∫ x, (f x - f xstar) * ‖Ψ t x‖ ^ 2

/-- `⟨(x̂ − x*)·∇f⟩_t`. -/
def momG (f : Rd d → ℝ) (xstar : Rd d) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  ∫ x, fderiv ℝ f x (x - xstar) * ‖Ψ t x‖ ^ 2

/-- `⟨i[f, p̂²]⟩_t = −2∑_j ∫ ∂_jf Im(Ψ̄_t ∂_jΨ_t)`. -/
def momK (f : Rd d → ℝ) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  -2 * ∫ x, ∑ j, pdR f x j * (conj (Ψ t x) * pd (Ψ t) x j).im

/-- **LHLW23 (B.3)**: `𝔼[f]_{∼Ψ_t} = ⟨f⟩_t`. -/
def expectF (f : Rd d → ℝ) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ := ∫ x, f x * ‖Ψ t x‖ ^ 2

/-- `⟨Ĵ²⟩_t`, read as `‖ĴΨ_t‖²` with `Ĵ = e^{−γ_t}p̂ + (x̂ − x*)` (B.6). -/
def jSq (xstar : Rd d) (γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  ∫ x, ∑ j, ‖(Real.exp (-γ t) : ℂ) * (-I * pd (Ψ t) x j) + ((x - xstar) j : ℂ) * Ψ t x‖ ^ 2

/-- **LHLW23 (B.6)**: the quantum Lyapunov function `𝒲(t) = ⟨Ĵ²/2⟩_t + e^{β_t}⟨f − f(x*)⟩_t`. -/
def lyap (f : Rd d → ℝ) (xstar : Rd d) (β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ) (t : ℝ) : ℝ :=
  jSq xstar γ Ψ t / 2 + Real.exp (β t) * momF f xstar Ψ t

/-! ## Hypotheses -/

/-- Theorem 1's objective: `f` continuously differentiable and convex, `x*` its unique local
minimizer. -/
structure IsObjective (f : Rd d → ℝ) (xstar : Rd d) : Prop where
  contDiff : ContDiff ℝ 1 f
  convex : ConvexOn ℝ Set.univ f
  isLocalMin : IsLocalMin f xstar
  unique : ∀ y, IsLocalMin f y → y = xstar

/-- **LHLW23 (A.25)**, the ideal scaling condition, for `t ≥ 0`. -/
structure IdealScaling (α β γ : ℝ → ℝ) : Prop where
  differentiable_β : ∀ t, 0 ≤ t → DifferentiableAt ℝ β t
  differentiable_γ : ∀ t, 0 ≤ t → DifferentiableAt ℝ γ t
  deriv_β : ∀ t, 0 ≤ t → deriv β t ≤ Real.exp (α t)
  deriv_γ : ∀ t, 0 ≤ t → deriv γ t = Real.exp (α t)

/-- **(H1)**: `Ψ` is a classical solution of `i∂_tΨ = Ĥ(t)Ψ` (Theorem 1, (A.24)), twice
continuously differentiable in `x` for `t ≥ 0`. -/
structure SolvesQHD (f : Rd d → ℝ) (α β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ) : Prop where
  contDiff : ∀ t, 0 ≤ t → ContDiff ℝ 2 (Ψ t)
  schrodinger : ∀ t, 0 < t → ∀ x,
    HasDerivAt (fun s => Ψ s x) (-I * qhdAct f α β γ t (Ψ t) x) t

/-- **(H2)**: for `t ≥ 0` the moments `⟨1⟩`, `⟨p̂_j²⟩`, `⟨|x̂ − x*|²⟩`, `⟨f − f(x*)⟩` and
`⟨(x̂ − x*)·∇f⟩` are finite (their integrands are integrable). -/
structure FiniteMoments (f : Rd d → ℝ) (xstar : Rd d) (Ψ : ℝ → Rd d → ℂ) : Prop where
  norm : ∀ t, 0 ≤ t → Integrable (fun x => ‖Ψ t x‖ ^ 2)
  momentum : ∀ t, 0 ≤ t → ∀ j, Integrable (fun x => ‖pd (Ψ t) x j‖ ^ 2)
  position : ∀ t, 0 ≤ t → Integrable (fun x => ‖x - xstar‖ ^ 2 * ‖Ψ t x‖ ^ 2)
  objective : ∀ t, 0 ≤ t → Integrable (fun x => (f x - f xstar) * ‖Ψ t x‖ ^ 2)
  virial : ∀ t, 0 ≤ t → Integrable (fun x => fderiv ℝ f x (x - xstar) * ‖Ψ t x‖ ^ 2)

/-- **(H3)**: the Ehrenfest identities along `Ψ`: Lemma 1 (B.9) with Lemma 2 for the observables
`1`, `|x̂ − x*|²`, `(x̂ − x*)·p̂`, `p̂²`, `f`, with `a = e^{α−γ}`, `b = e^{α+β+γ}`:
`⟨1⟩' = 0`, `⟨|x̂ − x*|²⟩' = 2a⟨(x̂ − x*)·p̂ − id/2⟩`, `⟨(x̂ − x*)·p̂ − id/2⟩' = a⟨p̂²⟩ − b⟨(x̂ − x*)·∇f⟩`,
`⟨p̂²⟩' = b⟨i[f, p̂²]⟩`, `⟨f⟩' = −(a/2)⟨i[f, p̂²]⟩`; the moments are continuous for `t ≥ 0`. -/
structure EhrenfestIdentities (f : Rd d → ℝ) (xstar : Rd d) (α β γ : ℝ → ℝ)
    (Ψ : ℝ → Rd d → ℂ) : Prop where
  continuous_N : ContinuousOn (momN Ψ) (Set.Ici 0)
  continuous_Q : ContinuousOn (momQ xstar Ψ) (Set.Ici 0)
  continuous_D : ContinuousOn (momD xstar Ψ) (Set.Ici 0)
  continuous_P : ContinuousOn (momP Ψ) (Set.Ici 0)
  continuous_F : ContinuousOn (momF f xstar Ψ) (Set.Ici 0)
  norm : ∀ t, 0 < t → HasDerivAt (momN Ψ) 0 t
  position : ∀ t, 0 < t →
    HasDerivAt (momQ xstar Ψ) (2 * kin α γ t * momD xstar Ψ t) t
  dilation : ∀ t, 0 < t →
    HasDerivAt (momD xstar Ψ) (kin α γ t * momP Ψ t - pot α β γ t * momG f xstar Ψ t) t
  momentum : ∀ t, 0 < t → HasDerivAt (momP Ψ) (pot α β γ t * momK f Ψ t) t
  objective : ∀ t, 0 < t → HasDerivAt (momF f xstar Ψ) (-(kin α γ t / 2) * momK f Ψ t) t

/-- The setting of Theorem 1 with (H1)–(H3) and a normalized initial wave function. -/
structure Hypotheses (f : Rd d → ℝ) (xstar : Rd d) (α β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ) :
    Prop where
  objective : IsObjective f xstar
  scaling : IdealScaling α β γ
  solves : SolvesQHD f α β γ Ψ
  finite : FiniteMoments f xstar Ψ
  ehrenfest : EhrenfestIdentities f xstar α β γ Ψ
  normalized : momN Ψ 0 = 1

end

/-! ## The claims -/

/-- **LHLW23 Lemma 1 (B.9)–(B.13)**, in an inner product space `V` (the common domain of the
operators) with its domain condition explicit: if `Ψ̇ = −iĤΨ` with `Ĥ(t)` symmetric, and `Ô(s)Ψ(s)`
is differentiable with derivative `(dÔ/dt)Ψ + ÔΨ̇`, then
`d/dt⟨Ô(t)⟩_t = ⟨dÔ/dt⟩_t + ⟨i[Ĥ(t), Ô(t)]⟩_t`. -/
def Lemma1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (H O O' : ℝ → V →ₗ[ℂ] V)
    (Ψ : ℝ → V) (t : ℝ),
    (∀ u v, ⟪H t u, v⟫_ℂ = ⟪u, H t v⟫_ℂ) →
    HasDerivAt Ψ (-I • H t (Ψ t)) t →
    HasDerivAt (fun s => O s (Ψ s)) (O' t (Ψ t) + O t (-I • H t (Ψ t))) t →
    HasDerivAt (fun s => ⟪Ψ s, O s (Ψ s)⟫_ℂ)
      (⟪Ψ t, O' t (Ψ t)⟫_ℂ + ⟪Ψ t, I • (H t (O t (Ψ t)) - O t (H t (Ψ t)))⟫_ℂ) t

/-- **LHLW23 Lemma 2 (B.14a)–(B.14b)** as printed (one dimension): if `x̂p̂ − p̂x̂ = i`, then
`i[p̂², x̂²] = 4x̂p̂ − 2i` and `i[p̂², x̂p̂] = 2p̂²`, in any complex algebra. -/
def Lemma2 : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℂ R] (x p : R), x * p - p * x = algebraMap ℂ R I →
    algebraMap ℂ R I * (p ^ 2 * x ^ 2 - x ^ 2 * p ^ 2) = 4 * (x * p) - algebraMap ℂ R (2 * I) ∧
    algebraMap ℂ R I * (p ^ 2 * (x * p) - x * p * p ^ 2) = 2 * p ^ 2

/-- **Lemma 2 in `ℝ^d`** (issue QHDCONVEX-1): if `[x̂_j, p̂_k] = iδ_{jk}` and the `x̂_j`, and the
`p̂_k`, commute, then `i[p̂², |x̂|²] = 4x̂·p̂ − 2id` and `i[p̂², x̂·p̂] = 2p̂²`. -/
def Lemma2Dim : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℂ R] (d : ℕ) (x p : Fin d → R),
    (∀ j k, x j * p k - p k * x j = if j = k then algebraMap ℂ R I else 0) →
    (∀ j k, x j * x k = x k * x j) → (∀ j k, p j * p k = p k * p j) →
    algebraMap ℂ R I * ((∑ k, p k ^ 2) * (∑ j, x j ^ 2) - (∑ j, x j ^ 2) * (∑ k, p k ^ 2)) =
        4 * (∑ j, x j * p j) - algebraMap ℂ R (2 * I * d) ∧
      algebraMap ℂ R I * ((∑ k, p k ^ 2) * (∑ j, x j * p j) - (∑ j, x j * p j) * (∑ k, p k ^ 2)) =
        2 * ∑ k, p k ^ 2

/-- **LHLW23 (B.14c)**: `i[f, x̂·p̂]φ = −(x̂·∇f)φ`, at every point where `f` and `φ` are
differentiable. -/
def Lemma2c : Prop :=
  ∀ (d : ℕ) (f : Rd d → ℝ) (φ : Rd d → ℂ) (x : Rd d),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ φ x →
    I * ((f x : ℂ) * ∑ j, (x j : ℂ) * (-I * pd φ x j) -
        ∑ j, (x j : ℂ) * (-I * pd (fun y => (f y : ℂ) * φ y) x j)) =
      -(∑ j, (x j : ℂ) * (pdR f x j : ℂ)) * φ x

/-- **LHLW23 (B.22)**: the derivative of the Lyapunov function,
`𝒲' = (e^{α} − γ̇)[e^{−2γ}⟨p̂²⟩ + e^{−γ}⟨x̂p̂ − i/2⟩] + β̇e^{β}⟨f⟩ − e^{α+β}⟨x̂·∇f⟩` (shifted, R3). -/
def EqB22 : Prop :=
  ∀ (d : ℕ) (f : Rd d → ℝ) (xstar : Rd d) (α β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ),
    Hypotheses f xstar α β γ Ψ → ∀ t, 0 < t →
    HasDerivAt (lyap f xstar β γ Ψ)
      ((Real.exp (α t) - deriv γ t) *
          (Real.exp (-2 * γ t) * momP Ψ t + Real.exp (-γ t) * momD xstar Ψ t) +
        deriv β t * Real.exp (β t) * momF f xstar Ψ t -
        Real.exp (α t + β t) * momG f xstar Ψ t) t

/-- **LHLW23 Proposition 2**: `𝒲(t) ≤ 𝒲(0)` for `t ≥ 0`. -/
def Proposition2 : Prop :=
  ∀ (d : ℕ) (f : Rd d → ℝ) (xstar : Rd d) (α β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ),
    Hypotheses f xstar α β γ Ψ → ∀ t, 0 ≤ t → lyap f xstar β γ Ψ t ≤ lyap f xstar β γ Ψ 0

/-- **LHLW23 Theorem 1, (B.7)–(B.8)**: `e^{β_t}(𝔼[f]_{∼Ψ_t} − f(x*)) ≤ 𝒲(t)` and
`𝔼[f]_{∼Ψ_t} − f(x*) ≤ 𝒲(0)e^{−β_t}` (the `O(e^{−β_t})` of (B.4), with the constant `𝒲(0)`). -/
def Theorem1 : Prop :=
  ∀ (d : ℕ) (f : Rd d → ℝ) (xstar : Rd d) (α β γ : ℝ → ℝ) (Ψ : ℝ → Rd d → ℂ),
    Hypotheses f xstar α β γ Ψ → ∀ t, 0 ≤ t →
      Real.exp (β t) * (expectF f Ψ t - f xstar) ≤ lyap f xstar β γ Ψ t ∧
      expectF f Ψ t - f xstar ≤ lyap f xstar β γ Ψ 0 * Real.exp (-β t)

/-- The statement of item `QHDCONVEX`. -/
def Statement : Prop :=
  Lemma1 ∧ Lemma2 ∧ Lemma2Dim ∧ Lemma2c ∧ EqB22 ∧ Proposition2 ∧ Theorem1

end QCertBench.QHDCONVEX
