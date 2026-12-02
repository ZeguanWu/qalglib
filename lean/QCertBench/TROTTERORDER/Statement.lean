import QCertBench.TROTTER.Statement
import QCertBench.TORDERED.Statement

/-!
# TROTTERORDER: types of Trotter error and order conditions (statement)

Item `TROTTERORDER` (`items/TROTTERORDER/ITEM.md`), library block `trotterorder`, which uses
blocks `trotter` (item `TROTTER`: `productFormula`, CSTWZ (15), and `IsOrder`, CSTWZ (16)) and
`tordered` (item `TORDERED`: `texp`, CSTWZ's `exp_T`). This file states; it proves nothing.
`QCertBench.TROTTERORDER.Main` proves `statement : Statement`.

## Source

A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu, *A theory of Trotter error*,
arXiv:1912.08854v3 (library source `CSTWZ19`, registry key `arxiv:1912.08854`), §3.2–3.4,
pp. 17–19, with the proofs in Appendices A–B, pp. 45–51 (printed page = PDF page). Formulas
checked on rendered pages 9–11, 17–19 and 45–51.
* p. 10, (6): `←∏_γ A_γ = A_Γ ⋯ A₂A₁` (indices increasing from right to left) and
  `→∏_γ A_γ = A₁A₂ ⋯ A_Γ`. p. 10: "`f = O(g)` if there exist `c, t₀ > 0` such that
  `|f(τ)| ≤ c|g(τ)|` whenever `|τ| ≤ t₀`", for operator-valued `f` through `‖f(τ)‖`; p. 18 and
  p. 48 repeat it for `ℱ(τ) = O(τ^p)`.
* p. 17: the lexicographic order: "`(υ, γ) ⪰ (υ′, γ′)` if `υ > υ′`, or if `υ = υ′` and
  `γ ≥ γ′`"; `≻` is `⪰` and `≠`.
* **Theorem 8** (Types of Trotter error), p. 17 (restated p. 47). "Let `H = ∑_{γ=1}^Γ H_γ` be an
  operator with `Γ` summands. The evolution under `H` for time `t ∈ ℝ` is given by `e^{tH}`, which
  we decompose using the product formula `𝒮(t) = ∏_{υ=1}^Υ ∏_{γ=1}^Γ e^{t a_{(υ,γ)} H_{π_υ(γ)}}`.
  Then,
  1. … the additive form `𝒮(t) = e^{tH} + ∫₀ᵗ dτ e^{(t−τ)H} 𝒮(τ)𝒯(τ)`, where (32)
     `𝒯(τ) = ∑_{(υ,γ)} →∏_{(υ′,γ′)≺(υ,γ)} e^{−τ a_{(υ′,γ′)} H_{π_υ′(γ′)}} (a_{(υ,γ)} H_{π_υ(γ)})
     ←∏_{(υ′,γ′)≺(υ,γ)} e^{τ a_{(υ′,γ′)} H_{π_υ′(γ′)}} − →∏_{(υ′,γ′)} e^{−τ a H} H ←∏_{(υ′,γ′)} e^{τ a H}`;
  2. … the exponentiated form `𝒮(t) = exp_𝒯(∫₀ᵗ dτ (H + ℰ(τ)))`, where (33)
     `ℰ(τ) = ∑_{(υ,γ)} ←∏_{(υ′,γ′)≻(υ,γ)} e^{τ a H} (a_{(υ,γ)} H_{π_υ(γ)}) →∏_{(υ′,γ′)≻(υ,γ)} e^{−τ a H} − H`;
  3. … the multiplicative form `𝒮(t) = e^{tH}(I + ℳ(t))`, where (34)
     `ℳ(t) = exp_𝒯(∫₀ᵗ dτ e^{−τH} ℰ(τ) e^{τH}) − I`."
* **Theorem 9** (Order conditions of Trotter error), pp. 18–19 (restated p. 50). "Let `H` be an
  operator, and let `𝒮(τ), 𝒯(τ), ℰ(τ)`, and `ℳ(τ)` be infinitely differentiable operator-valued
  functions defined for `τ ∈ ℝ`, such that (36) `𝒮(t) = e^{tH} + ∫₀ᵗ dτ e^{(t−τ)H} 𝒮(τ)𝒯(τ)
  = exp_𝒯(∫₀ᵗ dτ (H + ℰ(τ))) = e^{tH}(I + ℳ(t))`. For any nonnegative integer `p`, the following
  conditions are equivalent: 1. `𝒮(t) = e^{tH} + O(t^{p+1})`; 2. `𝒯(τ) = O(τ^p)`;
  3. `ℰ(τ) = O(τ^p)`; and 4. `ℳ(t) = O(t^{p+1})`."
* §3.4, p. 19 (and App. C, p. 51), the application: for a `p`th-order product formula, "both
  `𝒯(τ)` and `ℰ(τ)` consist of conjugations of matrix exponentials and have order condition
  `𝒯(τ), ℰ(τ) ∈ O(τ^p)` (Theorem 9)".

## Model (each point is a reading choice in `ITEM.md`)

* Operators are complex matrices indexed by a finite type `ι` with Mathlib's L2 operator norm,
  `e^X` is `NormedSpace.exp X`, as in items `TROTTER` and `TORDERED`. The claims quantify over
  `ι : Type`, like item `TROTTER`'s.
* The product formula is item `TROTTER`'s `productFormula a π H` (15), with real coefficients
  `a : Fin Υ → Fin Γ → ℝ`, permutations `π`, any `Υ, Γ` (`0`-based indices). Its factor
  `(υ, γ) = (0, 0)` acts first (rightmost), so `productFormula a π H t = ←∏_{(υ,γ)} e^{t a H}` in
  the lexicographic order `LexLt` on `Fin Υ × Fin Γ`.
* `lexPairs Υ Γ` lists `Fin Υ × Fin Γ` in increasing lexicographic order. A product over
  `(υ′, γ′) ≺ (υ, γ)` is over `lexPairs` filtered by `LexLt · (υ, γ)`; `→∏` is `List.prod` of
  that list and `←∏` is `List.prod` of its reverse. The sums over `(υ, γ)` are over all pairs.
* `𝒯`, `ℰ`, `ℳ` are definitions (`errT`, `errE`, `errM`), as printed ("where …"); the claims are
  the three forms. `exp_𝒯(∫_s^t dτ G(τ))` is item `TORDERED`'s `texp G s t`, which for continuous
  `G` is the unique solution of `U′ = GU`, `U(s) = I` (`TORDERED.ExistsUnique`).
* `O(·)` is at `τ → 0` on both sides (CSTWZ p. 10): `=O[𝓝 0]`. Condition 1 of Theorem 9 is item
  `TROTTER`'s `IsOrder p 𝒮 H`.
-/

namespace QCertBench.TROTTERORDER

open Matrix Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator ContDiff
open QCertBench.TROTTER (productFormula IsOrder)
open QCertBench.TORDERED (texp)

/-- The strict lexicographic order on stage–summand pairs (CSTWZ p. 17): `(υ′, γ′) ≺ (υ, γ)` if
`υ′ < υ`, or if `υ′ = υ` and `γ′ < γ`. -/
def LexLt {Υ Γ : ℕ} (q p : Fin Υ × Fin Γ) : Prop :=
  q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)

instance {Υ Γ : ℕ} : DecidableRel (LexLt (Υ := Υ) (Γ := Γ)) := fun q p => by
  unfold LexLt; infer_instance

/-- The pairs `(υ, γ)` in increasing lexicographic order: `(0, 0), (0, 1), …, (Υ − 1, Γ − 1)`. -/
def lexPairs (Υ Γ : ℕ) : List (Fin Υ × Fin Γ) :=
  (List.finRange Υ).flatMap fun υ => (List.finRange Γ).map fun γ => (υ, γ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ}

/-- The factor `e^{τ a_{(υ,γ)} H_{π_υ(γ)}}` of the product formula (15) at time `τ`. -/
noncomputable def factorExp (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) (τ : ℝ) (q : Fin Υ × Fin Γ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((τ * a q.1 q.2) • H (π q.1 q.2))

/-- The generator `a_{(υ,γ)} H_{π_υ(γ)}` of the factor `(υ, γ)`. -/
noncomputable def generator (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) (q : Fin Υ × Fin Γ) : Matrix ι ι ℂ :=
  a q.1 q.2 • H (π q.1 q.2)

/-- **CSTWZ (32)**, the operator `𝒯(τ)` of the additive form:
`∑_{(υ,γ)} →∏_{≺(υ,γ)} e^{−τ a H} (a_{(υ,γ)} H_{π_υ(γ)}) ←∏_{≺(υ,γ)} e^{τ a H} − →∏ e^{−τ a H} H ←∏ e^{τ a H}`,
with `H = ∑_γ H_γ`. -/
noncomputable def errT (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  (∑ p : Fin Υ × Fin Γ,
      (((lexPairs Υ Γ).filter fun q => LexLt q p).map (factorExp a π H (-τ))).prod *
        generator a π H p *
        (((lexPairs Υ Γ).filter fun q => LexLt q p).map (factorExp a π H τ)).reverse.prod) -
    ((lexPairs Υ Γ).map (factorExp a π H (-τ))).prod * (∑ γ, H γ) *
      ((lexPairs Υ Γ).map (factorExp a π H τ)).reverse.prod

/-- **CSTWZ (33)**, the operator `ℰ(τ)` of the exponentiated form:
`∑_{(υ,γ)} ←∏_{≻(υ,γ)} e^{τ a H} (a_{(υ,γ)} H_{π_υ(γ)}) →∏_{≻(υ,γ)} e^{−τ a H} − H`, with
`H = ∑_γ H_γ`. -/
noncomputable def errE (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  (∑ p : Fin Υ × Fin Γ,
      (((lexPairs Υ Γ).filter fun q => LexLt p q).map (factorExp a π H τ)).reverse.prod *
        generator a π H p *
        (((lexPairs Υ Γ).filter fun q => LexLt p q).map (factorExp a π H (-τ))).prod) -
    ∑ γ, H γ

/-- **CSTWZ (34)**, the multiplicative error `ℳ(t) = exp_𝒯(∫₀ᵗ dτ e^{−τH} ℰ(τ) e^{τH}) − I`, with
`H = ∑_γ H_γ` and `exp_𝒯` item `TORDERED`'s `texp`. -/
noncomputable def errM (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  texp (fun τ => NormedSpace.exp ((-τ) • ∑ γ, H γ) * errE a π H τ *
    NormedSpace.exp (τ • ∑ γ, H γ)) 0 t - 1

/-- **CSTWZ Theorem 8** (Types of Trotter error): for every product formula (15) and every
`t ∈ ℝ`, with `H = ∑_γ H_γ`,
1. `𝒮(t) = e^{tH} + ∫₀ᵗ dτ e^{(t−τ)H} 𝒮(τ) 𝒯(τ)` (additive form, (32));
2. `𝒮(t) = exp_𝒯(∫₀ᵗ dτ (H + ℰ(τ)))` (exponentiated form, (33));
3. `𝒮(t) = e^{tH}(I + ℳ(t))` (multiplicative form, (34)). -/
def Theorem8 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Υ Γ : ℕ) (a : Fin Υ → Fin Γ → ℝ)
    (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ) (t : ℝ),
    productFormula a π H t = NormedSpace.exp (t • ∑ γ, H γ) +
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • ∑ γ, H γ) * productFormula a π H τ *
          errT a π H τ ∧
      productFormula a π H t = texp (fun τ => (∑ γ, H γ) + errE a π H τ) 0 t ∧
      productFormula a π H t = NormedSpace.exp (t • ∑ γ, H γ) * (1 + errM a π H t)

/-- **CSTWZ Theorem 9** (Order conditions of Trotter error), as printed: for an operator `H` and
infinitely differentiable `𝒮, 𝒯, ℰ, ℳ` on `ℝ` with (36) at every `t`, and every `p ≥ 0`,
condition 1 (`𝒮(t) = e^{tH} + O(t^{p+1})`) is equivalent to 2 (`𝒯(τ) = O(τ^p)`), to 3
(`ℰ(τ) = O(τ^p)`) and to 4 (`ℳ(t) = O(t^{p+1})`), all as `τ → 0`. -/
def Theorem9 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (S T E M : ℝ → Matrix ι ι ℂ),
    ContDiff ℝ ∞ S → ContDiff ℝ ∞ T → ContDiff ℝ ∞ E → ContDiff ℝ ∞ M →
    (∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * T τ) →
    (∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t) →
    (∀ t : ℝ, S t = NormedSpace.exp (t • H) * (1 + M t)) →
    ∀ p : ℕ,
      (IsOrder p S H ↔ T =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
      (IsOrder p S H ↔ E =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
      (IsOrder p S H ↔ M =O[𝓝 0] fun t : ℝ => t ^ (p + 1))

/-- **The order conditions of a product formula** (the block's Theorem 9; CSTWZ §3.4, p. 19, and
App. C, p. 51, apply Theorem 9 to the operators of Theorem 8): for every product formula (15),
`H = ∑_γ H_γ` and every `p ≥ 0`, `𝒮` is of order `p` iff `𝒯(τ) = O(τ^p)`, iff `ℰ(τ) = O(τ^p)`,
iff `ℳ(t) = O(t^{p+1})`. -/
def OrderConditions : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Υ Γ : ℕ) (a : Fin Υ → Fin Γ → ℝ)
    (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ) (p : ℕ),
    (IsOrder p (productFormula a π H) (∑ γ, H γ) ↔ errT a π H =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
    (IsOrder p (productFormula a π H) (∑ γ, H γ) ↔ errE a π H =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
    (IsOrder p (productFormula a π H) (∑ γ, H γ) ↔
      errM a π H =O[𝓝 0] fun t : ℝ => t ^ (p + 1))

/-- The statement of item `TROTTERORDER`: CSTWZ Theorems 8 and 9, and Theorem 9 for the operators
of Theorem 8. -/
def Statement : Prop :=
  Theorem8 ∧ Theorem9 ∧ OrderConditions

end QCertBench.TROTTERORDER
