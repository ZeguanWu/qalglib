import Mathlib

/-!
# CARLEMANLIN: error of truncated Carleman linearization (statement)

Item `CARLEMANLIN` (`items/CARLEMANLIN/ITEM.md`), library block `carlemanlin` (families CARLEMAN and
ODE), which uses the blocks `tensor` and `opnorm` (Mathlib: Euclidean spaces, operator norms). This
file states; it proves nothing. `QCertBench.CARLEMANLIN.Main` proves `statement : Statement`.

## Source

J.-P. Liu, H. Ø. Kolden, H. K. Krovi, N. F. Loureiro, K. Trivisa, A. M. Childs, *Efficient quantum
algorithm for dissipative nonlinear differential equations*, arXiv:2011.03185**v4** (library source
`LKK20`, registry key `arxiv:2011.03185`), §2 (pp. 3–4) and §4.1.1 (pp. 7–11). Printed page = PDF page.
Formulas checked against rendered pages 4 and 7–11 on 2026-11-07.

* (2.1) `du/dt = F₂u^{⊗2} + F₁u + F₀(t)`, `u(0) = u_in`, `u ∈ ℝⁿ`, `F₂ ∈ ℝ^{n×n²}`, `F₁ ∈ ℝ^{n×n}`,
  `u^{⊗2} = [u₁², u₁u₂, …, u₁uₙ, u₂u₁, …, uₙ²]ᵀ`, on `t ∈ [0, T]`; `‖·‖` is the spectral norm.
* Problem 1: `F₁` diagonalizable, `Re(λₙ) ≤ ⋯ ≤ Re(λ₁) < 0`,
  (2.2) `R := (‖u_in‖‖F₂‖ + ‖F₀‖/‖u_in‖)/|Re(λ₁)|`, `‖F₀‖ := max_{t∈[0,T]} ‖F₀(t)‖`.
* (2.3) `‖F₂‖ + ‖F₀‖ < |Re(λ₁)|`, reached by rescaling `u`: "We use this rescaling in our algorithm
  and its analysis."
* (3.1)–(3.5): `dŷ/dt = A(t)ŷ + b(t)`, `ŷ = (ŷ₁, …, ŷ_N)`, `ŷ_in = [u_in; u_in^{⊗2}; …; u_in^{⊗N}]`,
  block row `j` is `A^j_{j−1}ŷ_{j−1} + A^j_jŷ_j + A^j_{j+1}ŷ_{j+1}` (no `A^N_{N+1}` column) and
  `b = (F₀(t), 0, …, 0)`, with
  `A^j_{j+1} = F₂ ⊗ I^{⊗j−1} + I ⊗ F₂ ⊗ I^{⊗j−2} + ⋯ + I^{⊗j−1} ⊗ F₂`, and `A^j_j`, `A^j_{j−1}` the
  same sums with `F₁`, `F₀(t)`.
* **Lemma 1.** "Consider an instance of the quadratic ODE (2.1), and assume R < 1 as defined in
  (2.2). Let (4.1) `r± := (−Re(λ₁) ± √(Re(λ₁)² − 4‖F₂‖‖F₀‖))/(2‖F₂‖)`. Then r± are distinct real
  numbers with `0 ≤ r₋ < r₊`, and the solution u(t) of (2.1) satisfies `‖u(t)‖ < ‖u_in‖ < r₊` for any
  t > 0."
* **Lemma 2.** "… As in Problem 1, assume that the eigenvalues λⱼ of F₁ satisfy
  `Re(λₙ) ≤ ⋯ ≤ Re(λ₁) < 0`. Assume that R defined in (2.2) satisfies R < 1 and assume that
  `‖F₀‖ ≤ ‖F₂‖`. Then for any j ∈ [N], the error `ηⱼ(t) := u^{⊗j}(t) − ŷⱼ(t)` satisfies
  (4.12) `‖ηⱼ(t)‖ ≤ ‖η(t)‖ ≤ tN‖F₂‖‖u_in‖^{N+1}`."
* **Corollary 1.** "Under the same setting of Lemma 2, assume F₀(t) = 0 in (2.1). Then for any
  j ∈ [N], … (4.28) `‖ηⱼ(t)‖ ≤ ‖u_in‖^j R^{N+1−j}`. For j = 1, we have the tighter bound (4.29)
  `‖η₁(t)‖ ≤ ‖u_in‖ R^N (1 − e^{Re(λ₁)t})^N`."

## Model (each point is a reading choice listed in `ITEM.md`)

* **CARLEMAN-2 (R2).** The proofs of Lemma 1 ((4.2)), Lemma 2 ((4.17)) and Corollary 1 (the bound on
  `‖e^{A^j_j t}‖`) all use `u†(F₁ + F₁†)u ≤ 2 Re(λ₁)‖u‖²`, which holds for normal `F₁` and fails for
  some diagonalizable `F₁`. Here `Re(λ₁)` is replaced everywhere (hypotheses, `R`, `r±`, (4.29)) by a
  number `ℓ < 0` with `⟨v, F₁v⟩ ≤ ℓ‖v‖²` for every `v`, i.e. `μ₂(F₁) ≤ ℓ` for the logarithmic norm
  `μ₂(F₁) = λ_max((F₁ + F₁ᵀ)/2)`. `ℓ = μ₂(F₁)` is the sharpest choice; for normal `F₁`, `μ₂(F₁) =
  Re(λ₁)`. Diagonalizability is not assumed (R3): no step uses it once this repair is made.
* **(2.3) in Lemma 2 (R4).** Lemma 2's proof uses (2.3) at (4.19); it is a hypothesis of `Lemma2`.
  Corollary 1's proof does not use it, so `Corollary1` does not assume it (R5).
* **`‖F₀‖` (R6).** A number `f₀ ≥ 0` with `‖F₀(t)‖ ≤ f₀` on `[0, T]`; `f₀ = max ‖F₀(t)‖` is the source's
  case. `F₀` is any function (its `C¹` regularity is not used here).
* **Implicit hypotheses (R7).** `u_in ≠ 0` (`R` divides by `‖u_in‖`); `F₂ ≠ 0` in Lemma 1 (`r±` divide by
  `‖F₂‖`, and its proof sets `a = ‖F₂‖ > 0`).
* **Solutions (R8).** `u` is any solution of (2.1) on `[0, T]` and `ŷ` any solution of (3.1) on
  `[0, T]`, with derivatives taken within `[0, T]` (one-sided at the endpoints). Existence is not
  claimed; the source does not prove it.
* **Representation (R9).** Vectors are real, in Euclidean spaces; matrices are continuous linear maps
  between them, with the operator norm (the spectral norm). `F₂`'s columns are indexed by pairs
  `(p, q)`, the entry `u_p u_q` of `u^{⊗2}`. `u^{⊗j}` is indexed by words `i : Fin j → Fin n`, with
  entry `∏ₖ u_{i k}`; this permutes the source's lexicographic coordinates and changes no norm. The
  Kronecker sums are built by `A ↦ F ⊗ I + I ⊗ A` on the first tensor factor, which unfolds to
  (3.3)–(3.5). The truncated system is a family `ŷ_j` for all `j : ℕ` with `ŷ₀ ≡ 1` (`= u^{⊗0}`, so
  `A^1_0 ŷ₀ = F₀(t)` is `b(t)`) and `ŷ_{N+1} ≡ 0` (the dropped `u^{⊗(N+1)}`); levels `1, …, N` obey
  (3.2).
* **`‖η(t)‖` (R10).** The Euclidean norm of `(η₁, …, η_N)`, `√(Σⱼ ‖ηⱼ(t)‖²)`.
* **Lemma 1's conclusion (R11).** "r± are distinct real numbers" is read with the proof ("distinct
  real roots of `ax² + bx + c`"): a positive discriminant and `r±` roots of
  `‖F₂‖x² + ℓx + f₀`. The proof's `r₋ < ‖u_in‖` (p. 8, used by Theorem 1's proof on p. 21) is added.
-/

namespace QCertBench.CARLEMANLIN

open Set
open scoped RealInnerProductSpace

/-- `ℝⁿ` with the Euclidean norm. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `ℝ^{n²}`, where `u^{⊗2}` lives: coordinates indexed by pairs `(p, q)`, the columns of `F₂`. -/
abbrev Vec2 (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- `ℝ^{n^j}`, where `u^{⊗j}` lives: coordinates indexed by words `i : Fin j → Fin n`. -/
abbrev TVec (n j : ℕ) := EuclideanSpace ℝ (Fin j → Fin n)

variable {n : ℕ}

/-- `u^{⊗2}`, the argument of `F₂` in (2.1): `(u^{⊗2})_{(p,q)} = u_p u_q`. -/
def sq (u : Vec n) : Vec2 n :=
  WithLp.toLp 2 fun pq => u pq.1 * u pq.2

/-- `u^{⊗j}`: `(u^{⊗j})_i = ∏ₖ u_{i k}`. For `j = 0` it is the vector `(1)`. -/
def tpow (u : Vec n) (j : ℕ) : TVec n j :=
  WithLp.toLp 2 fun i => ∏ k, u (i k)

/-- `F ⊗ I^{⊗m}` on `ℝ^{n^{m+1}}`, for `F : ℝⁿ → ℝⁿ`: `F` acts on the first tensor factor. -/
def kron1 (F : Vec n →L[ℝ] Vec n) (m : ℕ) : TVec n (m + 1) →ₗ[ℝ] TVec n (m + 1) where
  toFun x := WithLp.toLp 2 fun i =>
    F (WithLp.toLp 2 fun a => x (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n)) (i 0)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    rw [show (WithLp.toLp 2 fun a => x (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n) +
        y (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n) : Vec n) =
        WithLp.toLp 2 (fun a => x (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n)) +
        WithLp.toLp 2 (fun a => y (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n)) from rfl,
      map_add, PiLp.add_apply]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (WithLp.toLp 2 fun a => c * x (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n) :
        Vec n) = c • WithLp.toLp 2 (fun a => x (Fin.cons a (Fin.tail i) : Fin (m + 1) → Fin n))
        from rfl, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- `F ⊗ I^{⊗m} : ℝ^{n^{m+2}} → ℝ^{n^{m+1}}`, for `F : ℝ^{n²} → ℝⁿ`: `F` maps the first two tensor
factors `(p, q)` to one. -/
def kron2 (F : Vec2 n →L[ℝ] Vec n) (m : ℕ) : TVec n (m + 1 + 1) →ₗ[ℝ] TVec n (m + 1) where
  toFun x := WithLp.toLp 2 fun i =>
    F (WithLp.toLp 2 fun pq : Fin n × Fin n =>
      x (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
        Fin (m + 1 + 1) → Fin n)) (i 0)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    rw [show (WithLp.toLp 2 fun pq : Fin n × Fin n =>
          x (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n) +
          y (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n) : Vec2 n) =
        WithLp.toLp 2 (fun pq : Fin n × Fin n =>
          x (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n)) +
        WithLp.toLp 2 (fun pq : Fin n × Fin n =>
          y (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n)) from rfl,
      map_add, PiLp.add_apply]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (WithLp.toLp 2 fun pq : Fin n × Fin n =>
          c * x (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n) : Vec2 n) =
        c • WithLp.toLp 2 (fun pq : Fin n × Fin n =>
          x (Fin.cons pq.1 (Fin.cons pq.2 (Fin.tail i) : Fin (m + 1) → Fin n) :
            Fin (m + 1 + 1) → Fin n)) from rfl,
      map_smul, PiLp.smul_apply, smul_eq_mul]

/-- `f ⊗ I^{⊗m} : ℝ^{n^m} → ℝ^{n^{m+1}}`, for a vector `f ∈ ℝⁿ` (the `n × 1` matrix `F₀(t)`). -/
def kron0 (f : Vec n) (m : ℕ) : TVec n m →ₗ[ℝ] TVec n (m + 1) where
  toFun x := WithLp.toLp 2 fun i => f (i 0) * x (Fin.tail i)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `I ⊗ G`: `G` acts on all tensor factors but the first. -/
def idTensor {a b : ℕ} (G : TVec n a →ₗ[ℝ] TVec n b) : TVec n (a + 1) →ₗ[ℝ] TVec n (b + 1) where
  toFun x := WithLp.toLp 2 fun i =>
    G (WithLp.toLp 2 fun r => x (Fin.cons (i 0) r : Fin (a + 1) → Fin n)) (Fin.tail i)
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    rw [show (WithLp.toLp 2 fun r => x (Fin.cons (i 0) r : Fin (a + 1) → Fin n) +
        y (Fin.cons (i 0) r : Fin (a + 1) → Fin n) : TVec n a) =
        WithLp.toLp 2 (fun r => x (Fin.cons (i 0) r : Fin (a + 1) → Fin n)) +
        WithLp.toLp 2 (fun r => y (Fin.cons (i 0) r : Fin (a + 1) → Fin n)) from rfl,
      map_add, PiLp.add_apply]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (WithLp.toLp 2 fun r => c * x (Fin.cons (i 0) r : Fin (a + 1) → Fin n) :
        TVec n a) = c • WithLp.toLp 2 (fun r => x (Fin.cons (i 0) r : Fin (a + 1) → Fin n))
        from rfl, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- `A^j_j = F₁ ⊗ I^{⊗j−1} + I ⊗ F₁ ⊗ I^{⊗j−2} + ⋯ + I^{⊗j−1} ⊗ F₁` on `ℝ^{n^j}` ((3.4)); `0` for
`j = 0`. -/
def diagOp (F : Vec n →L[ℝ] Vec n) : (j : ℕ) → TVec n j →ₗ[ℝ] TVec n j
  | 0 => 0
  | m + 1 => kron1 F m + idTensor (diagOp F m)

/-- `A^j_{j+1} = F₂ ⊗ I^{⊗j−1} + I ⊗ F₂ ⊗ I^{⊗j−2} + ⋯ + I^{⊗j−1} ⊗ F₂ : ℝ^{n^{j+1}} → ℝ^{n^j}`
((3.3)); `0` for `j = 0`. -/
def upOp (F : Vec2 n →L[ℝ] Vec n) : (j : ℕ) → TVec n (j + 1) →ₗ[ℝ] TVec n j
  | 0 => 0
  | m + 1 => kron2 F m + idTensor (upOp F m)

/-- `A^{m+1}_m = f ⊗ I^{⊗m} + I ⊗ f ⊗ I^{⊗m−1} + ⋯ + I^{⊗m} ⊗ f : ℝ^{n^m} → ℝ^{n^{m+1}}` ((3.5),
with `f = F₀(t)`). -/
def lowOp (f : Vec n) : (m : ℕ) → TVec n m →ₗ[ℝ] TVec n (m + 1)
  | 0 => kron0 f 0
  | m + 1 => kron0 f (m + 1) + idTensor (lowOp f m)

/-- `R` of (2.2), with `Re(λ₁)` replaced by `ℓ` (R2) and `‖F₀‖` by `f₀` (R6). -/
noncomputable def Rnum (F2 : Vec2 n →L[ℝ] Vec n) (uin : Vec n) (ℓ f0 : ℝ) : ℝ :=
  (‖uin‖ * ‖F2‖ + f0 / ‖uin‖) / |ℓ|

/-- `r₊` of (4.1), with `Re(λ₁)` replaced by `ℓ` and `‖F₀‖` by `f₀`. -/
noncomputable def rPlus (F2 : Vec2 n →L[ℝ] Vec n) (ℓ f0 : ℝ) : ℝ :=
  (-ℓ + √(ℓ ^ 2 - 4 * ‖F2‖ * f0)) / (2 * ‖F2‖)

/-- `r₋` of (4.1), with `Re(λ₁)` replaced by `ℓ` and `‖F₀‖` by `f₀`. -/
noncomputable def rMinus (F2 : Vec2 n →L[ℝ] Vec n) (ℓ f0 : ℝ) : ℝ :=
  (-ℓ - √(ℓ ^ 2 - 4 * ‖F2‖ * f0)) / (2 * ‖F2‖)

/-- `u` solves (2.1) on `[0, T]`: `u(0) = u_in`, and at every `t ∈ [0, T]` it has derivative
`F₂u^{⊗2} + F₁u + F₀(t)` within `[0, T]`. -/
def SolvesQuad (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (F0 : ℝ → Vec n) (uin : Vec n)
    (T : ℝ) (u : ℝ → Vec n) : Prop :=
  u 0 = uin ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F2 (sq (u t)) + F1 (u t) + F0 t) (Icc 0 T) t

/-- `ŷ` solves the truncated Carleman system (3.1)–(3.5) at level `N` on `[0, T]`: `ŷ₀ ≡ u_in^{⊗0}`
(the constant `1`), `ŷ_{N+1} ≡ 0` (the dropped `u^{⊗(N+1)}`), `ŷⱼ(0) = u_in^{⊗j}` for `1 ≤ j ≤ N`, and
for `1 ≤ j ≤ N` (`j = m + 1`) and `t ∈ [0, T]`,
`dŷⱼ/dt = A^j_{j+1}ŷ_{j+1} + A^j_jŷⱼ + A^j_{j−1}(t)ŷ_{j−1}` within `[0, T]`. -/
def SolvesTrunc (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (F0 : ℝ → Vec n) (uin : Vec n)
    (T : ℝ) (N : ℕ) (y : (j : ℕ) → ℝ → TVec n j) : Prop :=
  (∀ t, y 0 t = tpow uin 0) ∧ (∀ t, y (N + 1) t = 0) ∧
    (∀ j, 1 ≤ j → j ≤ N → y j 0 = tpow uin j) ∧
    ∀ m, m + 1 ≤ N → ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (y (m + 1))
        (upOp F2 (m + 1) (y (m + 1 + 1) t) + diagOp F1 (m + 1) (y (m + 1) t) +
          lowOp (F0 t) m (y m t)) (Icc 0 T) t

/-- `‖η(t)‖`, the Euclidean norm of `η = (η₁, …, η_N)`, `ηⱼ = u^{⊗j} − ŷⱼ` (R10). -/
noncomputable def errNorm (N : ℕ) (u : ℝ → Vec n) (y : (j : ℕ) → ℝ → TVec n j) (t : ℝ) : ℝ :=
  √(∑ j ∈ Finset.Icc 1 N, ‖tpow (u t) j - y j t‖ ^ 2)

/-- **LKK20 Lemma 1** (with (4.1)), in the reading R2, R6, R7, R11: if `ℓ < 0` bounds the numerical
range of `F₁`, `‖F₀(t)‖ ≤ f₀` on `[0, T]`, `u_in ≠ 0`, `F₂ ≠ 0` and `R < 1`, then `r±` are distinct
real roots of `‖F₂‖x² + ℓx + f₀` with `0 ≤ r₋ < r₊`, `r₋ < ‖u_in‖ < r₊`, and every solution `u` of
(2.1) on `[0, T]` has `‖u(t)‖ < ‖u_in‖` for `0 < t ≤ T`. -/
def Lemma1 : Prop :=
  ∀ (n : ℕ) (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (F0 : ℝ → Vec n) (uin : Vec n)
    (u : ℝ → Vec n) (T ℓ f0 : ℝ),
    ℓ < 0 → (∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) →
    0 ≤ f0 → (∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ f0) → uin ≠ 0 → F2 ≠ 0 →
    Rnum F2 uin ℓ f0 < 1 → SolvesQuad F2 F1 F0 uin T u →
    0 < ℓ ^ 2 - 4 * ‖F2‖ * f0 ∧
      ‖F2‖ * rMinus F2 ℓ f0 ^ 2 + ℓ * rMinus F2 ℓ f0 + f0 = 0 ∧
      ‖F2‖ * rPlus F2 ℓ f0 ^ 2 + ℓ * rPlus F2 ℓ f0 + f0 = 0 ∧
      0 ≤ rMinus F2 ℓ f0 ∧ rMinus F2 ℓ f0 < rPlus F2 ℓ f0 ∧
      rMinus F2 ℓ f0 < ‖uin‖ ∧ ‖uin‖ < rPlus F2 ℓ f0 ∧
      ∀ t ∈ Ioc 0 T, ‖u t‖ < ‖uin‖

/-- **LKK20 Lemma 2** ((4.12)), in the reading R2, R4, R6–R10: under the hypotheses of Lemma 1
(except `F₂ ≠ 0`), with `f₀ ≤ ‖F₂‖` and (2.3) `‖F₂‖ + f₀ < |ℓ|`, for every solution `u` of (2.1) and
every solution `ŷ` of the level-`N` truncated Carleman system on `[0, T]`, and every `t ∈ [0, T]`:
`‖ηⱼ(t)‖ ≤ ‖η(t)‖` for `j ∈ [N]`, and `‖η(t)‖ ≤ tN‖F₂‖‖u_in‖^{N+1}`. -/
def Lemma2 : Prop :=
  ∀ (n N : ℕ) (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (F0 : ℝ → Vec n) (uin : Vec n)
    (u : ℝ → Vec n) (y : (j : ℕ) → ℝ → TVec n j) (T ℓ f0 : ℝ),
    ℓ < 0 → (∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) →
    0 ≤ f0 → (∀ t ∈ Icc 0 T, ‖F0 t‖ ≤ f0) → uin ≠ 0 →
    Rnum F2 uin ℓ f0 < 1 → f0 ≤ ‖F2‖ → ‖F2‖ + f0 < |ℓ| →
    SolvesQuad F2 F1 F0 uin T u → SolvesTrunc F2 F1 F0 uin T N y →
    ∀ t ∈ Icc 0 T,
      (∀ j, 1 ≤ j → j ≤ N → ‖tpow (u t) j - y j t‖ ≤ errNorm N u y t) ∧
        errNorm N u y t ≤ t * N * ‖F2‖ * ‖uin‖ ^ (N + 1)

/-- **LKK20 Corollary 1** ((4.28), (4.29)), in the reading R2, R5, R7–R9: with `F₀ ≡ 0`, if `ℓ < 0`
bounds the numerical range of `F₁`, `u_in ≠ 0` and `R < 1`, then for every solution `u` of (2.1) and
every solution `ŷ` of the level-`N` truncated Carleman system on `[0, T]`, and every `t ∈ [0, T]`:
`‖ηⱼ(t)‖ ≤ ‖u_in‖^j R^{N+1−j}` for `j ∈ [N]`, and `‖η₁(t)‖ ≤ ‖u_in‖ R^N (1 − e^{ℓt})^N` if `N ≥ 1`. -/
def Corollary1 : Prop :=
  ∀ (n N : ℕ) (F2 : Vec2 n →L[ℝ] Vec n) (F1 : Vec n →L[ℝ] Vec n) (uin : Vec n)
    (u : ℝ → Vec n) (y : (j : ℕ) → ℝ → TVec n j) (T ℓ : ℝ),
    ℓ < 0 → (∀ v : Vec n, ⟪v, F1 v⟫ ≤ ℓ * ‖v‖ ^ 2) → uin ≠ 0 →
    Rnum F2 uin ℓ 0 < 1 →
    SolvesQuad F2 F1 (fun _ => 0) uin T u → SolvesTrunc F2 F1 (fun _ => 0) uin T N y →
    ∀ t ∈ Icc 0 T,
      (∀ j, 1 ≤ j → j ≤ N →
        ‖tpow (u t) j - y j t‖ ≤ ‖uin‖ ^ j * Rnum F2 uin ℓ 0 ^ (N + 1 - j)) ∧
      (1 ≤ N →
        ‖tpow (u t) 1 - y 1 t‖ ≤ ‖uin‖ * Rnum F2 uin ℓ 0 ^ N * (1 - Real.exp (ℓ * t)) ^ N)

/-- The statement of item `CARLEMANLIN`: LKK20 Lemma 1, Lemma 2 and Corollary 1. -/
def Statement : Prop :=
  Lemma1 ∧ Lemma2 ∧ Corollary1

end QCertBench.CARLEMANLIN
