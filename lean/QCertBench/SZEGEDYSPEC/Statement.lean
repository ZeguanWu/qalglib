import QCertBench.JORDANROT.Statement
import QCertBench.MARKOV.Statement

/-!
# SZEGEDYSPEC: the spectral theorem for quantized walks (statement)

Item `SZEGEDYSPEC` (`items/SZEGEDYSPEC/ITEM.md`), library block `szegedyspec`. This file states; it
proves nothing. `QCertBench.SZEGEDYSPEC.Main` states `statement : Statement`, which step 3 proves.

## The block

"Let `{v_i}` and `{w_j}` be orthonormal systems spanning subspaces `A` and `B`, with discriminant
matrix `M_ij = ⟨v_i|w_j⟩`. The eigenvalues of `μ = ref_B ref_A` on `A + B` are determined by the
singular values `cos θ` of `M`: each singular value in `(0, 1)` gives the pair `e^{±2iθ}`, singular
value `1` gives eigenvalue `1` on `A ∩ B`, and the rest of `A + B` has eigenvalue `−1`. For the walk
of a Markov chain `P`, `M` is the discriminant `√(p_xy p_yx)`, so the phase gap of the walk is about
`2√δ` when `P` has spectral gap `δ`."

## Sources (reading choice R1 in `ITEM.md`; formulas checked on rendered pages)

* **Sze04.** M. Szegedy, arXiv:quant-ph/0401053v1. §5 (pp. 5–7): the general reflection, `C`, `R`,
  Definitions 3–5 and **Theorem 1** (the table, p. 7). §12 (pp. 20–24): its proof, Lemmas 4–9 and
  Eqs. (36)–(41). §13 (pp. 24–25): Lemma 10 and **Theorem 5** (norms). §3 (p. 4) and §6 (p. 8): the
  walk of a Markov chain `P` and its discriminant `D = √(P ∘ Pᵀ)`. (The library's locator "§8"
  for the proof is §12; issue SZS-1.)
* **MNRS07.** F. Magniez, A. Nayak, J. Roland, M. Santha, arXiv:quant-ph/0608026v4. §1.2 (p. 2):
  the eigenvalue gap `δ`. §2 (p. 7): the walk `W(P) = ref(B)·ref(A)`, the discriminant
  `D(P) = diag(π)^{1/2} P diag(π)^{−1/2}`, Theorem 4 (Szegedy's theorem as quoted), and the phase gap
  `Δ(P) = 2θ`, `θ` the smallest angle in `(0, π/2]` with `cos θ` a singular value of `D(P)`, with
  the remark that the angular distance of `1` from any other eigenvalue is at least `Δ(P)`. Proof of
  Theorem 3 (p. 11): `Δ(P) ≥ |1 − e^{2iθ₁}| = 2√(1 − |λ₁|²) ≥ 2√δ`.

## Model (each point is a reading choice in `ITEM.md`)

* `H` is any complex inner product space (Sze04: "a Hilbert space"; completeness is never used).
  The systems are finite families `v : ι → H`, `w : κ → H`, orthonormal (Mathlib's `Orthonormal`),
  over any finite index types (Sze04's `[n]`, `[m]`). `A = span v`, `B = span w` (`spanOf`).
* `C = ∑_i |v_i⟩⟨v_i|` and `R = ∑_j |w_j⟩⟨w_j|` (`proj`), `ref_A = 2C − I` (JORDANROT's `refl`),
  and `μ = ref_B ref_A = (2R − I)(2C − I)` with `ref_A` acting first (`walkOp`, JORDANROT's
  `reflProd`). That `2C − I` is the general reflection is a clause (Lemma 4).
* Mathlib's inner product `⟪x, y⟫` is conjugate-linear in `x`; Sze04's is linear in the first
  argument (`v_l v_i^* = ⟨v_l, v_i⟩`, p. 20) and his vectors act on rows (`(a, b)M = λ(a, b)`). The
  Gram matrix is taken in Mathlib's convention, `G_kl = ⟪x_k, x_l⟫`, and eigenvectors are columns,
  `M *ᵥ c = λ c`. Sze04's `M` is the transpose of this one and his row equation is exactly this
  column equation, so `S_λ`, `ã`, `b̃` are his (R3).
* `M = Gram(v_1, …, v_n, w_1, …, w_m) − I` (Definition 5) is `discr`, indexed by `ι ⊕ κ`; a vector
  `(a, b)` is `c : ι ⊕ κ → ℂ` with `a = c ∘ inl`, `b = c ∘ inr`; `ã`, `b̃`, `(a, b)~` are
  `tildeA`, `tildeB`, `tilde` (Definition 4); `S_λ` is the eigenspace `eigM` of `M` (Lemma 9). The
  block's `M_ij = ⟨v_i|w_j⟩` is the off-diagonal block `discrBlock`.
* "The eigenvectors of `μ` on `A + B` for the eigenvalue `ν`" is the eigenspace of `μ` intersected
  with `A ⊔ B` (`eigOn`). Each row of the table says which subspace it is (R4).
* The table's eigenvalues are written as printed, `2λ² − 1 ∓ 2iλ√(1 − λ²)` (`eigRow2`, `eigRow3`);
  the block's `e^{∓2iθ}` for `λ = cos θ` is a clause of `SingularForm` (R5).
* A singular value of a matrix `X` is a `σ ≥ 0` with `σ²` an eigenvalue of `X†X`
  (`IsSingularValue`), and its multiplicity is the dimension of that eigenspace (`svMult`): the
  block `svd`'s "the `σ_j²` are the eigenvalues of `A†A`" (R6).
* The walk of a Markov chain `P` (a row-stochastic real matrix on a finite type `X`, as in item
  MARKOV) is Szegedy's quantization of the bipartite walk `(P, P)` (§3, §6): `v_x = ∑_y √p_xy |x,y⟩`
  and `w_y = ∑_x √p_yx |x,y⟩` in `ℂ^{X×X}` (`walkA`, `walkB`). For a reversible chain these are
  MNRS's `|x⟩|p_x⟩` and `|p*_y⟩|y⟩` (R8).
* `δ` is MNRS's eigenvalue gap, MARKOV's `eigGap`. `Δ(P)` is `phaseGap`, MNRS's definition, with
  `sInf` for "the smallest". "About `2√δ`" is read as the bound MNRS prove, `Δ(P) ≥ 2√δ`, for an
  ergodic reversible chain on at least two states, and the walk's phase gap as MNRS's remark: every
  eigenvalue `≠ 1` of the walk is `e^{iφ}` with `Δ(P) ≤ φ ≤ 2π − Δ(P)` (R9).
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace
open Matrix
open QCertBench.JORDANROT (refl reflProd)

noncomputable section

universe u

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The subspace spanned by a family: Sze04's `A = ⟨v_1, …, v_n⟩`, `B = ⟨w_1, …, w_m⟩` (p. 5). -/
def spanOf (u : ι → H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range u)

/-- `C = ∑_i v_i v_i^*` (Sze04 (1), p. 6 and p. 20): the map `x ↦ ∑_i ⟨v_i|x⟩ v_i`. -/
def proj (u : ι → H) : H →L[ℂ] H :=
  ∑ i, (innerSL ℂ (u i)).smulRight (u i)

/-- **The walk operator** `μ = ref_B ref_A = (2R − I)(2C − I)` (Sze04 Definition 1, Theorem 1):
`ref_A = 2C − I` acts first. -/
def walkOp (v : ι → H) (w : κ → H) : H →L[ℂ] H :=
  reflProd (proj w) (proj v)

/-- **The discriminant matrix** `M = Gram(v_1, …, v_n, w_1, …, w_m) − I` (Sze04 Definition 5),
indexed by `ι ⊕ κ`, with the Gram matrix `⟪x_k, x_l⟫` in Mathlib's convention. -/
def discr [DecidableEq ι] [DecidableEq κ] (v : ι → H) (w : κ → H) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  Matrix.of (fun k l => ⟪Sum.elim v w k, Sum.elim v w l⟫_ℂ) - 1

/-- **The block's discriminant** `M_ij = ⟨v_i|w_j⟩`: the off-diagonal block of `discr`. -/
def discrBlock (v : ι → H) (w : κ → H) : Matrix ι κ ℂ :=
  Matrix.of fun i j => ⟪v i, w j⟫_ℂ

/-- `ã = ∑_i α_i v_i` for `c = (a, b)` (Sze04 Definition 4). -/
def tildeA (v : ι → H) (_w : κ → H) : (ι ⊕ κ → ℂ) →ₗ[ℂ] H :=
  Fintype.linearCombination ℂ (Sum.elim v (0 : κ → H))

/-- `b̃ = ∑_j β_j w_j` for `c = (a, b)` (Sze04 Definition 4). -/
def tildeB (_v : ι → H) (w : κ → H) : (ι ⊕ κ → ℂ) →ₗ[ℂ] H :=
  Fintype.linearCombination ℂ (Sum.elim (0 : ι → H) w)

/-- `(a, b)~ = ã + b̃` (Sze04 Definition 4). -/
def tilde (v : ι → H) (w : κ → H) : (ι ⊕ κ → ℂ) →ₗ[ℂ] H :=
  Fintype.linearCombination ℂ (Sum.elim v w)

/-- `τ₊ : (a, b) ↦ ã − λb̃ + i√(1 − λ²) b̃` (Sze04, proof of Lemma 9, p. 24). -/
def tauPlus (v : ι → H) (w : κ → H) (l : ℝ) : (ι ⊕ κ → ℂ) →ₗ[ℂ] H :=
  tildeA v w - (l : ℂ) • tildeB v w + (Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w

/-- `τ₋ : (a, b) ↦ ã − λb̃ − i√(1 − λ²) b̃` (Sze04, proof of Lemma 9, p. 24). -/
def tauMinus (v : ι → H) (w : κ → H) (l : ℝ) : (ι ⊕ κ → ℂ) →ₗ[ℂ] H :=
  tildeA v w - (l : ℂ) • tildeB v w - (Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w

/-- `S_λ = {(a, b) : (a, b)M = λ(a, b)}` (Sze04, proof of Lemma 9), as the eigenspace of `M`. -/
def eigM [DecidableEq ι] [DecidableEq κ] (v : ι → H) (w : κ → H) (l : ℂ) :
    Submodule ℂ (ι ⊕ κ → ℂ) :=
  Module.End.eigenspace (Matrix.toLin' (discr v w)) l

/-- The eigenvectors of `μ` on `A + B` for the eigenvalue `z`, with `0`: the eigenspace of `μ`
intersected with `A ⊔ B`. -/
def eigOn (v : ι → H) (w : κ → H) (z : ℂ) : Submodule ℂ H :=
  Module.End.eigenspace ((walkOp v w : H →L[ℂ] H) : H →ₗ[ℂ] H) z ⊓ (spanOf v ⊔ spanOf w)

/-- `(a, 0)` for `c = (a, b)`. -/
def leftPart (c : ι ⊕ κ → ℂ) : ι ⊕ κ → ℂ :=
  Sum.elim (fun i => c (Sum.inl i)) 0

/-- `(0, b)` for `c = (a, b)`. -/
def rightPart (c : ι ⊕ κ → ℂ) : ι ⊕ κ → ℂ :=
  Sum.elim 0 (fun j => c (Sum.inr j))

/-- The eigenvalue of the table's second row, `2λ² − 1 − 2iλ√(1 − λ²)`. -/
def eigRow2 (l : ℝ) : ℂ :=
  2 * (l : ℂ) ^ 2 - 1 - 2 * Complex.I * (l : ℂ) * (Real.sqrt (1 - l ^ 2) : ℂ)

/-- The eigenvalue of the table's third row, `2λ² − 1 + 2iλ√(1 − λ²)`. -/
def eigRow3 (l : ℝ) : ℂ :=
  2 * (l : ℂ) ^ 2 - 1 + 2 * Complex.I * (l : ℂ) * (Real.sqrt (1 - l ^ 2) : ℂ)

/-- `σ` is a singular value of `X`: `σ ≥ 0` and `σ²` is an eigenvalue of `X†X` (block `svd`). -/
def IsSingularValue [DecidableEq κ] {ι' : Type*} [Fintype ι'] (X : Matrix ι' κ ℂ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ Module.End.HasEigenvalue (Matrix.toLin' (Xᴴ * X)) ((σ : ℂ) ^ 2)

/-- The multiplicity of `σ` as a singular value of `X`: the dimension of the `σ²`-eigenspace of
`X†X`. -/
def svMult [DecidableEq κ] {ι' : Type*} [Fintype ι'] (X : Matrix ι' κ ℂ) (σ : ℝ) : ℕ :=
  Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (Xᴴ * X)) ((σ : ℂ) ^ 2))

variable [DecidableEq ι] [DecidableEq κ]

/-- **The claims of Sze04 §5 that §12 proves**, for orthonormal `v`, `w`:
1. Lemma 4: `C` and `R` are the orthogonal projections onto `A` and `B`, and `2C − I = ref_A`,
   `2R − I = ref_B` (`ref` fixes the subspace and negates its orthogonal complement, p. 5);
2. Definition 3 and the sentence after it: `μ` is the identity on the idle subspace `A^⊥ ∩ B^⊥`,
   so every eigenvector of `μ` for an eigenvalue `≠ 1` lies in the busy subspace `A + B`;
3. Definition 4: `A + B = {ã + b̃}`;
4. before Theorem 1 (Lemmas 5 and 7): the eigenvalues of `M` are real, in `[−1, 1]`, and symmetric
   to `0`, with the same multiplicity for `λ` and `−λ`. -/
def Section5 (v : ι → H) (w : κ → H) : Prop :=
  (∀ x ∈ spanOf v, proj v x = x) ∧ (∀ x ∈ (spanOf v)ᗮ, proj v x = 0) ∧
  (∀ x ∈ spanOf w, proj w x = x) ∧ (∀ x ∈ (spanOf w)ᗮ, proj w x = 0) ∧
  (∀ x ∈ spanOf v, refl (proj v) x = x) ∧ (∀ x ∈ (spanOf v)ᗮ, refl (proj v) x = -x) ∧
  (∀ x ∈ spanOf w, refl (proj w) x = x) ∧ (∀ x ∈ (spanOf w)ᗮ, refl (proj w) x = -x) ∧
  (∀ x ∈ (spanOf v)ᗮ ⊓ (spanOf w)ᗮ, walkOp v w x = x) ∧
  (∀ z : ℂ, z ≠ 1 →
    Module.End.eigenspace ((walkOp v w : H →L[ℂ] H) : H →ₗ[ℂ] H) z ≤ spanOf v ⊔ spanOf w) ∧
  spanOf v ⊔ spanOf w = LinearMap.range (tilde v w) ∧
  (∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) z →
    ∃ l : ℝ, z = l ∧ -1 ≤ l ∧ l ≤ 1) ∧
  (∀ z : ℂ, Module.finrank ℂ (eigM v w z) = Module.finrank ℂ (eigM v w (-z)))

/-- **The table of Sze04 Theorem 1** (p. 7), row by row, on `A + B`:
1. eigenvalue `1`: all vectors in `A ∩ B`, a space of dimension `d₁ = dim S₁`;
2. eigenvalue `2λ² − 1 − 2iλ√(1 − λ²)`: the vectors `ã − λb̃ + i√(1 − λ²) b̃` for `(a, b) ∈ S_λ`,
   `1 > λ > 0`;
3. eigenvalue `2λ² − 1 + 2iλ√(1 − λ²)`: the vectors `ã − λb̃ − i√(1 − λ²) b̃` for `(a, b) ∈ S_λ`,
   `1 > λ > 0`;
4. eigenvalue `−1`: the span of the vectors `ã` and `b̃` for `(a, b) ∈ S₀`, which is `{(a, b)~ :
   (a, b) ∈ S₀}`; and `(a, b) ∈ S₀` implies `(a, 0), (0, b) ∈ S₀`. -/
def Table (v : ι → H) (w : κ → H) : Prop :=
  eigOn v w 1 = spanOf v ⊓ spanOf w ∧
  Module.finrank ℂ (spanOf v ⊓ spanOf w : Submodule ℂ H) = Module.finrank ℂ (eigM v w 1) ∧
  (∀ l : ℝ, 0 < l → l < 1 →
    eigOn v w (eigRow2 l) = (eigM v w l).map (tauPlus v w l) ∧
    eigOn v w (eigRow3 l) = (eigM v w l).map (tauMinus v w l)) ∧
  eigOn v w (-1) = (eigM v w 0).map (tilde v w) ∧
  (∀ c ∈ eigM v w 0, leftPart c ∈ eigM v w 0 ∧ rightPart c ∈ eigM v w 0)

/-- **The dimensions (Sze04 Lemma 9, p. 24)**: `τ₊` and `τ₋` are injective on `S_λ` for
`0 ≤ λ < 1`, so the eigenspaces of rows 2 and 3 have dimension `d_λ = dim S_λ`, and the
`−1`-eigenspace has dimension `d₀`. -/
def Dimensions (v : ι → H) (w : κ → H) : Prop :=
  (∀ l : ℝ, 0 ≤ l → l < 1 →
    Set.InjOn (tauPlus v w l) (eigM v w l) ∧ Set.InjOn (tauMinus v w l) (eigM v w l)) ∧
  (∀ l : ℝ, 0 < l → l < 1 →
    Module.finrank ℂ (eigOn v w (eigRow2 l)) = Module.finrank ℂ (eigM v w l) ∧
    Module.finrank ℂ (eigOn v w (eigRow3 l)) = Module.finrank ℂ (eigM v w l)) ∧
  Module.finrank ℂ (eigOn v w (-1)) = Module.finrank ℂ (eigM v w 0)

/-- **No other eigenvalues on `A + B`** (Sze04 p. 24: "we have found all … eigenvectors of the
busy subspace"): an eigenvalue of `μ` with an eigenvector in `A + B` is `1`, `−1`, or a row-2 or
row-3 eigenvalue for an eigenvalue `λ ∈ (0, 1)` of `M`. -/
def NoOther (v : ι → H) (w : κ → H) : Prop :=
  ∀ z : ℂ, eigOn v w z ≠ ⊥ →
    z = 1 ∨ z = -1 ∨ ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (discr v w)) l ∧ (z = eigRow2 l ∨ z = eigRow3 l)

/-- **Norms (Sze04 §13, p. 25, and Theorem 5)**: for `0 ≤ λ < 1`, `τ₊` and `τ₋` scale inner products
on `S_λ` by `1 − λ²`; so for `|(a, b)| = 1` the eigenvectors of rows 2 and 3 have norm
`√(1 − λ²)`; and an eigenvector `ã ∈ A ∩ B` with `|a| = 1` has norm `1`. -/
def Norms (v : ι → H) (w : κ → H) : Prop :=
  (∀ l : ℝ, 0 ≤ l → l < 1 → ∀ c ∈ eigM v w l, ∀ c' ∈ eigM v w l,
    ⟪tauPlus v w l c, tauPlus v w l c'⟫_ℂ = ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k ∧
    ⟪tauMinus v w l c, tauMinus v w l c'⟫_ℂ = ((1 - l ^ 2 : ℝ) : ℂ) * ∑ k, star (c k) * c' k) ∧
  (∀ l : ℝ, 0 ≤ l → l < 1 → ∀ c ∈ eigM v w l, ∑ k, ‖c k‖ ^ 2 = 1 →
    ‖tauPlus v w l c‖ = Real.sqrt (1 - l ^ 2) ∧ ‖tauMinus v w l c‖ = Real.sqrt (1 - l ^ 2)) ∧
  (∀ a : ι → ℂ, ∑ i, a i • v i ∈ spanOf v ⊓ spanOf w → ∑ i, ‖a i‖ ^ 2 = 1 →
    ‖∑ i, a i • v i‖ = 1)

/-- **The block's form, through singular values** (blocks `szegedyspec` and `svd`; MNRS Theorem 4
as quoted). With `X = discrBlock v w`, `X_ij = ⟨v_i|w_j⟩`:
1. each `σ > 0` is an eigenvalue of `M` exactly when it is a singular value of `X`, with the same
   multiplicity; in particular the multiplicity of the singular value `1` is `dim (A ∩ B)`;
2. for `λ = cos θ`, `θ ∈ (0, π/2)`, the rows' eigenvalues are `e^{−2iθ}` and `e^{2iθ}`;
3. the `−1` part of `A + B` is `(A ∩ B^⊥) ⊕ (A^⊥ ∩ B)`, of dimensions `dim ker X†` (left singular
   vectors for `0`) and `dim ker X` (right singular vectors for `0`), and `d₀` is their sum. -/
def SingularForm (v : ι → H) (w : κ → H) : Prop :=
  (∀ σ : ℝ, 0 < σ → Module.finrank ℂ (eigM v w σ) = svMult (discrBlock v w) σ) ∧
  Module.finrank ℂ (spanOf v ⊓ spanOf w : Submodule ℂ H) = svMult (discrBlock v w) 1 ∧
  (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 →
    eigRow2 (Real.cos θ) = Complex.exp (-(2 * θ : ℝ) * Complex.I) ∧
    eigRow3 (Real.cos θ) = Complex.exp ((2 * θ : ℝ) * Complex.I)) ∧
  eigOn v w (-1) = (spanOf v ⊓ (spanOf w)ᗮ) ⊔ ((spanOf v)ᗮ ⊓ spanOf w) ∧
  Module.finrank ℂ (spanOf v ⊓ (spanOf w)ᗮ : Submodule ℂ H) =
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w)ᴴ)) ∧
  Module.finrank ℂ ((spanOf v)ᗮ ⊓ spanOf w : Submodule ℂ H) =
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w))) ∧
  Module.finrank ℂ (eigM v w 0) =
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w)ᴴ)) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (discrBlock v w)))

end General

/-- **Sze04 Theorem 1, with its proof in §12, Theorem 5, and the block's singular-value form**:
for every complex inner product space `H` and orthonormal systems `v`, `w` in it. -/
def SpectralTheorem : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι κ : Type) [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (v : ι → H) (w : κ → H),
    Orthonormal ℂ v → Orthonormal ℂ w →
      Section5 v w ∧ Table v w ∧ Dimensions v w ∧ NoOther v w ∧ Norms v w ∧ SingularForm v w

section Markov

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Szegedy's `c_x = ∑_y √(P[x, y]) |x⟩|y⟩` (§3, p. 4, for the walk `(P, P)` of §6), MNRS's
`|x⟩|p_x⟩` (p. 7). -/
def walkA (P : Matrix X X ℝ) (x : X) : EuclideanSpace ℂ (X × X) :=
  ∑ y, (Real.sqrt (P x y) : ℂ) • EuclideanSpace.single (x, y) (1 : ℂ)

/-- Szegedy's `r_y = ∑_x √(P[y, x]) |x⟩|y⟩` (§3, p. 4, for the walk `(P, P)` of §6), MNRS's
`|p*_y⟩|y⟩` for a reversible chain (p. 7). -/
def walkB (P : Matrix X X ℝ) (y : X) : EuclideanSpace ℂ (X × X) :=
  ∑ x, (Real.sqrt (P y x) : ℂ) • EuclideanSpace.single (x, y) (1 : ℂ)

/-- The half discriminant `D = √(P ∘ Pᵀ)`, `D_xy = √(p_xy p_yx)` (Sze04 §6, p. 8; MNRS `D(P)`). -/
def halfDiscr (P : Matrix X X ℝ) : Matrix X X ℂ :=
  Matrix.of fun x y => (Real.sqrt (P x y * P y x) : ℂ)

/-- MNRS's phase gap `Δ(P) = 2θ`, `θ` the smallest angle in `(0, π/2]` such that `cos θ` is a
singular value of `D(P)` (p. 7). -/
def phaseGap (P : Matrix X X ℝ) : ℝ :=
  2 * sInf {θ : ℝ | θ ∈ Set.Ioc 0 (Real.pi / 2) ∧ IsSingularValue (halfDiscr P) (Real.cos θ)}

end Markov

/-- **The walk of a Markov chain** (Sze04 pp. 4–5 and §6; MNRS p. 7): for every row-stochastic `P`,
the vectors `v_x`, `w_y` are orthonormal systems whose discriminant is `√(p_xy p_yx)`; the singular
values of `D` lie in `[0, 1]`; and every eigenvalue `z ≠ 1` of the walk is `e^{iφ}` with
`Δ(P) ≤ φ ≤ 2π − Δ(P)` (MNRS: "the angular distance of `1` from any other eigenvalue is at least
`Δ(P)`"). -/
def MarkovWalk : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ), P ∈ rowStochastic ℝ X →
    Orthonormal ℂ (walkA P) ∧ Orthonormal ℂ (walkB P) ∧
    discrBlock (walkA P) (walkB P) = halfDiscr P ∧
    (∀ σ : ℝ, IsSingularValue (halfDiscr P) σ → σ ≤ 1) ∧
    ∀ z : ℂ, Module.End.HasEigenvalue
        ((walkOp (walkA P) (walkB P) : _ →L[ℂ] _) : EuclideanSpace ℂ (X × X) →ₗ[ℂ] _) z →
      z ≠ 1 → ∃ φ ∈ Set.Icc (phaseGap P) (2 * Real.pi - phaseGap P),
        z = Complex.exp ((φ : ℂ) * Complex.I)

/-- **The phase gap** (MNRS p. 7 and the proof of Theorem 3, p. 11): for an ergodic chain `P` on at
least two states, reversible with respect to its stationary distribution `π`, the discriminant is
`D(P) = diag(π)^{1/2} P diag(π)^{−1/2}`, with entries `√π_x p_xy / √π_y`, and `Δ(P) ≥ 2√δ` for the
eigenvalue gap `δ` of `P`. -/
def PhaseGapBound : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ),
    P ∈ rowStochastic ℝ X → MARKOV.IsErgodic P → MARKOV.IsStationary π P →
    MARKOV.IsReversible π P → 1 < Fintype.card X →
      halfDiscr P =
          Matrix.of (fun x y => ((Real.sqrt (π x) * P x y / Real.sqrt (π y) : ℝ) : ℂ)) ∧
        2 * Real.sqrt (MARKOV.eigGap P) ≤ phaseGap P

/-- **The statement of item SZEGEDYSPEC**: Szegedy's spectral theorem (Theorem 1 with §12, §13 and
Theorem 5, and the block's singular-value form), the walk of a Markov chain, and the phase gap. -/
def Statement : Prop :=
  SpectralTheorem.{u} ∧ MarkovWalk ∧ PhaseGapBound

end

end QCertBench.SZEGEDYSPEC
