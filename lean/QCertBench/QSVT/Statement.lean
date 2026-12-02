import QCertBench.QSPREAL.Statement
import QCertBench.JORDANROT.Statement
import QCertBench.CIRCUIT.Model

/-!
# QSVT: singular value transformation (statement)

Item `QSVT` (`items/QSVT/ITEM.md`), library block `qsvt`. This file states; it proves nothing.
`QCertBench.QSVT.Main` states `statement : Statement`, which step 3 proves.

## Source

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond: exponential
improvements for quantum matrix arithmetics*, arXiv:1806.01838v1 (library source `GSLW`, registry key
`arxiv:1806.01838`), §2 Definition 2 (p. 11) and §3.2, pp. 14–21. Formulas checked against rendered PDF
pages on 2026-10-31.

* **Definition 11** (p. 15). `U` unitary, `Π`, `Π̃` orthogonal projectors on a finite-dimensional
  Hilbert space `H_U`, `A = Π̃UΠ`, `d = rank Π`, `d̃ = rank Π̃`, `d_min = min(d, d̃)`. "By singular value
  decomposition we know that there exist orthonormal bases (`|ψ_i⟩ : i ∈ [d]`), (`|ψ̃_i⟩ : i ∈ [d̃]`) of
  the subspaces `img(Π)` and `img(Π̃)` respectively, such that `A = ∑_{i=1}^{d_min} ς_i|ψ̃_i⟩⟨ψ_i|`,
  (17) and for all `i ∈ [d_min]`: `ς_i ∈ ℝ₀⁺`. Moreover, `ς_i ≥ ς_j` for all `i ≤ j ∈ [d_min]`."
* **Definition 12** (p. 15). `k` is the largest index with `ς_k = 1`, `r = rank(A)`. For `i ∈ [k]`:
  `H_i = Span(|ψ_i⟩)`, `H̃_i = Span(|ψ̃_i⟩)`. For `i ∈ [r] ∖ [k]`: `H_i = Span(|ψ_i⟩, |ψ_i^⊥⟩)` with
  `|ψ_i^⊥⟩ = (I−Π)U†|ψ̃_i⟩ / ‖(I−Π)U†|ψ̃_i⟩‖ = (I−Π)U†|ψ̃_i⟩ / √(1−ς_i²)`, and `H̃_i = Span(|ψ̃_i⟩, |ψ̃_i^⊥⟩)`
  with `|ψ̃_i^⊥⟩ = (I−Π̃)U|ψ_i⟩ / ‖(I−Π̃)U|ψ_i⟩‖ = (I−Π̃)U|ψ_i⟩ / √(1−ς_i²)`. For `i ∈ [d] ∖ [r]`:
  `H_i^R = Span(|ψ_i⟩)`, `H̃_i^R = Span(U|ψ_i⟩)`. For `i ∈ [d̃] ∖ [r]`: `H_i^L = Span(U†|ψ̃_i⟩)`,
  `H̃_i^L = Span(|ψ̃_i⟩)`. `H_⊥` and `H̃_⊥` are the orthogonal complements of the sums of these.
* **Orthonormality** (p. 16, (18)–(23) and Table 2).
* **Lemma 14** (p. 17). The block form (24) of `U`, the forms (25), (27) of `2Π−I`, `2Π̃−I`, and (26),
  (28) of `e^{iφ(2Π−I)}`, `e^{iφ(2Π̃−I)}`, with the proof's (29)–(30).
* **Definition 15** (p. 17). `U_Φ = e^{iφ₁(2Π̃−I)}U ∏_{j=1}^{(n−1)/2}(e^{iφ_{2j}(2Π−I)}U†e^{iφ_{2j+1}(2Π̃−I)}U)`
  for odd `n`, and `U_Φ = ∏_{j=1}^{n/2}(e^{iφ_{2j−1}(2Π−I)}U†e^{iφ_{2j}(2Π̃−I)}U)` for even `n`. (31)
* **Definition 16** (p. 18). For `f : ℝ → ℂ` even or odd and an SVD of `A ∈ ℂ^{d̃×d}`:
  `f^{(SV)}(A) = ∑_{i=1}^{d_min} f(ς_i)|ψ̃_i⟩⟨ψ_i|` for odd `f`, and
  `f^{(SV)}(A) = ∑_{i=1}^{d} f(ς_i)|ψ_i⟩⟨ψ_i|` for even `f`, "where for `i ∈ [d] ∖ [d_min]` we define
  `ς_i := 0`".
* **Theorem 17** (p. 18). `P^{(SV)}(Π̃UΠ) = Π̃U_ΦΠ` if `n` is odd, `= ΠU_ΦΠ` if `n` is even, (32) for
  "`P ∈ ℂ[x]` and `Φ ∈ ℝⁿ` … as in Corollary 8".
* **Corollary 18** (p. 19). For `P_ℜ ∈ ℝ[x]` of degree `n`, parity-(`n mod 2`), `|P_ℜ| ≤ 1` on `[−1, 1]`,
  "there exist `Φ ∈ ℝⁿ`" with
  `P_ℜ^{(SV)}(Π̃UΠ) = (⟨+|⊗Π̃)(|0⟩⟨0|⊗U_Φ + |1⟩⟨1|⊗U_{−Φ})(|+⟩⊗Π)` for odd `n`, and with `⟨+|⊗Π` for
  even `n`. (33)
* **Definition 2** (p. 11). `C_ΠNOT := X ⊗ Π + I ⊗ (I − Π)`.
* **Lemma 19** (p. 20), proof "See the constructions of Figure 1" (p. 21). "`U_Φ` … can [be]
  implemented using a single ancilla qubit with `n` uses of `U` and `U†`, `n` uses of `C_ΠNOT` and `n`
  uses of `C_Π̃NOT` gates and `n` single qubit gates." The sentence before it: "`e^{iφ(2Π−I)} =
  C_ΠNOT(I ⊗ e^{−iφσ_z})C_ΠNOT`". Figure 1b: "`|b⟩⟨b| ⊗ e^{(−1)^b iφ(2Π−I)}`".

## Where the statement differs from the print (each point is a reading choice in `ITEM.md`)

* **The odd count of Lemma 19** (issue QSVT-2). Figure 1d's circuit has `(n−1)/2` phases with `Π` and
  `(n+1)/2` phases with `Π̃`, so `n − 1` gates `C_ΠNOT` and `n + 1` gates `C_Π̃NOT` for odd `n`, not
  `n` and `n`. At `n = 1` there is no `C_ΠNOT` and there are two `C_Π̃NOT`. `Lemma19` counts what the
  construction uses; the total `2n` is as printed.
* **The ancilla in Lemma 19's display** (issue QSVT-3). `e^{iφ(2Π−I)} = C_ΠNOT(I ⊗ e^{−iφσ_z})C_ΠNOT`
  holds only on an ancilla in `|0⟩` and with the ancilla written first, as Definition 2 has it. Figure 1b
  has the correct form; `Lemma19` states it for both ancilla values.
* **Corollary 18 at `n = 0` is false** (issue QSVT-4, inherited from QSPR-2): `P_ℜ = 1/2`, the empty
  `Φ`, and any `Π ≠ 0`. `Corollary18` assumes `1 ≤ n`, as Corollary 10, which its proof uses, does.
* **`Corollary18` chooses `Φ` before `E`, `U`, `Π`, `Π̃`.** The print says "there exist `Φ`" after
  "Let `U, Π, Π̃` be as in Theorem 17"; its proof takes `Φ` from Corollary 10, which knows only `P_ℜ`.
* **`A ∈ ℂ^{d̃×d}` in Definition 16** is the map `img Π → img Π̃` written in Definition 11's bases, as
  Theorem 17 needs. On all of `H_U`, the even transform would not vanish on `ker Π`, and (32) would fail.
* **Excluded (rule 5, issue QSVT-5):** Lemma 19's controlled `U_Φ` and its multiply controlled form.
  Figure 1c shows only one controlled phase gate. A derivation is recorded in `ITEM.md`.
* **`[·]` in Lemma 14.** On `H_⊥`, (24) claims only that `U` maps `H_⊥` onto `H̃_⊥`, and that is what is
  stated. (25) and (27) leave `[·]` there too; the statement says what JOR-1 records: `Π` and `Π̃` vanish on
  those spaces.

## Model (each point is a reading choice in `ITEM.md`)

* `E` is any finite-dimensional complex inner product space, GSLW's `H_U`. `U` is unitary in Mathlib's
  sense, `U† = star U`; projectors are `IsStarProjection`, as in items `JORDAN`, `JORDANROT`.
* `2Π − I` is `JORDANROT.refl`, and `e^{iφ(2Π−I)}` is Mathlib's `NormedSpace.exp` (`phaseOp`).
* An SVD (`IsSVD`) is data: `d`, `d̃`, `ς`, `ψ`, `ψ̃`. Indices are natural numbers from `0`: Lean's `i` is
  the source's `i + 1`, so the source's `[k]`, `[r] ∖ [k]`, `[d] ∖ [r]` are `i < k`, `k ≤ i < r`,
  `r ≤ i < d`. `ς : ℕ → ℝ` is `0` from `d_min` on, Definition 16's convention. Vectors at indices
  outside the ranges are not constrained and are never used.
* Every claim about an SVD holds for **every** SVD, and one exists (`Definition11`).
* `f^{(SV)}` is `svOdd` or `svEven`, as a function of the SVD; `WellDefined` shows it does not depend on
  the SVD.
* "`P` and `Φ` as in Corollary 8" is `QSPREAL.Achieves Φ P`, which is (14); the printed proof uses only
  (14), so `Theorem17` holds for every such `Φ`, `P`. Corollary 8 (item `QSPREAL`) gives `Φ` for a `P`
  meeting its requirements.
* In Corollary 18, the ancilla is CIRCUIT's `State 1` with `|+⟩ = H|0⟩`, and `ℂ² ⊗ H_U` is Mathlib's
  `TensorProduct`.
* In Lemma 19, the system is `s` qubits, ancilla on wire `0` (first, as in Definition 2). The program
  `prog Φ` is a CIRCUIT `Circuit` over the alphabet `Sym`. It is defined from `Φ` alone. Its operators
  come from `Sym.mat` for universally quantified `U`, `Π`, `Π̃`, with `C_ΠNOT` as boxes used forward only
  (rule 3), and its counts are `Circuit.count` of the same instruction list. Item `AA`'s `Query.Program`
  is not used, because its elementary gates do not contain `e^{−iφσ_z}`.

Auto-approved 2026-10-31 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace TensorProduct
open Polynomial QCertBench.CIRCUIT
open QCertBench.QSPREAL (Achieves Requirements)
open QCertBench.QSPCHAR (HasParity)

noncomputable section

universe u

section Operators

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The phase operators and the alternating sequence (Definition 15) -/

/-- The phase operator `e^{iφ(2Π−I)}` (GSLW (26), Definition 15). -/
def phaseOp (P : E →L[ℂ] E) (φ : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp (((φ : ℂ) * Complex.I) • JORDANROT.refl P)

/-- The source's `φ_j` for `j ∈ {1, …, n}`, from Lean's `Φ : Fin n → ℝ`. -/
def phaseAt {n : ℕ} (Φ : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j - 1 < n then Φ ⟨j - 1, h⟩ else 0

variable [FiniteDimensional ℂ E]

/-- **GSLW Definition 15, (31)**, the phased alternating sequence `U_Φ`; `∏_{j=1}^m` has `j = 1` on the
left, as in Figure 1d. The argument order is `U, Π, Π̃`. -/
def Uphi (U Pi Pit : E →L[ℂ] E) {n : ℕ} (Φ : Fin n → ℝ) : E →L[ℂ] E :=
  if Even n then
    ((List.range (n / 2)).map fun j =>
      phaseOp Pi (phaseAt Φ (2 * (j + 1) - 1)) * star U *
        phaseOp Pit (phaseAt Φ (2 * (j + 1))) * U).prod
  else
    phaseOp Pit (phaseAt Φ 1) * U *
      ((List.range ((n - 1) / 2)).map fun j =>
        phaseOp Pi (phaseAt Φ (2 * (j + 1))) * star U *
          phaseOp Pit (phaseAt Φ (2 * (j + 1) + 1)) * U).prod

/-! ### Definitions 11, 12 and 16 -/

/-- **GSLW Definition 11, (17), with Definition 16's convention.** `d`, `dt`, `ς`, `ψ`, `ψt` are a
singular value decomposition of `A` between `img Π` and `img Π̃`: orthonormal bases `ψ_i` (`i < d`) of
`img Π`, `ψ̃_i` (`i < d̃`) of `img Π̃`, values `ς_i ≥ 0` decreasing, `0` from `d_min` on, and
`A = ∑_{i < d_min} ς_i|ψ̃_i⟩⟨ψ_i|`. -/
def IsSVD (Pi Pit A : E →L[ℂ] E) (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Prop :=
  Orthonormal ℂ (fun i : Fin d => ψ i) ∧
  Submodule.span ℂ (Set.range fun i : Fin d => ψ i) = LinearMap.range (Pi : E →ₗ[ℂ] E) ∧
  Orthonormal ℂ (fun i : Fin dt => ψt i) ∧
  Submodule.span ℂ (Set.range fun i : Fin dt => ψt i) = LinearMap.range (Pit : E →ₗ[ℂ] E) ∧
  (∀ i, 0 ≤ ς i) ∧ Antitone ς ∧ (∀ i, min d dt ≤ i → ς i = 0) ∧
  A = ∑ i ∈ Finset.range (min d dt), (ς i : ℂ) • InnerProductSpace.rankOne ℂ (ψt i) (ψ i)

/-- The source's `k` (Definition 12): the number of `i < d_min` with `ς_i = 1`. As `ς` is decreasing and
at most `1`, these are the first `k` indices (`Lemma14`, `Cuts`), so `k` is "the largest index for which
`ς_k = 1`" when the indices start at `1`, and `0` if there is none. -/
def topCount (d dt : ℕ) (ς : ℕ → ℝ) : ℕ :=
  open Classical in ((Finset.range (min d dt)).filter fun i => ς i = 1).card

/-- The source's `r = rank(A)` (Definition 12). -/
def rankOf (A : E →L[ℂ] E) : ℕ :=
  Module.finrank ℂ (LinearMap.range (A : E →ₗ[ℂ] E))

/-- `|ψ_i^⊥⟩ = (I−Π)U†|ψ̃_i⟩ / √(1−ς_i²)` (Definition 12). -/
def psiPerp (U Pi : E →L[ℂ] E) (ς : ℕ → ℝ) (ψt : ℕ → E) (i : ℕ) : E :=
  ((√(1 - ς i ^ 2) : ℝ) : ℂ)⁻¹ • ((1 - Pi) (star U (ψt i)))

/-- `|ψ̃_i^⊥⟩ = (I−Π̃)U|ψ_i⟩ / √(1−ς_i²)` (Definition 12). -/
def psitPerp (U Pit : E →L[ℂ] E) (ς : ℕ → ℝ) (ψ : ℕ → E) (i : ℕ) : E :=
  ((√(1 - ς i ^ 2) : ℝ) : ℂ)⁻¹ • ((1 - Pit) (U (ψ i)))

/-- The vectors spanning the `H` side of Definition 12: `ψ_i` (`i < d`), `ψ_i^⊥` (`k ≤ i < r`) and
`U†ψ̃_i` (`r ≤ i < d̃`). -/
def spanH (U Pi : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Set E :=
  {v | (∃ i < d, v = ψ i) ∨ (∃ i, k ≤ i ∧ i < r ∧ v = psiPerp U Pi ς ψt i) ∨
    (∃ i, r ≤ i ∧ i < dt ∧ v = star U (ψt i))}

/-- The vectors spanning the `H̃` side of Definition 12: `ψ̃_i` (`i < d̃`), `ψ̃_i^⊥` (`k ≤ i < r`) and
`Uψ_i` (`r ≤ i < d`). -/
def spanHt (U Pit : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Set E :=
  {v | (∃ i < dt, v = ψt i) ∨ (∃ i, k ≤ i ∧ i < r ∧ v = psitPerp U Pit ς ψ i) ∨
    (∃ i, r ≤ i ∧ i < d ∧ v = U (ψ i))}

/-- `H_⊥` (Definition 12). -/
def Hperp (U Pi : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Submodule ℂ E :=
  (Submodule.span ℂ (spanH U Pi d dt k r ς ψ ψt))ᗮ

/-- `H̃_⊥` (Definition 12). -/
def HtPerp (U Pit : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Submodule ℂ E :=
  (Submodule.span ℂ (spanHt U Pit d dt k r ς ψ ψt))ᗮ

/-- **GSLW Definition 16, odd `f`**: `f^{(SV)}(A) = ∑_{i < d_min} f(ς_i)|ψ̃_i⟩⟨ψ_i|`. -/
def svOdd (f : ℝ → ℂ) (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : E →L[ℂ] E :=
  ∑ i ∈ Finset.range (min d dt), f (ς i) • InnerProductSpace.rankOne ℂ (ψt i) (ψ i)

/-- **GSLW Definition 16, even `f`**: `f^{(SV)}(A) = ∑_{i < d} f(ς_i)|ψ_i⟩⟨ψ_i|`, with `ς_i = 0` from
`d_min` on (`IsSVD`). -/
def svEven (f : ℝ → ℂ) (d : ℕ) (ς : ℕ → ℝ) (ψ : ℕ → E) : E →L[ℂ] E :=
  ∑ i ∈ Finset.range d, f (ς i) • InnerProductSpace.rankOne ℂ (ψ i) (ψ i)

/-- The polynomial `P` as a function `ℝ → ℂ`, for `P^{(SV)}`. -/
def polyFun (P : ℂ[X]) : ℝ → ℂ :=
  fun x => P.eval (x : ℂ)

/-- The real polynomial `P_ℜ` as a function `ℝ → ℂ`, for `P_ℜ^{(SV)}`. -/
def realPolyFun (Pt : ℝ[X]) : ℝ → ℂ :=
  fun x => ((Pt.eval x : ℝ) : ℂ)

/-! ### The ancilla of Corollary 18 -/

/-- `|+⟩ = H|0⟩`, on CIRCUIT's one-qubit register. -/
def ketPlus : State 1 :=
  act Gate.H.mat (ket ![0])

/-- `|+⟩ ⊗ Π : H_U → ℂ² ⊗ H_U`, `w ↦ |+⟩ ⊗ Πw`. -/
def plusKetTensor (Pi : E →L[ℂ] E) : E →ₗ[ℂ] State 1 ⊗[ℂ] E :=
  TensorProduct.mk ℂ (State 1) E ketPlus ∘ₗ (Pi : E →ₗ[ℂ] E)

/-- `⟨+| ⊗ Π' : ℂ² ⊗ H_U → H_U`, `v ⊗ w ↦ ⟨+|v⟩ Π'w`. -/
def plusBraTensor (Pi' : E →L[ℂ] E) : State 1 ⊗[ℂ] E →ₗ[ℂ] E :=
  TensorProduct.lid ℂ E ∘ₗ TensorProduct.map (innerₛₗ ℂ ketPlus) (Pi' : E →ₗ[ℂ] E)

/-- `|0⟩⟨0| ⊗ U₀ + |1⟩⟨1| ⊗ U₁` on `ℂ² ⊗ H_U`. -/
def selectOp (U₀ U₁ : E →L[ℂ] E) : State 1 ⊗[ℂ] E →ₗ[ℂ] State 1 ⊗[ℂ] E :=
  TensorProduct.map (act (proj ![0]) : State 1 →ₗ[ℂ] State 1) (U₀ : E →ₗ[ℂ] E) +
    TensorProduct.map (act (proj ![1]) : State 1 →ₗ[ℂ] State 1) (U₁ : E →ₗ[ℂ] E)

/-- The right side of (33), with `Π'` the projector on the left:
`(⟨+| ⊗ Π')(|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{−Φ})(|+⟩ ⊗ Π)`. -/
def averaged (U Pi Pit Pi' : E →L[ℂ] E) {n : ℕ} (Φ : Fin n → ℝ) : E →ₗ[ℂ] E :=
  plusBraTensor Pi' ∘ₗ selectOp (Uphi U Pi Pit Φ) (Uphi U Pi Pit (fun j => -Φ j)) ∘ₗ plusKetTensor Pi

end Operators

/-! ### The claims about operators on `E` -/

section Claims

variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **GSLW Definition 11**, its existence claim: every `A = Π̃UΠ` has a singular value decomposition. -/
def Definition11 : Prop :=
  ∀ U Pi Pit : E →L[ℂ] E, U ∈ unitary (E →L[ℂ] E) → IsStarProjection Pi → IsStarProjection Pit →
    ∃ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt

/-- **Definition 16 does not depend on the chosen decomposition** (a local derivation; the source does
not address it): two singular value decompositions of the same `A` give the same `f^{(SV)}(A)`, for
`f` odd and for `f` even. -/
def WellDefined : Prop :=
  ∀ (Pi Pit A : E →L[ℂ] E) (f : ℝ → ℂ) (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E)
    (d' dt' : ℕ) (ς' : ℕ → ℝ) (ψ' ψt' : ℕ → E),
    IsStarProjection Pi → IsStarProjection Pit →
    IsSVD Pi Pit A d dt ς ψ ψt → IsSVD Pi Pit A d' dt' ς' ψ' ψt' →
    ((∀ x, f (-x) = -f x) → svOdd f d dt ς ψ ψt = svOdd f d' dt' ς' ψ' ψt') ∧
    ((∀ x, f (-x) = f x) → svEven f d ς ψ = svEven f d' ς' ψ')

/-- **The phase operators in closed form,** the content of GSLW (26) and (28):
`e^{iφ(2Π−I)} = e^{iφ}Π + e^{−iφ}(I−Π)`. -/
def PhaseForm : Prop :=
  ∀ (Pi : E →L[ℂ] E) (φ : ℝ), IsStarProjection Pi →
    phaseOp Pi φ = Complex.exp ((φ : ℂ) * Complex.I) • Pi +
      Complex.exp (-((φ : ℂ) * Complex.I)) • (1 - Pi)

/-- The cuts of Definition 12: `k ≤ r ≤ d_min`, `ς_i = 1` for `i < k`, `0 < ς_i < 1` for `k ≤ i < r`,
and `ς_i = 0` from `r` on. Part of `Lemma14`. -/
def Cuts (d dt k r : ℕ) (ς : ℕ → ℝ) : Prop :=
  k ≤ r ∧ r ≤ min d dt ∧ (∀ i < k, ς i = 1) ∧ (∀ i, k ≤ i → i < r → 0 < ς i ∧ ς i < 1) ∧
    ∀ i, r ≤ i → ς i = 0

variable {E} in
/-- **GSLW Table 2, (19)–(22), and its "by symmetry" half** for the data of Definition 12:
the vectors spanning the subspaces are orthonormal. (18), (23) are part of `IsSVD`. -/
def Table2 (U Pi Pit : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Prop :=
  -- `H` side: (19), (20), (21), (22), and `U†ψ̃_i` orthonormal by (23)
  (∀ i j, i < d → k ≤ j → j < r → ⟪ψ i, psiPerp U Pi ς ψt j⟫_ℂ = 0) ∧
  (∀ i j, i < d → r ≤ j → j < dt → ⟪ψ i, star U (ψt j)⟫_ℂ = 0) ∧
  (∀ i j, k ≤ i → i < r → k ≤ j → j < r →
    ⟪psiPerp U Pi ς ψt i, psiPerp U Pi ς ψt j⟫_ℂ = if i = j then 1 else 0) ∧
  (∀ i j, k ≤ i → i < r → r ≤ j → j < dt → ⟪psiPerp U Pi ς ψt i, star U (ψt j)⟫_ℂ = 0) ∧
  (∀ i j, i < dt → j < dt → ⟪star U (ψt i), star U (ψt j)⟫_ℂ = if i = j then 1 else 0) ∧
  -- `H̃` side, by the symmetry the source appeals to
  (∀ i j, i < dt → k ≤ j → j < r → ⟪ψt i, psitPerp U Pit ς ψ j⟫_ℂ = 0) ∧
  (∀ i j, i < dt → r ≤ j → j < d → ⟪ψt i, U (ψ j)⟫_ℂ = 0) ∧
  (∀ i j, k ≤ i → i < r → k ≤ j → j < r →
    ⟪psitPerp U Pit ς ψ i, psitPerp U Pit ς ψ j⟫_ℂ = if i = j then 1 else 0) ∧
  (∀ i j, k ≤ i → i < r → r ≤ j → j < d → ⟪psitPerp U Pit ς ψ i, U (ψ j)⟫_ℂ = 0) ∧
  (∀ i j, i < d → j < d → ⟪U (ψ i), U (ψ j)⟫_ℂ = if i = j then 1 else 0)

variable {E} in
/-- **GSLW Lemma 14, (24)**: the action of `U` on the spanning vectors, the blocks of (24) read off
through (29)–(30), and `U` maps `H_⊥` onto `H̃_⊥`. On `H_i^R`, `H_i^L` the block `[1]` is `U(ψ_i) = Uψ_i`
and `U(U†ψ̃_i) = ψ̃_i`, the second stated, the first a tautology. -/
def BlockU (U Pi Pit : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Prop :=
  (∀ i < k, U (ψ i) = (ς i : ℂ) • ψt i) ∧
  (∀ i, k ≤ i → i < r →
    U (ψ i) = (ς i : ℂ) • ψt i + ((√(1 - ς i ^ 2) : ℝ) : ℂ) • psitPerp U Pit ς ψ i ∧
    U (psiPerp U Pi ς ψt i) =
      ((√(1 - ς i ^ 2) : ℝ) : ℂ) • ψt i - (ς i : ℂ) • psitPerp U Pit ς ψ i) ∧
  (∀ i, r ≤ i → i < dt → U (star U (ψt i)) = ψt i) ∧
  (Hperp U Pi d dt k r ς ψ ψt).map (U : E →ₗ[ℂ] E) = HtPerp U Pit d dt k r ς ψ ψt

variable {E} in
/-- **GSLW Lemma 14, (25), (27)**: `2Π − I` and `2Π̃ − I` block by block, written for `Π`, `Π̃`. On `H_⊥`,
`H̃_⊥`, where the print has `[·]`, both projectors vanish (JOR-1). With `PhaseForm` this gives (26), (28). -/
def BlockProj (U Pi Pit : E →L[ℂ] E) (d dt k r : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E) : Prop :=
  (∀ i < d, Pi (ψ i) = ψ i) ∧
  (∀ i, k ≤ i → i < r → Pi (psiPerp U Pi ς ψt i) = 0) ∧
  (∀ i, r ≤ i → i < dt → Pi (star U (ψt i)) = 0) ∧
  (∀ x ∈ Hperp U Pi d dt k r ς ψ ψt, Pi x = 0) ∧
  (∀ i < dt, Pit (ψt i) = ψt i) ∧
  (∀ i, k ≤ i → i < r → Pit (psitPerp U Pit ς ψ i) = 0) ∧
  (∀ i, r ≤ i → i < d → Pit (U (ψ i)) = 0) ∧
  (∀ x ∈ HtPerp U Pit d dt k r ς ψ ψt, Pit x = 0)

/-- **GSLW Lemma 14** with Definition 12 and Table 2, for every unitary `U`, every `Π`, `Π̃` and every
singular value decomposition of `Π̃UΠ`, with `k`, `r` as in Definition 12: the cuts, the norm in the
definition of `ψ^⊥` and `ψ̃^⊥`, the orthonormality, and the blocks of `U`, `Π`, `Π̃`. -/
def Lemma14 : Prop :=
  ∀ (U Pi Pit : E →L[ℂ] E) (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E),
    U ∈ unitary (E →L[ℂ] E) → IsStarProjection Pi → IsStarProjection Pit →
    IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt →
    let k := topCount d dt ς
    let r := rankOf (Pit * U * Pi)
    Cuts d dt k r ς ∧
    (∀ i, k ≤ i → i < r →
      ‖(1 - Pi) (star U (ψt i))‖ = √(1 - ς i ^ 2) ∧ ‖(1 - Pit) (U (ψ i))‖ = √(1 - ς i ^ 2)) ∧
    Table2 U Pi Pit d dt k r ς ψ ψt ∧
    BlockU U Pi Pit d dt k r ς ψ ψt ∧
    BlockProj U Pi Pit d dt k r ς ψ ψt

/-- **`P^{(SV)}` is an instance of Definition 16** (a local derivation): if `Φ` and `P` are related by
(14), then `P` is an odd function for odd `n` and an even function for even `n`. -/
def ParityOfAchieves : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → ℝ) (P : ℂ[X]), Achieves Φ P →
    (Odd n → ∀ x, polyFun P (-x) = -polyFun P x) ∧ (Even n → ∀ x, polyFun P (-x) = polyFun P x)

/-- **GSLW Theorem 17, (32)**, for every unitary `U`, every `Π`, `Π̃`, every `Φ` and `P` related by (14),
and every singular value decomposition of `Π̃UΠ`: `P^{(SV)}(Π̃UΠ) = Π̃U_ΦΠ` for odd `n`, and
`P^{(SV)}(Π̃UΠ) = ΠU_ΦΠ` for even `n`. -/
def Theorem17 : Prop :=
  ∀ (U Pi Pit : E →L[ℂ] E), U ∈ unitary (E →L[ℂ] E) → IsStarProjection Pi → IsStarProjection Pit →
    ∀ (n : ℕ) (Φ : Fin n → ℝ) (P : ℂ[X]), Achieves Φ P →
    ∀ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt →
      (Odd n → svOdd (polyFun P) d dt ς ψ ψt = Pit * Uphi U Pi Pit Φ * Pi) ∧
      (Even n → svEven (polyFun P) d ς ψ = Pi * Uphi U Pi Pit Φ * Pi)

end Claims

/-- **GSLW Corollary 18, (33)**, for `n ≥ 1` (false at `n = 0`, issue QSVT-4). `Φ` depends only on `P_ℜ`:
it is chosen before the space and `U`, `Π`, `Π̃`. For every singular value decomposition of `Π̃UΠ`,
`P_ℜ^{(SV)}(Π̃UΠ)` is the averaged operator, with `⟨+| ⊗ Π̃` on the left for odd `n` and `⟨+| ⊗ Π` for
even `n`. -/
def Corollary18 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Pt : ℝ[X], Pt.natDegree = n → HasParity Pt (n : ℤ) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pt.eval x| ≤ 1) →
    ∃ Φ : Fin n → ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (U Pi Pit : E →L[ℂ] E),
      U ∈ unitary (E →L[ℂ] E) → IsStarProjection Pi → IsStarProjection Pit →
      ∀ (d dt : ℕ) (ς : ℕ → ℝ) (ψ ψt : ℕ → E), IsSVD Pi Pit (Pit * U * Pi) d dt ς ψ ψt →
        (Odd n → (svOdd (realPolyFun Pt) d dt ς ψ ψt : E →ₗ[ℂ] E) = averaged U Pi Pit Pit Φ) ∧
        (Even n → (svEven (realPolyFun Pt) d ς ψ : E →ₗ[ℂ] E) = averaged U Pi Pit Pi Φ)

/-! ### Lemma 19: the circuit of Figure 1 -/

section Circuit

variable {s : ℕ}

/-- **GSLW Definition 2**, `C_ΠNOT := X ⊗ Π + I ⊗ (I − Π)`, the ancilla on the first wire. -/
def cNot (Pi : Op s) : Op (1 + s) :=
  Matrix.reindex (Fin.appendEquiv 1 s) (Fin.appendEquiv 1 s)
    (Matrix.kroneckerMap (· * ·) (op1 pauliXMat) Pi +
      Matrix.kroneckerMap (· * ·) (1 : Op 1) (1 - Pi))

/-- The symbols of Figure 1, by the number of qubits they act on: `U`, `U†`, the boxes `C_ΠNOT`,
`C_Π̃NOT`, and the single-qubit gate `e^{−iφσ_z}`. Nothing else is granted: no controlled `U`, no inverse
of a box. -/
inductive Sym (s : ℕ) : ℕ → Type
  /-- `U`. -/
  | U : Sym s s
  /-- `U†`. -/
  | Udag : Sym s s
  /-- `C_ΠNOT`. -/
  | cPi : Sym s (1 + s)
  /-- `C_Π̃NOT`. -/
  | cPit : Sym s (1 + s)
  /-- The single-qubit gate `e^{−iφσ_z}`. -/
  | rz (φ : ℝ) : Sym s 1

/-- The operators of the symbols: `U`, `U†`, the boxes as given, and `e^{−iφσ_z}`, which is `QSPCHAR`'s
`phase (−φ)`. -/
def Sym.mat (U : Op s) (CPi CPit : Op (1 + s)) : ∀ k, Sym s k → Op k
  | _, .U => U
  | _, .Udag => U.conjTranspose
  | _, .cPi => CPi
  | _, .cPit => CPit
  | _, .rz φ => op1 (QSPCHAR.phase (-φ))

/-- A symbol on the system wires `1, …, s`. -/
def onSystem (g : Sym s s) : Instr (Sym s) (1 + s) :=
  ⟨g, Fin.natAddEmb 1⟩

/-- A symbol on the ancilla and the system: all wires. -/
def onAll (g : Sym s (1 + s)) : Instr (Sym s) (1 + s) :=
  ⟨g, Function.Embedding.refl _⟩

/-- A one-qubit symbol on the ancilla, wire `0`. -/
def onAncilla (g : Sym s 1) : Instr (Sym s) (1 + s) :=
  ⟨g, Fin.castAddEmb s⟩

/-- **Figure 1b**: `C_ΠNOT`, then `e^{−iφσ_z}` on the ancilla, then `C_ΠNOT`, for `g` the box of `Π`. -/
def phaseProg (g : Sym s (1 + s)) (φ : ℝ) : Circuit (Sym s) (1 + s) :=
  [onAll g, onAncilla (.rz φ), onAll g]

/-- **Figure 1d** in time order, left to right as drawn there. Step `t = 0, …, n − 1` applies, with `φ`
the source's `φ_{n−t}`: for even `t`, `U` and then `e^{iφ(2Π̃−I)}`; for odd `t`, `U†` and then
`e^{iφ(2Π−I)}`. It is defined from `Φ` alone, before any oracle. -/
def prog {n : ℕ} (Φ : Fin n → ℝ) : Circuit (Sym s) (1 + s) :=
  (List.finRange n).flatMap fun t : Fin n =>
    if Even (t : ℕ) then onSystem .U :: phaseProg .cPit (Φ (Fin.rev t))
    else onSystem .Udag :: phaseProg .cPi (Φ (Fin.rev t))

/-- The number of instructions of a program with a given symbol kind. -/
def countU (C : Circuit (Sym s) (1 + s)) : ℕ :=
  Circuit.count (fun _ g => match g with | .U => true | _ => false) C

/-- The number of `U†` instructions. -/
def countUdag (C : Circuit (Sym s) (1 + s)) : ℕ :=
  Circuit.count (fun _ g => match g with | .Udag => true | _ => false) C

/-- The number of `C_ΠNOT` instructions. -/
def countPi (C : Circuit (Sym s) (1 + s)) : ℕ :=
  Circuit.count (fun _ g => match g with | .cPi => true | _ => false) C

/-- The number of `C_Π̃NOT` instructions. -/
def countPit (C : Circuit (Sym s) (1 + s)) : ℕ :=
  Circuit.count (fun _ g => match g with | .cPit => true | _ => false) C

/-- The number of single-qubit gates. -/
def countRz (C : Circuit (Sym s) (1 + s)) : ℕ :=
  Circuit.count (fun _ g => match g with | .rz _ => true | _ => false) C

/-- `(−1)^b Φ`: the phases of the sequence run on the ancilla value `b` (Figure 1b). -/
def signPhases {n : ℕ} (b : Fin 2) (Φ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (-1) ^ (b : ℕ) * Φ j

/-- `Π` is an orthogonal projector on the register: `Π² = Π` and `Π† = Π`. -/
def IsProjOp (Pi : Op s) : Prop :=
  Pi * Pi = Pi ∧ Pi.conjTranspose = Pi

end Circuit

/-- **GSLW Lemma 19**, its first sentence, with Definition 2, Figure 1b and Figure 1d, on `s` system qubits
and one ancilla, the boxes being `C_ΠNOT` and `C_Π̃NOT` of any orthogonal projectors `Π`, `Π̃` on the
register and `U` any unitary:
* `C_ΠNOT` is unitary (Definition 2);
* Figure 1b: `C_ΠNOT, e^{−iφσ_z}, C_ΠNOT` acts on `|b⟩ ⊗ ψ` as `|b⟩ ⊗ e^{(−1)^b iφ(2Π−I)}ψ`;
* `prog Φ` acts on `|b⟩ ⊗ ψ` as `|b⟩ ⊗ U_{(−1)^bΦ}ψ`: with the ancilla in `|0⟩` it implements `U_Φ`,
  and `|0⟩⟨0| ⊗ U_Φ + |1⟩⟨1| ⊗ U_{−Φ}` is one program;
* the counts of the same program: `n` uses of `U` and `U†` together, `n` single-qubit gates, `2⌊n/2⌋`
  uses of `C_ΠNOT`, `2⌈n/2⌉` uses of `C_Π̃NOT`, so `n` and `n` for even `n` as printed, and `n − 1`,
  `n + 1` for odd `n` (issue QSVT-2). -/
def Lemma19 : Prop :=
  ∀ (s : ℕ) (U Pi Pit : Op s), U ∈ Matrix.unitaryGroup (Qubits s) ℂ → IsProjOp Pi → IsProjOp Pit →
    cNot Pi ∈ Matrix.unitaryGroup (Qubits (1 + s)) ℂ ∧
    (∀ (b : Fin 2) (φ : ℝ) (v : State s),
      act (Circuit.eval (Sym.mat U (cNot Pi) (cNot Pit)) (phaseProg (s := s) .cPi φ))
          (tensor (ket ![b]) v) =
        tensor (ket ![b]) (phaseOp (act Pi) ((-1) ^ (b : ℕ) * φ) v)) ∧
    ∀ (n : ℕ) (Φ : Fin n → ℝ),
      (∀ (b : Fin 2) (v : State s),
        act (Circuit.eval (Sym.mat U (cNot Pi) (cNot Pit)) (prog (s := s) Φ))
            (tensor (ket ![b]) v) =
          tensor (ket ![b]) (Uphi (act U) (act Pi) (act Pit) (signPhases b Φ) v)) ∧
      countU (prog (s := s) Φ) = (n + 1) / 2 ∧ countUdag (prog (s := s) Φ) = n / 2 ∧
      countRz (prog (s := s) Φ) = n ∧
      countPi (prog (s := s) Φ) = 2 * (n / 2) ∧ countPit (prog (s := s) Φ) = 2 * ((n + 1) / 2) ∧
      Circuit.size (prog (s := s) Φ) = 4 * n

/-! ### The statement -/

/-- The statement of item `QSVT`, on every finite-dimensional complex inner product space: Definition
11's existence claim, that Definition 16 does not depend on the decomposition, the closed form of the
phase operators, Lemma 14, the parity that makes `P^{(SV)}` an instance of Definition 16, Theorem 17; and
Corollary 18 and Lemma 19. -/
def Statement : Prop :=
  (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    Definition11 E ∧ WellDefined E ∧ PhaseForm E ∧ Lemma14 E ∧ Theorem17 E) ∧
  ParityOfAchieves ∧ Corollary18.{u} ∧ Lemma19

end

end QCertBench.QSVT
