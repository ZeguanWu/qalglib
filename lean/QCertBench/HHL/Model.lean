import QCertBench.CLOCK.Model
import QCertBench.QLSP.Model

/-!
# HHL: the exact-circuit core of Harrow–Hassidim–Lloyd (model)

Item `HHL` (`items/HHL/ITEM.md`), library block `hhl` (family HHL). This file only defines;
`QCertBench.HHL.Statement` states the claims. Both files are frozen.

## Source

A. W. Harrow, A. Hassidim, S. Lloyd, *Quantum algorithm for linear systems of equations*,
arXiv:0811.3171**v3** (library source `HHL`): the main text (pp. 2–3), App. A opening and A1
(pp. 5–6: `B`, (A1), steps 1–5 of `U_invert`, the filters (A3)), App. A2 (pp. 7–10: Theorem 1,
Lemma 2, the proof of (A4), (A7)–(A9), Lemma 3), App. A3 (pp. 10–11; item CLOCK).

## Model (each point is a reading choice in `ITEM.md`)

* **Registers.** The clock `C` has labels `Fin T` (item CLOCK); the system is QLSP's `n`-qubit
  register (`State n`, `Op n`), `N = 2^n`; the flag `S` is three-dimensional, `Flag = Fin 3` with
  `nothing = 0`, `well = 1`, `ill = 2`. The whole register has labels `Lab T n = (Fin T × Qubits n) × Flag`
  (`C`, system, `S`, in HHL's order `|k⟩|u_j⟩|h⟩`).
* **The matrix.** `A : Op n` Hermitian (HHL reduce the non-Hermitian case by (1); not used). Its
  eigenvectors `|u_j⟩` and eigenvalues `λ_j` are Mathlib's `eigenvectorBasis` and `eigenvalues`.
* **The filters (A3)** with HHL's choice `κ' = 2κ` ("say `κ' = 2κ`", p. 5; Lemma 3 "with `κ' = 2κ`"),
  so `C = 2`: `filterF`, `filterG`, and `|h(λ)⟩ = flagState κ λ`. `λ̃_k = 2πk/t₀` (`lamTilde`).
* **`U_invert` with exact steps** (HHL's `Ũ`, "a version of `U_invert` in which everything except
  the phase estimation is exact", p. 7):
  1. a unitary `V` on `C` with `V|0⟩ = |Ψ₀⟩`, CLOCK's state (`IsClockPrep`; HHL's `ε_Ψ = 0`);
  2. the conditional evolution `∑_τ |τ⟩⟨τ|^C ⊗ e^{iAτt₀/T}`, exact, with `e^{iAs}` on `A`'s spectral
     decomposition (`evolOp`; HHL's `ε_H = 0`; an idealization of the simulation step);
  3. "the Fourier transform to the register `C`", read as `F_T†` (DFT's `dft T`), so that outcome `k`
     has HHL's amplitude (A23), `α_{k|j} = CLOCK.amp T (λ_j t₀) k`;
  4. unitaries `R_k` on `S` with `R_k|nothing⟩ = |h(λ̃_k)⟩`, applied controlled on `|k⟩^C`
     (`IsFlagRot`; "adjoin a three-dimensional register `S` in the state `|h(λ̃_k)⟩`");
  5. the inverse of steps 1–3, `P̃†`.

  So `uInvert = (P̃† ⊗ I)(∑_k |k⟩⟨k| ⊗ I ⊗ R_k)(P̃ ⊗ I)` with `P̃ = (F_T† ⊗ I) W (V ⊗ I)`.
* **Inputs** are `|0⟩^C|b⟩|nothing⟩^S` (the ancilla-`|0⟩` subspace, HI5; HHL "do not write down
  ancilla qubits in the `|0⟩` state").
* **The ideal map** `U|b⟩ = ∑_j β_j |0⟩^C|u_j⟩|h(λ_j)⟩` with `β_j = ⟨u_j|b⟩` (p. 8, "`|φ⟩ = U|b⟩`").
* **The distribution** `Pr(j, k) = |β_j|²|α_{k|j}|²` (`prob`) and `δ = λ_j t₀ − 2πk` (`dev`, CLOCK's `delta`).
* **Postselection.** `f(A)`, `g(A)` are Mathlib's functional calculus `hA.cfc`; HHL's
  well-conditioned subspace is spanned by the eigenvectors with eigenvalue `≥ 1/κ` (p. 5,
  `IsWellCond`).
-/

namespace QCertBench.HHL

open Matrix QCertBench.CIRCUIT
open scoped Kronecker

noncomputable section

/-! ## The filters (A3) and the flag state -/

/-- The flag register `S`: three levels. -/
abbrev Flag : Type := Fin 3

/-- `|nothing⟩`, the flag's initial state. -/
abbrev nothing : Flag := 0
/-- `|well⟩`. -/
abbrev well : Flag := 1
/-- `|ill⟩`. -/
abbrev ill : Flag := 2

/-- **(A3a)** with `κ' = 2κ`: `1/(2κλ)` for `λ ≥ 1/κ`, `½ sin(π/2 · (λ − 1/κ')/(1/κ − 1/κ'))` for
`1/κ > λ ≥ 1/κ'`, `0` for `1/κ' > λ`. -/
def filterF (κ x : ℝ) : ℝ :=
  if 1 / κ ≤ x then 1 / (2 * κ * x)
  else if 1 / (2 * κ) ≤ x then
    1 / 2 * Real.sin (Real.pi / 2 * ((x - 1 / (2 * κ)) / (1 / κ - 1 / (2 * κ))))
  else 0

/-- **(A3b)** with `κ' = 2κ`: `0` for `λ ≥ 1/κ`, `½ cos(π/2 · (λ − 1/κ')/(1/κ − 1/κ'))` for
`1/κ > λ ≥ 1/κ'`, `½` for `1/κ' > λ`. -/
def filterG (κ x : ℝ) : ℝ :=
  if 1 / κ ≤ x then 0
  else if 1 / (2 * κ) ≤ x then
    1 / 2 * Real.cos (Real.pi / 2 * ((x - 1 / (2 * κ)) / (1 / κ - 1 / (2 * κ))))
  else 1 / 2

/-- **Step 4's flag state** `|h(λ)⟩ = √(1 − f(λ)² − g(λ)²)|nothing⟩ + f(λ)|well⟩ + g(λ)|ill⟩`. -/
def flagState (κ x : ℝ) : EuclideanSpace ℂ Flag :=
  WithLp.toLp 2 ![((Real.sqrt (1 - filterF κ x ^ 2 - filterG κ x ^ 2) : ℝ) : ℂ),
    ((filterF κ x : ℝ) : ℂ), ((filterG κ x : ℝ) : ℂ)]

/-- `λ̃_k = 2πk/t₀` (step 3). -/
def lamTilde (t₀ : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi * k / t₀

/-! ## The registers and `U_invert` -/

/-- Labels of `C` ⊗ the system. -/
abbrev CS (T n : ℕ) : Type := Fin T × Qubits n

/-- Labels of `C` ⊗ the system ⊗ `S`. -/
abbrev Lab (T n : ℕ) : Type := CS T n × Flag

variable {n : ℕ}

/-- `e^{iAs}` for Hermitian `A`, on its spectral decomposition: `∑_j e^{iλ_j s}|u_j⟩⟨u_j|`. -/
def evolOp {A : Op n} (hA : A.IsHermitian) (s : ℝ) : Op n :=
  (hA.eigenvectorUnitary : Op n) *
    diagonal (fun j => Complex.exp (Complex.I * ((hA.eigenvalues j * s : ℝ) : ℂ))) *
    star (hA.eigenvectorUnitary : Op n)

/-- **Step 2**: `∑_τ |τ⟩⟨τ|^C ⊗ e^{iAτt₀/T}`. -/
def condEvol {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) : Matrix (CS T n) (CS T n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then evolOp hA ((p.1 : ℝ) * t₀ / T) p.2 q.2 else 0

/-- **Steps 1–3**: `P̃ = (F_T† ⊗ I)(∑_τ |τ⟩⟨τ| ⊗ e^{iAτt₀/T})(V ⊗ I)`. -/
def stepsP {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) (V : Matrix (Fin T) (Fin T) ℂ) :
    Matrix (CS T n) (CS T n) ℂ :=
  ((DFT.dft T)ᴴ ⊗ₖ (1 : Op n)) * condEvol hA T t₀ * (V ⊗ₖ (1 : Op n))

/-- **Step 4**: `∑_k |k⟩⟨k|^C ⊗ I ⊗ R_k`. -/
def flagRot (T n : ℕ) (R : Fin T → Matrix Flag Flag ℂ) : Matrix (Lab T n) (Lab T n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then R p.1.1 p.2 q.2 else 0

/-- **`U_invert`** with exact steps (HHL's `Ũ`): `(P̃† ⊗ I)(step 4)(P̃ ⊗ I)`. -/
def uInvert {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) (V : Matrix (Fin T) (Fin T) ℂ)
    (R : Fin T → Matrix Flag Flag ℂ) : Matrix (Lab T n) (Lab T n) ℂ :=
  ((stepsP hA T t₀ V)ᴴ ⊗ₖ (1 : Matrix Flag Flag ℂ)) * flagRot T n R *
    (stepsP hA T t₀ V ⊗ₖ (1 : Matrix Flag Flag ℂ))

/-- Step 1's device: a unitary `V` on `C` with `V|0⟩ = |Ψ₀⟩` (column `0` of `V` is CLOCK's state). -/
def IsClockPrep (T : ℕ) (V : Matrix (Fin T) (Fin T) ℂ) : Prop :=
  V ∈ unitaryGroup (Fin T) ℂ ∧ ∀ τ i : Fin T, (i : ℕ) = 0 → V τ i = CLOCK.clockState T τ

/-- Step 4's devices: unitaries `R_k` on `S` with `R_k|nothing⟩ = |h(λ̃_k)⟩`. -/
def IsFlagRot (κ t₀ : ℝ) (T : ℕ) (R : Fin T → Matrix Flag Flag ℂ) : Prop :=
  ∀ k, R k ∈ unitaryGroup Flag ℂ ∧ ∀ s, R k s nothing = flagState κ (lamTilde t₀ k) s

/-! ## Inputs, outputs and the ideal map -/

/-- The input `|0⟩^C|b⟩|nothing⟩^S`. -/
def input (T : ℕ) (b : State n) : EuclideanSpace ℂ (Lab T n) :=
  WithLp.toLp 2 fun p => if (p.1.1 : ℕ) = 0 ∧ p.2 = nothing then b p.1.2 else 0

/-- The output `Ũ|0⟩|b⟩|nothing⟩` (HHL's `|φ̃⟩`). -/
def actual {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) (V : Matrix (Fin T) (Fin T) ℂ)
    (R : Fin T → Matrix Flag Flag ℂ) (b : State n) : EuclideanSpace ℂ (Lab T n) :=
  WithLp.toLp 2 (uInvert hA T t₀ V R *ᵥ (input T b).ofLp)

/-- `β_j = ⟨u_j|b⟩`. -/
def beta {A : Op n} (hA : A.IsHermitian) (b : State n) (j : Qubits n) : ℂ :=
  inner ℂ (hA.eigenvectorBasis j) b

/-- **The ideal map** `|φ⟩ = U|b⟩ = ∑_j β_j |0⟩^C|u_j⟩|h(λ_j)⟩`. -/
def ideal {A : Op n} (hA : A.IsHermitian) (κ : ℝ) (T : ℕ) (b : State n) :
    EuclideanSpace ℂ (Lab T n) :=
  WithLp.toLp 2 fun p => if (p.1.1 : ℕ) = 0 then
    ∑ j, beta hA b j * hA.eigenvectorBasis j p.1.2 * flagState κ (hA.eigenvalues j) p.2 else 0

/-- `Pr(j, k) = |β_j|²|α_{k|j}|²`, with `α_{k|j}` CLOCK's amplitude at `θ = λ_j t₀`. -/
def prob {A : Op n} (hA : A.IsHermitian) (T : ℕ) (t₀ : ℝ) (b : State n) (j : Qubits n)
    (k : Fin T) : ℝ :=
  ‖beta hA b j‖ ^ 2 * ‖CLOCK.amp T (hA.eigenvalues j * t₀) k‖ ^ 2

/-- `δ = λ_j t₀ − 2πk = t₀(λ_j − λ̃_k)` (CLOCK's `delta`). -/
def dev {A : Op n} (hA : A.IsHermitian) (t₀ : ℝ) (j : Qubits n) (k : ℕ) : ℝ :=
  CLOCK.delta (hA.eigenvalues j * t₀) k

/-- HHL's well-conditioned subspace (p. 5): `|b⟩` has no component on eigenvectors with
eigenvalue `< 1/κ`. -/
def IsWellCond {A : Op n} (hA : A.IsHermitian) (κ : ℝ) (b : State n) : Prop :=
  ∀ j, hA.eigenvalues j < 1 / κ → beta hA b j = 0

end

end QCertBench.HHL
