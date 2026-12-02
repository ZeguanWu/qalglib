import QCertBench.DIAMOND.Model

/-!
# QDRIFT: the qDRIFT random compiler (definitions)

Item `QDRIFT` (`items/QDRIFT/ITEM.md`), library block `qdrift`, the target of family QDRIFT. This
file only defines; `QCertBench.QDRIFT.Statement` states the claims about these definitions.

## Source

E. Campbell, *A random compiler for fast Hamiltonian simulation*, arXiv:1811.08017v2 (library
source `Cam18`; PDF page = printed page), checked on rendered pages 2, 3, 6 and 7 (2026-11-10):
* p. 2, Eq. (1): "`H = ∑_{j=1}^L h_j H_j` decomposed into a sum of `H_j` each of which is Hermitian
  and normalised (such that the largest singular value of `H_j` is 1). We can always choose `H_j` so
  that the weighting `h_j` are positive real numbers. Herein we denote `λ = ∑_j h_j`".
* p. 2: "The strength `τ_j` of each unitary is fixed to a constant `τ_j = τ := tλ/N`"; "`p_j = h_j/λ`";
  Fig. 1, step 5(c): "Append `e^{iλtH_j/N}` to ordered list `V_list`".
* p. 3, Eq. (4): "`V_j = ∏_{k=1}^N e^{iτH_{j_k}}`", "selected from the product distribution
  `P_j = λ^{−N} ∏_{k=1}^N h_{j_k}`"; Eqs. (5)–(6): "`ℰ(ρ) = ∑_j p_j e^{iτH_j} ρ e^{−iτH_j}`
  `= ∑_j (h_j/λ) e^{iτH_j} ρ e^{−iτH_j}`"; Eq. (8): "`𝒰_N(ρ) = e^{itH/N} ρ e^{−itH/N}`"; Eq. (11):
  "the error of `N` repetitions `ℰ^N` relative to the target unitary `U`".
* p. 6, (B1)–(B2): "`e^{iHt} ρ e^{−iHt} = e^{tℒ}(ρ) = ∑_{n=0}^∞ tⁿℒⁿ(ρ)/n!`", "`ℒ(ρ) = i(Hρ − ρH)`";
  (B4)–(B5): "`ℒ = ∑_j h_j ℒ_j`", the `ℒ_j` generating the unitaries of the `H_j`.
* App. A, (A1) (p. 5): "`d_⋄(ℰ, 𝒩) = ½‖ℰ − 𝒩‖_⋄`", which is item DIAMOND's `diamondDist`.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Operators** on a finite-dimensional system are complex matrices indexed by a finite type `X`;
  **maps** of operators are DIAMOND's (CPTP's) `Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ`.
* **The exponential** `e^{isK}` is Mathlib's `NormedSpace.exp` of `(i s) • K` (block `matexp`).
* **A unitary channel** `ρ ↦ U ρ U*` is `conjMap U`. For Hermitian `K`, `(e^{isK})* = e^{−isK}`, so
  `conjMap (expI K s)` is the source's `e^{isK} ρ e^{−isK}`.
* **The Liouvillian** `ℒ_K(ρ) = i(Kρ − ρK)` is `liou K`; its powers are powers in the monoid of
  linear maps, so `ℒⁿ` is `n` repeated applications, as in App. A (p. 6, "`𝒫ⁿ` to denote `n`
  repeated applications of a superoperator").
* **The terms** are indexed by a finite type `ι` (the source's `j = 1, …, L`): weights `h : ι → ℝ` and
  operators `Hs : ι → Matrix X X ℂ`.
* **The random circuit** of a sample `j : Fin N → ι` is the list of gates `e^{iτH_{j_k}}` in time order
  (Fig. 1's `V_list`), and its unitary applies the gate of step `0` first and the gate of step
  `N − 1` last (`circuit`). Eq. (4) writes the product without fixing the order; the averaged channel
  (`Average` in the statement) does not depend on it.
* **`N` repetitions** `ℰ^N` are DIAMOND's `chain` of `N` copies of `ℰ`.
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.DIAMOND

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]

/-- `e^{isK}`: Mathlib's matrix exponential of `(i s) K` (block `matexp`). -/
def expI (K : Matrix X X ℂ) (s : ℝ) : Matrix X X ℂ :=
  NormedSpace.exp ((Complex.I * (s : ℂ)) • K)

/-- The unitary channel `ρ ↦ U ρ U*`. -/
def conjMap (U : Matrix X X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun ρ := U * ρ * Uᴴ
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **(B2)**: the Liouvillian `ℒ_K(ρ) = i(Kρ − ρK)`. -/
def liou (K : Matrix X X ℂ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ where
  toFun ρ := Complex.I • (K * ρ - ρ * K)
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul, ← smul_add]; abel_nf
  map_smul' c ρ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm, RingHom.id_apply]

/-- **Eq. (1)**: `λ = ∑_j h_j`. -/
def lam (h : ι → ℝ) : ℝ :=
  ∑ j, h j

/-- **Eq. (1)**: `H = ∑_j h_j H_j`. -/
def ham (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ j, ((h j : ℝ) : ℂ) • Hs j

/-- **p. 2**: `τ = tλ/N`. -/
def tau (h : ι → ℝ) (t : ℝ) (N : ℕ) : ℝ :=
  t * lam h / N

/-- **Eqs. (5)–(6)**: the qDRIFT channel `ℰ(ρ) = ∑_j (h_j/λ) e^{iτH_j} ρ e^{−iτH_j}`. -/
def qdriftChannel (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) (t : ℝ) (N : ℕ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  ∑ j, ((h j / lam h : ℝ) : ℂ) • conjMap (expI (Hs j) (tau h t N))

/-- **Eq. (8)**: one `N`-th of the target evolution, `𝒰_N(ρ) = e^{itH/N} ρ e^{−itH/N}`. -/
def stepChannel (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) (t : ℝ) (N : ℕ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  conjMap (expI (ham h Hs) (t / N))

/-- **Eq. (11), (B13)**: the target evolution `𝒰(ρ) = e^{itH} ρ e^{−itH}`. -/
def targetChannel (h : ι → ℝ) (Hs : ι → Matrix X X ℂ) (t : ℝ) : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ :=
  conjMap (expI (ham h Hs) t)

/-- **Fig. 1**: the ordered gate list `V_list` of a sample `j`: the gate `e^{iτH_{j_k}}` at step `k`. -/
def gates (Hs : ι → Matrix X X ℂ) (τ : ℝ) {N : ℕ} (j : Fin N → ι) : List (Matrix X X ℂ) :=
  List.ofFn fun k => expI (Hs (j k)) τ

/-- **Eq. (4)**: the unitary `V_j` of a sample `j`, the gate of step `0` applied first. -/
def circuit (Hs : ι → Matrix X X ℂ) (τ : ℝ) : {N : ℕ} → (Fin N → ι) → Matrix X X ℂ
  | 0, _ => 1
  | N + 1, j => expI (Hs (j (Fin.last N))) τ * circuit Hs τ fun k => j k.castSucc

/-- **Eq. (4)**: the probability `P_j = ∏_k h_{j_k}/λ` of a sample `j`. -/
def sampleProb (h : ι → ℝ) {N : ℕ} (j : Fin N → ι) : ℝ :=
  ∏ k, h (j k) / lam h

end

end QCertBench.QDRIFT
