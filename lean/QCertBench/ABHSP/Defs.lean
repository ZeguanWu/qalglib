import QCertBench.DFT.Defs
import QCertBench.ADVPOS.Model

/-!
# ABHSP: the finite abelian hidden subgroup algorithm (definitions)

Item `ABHSP` (`items/ABHSP/ITEM.md`), library block `abhsp`, the target of family `HSP`. This file
only defines; it states and proves nothing. `QCertBench.ABHSP.Algorithm` builds Lomont's algorithm
from these definitions, and `QCertBench.ABHSP.Statement` states the item's claims. All three files
are frozen.

## Source

C. Lomont, *The hidden subgroup problem – review and open problems*, arXiv:quant-ph/0411037**v1**
(library source `Lom`), checked against rendered pages (pp. 11–12, 17–23, 76–77) on 2026-11-09:

* §3.1, Definition 3.1: `f : G → X` *separates cosets* of `H` if `f(g₁) = f(g₂)` iff `g₁H = g₂H`.
  The black box is `U_f|g⟩|x⟩ = |g⟩|x ⊕ f(g)⟩`, "`⊕` bitwise addition on the state indices".
* §3.5: `G = ℤ_{N₁} ⊕ ⋯ ⊕ ℤ_{N_k}` with its decomposition known; elements are `k`-tuples
  `g = (g₁, …, g_k)`, `g_j ∈ {0, 1, …, N_j − 1}`.
* §3.5.1, (47)–(48) and the text after them: the character `χ_g(h) = ∏_{j=1}^k ω_{N_j}^{g_j h_j}`;
  (51) the orthogonal subgroup `H^⊥ = {g ∈ G | χ_g(h) = 1 for all h ∈ H}`, and "for any subset
  `X ⊆ G`, … `h` is orthogonal to `X` if `χ_h(x) = 1` for all `x ∈ X`".
* §3.5.2, (57)–(59): `F_G = (1/√|G|) ∑_{g,h∈G} χ_g(h)|g⟩⟨h|`, `τ_t = ∑_{g∈G} |t + g⟩⟨g|`,
  `φ_h = ∑_{g∈G} χ_g(h)|g⟩⟨g|`; the proof of Theorem 3.11: `|H⟩ = (1/√|H|) ∑_{h∈H}|h⟩`.
* §3.5.2, p. 23: `d = LCM{N₁, …, N_k}`, `α_l = d/N_l`, and the system (70)
  `α₁g^j_1X₁ + ⋯ + α_kg^j_kX_k ≡ 0 (mod d)`, `j = 1, …, t`.
* Appendix D, Definition D.2: `ψ_t(G) = prob{⟨g₁, …, g_t⟩ = G}` for `g_i` chosen uniformly at random.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The group** (R2) is `Grp N = ∀ j : Fin k, Fin (N j)`: the decomposition is public data `N`, every
  `N j ≥ 1` (`NeZero`), every `k` (including `k = 0`, the trivial group). Addition is Lean's
  addition modulo `N j` in each coordinate, so `g j` is the integer `(g j : ℕ) ∈ {0, …, N j − 1}`.
* **Characters** use DFT's `root N = e^{2πi/N}` (item `DFT`, accepted) with the natural-number product
  of the labels in the exponent, as DFT's `dft`. The claim `TensorQFT` relates `fourier N` to DFT's
  `dft (N j)`; `Sanity.lean` checks `G = ℤ₂`, where `fourier N` is the Hadamard matrix.
* **Kets.** Vectors are functions `Grp N → ℂ` and operators matrices, as in item `CONV` (R9); the
  ket of a subset `S` is `setKet N S`.
* **Cosets** (Definition 3.1): `g₁H = g₂H` is the equality of the classes of `g₁` and `g₂` in Mathlib's
  quotient `Grp N ⧸ H`.
* **(70)** is read on `G` itself: `x ∈ sol N ω` iff `∑_l α_l (ω j)_l x_l ≡ 0 (mod d)` for every `j`,
  with the integers `(ω j)_l, x_l` in `{0, …, N_l − 1}`. Lomont's unknowns `X_l` modulo `d` are
  related to these in the claim `SmithSampling` (Statement).
* **`ψ_t`** (Definition D.2) is `genProb K t`: the fraction of the `t`-tuples of `K` that generate
  `K`, for any finite group `K` written additively (Mathlib's `AddGroup` need not be commutative).
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT

noncomputable section

/-! ## The group `G = ℤ_{N₁} ⊕ ⋯ ⊕ ℤ_{N_k}` and its characters -/

section Group

variable {k : ℕ} (N : Fin k → ℕ)

/-- **Lomont §3.5**: `G = ℤ_{N₁} ⊕ ⋯ ⊕ ℤ_{N_k}`, elements `g = (g₁, …, g_k)` with
`g_j ∈ {0, 1, …, N_j − 1}`. -/
abbrev Grp : Type :=
  (j : Fin k) → Fin (N j)

/-- **Lomont (47)–(48)** and the definition after them: the character
`χ_g(h) = ∏_{j=1}^k ω_{N_j}^{g_j h_j}`, with `ω_N = e^{2πi/N}` (DFT's `root`). -/
def chi (g h : Grp N) : ℂ :=
  ∏ j, root (N j) ^ ((g j : ℕ) * (h j : ℕ))

/-- **Lomont (57)**: the Fourier transform over `G`, `F_G = (1/√|G|) ∑_{g,h∈G} χ_g(h)|g⟩⟨h|`; the
entry in row `g`, column `h` is `χ_g(h)/√|G|`. -/
def fourier : Matrix (Grp N) (Grp N) ℂ :=
  Matrix.of fun g h => ((Real.sqrt (Fintype.card (Grp N)) : ℝ) : ℂ)⁻¹ * chi N g h

/-- The tensor product `A₁ ⊗ ⋯ ⊗ A_k` of matrices on the factors `ℤ_{N_j}`, written on `G`: its
entry in row `g`, column `h` is `∏_j (A_j)_{g_j h_j}`. Lomont §3.5.2, p. 23, uses it in
"`F_G = ⊗_{j=1}^k F_{N_j}`". -/
def piKron (A : (j : Fin k) → Matrix (Fin (N j)) (Fin (N j)) ℂ) : Matrix (Grp N) (Grp N) ℂ :=
  Matrix.of fun g h => ∏ j, A j (g j) (h j)

variable [∀ j, NeZero (N j)]

/-- **Lomont (58)**: the translation operator `τ_t = ∑_{g∈G} |t + g⟩⟨g|`. -/
def transl (t : Grp N) : Matrix (Grp N) (Grp N) ℂ :=
  Matrix.of fun g' g => if g' = t + g then 1 else 0

/-- **Lomont (59)**: the phase-change operator `φ_h = ∑_{g∈G} χ_g(h)|g⟩⟨g|`. -/
def phaseOp (h : Grp N) : Matrix (Grp N) (Grp N) ℂ :=
  Matrix.diagonal fun g => chi N g h

/-- **Lomont (51)** and the sentence before it: the elements of `G` orthogonal to every element of
`S`, `S^⊥ = {g ∈ G | χ_g(h) = 1 for all h ∈ S}`. For a subgroup `H` this is `H^⊥`. -/
def orth (S : Set (Grp N)) : Set (Grp N) :=
  {g | ∀ h ∈ S, chi N g h = 1}

/-- **Lomont, proof of Theorem 3.11**: the ket of a subset, `|S⟩ = (1/√|S|) ∑_{h∈S} |h⟩`. -/
def setKet (S : Set (Grp N)) : Grp N → ℂ :=
  S.indicator fun _ => ((Real.sqrt (Nat.card S) : ℝ) : ℂ)⁻¹

/-- **Lomont Definition 3.1**: `f` separates cosets of `H`: `f(g₁) = f(g₂)` iff `g₁H = g₂H`. -/
def SeparatesCosets {Y : Type*} (f : Grp N → Y) (H : AddSubgroup (Grp N)) : Prop :=
  ∀ g₁ g₂ : Grp N, f g₁ = f g₂ ↔ (g₁ : Grp N ⧸ H) = (g₂ : Grp N ⧸ H)

/-- A transversal of `H` in `G` (Lomont §3.5.2, step 2: "`T = {t₁, …, t_m}` is a transversal (set
of coset representatives) for `H` in `G`"): exactly one element of `T` in each coset. -/
def IsTransversal (H : AddSubgroup (Grp N)) (T : Finset (Grp N)) : Prop :=
  ∀ c : Grp N ⧸ H, ∃! t, t ∈ T ∧ (t : Grp N ⧸ H) = c

end Group

/-! ## The linear system (70) -/

section System

variable {k : ℕ} (N : Fin k → ℕ)

/-- **Lomont §3.5.2, p. 23**: `d = LCM{N₁, …, N_k}`. -/
def lcmN : ℕ :=
  Finset.univ.lcm N

/-- **Lomont §3.5.2, p. 23**: `α_l = d/N_l`, so that `N_l α_l = d`. -/
def alpha (l : Fin k) : ℕ :=
  lcmN N / N l

/-- **Lomont (70)**: the elements `x ∈ G` that solve the system
`α₁ g^j_1 x₁ + ⋯ + α_k g^j_k x_k ≡ 0 (mod d)` for every sample `g^j = ω j`, `j = 1, …, T`. -/
def sol [∀ j, NeZero (N j)] {T : ℕ} (ω : Fin T → Grp N) : Finset (Grp N) :=
  Finset.univ.filter fun x =>
    ∀ j : Fin T, (∑ l, alpha N l * ((ω j l : ℕ) * (x l : ℕ))) % lcmN N = 0

end System

/-! ## Random generation (Appendix D) -/

section Generation

/-- **Lomont Definition D.2**: `ψ_t(K)`, the probability that `t` elements chosen independently and
uniformly at random from the finite group `K` generate `K`: the number of generating `t`-tuples
divided by `|K|^t`. -/
def genProb (K : Type*) [AddGroup K] [Fintype K] (t : ℕ) : ℝ :=
  (Nat.card {s : Fin t → K // AddSubgroup.closure (Set.range s) = ⊤} : ℝ) /
    (Fintype.card K : ℝ) ^ t

end Generation

/-! ## Sampling algorithms -/

section Sampling

open QCertBench.ADVPOS QCertBench.HELSTROM QCertBench.DENSITY

/-- **Lomont §3.5.2**, the shape of the algorithm of Theorem 3.13: `runs` independent runs of one
query program `prog` of item `ADVPOS` (`Amb02` §2: `U₀ → O → ⋯ → O → U_T` started in a basis state,
arbitrary unitaries that do not depend on the input), each ended by measuring the workspace in the
basis of labels and reading `read w` from the label `w`; then a classical randomized
post-processing `post`, a probability kernel from the `runs` readings to the outputs. The structure
holds no oracle, so an algorithm is chosen before the oracle. -/
structure SamplingAlg (W O Out : Type*) [Fintype W] [DecidableEq W] [Fintype Out] where
  /-- One run before its measurement. -/
  prog : Algorithm W
  /-- What a run reports: the measured label `w` gives `read w`. -/
  read : W → O
  /-- The number of independent runs. -/
  runs : ℕ
  /-- The classical post-processing: the probability of each output given the readings. -/
  post : (Fin runs → O) → Out → ℝ
  post_nonneg : ∀ ω o, 0 ≤ post ω o
  post_sum : ∀ ω, ∑ o, post ω o = 1

namespace SamplingAlg

variable {W O Out : Type*} [Fintype W] [DecidableEq W] [Fintype Out] [Fintype O] [DecidableEq O]

/-- The number of queries, computed from the algorithm: `runs` times the queries of one run. -/
def queries (A : SamplingAlg W O Out) : ℕ :=
  A.runs * A.prog.queries

/-- The probability that one run reports `o`, by the Born rule of item `HELSTROM`
(`outcomeProb`) for the label measurement of item `ADVPOS`, on the final state of the run with the
query operator `Q`. -/
def runProb (A : SamplingAlg W O Out) (Q : Matrix W W ℂ) (o : O) : ℝ :=
  outcomeProb (labelMeasurement A.read) (ketbra (A.prog.finalState Q)) o

/-- The probability that the output lies in `E` when the query operator is `Q`: the runs are
independent, so the readings `ω` have probability `∏_i runProb (ω i)`, and the post-processing then
outputs `o` with probability `post ω o`. -/
def outProb (A : SamplingAlg W O Out) (Q : Matrix W W ℂ) (E : Set Out) : ℝ :=
  ∑ ω : Fin A.runs → O, (∏ i, A.runProb Q (ω i)) * ∑ o, E.indicator (A.post ω) o

end SamplingAlg

end Sampling

end

end QCertBench.ABHSP
