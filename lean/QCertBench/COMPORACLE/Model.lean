import QCertBench.ADVPOS.Model
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# COMPORACLE: Zhandry's compressed oracle (definitions)

Item `COMPORACLE` (`items/COMPORACLE/ITEM.md`), library block `comporacle`, the target of family
`COMPORACLE`. This file only defines; it states and proves nothing. `QCertBench.COMPORACLE.Statement`
states the item's claims about these definitions, so every definition below is part of the frozen
statement.

## Source

K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the compressed-oracle technique, and post-quantum
security of proofs of sequential work*, arXiv:2010.11658v4 (library source `CFHL20`), checked
against rendered PDF pages on 2026-11-09. Zhandry's original (`Zha19`) was not read (issue
COMPORACLE-1); it enters only where `CFHL20` attributes a result to it.

* §3.2, p. 8: `𝒴` is a finite Abelian group of cardinality `M`; `𝒴̂` its dual group (homomorphisms
  `𝒴 → {ω ∈ ℂ | |ω| = 1}`), written additively with neutral element `0̂`; the Fourier basis (5),
  `|ŷ⟩ = (1/√M) ∑_y ŷ(y)* |y⟩`; `ℂ[𝒴 ∪ {⊥}]` with a unit vector `|⊥⟩` orthogonal to `ℂ[𝒴]`.
* §3.3, pp. 8–9: `𝔥` the functions `H : 𝒳 → 𝒴` (`𝒳` a non-empty finite set), `|H⟩ = ⊗_x |H(x)⟩`;
  databases `D : 𝒳 → 𝒴 ∪ {⊥}`, `|D⟩ = ⊗_x |D(x)⟩ ∈ ℂ[𝔇]`; `D(x) = (D(x₁), …, D(x_k))`.
* §4.1, p. 9: the purified oracle starts in `∑_H |H⟩ = ⊗_x |0̂⟩` (6); a query is
  `O : |x⟩|y⟩ ⊗ |H⟩ ↦ |x⟩|y + H(x)⟩ ⊗ |H⟩`, in the Fourier basis (7)
  `|x⟩|ŷ⟩ ⊗ |Ĥ⟩ ↦ |x⟩|ŷ⟩ ⊗ |Ĥ − ŷ·δ_x⟩`; the compression
  `Comp_x = |⊥⟩⟨0̂| + ∑_{ẑ≠0̂} |ẑ⟩⟨ẑ|` and `Comp = ⊗_x Comp_x`, with `Comp|Π₀⟩ = |⊥⟩`.
* §4.2, p. 10: Lemma 4.1 (`P_x = |y₁⟩⟨y₁| ⊗ ⋯ ⊗ |y_ℓ⟩⟨y_ℓ|` on registers `x₁, …, x_ℓ`) and
  Corollary 4.2.
* §4.3, pp. 11–12: `Comp_x` extended to a unitary by `Comp_x|⊥⟩ = |0̂⟩`; `cO := Comp ∘ O ∘ Comp†`,
  `cO_{xŷ} := Comp_x ∘ O_{xŷ} ∘ Comp_x†`; Lemma 4.3 and Figure 1; inequality (8).
* §4.4, pp. 12–13: a `k`-parallel query `O^k : |x⟩|y⟩ ⊗ |H⟩ ↦ |x⟩|y + H(x)⟩ ⊗ |H⟩` for
  `x ∈ 𝒳^k`, `y ∈ 𝒴^k`, `k` a positive integer; `cO^k` acts as `|x⟩|ŷ⟩ ⊗ |Γ⟩ ↦ |x⟩|ŷ⟩ ⊗ cO_{xŷ}|Γ⟩`
  with `cO_{xŷ} = cO_{x₁ŷ₁} ⋯ cO_{x_kŷ_k}`.
* §5, pp. 13–21: the collision bound, Theorem 5.29.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Sets and groups.** `X` is any finite type (`𝒳`; non-emptiness is a hypothesis where used), `Y`
  any finite additive commutative group (`𝒴`), and `M = Fintype.card Y`. The dual group `𝒴̂` is
  Mathlib's `AddChar Y ℂ`, whose sum `ψ + φ` is the pointwise product and whose `0` is the trivial
  character `0̂`; Mathlib proves it has `M` elements (`AddChar.card_eq`). No isomorphism `𝒴 ≅ 𝒴̂`,
  and hence no QFT matrix, is used, as in the source (footnote 6).
* **Registers.** A register `ℂ[𝒴 ∪ {⊥}]` has the basis labels `Option Y` (`none` is `⊥`). A vector
  is a function `Option Y → ℂ` and an operator a `Matrix (Option Y) (Option Y) ℂ`. `ℂ[𝔇]` is
  `EuclideanSpace ℂ (X → Option Y)`, `ℂ[𝔥]` is `EuclideanSpace ℂ (X → Y)`, and the table `H` is the
  database `tableDB H = some ∘ H`. An operator `⊗_x B_x` is `tensorOp B`, whose entry at `(D', D)` is
  `∏_x B_x(D'(x), D(x))`; `regOp a B` is `B` on register `a` and the identity elsewhere.
* **Algorithms** are the accepted query model of item `ADVPOS`: `ADVPOS.Algorithm` holds the start
  label, `U₀` and the list `U₁, …, U_q` of arbitrary unitaries on the workspace. For `k`-parallel
  queries the workspace is `Work X Y k Z = (Fin k → X) × (Fin k → Y) × Z`: `k` input registers, `k`
  response registers and any finite rest `Z`. With the standard oracle `H` the query is
  `ADVPOS.xorQuery`, `|x, y, z⟩ ↦ |x, y + H(x), z⟩` (§4.4), and the run is `Algorithm.finalState`.
  The query count is `Algorithm.queries`, from the same list.
* **The oracle's register.** With the purified or compressed oracle the state lives on
  `Work X Y k Z × (X → Option Y)`, and the algorithm's unitaries act as `U ⊗ I` (`jointRun`). The query
  `oracleQuery` is `|x, y, z⟩|D⟩ ↦ |x, y + D(x), z⟩|D⟩`, where an entry `⊥` adds `0`: this is `O` on
  `ℂ[𝔥]`, extended to `ℂ[𝔇]` as in the proof of Lemma 4.3 (`O_{xŷ}|⊥⟩ = |⊥⟩`). The purified run
  starts in `|0⟩ ⊗ purStart`, the compressed run in the basis state `|0⟩ ⊗ |⊥⟩` with the query
  `cO = Comp ∘ O ∘ Comp†` (§4.3).
* **Outputs and probabilities.** The algorithm's output is read by measuring its whole workspace in
  the basis of labels (the source's proof of Corollary 4.2 measures `x`, `y` and then the rest `w`).
  With the standard oracle, `probStd` averages over the uniformly random `H`. With the compressed
  oracle, `probComp` measures the workspace and the database in the computational basis.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped ComplexConjugate Kronecker

noncomputable section

/-! ## One register `ℂ[𝒴 ∪ {⊥}]` (`CFHL20` §3.2, §4.1, §4.3) -/

section OneRegister

variable {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- **`CFHL20` (5)**: the Fourier basis vector `|ŷ⟩ = (1/√M) ∑_y ŷ(y)* |y⟩` of `ℂ[𝒴]`, as a vector of
`ℂ[𝒴 ∪ {⊥}]` (no `⊥` component). -/
def fourierVec (yh : AddChar Y ℂ) : Option Y → ℂ
  | none => 0
  | some y => conj (yh y) / (Real.sqrt (Fintype.card Y) : ℂ)

/-- **`CFHL20` §3.2**: the vector `|⊥⟩`, orthogonal to `ℂ[𝒴]`. -/
def botVec : Option Y → ℂ :=
  Pi.single none 1

/-- The operator `|a⟩⟨b|` on `ℂ[𝒴 ∪ {⊥}]`: entry `(u, r)` is `a(u) · conj(b(r))`. -/
def ketBra (a b : Option Y → ℂ) : Matrix (Option Y) (Option Y) ℂ :=
  Matrix.of fun u r => a u * conj (b r)

/-- **`CFHL20` §4.1 and §4.3**: the compression of one register,
`Comp_x = |⊥⟩⟨0̂| + ∑_{ẑ≠0̂} |ẑ⟩⟨ẑ|` on `ℂ[𝒴]`, extended to `ℂ[𝒴 ∪ {⊥}]` by `Comp_x|⊥⟩ = |0̂⟩` (§4.3,
"This turns `Comp_x` into a unitary"). -/
def compReg : Matrix (Option Y) (Option Y) ℂ :=
  ketBra botVec (fourierVec 0) + ketBra (fourierVec 0) botVec +
    ∑ zh ∈ univ.filter (fun zh : AddChar Y ℂ => zh ≠ 0), ketBra (fourierVec zh) (fourierVec zh)

/-- **`CFHL20` (7)**: `O_{xŷ}` on one register, `|r̂⟩ ↦ |r̂ − ŷ⟩` in the Fourier basis, with
`|⊥⟩ ↦ |⊥⟩` as in the proof of Lemma 4.3. -/
def shiftReg (yh : AddChar Y ℂ) : Matrix (Option Y) (Option Y) ℂ :=
  ketBra botVec botVec + ∑ rh : AddChar Y ℂ, ketBra (fourierVec (rh - yh)) (fourierVec rh)

/-- **`CFHL20` §4.3**: `cO_{xŷ} = Comp_x ∘ O_{xŷ} ∘ Comp_x†` on one register. -/
def cOreg (yh : AddChar Y ℂ) : Matrix (Option Y) (Option Y) ℂ :=
  compReg * shiftReg yh * compRegᴴ

/-- **`CFHL20` Figure 1, with the entry `γ_{⊥,r}` as the proof of Lemma 4.3 derives it**: the matrix
`γ^ŷ_{u,r} = ⟨u|cO_{xŷ}|r⟩` for `ŷ ≠ 0̂`. Figure 1 prints `γ_{⊥,r} = ŷ*(r)/√M`; the proof's last
display gives `ŷ(r)/√M` (issue COMPORACLE-2). -/
def gamma (yh : AddChar Y ℂ) : Option Y → Option Y → ℂ
  | none, none => 0
  | none, some r => yh r / (Real.sqrt (Fintype.card Y) : ℂ)
  | some u, none => yh u / (Real.sqrt (Fintype.card Y) : ℂ)
  | some u, some r =>
    if u = r then (1 - 2 / (Fintype.card Y : ℂ)) * yh u + 1 / (Fintype.card Y : ℂ)
    else (1 - yh r - yh u) / (Fintype.card Y : ℂ)

end OneRegister

/-! ## Databases `ℂ[𝔇] = ⊗_x ℂ[𝒴 ∪ {⊥}]` (`CFHL20` §3.3, §4.1) -/

section Databases

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- The operator `⊗_x B_x` on `ℂ[𝔇]`: entry `(D', D)` is `∏_x B_x(D'(x), D(x))`. -/
def tensorOp (B : X → Matrix (Option Y) (Option Y) ℂ) :
    Matrix (X → Option Y) (X → Option Y) ℂ :=
  Matrix.of fun D' D => ∏ x, B x (D' x) (D x)

/-- The operator `B` on register `a` of `ℂ[𝔇]`, the identity on the other registers. -/
def regOp (a : X) (B : Matrix (Option Y) (Option Y) ℂ) : Matrix (X → Option Y) (X → Option Y) ℂ :=
  tensorOp (Function.update (fun _ => (1 : Matrix (Option Y) (Option Y) ℂ)) a B)

/-- **`CFHL20` §4.1, §4.3**: `Comp = ⊗_x Comp_x`, a unitary on `ℂ[𝔇]`. -/
def comp : Matrix (X → Option Y) (X → Option Y) ℂ :=
  tensorOp fun _ => compReg

/-- **`CFHL20` §4.1**: the trivial database `⊥`, mapping every `x` to `⊥`. -/
def emptyDB : X → Option Y :=
  fun _ => none

/-- **`CFHL20` §3.3**: the function table `H` as a database. -/
def tableDB (H : X → Y) : X → Option Y :=
  fun x => some (H x)

/-- **`CFHL20` (6)**: the purified oracle's start, the uniform superposition `∑_H |H⟩` of all function
tables, normalized. -/
def purStart : EuclideanSpace ℂ (X → Option Y) :=
  ((Real.sqrt (Fintype.card (X → Y)) : ℂ))⁻¹ • ∑ H : X → Y, EuclideanSpace.single (tableDB H) 1

/-- **`CFHL20` §4.1, Lemma 4.1**: `Comp : ℂ[𝔥] → ℂ[𝔇]`, `|Π⟩ ↦ |Δ⟩ = Comp|Π⟩`. -/
def compress (Pi : EuclideanSpace ℂ (X → Y)) : EuclideanSpace ℂ (X → Option Y) :=
  WithLp.toLp 2 fun D => ∑ H : X → Y, comp D (tableDB H) * Pi H

/-- **`CFHL20` Lemma 4.1**: `P_x = |y₁⟩⟨y₁| ⊗ ⋯ ⊗ |y_ℓ⟩⟨y_ℓ|` on registers `x₁, …, x_ℓ` of `ℂ[𝔥]`. -/
def projH {ℓ : ℕ} (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Pi : EuclideanSpace ℂ (X → Y)) :
    EuclideanSpace ℂ (X → Y) :=
  WithLp.toLp 2 fun H => if ∀ i, H (xs i) = ys i then Pi H else 0

/-- **`CFHL20` Lemma 4.1**: the same `P_x` on registers `x₁, …, x_ℓ` of `ℂ[𝔇]` (footnote 8: it maps
every `⊥` component to `0`). -/
def projD {ℓ : ℕ} (xs : Fin ℓ → X) (ys : Fin ℓ → Y) (Delta : EuclideanSpace ℂ (X → Option Y)) :
    EuclideanSpace ℂ (X → Option Y) :=
  WithLp.toLp 2 fun D => if ∀ i, D (xs i) = some (ys i) then Delta D else 0

/-- **`CFHL20` Definition 5.1, Remark 5.8**: the size of a database, the number of `x` with
`D(x) ≠ ⊥`. -/
def dbSize (D : X → Option Y) : ℕ :=
  #(univ.filter fun x => D x ≠ none)

end Databases

/-! ## Algorithms and the three oracles (`CFHL20` §4.1, §4.3, §4.4) -/

section Oracles

variable (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
variable (k : ℕ) (Z : Type*) [Fintype Z] [DecidableEq Z]

/-- The workspace of a `k`-parallel algorithm: `k` input registers in `𝒳`, `k` response registers in
`𝒴`, and any finite rest `Z` (`CFHL20` §4.4). -/
abbrev Work : Type _ :=
  (Fin k → X) × (Fin k → Y) × Z

variable {X Y}

/-- **`CFHL20` §4.4**: the `k`-parallel query `|x, y, z⟩ ↦ |x, y + H(x), z⟩` of the standard oracle
`H`, the query `ADVPOS.xorQuery` of the accepted query model. -/
def stdQuery (H : X → Y) : Matrix (Work X Y k Z) (Work X Y k Z) ℂ :=
  xorQuery Z (A := Fin k → Y) fun (xs : Fin k → X) i => H (xs i)

/-- **`CFHL20` §4.1, §4.4**: the purified oracle's `k`-parallel query `O^k` on the workspace and the
oracle's register, `|x, y, z⟩|D⟩ ↦ |x, y + D(x), z⟩|D⟩`; an entry `D(xᵢ) = ⊥` adds `0` (`O_{xŷ}|⊥⟩ = |⊥⟩`
in the proof of Lemma 4.3). -/
def oracleQuery :
    Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ :=
  Matrix.of fun p' p =>
    if p' = ((p.1.1, p.1.2.1 + fun i => (p.2 (p.1.1 i)).getD 0, p.1.2.2), p.2) then 1 else 0

/-- `Comp` acting on the oracle's register only, `I ⊗ Comp`. -/
def compOn : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ :=
  (1 : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ comp

/-- **`CFHL20` §4.3**: the compressed oracle's query `cO = Comp ∘ O ∘ Comp†`. -/
def cO : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ :=
  compOn k Z * oracleQuery k Z * (compOn k Z)ᴴ

variable {k Z}

/-- The run of an algorithm whose queries act jointly on its workspace and the oracle's register:
`U_t Q U_{t-1} ⋯ Q U₀ ψ₀` after `t` queries, each `U_j` acting as `U_j ⊗ I`. It is
`ADVPOS.Algorithm.stateAfter` with the oracle's register added. -/
def jointRun (A : Algorithm (Work X Y k Z))
    (Q : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ)
    (psi0 : EuclideanSpace ℂ (Work X Y k Z × (X → Option Y))) (t : ℕ) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  (A.rest.take t).foldl
    (fun ψ (U : Matrix.unitaryGroup (Work X Y k Z) ℂ) =>
      opAct ((U : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
        (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) (opAct Q ψ))
    (opAct ((A.first : Matrix (Work X Y k Z) (Work X Y k Z) ℂ) ⊗ₖ
      (1 : Matrix (X → Option Y) (X → Option Y) ℂ)) psi0)

/-- **`CFHL20` §4.1**: the run with the purified oracle, started in `|0⟩ ⊗ ∑_H |H⟩` (normalized). -/
def purRun (A : Algorithm (Work X Y k Z)) (t : ℕ) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  jointRun A (oracleQuery k Z)
    (WithLp.toLp 2 fun p => (if p.1 = A.zero then 1 else 0) * purStart p.2) t

/-- **`CFHL20` §4.1, §4.3**: the run with the compressed oracle, started in `|0⟩ ⊗ |⊥⟩`, each query
`cO`. -/
def compRun (A : Algorithm (Work X Y k Z)) (t : ℕ) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  jointRun A (cO k Z) (EuclideanSpace.single (A.zero, emptyDB) 1) t

/-- The partial trace over the oracle's register: entry `(v', v)` is `∑_D ρ((v', D), (v, D))`. -/
def trOracle (ρ : Matrix (Work X Y k Z × (X → Option Y)) (Work X Y k Z × (X → Option Y)) ℂ) :
    Matrix (Work X Y k Z) (Work X Y k Z) ℂ :=
  Matrix.of fun v' v => ∑ D : X → Option Y, ρ (v', D) (v, D)

/-- **`CFHL20` Corollary 4.2, standard oracle**: the probability that measuring the final workspace
gives a label `v` with `succ H v`, when `A` interacted with the standard random oracle initialized
with a uniformly random `H`. -/
def probStd (A : Algorithm (Work X Y k Z)) (succ : (X → Y) → Work X Y k Z → Prop)
    [∀ H v, Decidable (succ H v)] : ℝ :=
  (∑ H : X → Y, ∑ v, if succ H v then ‖A.finalState (stdQuery k Z H) v‖ ^ 2 else 0) /
    Fintype.card (X → Y)

/-- **`CFHL20` Corollary 4.2, compressed oracle**: the probability that measuring the final workspace
and the compressed oracle's register in the computational basis gives `(v, D)` with `succ D v`. -/
def probComp (A : Algorithm (Work X Y k Z)) (succ : (X → Option Y) → Work X Y k Z → Prop)
    [∀ D v, Decidable (succ D v)] : ℝ :=
  ∑ p : Work X Y k Z × (X → Option Y),
    if succ p.2 p.1 then ‖compRun A A.queries p‖ ^ 2 else 0

/-- **`CFHL20` §4.4**: the state `|x⟩|ŷ⟩|z⟩ ⊗ |Γ⟩` with the response registers in the Fourier basis
state `|ŷ₁⟩ ⊗ ⋯ ⊗ |ŷ_k⟩`. -/
def fourierIn (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) (z : Z)
    (Gamma : EuclideanSpace ℂ (X → Option Y)) :
    EuclideanSpace ℂ (Work X Y k Z × (X → Option Y)) :=
  WithLp.toLp 2 fun p =>
    if p.1.1 = xs ∧ p.1.2.2 = z then (∏ i, fourierVec (yh i) (some (p.1.2.1 i))) * Gamma p.2
    else 0

/-- **`CFHL20` §4.4**: `cO_{xŷ} = cO_{x₁ŷ₁} ⋯ cO_{x_kŷ_k}`, the factor `cO_{xᵢŷᵢ}` acting on register
`xᵢ`. -/
def cOxy (xs : Fin k → X) (yh : Fin k → AddChar Y ℂ) : Matrix (X → Option Y) (X → Option Y) ℂ :=
  (List.ofFn fun i => regOp (xs i) (cOreg (yh i))).prod

end Oracles

end

end QCertBench.COMPORACLE
