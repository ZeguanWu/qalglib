import QAlgLib.CTMODEL.Statement

/-!
# BOOLORCL: Boolean-function oracles and Boolean phase oracles over Clifford+T (statement)

Item `BOOLORCL` (`items/BOOLORCL/ITEM.md`), library block `boolorcl` (library version
2026-12-06-2, wave 12), family `USYN`. The block is the data-access primitive under the three
unitary-synthesis upper bounds: blocks `tanprod` (Tan's Lemma 4.1) and `liuselect` look up Boolean
functions with claim `BooleanOracle`, and blocks `yzzusyn` and `liuqdrift` use claim `SignOracle`.
This file adds three definitions (`oracleMap`, `boolOracle`, `signOracle`) and states the item's
two claims. It proves nothing. Every definition below is part of the frozen statement.

## Sources (formulas checked on rendered pages on 2026-12-07 and 2026-12-08)

* Xinyu Tan, *Unitary synthesis with fewer T gates*, arXiv:2509.25702v1 (registry key
  `arxiv:2509.25702`, library label `Tan25`), Lemma 2.3 (p. 4): "Let `r ≥ 1` be an integer and
  `f : {0,1}^n → {0,1}^r` be an arbitrary Boolean function. Define `U_f` as the unitary mapping
  `|x⟩|y⟩` to `|x⟩|y ⊕ f(x)⟩` for all `x ∈ {0,1}^n` and `y ∈ {0,1}^r`. Then `U_f` admits an exact
  Clifford+T implementation using `O(√(r · 2^n))` T gates and ancillae." Cited to [LKS24,
  Theorem 2], with a pointer to [GKW24, Remark 2.2] for a proof sketch.
* Yuan–Zhang–Zi, arXiv:2608.17846v2 (`arxiv:2608.17846`, `YZZ26`), Lemma II.3 (p. 3): "An
  `n`-qubit Boolean phase oracle `D ∈ U(2^n)` is a diagonal unitary whose diagonal entries are all
  `±1`. Every such unitary can be implemented exactly by a Clifford+T circuit using `O(2^{n/2})` T
  gates and `O(2^{n/2})` clean ancillas." (cited).
* Liu et al., arXiv:2610.18589v1 (`arxiv:2610.18589`, `Liu26`), Lemma 1 (p. 3), whose two
  paragraphs are both set in the lemma's italic type. First paragraph: for an arbitrary
  `f : {0,1}^m → {0,1}^r` (no lower bound on `r`), the Boolean oracle
  `O_f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩` "has an exact Clifford+T implementation with `O(√(r 2^m))` T
  gates and ancillas". Second paragraph (the sign oracle, with the kickback proof inline): for
  `σ ∈ {±1}^{2^m}` the diagonal sign oracle `S_σ := diag(σ)` is implemented with `O_f`, `r = 1`,
  `f(x) = (1 − σ_x)/2`, on an output qubit prepared in `|−⟩` and returned to `|0⟩` by Clifford gates
  ("phase kickback"), "so `S_σ` has an exact implementation with `O(2^{m/2})` T gates and ancillas".
* The cited proofs: Low–Kliuchnikov–Schaeffer, arXiv:1812.00954v2 (`arxiv:1812.00954`, `LKS18`),
  App. C, Theorem 2 and its proof (pp. 15–16); Gosset–Kothari–Wu, arXiv:2411.04790v3
  (`arxiv:2411.04790`, `GKW24`), Lemma 2.1 and Remark 2.2 (p. 8). They inform the proof route;
  the planned route is R6 in `ITEM.md`, a recorded change for the owner's later check. Their
  printed constructions reach `O(√(r 2^n))` only for `r ≤ 2^n`; the case `r > 2^n` rests on a
  local derivation the item supplies (`ITEM.md` R2).

## Model (each point is a reading choice listed in `items/BOOLORCL/ITEM.md`)

* **The Clifford+T model is item `CTMODEL`'s** (frozen 2026-12-06): programs over `H`, `S`, `T`,
  `CNOT`, the T-count `tCount` computed from the same program, and `HasExactImpl U ℓ m`: a program
  on `N + m` wires with exactly `ℓ` T letters that maps `ψ ⊗ |0^m⟩` to `(Uψ) ⊗ |0^m⟩` for every
  data state `ψ` (Tan25 Def. 1.2; the ancillas start in `|0⟩` and come back to `|0⟩` jointly with
  the output, YZZ26's "clean ancillas"). `m` counts every extra qubit (issue USYN-10).
* **Bit strings** are item `CIRCUIT`'s basis labels `Qubits n = Fin n → Fin 2`; `⊕` is `+` in
  `Fin 2`. A Boolean function `f : {0,1}^n → {0,1}^r` is any `f : Qubits n → Qubits r`.
* **`U_f`** (`boolOracle f`) is the permutation matrix of `oracleMap f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩`,
  with `x` on the first `n` wires and `y` on the last `r` (`CIRCUIT`'s `Fin.append` order). An
  implementation from `HasExactImpl` has the `n + r` data wires first and the `m` ancillas after
  them; item `CTMODEL`'s claim `Relabel` moves it to any wires with the same counts.
* **`S_σ`** (`signOracle σ`) is `Matrix.diagonal σ` for a sign vector `σ : Qubits n → ℂ` whose
  values are all `1` or `-1` (Liu26's `σ ∈ {±1}^{2^m}`, `S_σ = diag(σ)`; YZZ26's diagonal unitary
  with entries `±1` is the same set of matrices, `Sanity.lean`). The global phase counts, as in
  `CTMODEL`: for `n = 0`, `S_σ = -1` is a claim about a sign that only an ancilla can carry.
* **Big-O as explicit constants**: in each claim, one absolute constant `c`, chosen before `n`, `r`,
  `f` and `σ`, bounds both the T-count and the number of ancillas: `c √(r · 2^n)` for `U_f` (Tan's
  form) and `c √(2^n) = c 2^{n/2}` for `S_σ` (YZZ26's and Liu26's form). The bounds are real numbers
  (`Real.sqrt`). The maximum of the two constants serves both claims, as the block's one `c`.
* **Ranges**: every `n ≥ 0`; `r ≥ 1` as in Tan25 and GKW24 (`b ≥ 1`); every `f` and every `σ`.
  Liu26 Lemma 1 states no lower bound on `r`; its case `r = 0` (`U_f = I`) is left out
  (`ITEM.md` R8), so `BooleanOracle` is Liu26's first paragraph for `r ≥ 1`.
  The circuit may depend on `f` (resp. `σ`): the truth table is classical input to the compiler
  (Liu26 p. 3, "Lookup tables ... are inputs to the compiler"); nothing is an oracle here.

## Claims

* `BooleanOracle`: block (a), Tan25 Lemma 2.3 = GKW24 Lemma 2.1 = Liu26 Lemma 1's first
  paragraph for `r ≥ 1`.
* `SignOracle`: block (b), YZZ26 Lemma II.3 = Liu26 Lemma 1's second paragraph. It claims that
  an exact implementation within the bound exists; Liu26's kickback construction is the planned
  proof (`ITEM.md` R6 step 5), not part of the claim.

Not claimed (reading choices in `ITEM.md`): the block's weaker printed bound
`c (√(r 2^n) + r + n)` (issue USYN-2; it follows from `BooleanOracle`, and the source's own form is
claimed instead); LKS18 App. C Theorem 2's depth bounds, dirty-qubit variants and its parameter
`λ`; LKS18 App. C Theorem 1 (issue LKSPREP-3); the count of Clifford gates (GKW24 footnote 13).
-/

namespace QAlgLib.BOOLORCL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-! ## The oracles -/

/-- **The basis map of `U_f`**: `|x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩` on basis labels of `n + r` qubits, with
`x` the first `n` bits and `y` the last `r` bits (`⊕` is `+` in `Fin 2`). -/
def oracleMap {n r : ℕ} (f : Qubits n → Qubits r) (z : Qubits (n + r)) : Qubits (n + r) :=
  Fin.append (fun i => z (Fin.castAdd r i))
    ((fun j => z (Fin.natAdd n j)) + f (fun i => z (Fin.castAdd r i)))

/-- **The Boolean-function oracle `U_f`** (Tan25 Lemma 2.3; GKW24 Lemma 2.1; Liu26's `O_f`): the
permutation matrix of `oracleMap f`, so `U_f |x⟩|y⟩ = |x⟩|y ⊕ f(x)⟩` (`Sanity.lean`). -/
def boolOracle {n r : ℕ} (f : Qubits n → Qubits r) : Op (n + r) :=
  Matrix.of fun z z' => if z = oracleMap f z' then 1 else 0

/-- **The diagonal sign oracle `S_σ = diag(σ)`** (Liu26 p. 3; YZZ26's Boolean phase oracle `D`):
`S_σ |x⟩ = σ_x |x⟩`. The claim asks every `σ x` to be `1` or `-1`. -/
def signOracle {n : ℕ} (σ : Qubits n → ℂ) : Op n :=
  Matrix.diagonal σ

/-! ## The claims -/

/-- **Block (a), Tan25 Lemma 2.3** (= GKW24 Lemma 2.1; = Liu26 Lemma 1, first paragraph, for
`r ≥ 1`): there is an absolute constant `c` such that for all `n ≥ 0`, `r ≥ 1` and every
`f : {0,1}^n → {0,1}^r`, the oracle `U_f` admits an exact Clifford+T implementation (item
`CTMODEL`'s `HasExactImpl`: clean ancillas returned jointly, T-count of the same program) with at
most `c √(r · 2^n)` T gates and at most `c √(r · 2^n)` ancillas. -/
def BooleanOracle : Prop :=
  ∃ c : ℝ, ∀ (n r : ℕ), 1 ≤ r → ∀ f : Qubits n → Qubits r,
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * Real.sqrt ((r : ℝ) * 2 ^ n) ∧
      (m : ℝ) ≤ c * Real.sqrt ((r : ℝ) * 2 ^ n) ∧ HasExactImpl (boolOracle f) ℓ m

/-- **Block (b), YZZ26 Lemma II.3** (= Liu26 Lemma 1, second paragraph): there is an absolute
constant `c` such that for all `n ≥ 0` and every sign vector `σ ∈ {±1}^{2^n}`, the diagonal sign
oracle `S_σ = diag(σ)` admits an exact Clifford+T implementation with at most
`c √(2^n) = c 2^{n/2}` T gates and at most `c √(2^n)` clean ancillas. The claim is existence with
the bound; Liu26's kickback is the planned route (`ITEM.md` R6), not part of the claim. -/
def SignOracle : Prop :=
  ∃ c : ℝ, ∀ (n : ℕ) (σ : Qubits n → ℂ), (∀ x, σ x = 1 ∨ σ x = -1) →
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧ (m : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧
      HasExactImpl (signOracle σ) ℓ m

/-- **The statement of item `BOOLORCL`** (block `boolorcl`). -/
def Statement : Prop :=
  BooleanOracle ∧ SignOracle

end

end QAlgLib.BOOLORCL
