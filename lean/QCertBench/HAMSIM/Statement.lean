import QCertBench.HAMSIM.Sparse
import QCertBench.TRACEDIST.Model
import QCertBench.DENSITY.Model

/-!
# HAMSIM: sparse Hamiltonian simulation (statement)

Item `HAMSIM` (`items/HAMSIM/ITEM.md`), library blocks `hamsim` and `sparse`, which use blocks
`trotter` (item `TROTTER`), `arith` (item `ARITH`) and `query` (item `AA`). This file states; it
proves nothing. `QCertBench.HAMSIM.Main` proves `statement : Statement`.

## Sources

Formulas checked against rendered PDF pages on 2026-10-31.

D. W. Berry, G. Ahokas, R. Cleve, B. C. Sanders, *Efficient quantum algorithms for simulating sparse
Hamiltonians*, Commun. Math. Phys. 270, 359 (2007), arXiv:quant-ph/0508139v2 (library source `BACS`,
registry key `arxiv:quant-ph/0508139`):
* p. 2, `S₂(λ) = ∏_{j=1}^m e^{H_j λ/2} ∏_{j'=m}^1 e^{H_{j'} λ/2}`;
  pp. 2–3, `S_{2k}(λ) = [S_{2k−2}(p_k λ)]² S_{2k−2}((1 − 4p_k)λ) [S_{2k−2}(p_k λ)]²`,
  `p_k = (4 − 4^{1/(2k−1)})⁻¹` for `k > 1`.
* **Lemma 1**, (5)–(6): `‖exp(−it ∑_j H_j) − [S_{2k}(−it/r)]^r‖ ≤ 5(2·5^{k−1} mτ)^{2k+1}/r^{2k}` for
  `4m5^{k−1}τ/r ≤ 1` and `(16/3)(2·5^{k−1} mτ)^{2k+1}/r^{2k} ≤ 1`.
* the display before (8): `‖U₁ − U₂‖ ≥ ‖U₁|ψ⟩ − U₂|ψ⟩‖ ≥ ½ Tr|U₁|ψ⟩⟨ψ|U₁† − U₂|ψ⟩⟨ψ|U₂†| = D(…)`.
* **Theorem 1**, (1), with the proof's (8)–(9): `N_exp ≤ 2m5^{2k}(mτ)^{1+1/2k}/ε^{1/2k}` for
  `ε ≤ 1 ≤ 2m5^{k−1}τ`, `τ = ‖H‖t`, with `r = ⌈4·5^{k−1/2}(mτ)^{1+1/2k}/ε^{1/2k}⌉`.
* **(2)**: `k = round[½√(log₅(mτ/ε) + 1)]` gives `N_exp ≤ 4m²τ e^{2√(ln 5 ln(mτ/ε))}` for
  `ε ≤ 1 ≤ mτ/25`.
* **Lemma 2**, p. 6: "There exists a decomposition `H = ∑_{j=1}^m H_j`, where each `H_j` is 1-sparse,
  such that `m = 6d²` and each query to any `H_j` can be simulated by making `O(log* n)` queries
  to `H`."
* **Theorem 2**, (3): `N_bb ∈ O((log* n) d² 5^{2k} (d²τ)^{1+1/2k}/ε^{1/2k})`, with
  `log* n ≡ min{r | log₂^{(r)} n < 2}`.

D. Dervovic et al., arXiv:1802.08227v1 (library source `DHM`), §2.3.2, **Lemma 1** (the colouring
`colour(ab) := (index(a, b), index(b, a))` of a bipartite graph with at most `d²` colours).

The block `sparse`: "For Hermitian `A` row access also gives column access".

## Model (each point is a reading choice listed in `ITEM.md`)

* Matrices over `ℂ` indexed by a finite type, with Mathlib's L2 operator norm (`‖·‖`, BACS's spectral
  norm). `e^X` is `NormedSpace.exp X`. Each claim quantifies over the index type inside its constants.
* `suzuki k H λ` is `S_{2k}(λ)`, for `k ≥ 1`, with products from left to right as printed; `k = 0`
  plays no role (`suzuki 0 = 1`).
* A **sequence of exponentials** (BACS Problem 1) is a list `w` of pairs `(j, s)`, and `wordOp H w` is
  the product of the `e^{−i s H_j}` in list order. `N_exp` is the length of the list. `fullWord` is
  the sequence of `[S_{2k}(−it/r)]^r`, without merging neighbouring factors (R5).
* `τ = ‖∑_j H_j‖ t` in Lemma 1 and Theorem 1, with the hypothesis `‖H_j‖ ≤ ‖H‖` that BACS's proof
  states ("Each `H_j` satisfies `‖H_j‖ ≤ ‖H‖`"). Without it the printed bound is false (R3,
  `Sanity.lemma1_false_without_norm`).
* **Classical query algorithms** (`QueryTree`, for Lemma 2): adaptive decision trees over the query
  answers. `run f q` is the output, `DepthLE q T` says that `q` asks at most `T` queries on every path.
  A tree is chosen before `f`, so it cannot depend on `f`.
* **Quantum query algorithms** (`QAlg`, for Theorem 2): circuits of item `CIRCUIT` over the alphabet
  of any fixed unitaries and the box symbols of item `AA`'s query model. `queries` counts box calls,
  from the same list as `eval`. BACS counts black-box calls only (`N_bb`), so the other operations
  are free (R10). A program is chosen before the oracle.
-/

namespace QCertBench.HAMSIM

open QCertBench.CIRCUIT QCertBench.Query QCertBench.Sparse Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Product formulas (BACS §III) -/

section Formulas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- BACS `S₂(λ) = ∏_{j=1}^m e^{H_j λ/2} ∏_{j'=m}^1 e^{H_{j'} λ/2}`, the products from left to right
in the order printed. -/
def S2 (H : Fin m → Matrix ι ι ℂ) (lam : ℂ) : Matrix ι ι ℂ :=
  (List.ofFn fun j => NormedSpace.exp ((lam / 2) • H j)).prod *
    (List.ofFn fun j => NormedSpace.exp ((lam / 2) • H j)).reverse.prod

/-- BACS `p_k = (4 − 4^{1/(2k−1)})⁻¹`. -/
def pk (k : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * k - 1)))⁻¹

/-- BACS `S_{2k}(λ)`, `k ≥ 1`: `S₂`, and `[S_{2k−2}(p_k λ)]² S_{2k−2}((1 − 4p_k)λ) [S_{2k−2}(p_k λ)]²`
for `k > 1`. The value at `k = 0` is not used. -/
def suzuki : ℕ → (Fin m → Matrix ι ι ℂ) → ℂ → Matrix ι ι ℂ
  | 0, _, _ => 1
  | 1, H, lam => S2 H lam
  | k + 2, H, lam =>
    suzuki (k + 1) H ((pk (k + 2) : ℂ) * lam) ^ 2 *
      suzuki (k + 1) H ((1 - 4 * (pk (k + 2) : ℂ)) * lam) *
      suzuki (k + 1) H ((pk (k + 2) : ℂ) * lam) ^ 2

/-- The product `e^{−i s₁ H_{j₁}} e^{−i s₂ H_{j₂}} ⋯` of a sequence of exponentials (BACS Problem 1). -/
def wordOp (H : Fin m → Matrix ι ι ℂ) (w : List (Fin m × ℝ)) : Matrix ι ι ℂ :=
  (w.map fun e => NormedSpace.exp ((-(Complex.I * (e.2 : ℂ))) • H e.1)).prod

end Formulas

/-- The sequence of `S₂(−is)`. -/
def s2Word (m : ℕ) (s : ℝ) : List (Fin m × ℝ) :=
  List.ofFn (fun j => (j, s / 2)) ++ (List.ofFn fun j => (j, s / 2)).reverse

/-- The sequence of `S_{2k}(−is)`, with neighbouring factors of the same `H_j` kept apart. -/
def suzukiWord : ℕ → (m : ℕ) → ℝ → List (Fin m × ℝ)
  | 0, _, _ => []
  | 1, m, s => s2Word m s
  | k + 2, m, s =>
    let w := suzukiWord (k + 1) m (pk (k + 2) * s)
    w ++ w ++ suzukiWord (k + 1) m ((1 - 4 * pk (k + 2)) * s) ++ w ++ w

/-- The sequence of `[S_{2k}(−it/r)]^r`. -/
def fullWord (k m : ℕ) (t : ℝ) (r : ℕ) : List (Fin m × ℝ) :=
  (List.replicate r (suzukiWord k m (t / r))).flatten

/-- BACS (8): `r = ⌈4·5^{k−1/2}(mτ)^{1+1/2k}/ε^{1/2k}⌉`. -/
def steps (k m : ℕ) (τ ε : ℝ) : ℕ :=
  ⌈4 * (5 : ℝ) ^ ((k : ℝ) - 1 / 2) * (m * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k))⌉₊

/-! ## Lemma 1, the trace distance, Theorem 1 and (2) -/

/-- **BACS Lemma 1**, (5)–(6): for Hermitian `H_j` with `‖H_j‖ ≤ ‖H‖`, `H = ∑_j H_j`, `t ≥ 0`, `k ≥ 1`,
`r ≥ 1` and `τ = ‖H‖t`: if `4m5^{k−1}τ/r ≤ 1` and `(16/3)(2·5^{k−1}mτ)^{2k+1}/r^{2k} ≤ 1`, then
`‖exp(−it ∑_j H_j) − [S_{2k}(−it/r)]^r‖ ≤ 5(2·5^{k−1}mτ)^{2k+1}/r^{2k}`. -/
def Lemma1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k m r : ℕ) (H : Fin m → Matrix ι ι ℂ) (t : ℝ),
    1 ≤ k → 1 ≤ r → (∀ j, (H j).IsHermitian) → (∀ j, ‖H j‖ ≤ ‖∑ j, H j‖) → 0 ≤ t →
    4 * m * (5 : ℝ) ^ (k - 1) * (‖∑ j, H j‖ * t) / r ≤ 1 →
    16 / 3 * (2 * (5 : ℝ) ^ (k - 1) * m * (‖∑ j, H j‖ * t)) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤ 1 →
    ‖NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) -
        suzuki k H (-(Complex.I * (t : ℂ)) / (r : ℂ)) ^ r‖ ≤
      5 * (2 * (5 : ℝ) ^ (k - 1) * m * (‖∑ j, H j‖ * t)) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k)

/-- **BACS, the display before (8)**: for unitaries `U₁, U₂` and a unit vector `ψ`,
`‖U₁ − U₂‖ ≥ ‖U₁ψ − U₂ψ‖ ≥ D(|U₁ψ⟩⟨U₁ψ|, |U₂ψ⟩⟨U₂ψ|)`, with `D` the trace distance of item
`TRACEDIST`. -/
def TraceDistanceBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U₁ U₂ : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι),
    U₁ ∈ unitaryGroup ι ℂ → U₂ ∈ unitaryGroup ι ℂ → ‖ψ‖ = 1 →
    ‖toEuclideanCLM (𝕜 := ℂ) (n := ι) U₁ ψ - toEuclideanCLM (𝕜 := ℂ) (n := ι) U₂ ψ‖ ≤ ‖U₁ - U₂‖ ∧
    TRACEDIST.traceDist (DENSITY.ketbra (toEuclideanCLM (𝕜 := ℂ) (n := ι) U₁ ψ))
        (DENSITY.ketbra (toEuclideanCLM (𝕜 := ℂ) (n := ι) U₂ ψ)) ≤
      ‖toEuclideanCLM (𝕜 := ℂ) (n := ι) U₁ ψ - toEuclideanCLM (𝕜 := ℂ) (n := ι) U₂ ψ‖

/-- **BACS Theorem 1**, (1), with `r` from (8) and the count (9): for Hermitian `H_j` with
`‖H_j‖ ≤ ‖H‖`, `H = ∑_j H_j`, `t ≥ 0`, `k ≥ 1`, `0 < ε ≤ 1 ≤ 2m5^{k−1}τ` and `τ = ‖H‖t`, the sequence
of `[S_{2k}(−it/r)]^r` with `r` as in (8) is within `ε` of `e^{−iHt}`, it has
`N_exp = (2m5^{k−1}) r` exponentials, `N_exp ≤ 2m5^{2k}(mτ)^{1+1/2k}/ε^{1/2k}`, and for every unit vector
`ψ` the trace distance of the two final states is at most `ε` (BACS Problem 1). -/
def Theorem1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k m : ℕ) (H : Fin m → Matrix ι ι ℂ) (t ε : ℝ),
    1 ≤ k → (∀ j, (H j).IsHermitian) → (∀ j, ‖H j‖ ≤ ‖∑ j, H j‖) → 0 ≤ t → 0 < ε → ε ≤ 1 →
    1 ≤ 2 * m * (5 : ℝ) ^ (k - 1) * (‖∑ j, H j‖ * t) →
    let r := steps k m (‖∑ j, H j‖ * t) ε
    ‖NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) - wordOp H (fullWord k m t r)‖ ≤ ε ∧
    wordOp H (fullWord k m t r) = suzuki k H (-(Complex.I * (t : ℂ)) / (r : ℂ)) ^ r ∧
    (fullWord k m t r).length = 2 * m * 5 ^ (k - 1) * r ∧
    ((fullWord k m t r).length : ℝ) ≤
      2 * m * (5 : ℝ) ^ (2 * k) * (m * (‖∑ j, H j‖ * t)) ^ ((1 : ℝ) + 1 / (2 * k)) /
        ε ^ ((1 : ℝ) / (2 * k)) ∧
    ∀ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 →
      TRACEDIST.traceDist
        (DENSITY.ketbra (toEuclideanCLM (𝕜 := ℂ) (n := ι)
          (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j)) ψ))
        (DENSITY.ketbra (toEuclideanCLM (𝕜 := ℂ) (n := ι) (wordOp H (fullWord k m t r)) ψ)) ≤ ε

/-- **BACS (2)**: for Hermitian `H_j` with `‖H_j‖ ≤ ‖H‖`, `t ≥ 0`, `0 < ε ≤ 1 ≤ mτ/25` and
`τ = ‖H‖t`, the choice `k = round[½√(log₅(mτ/ε) + 1)]` has `k ≥ 1`, and with `r` as in (8) the
sequence of `[S_{2k}(−it/r)]^r` is within `ε` of `e^{−iHt}` and
`N_exp ≤ 4m²τ e^{2√(ln 5 ln(mτ/ε))}`. -/
def Eq2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (H : Fin m → Matrix ι ι ℂ) (t ε : ℝ),
    (∀ j, (H j).IsHermitian) → (∀ j, ‖H j‖ ≤ ‖∑ j, H j‖) → 0 ≤ t → 0 < ε → ε ≤ 1 →
    1 ≤ m * (‖∑ j, H j‖ * t) / 25 →
    let τ := ‖∑ j, H j‖ * t
    let k := (round ((1 / 2 : ℝ) * √(Real.logb 5 (m * τ / ε) + 1))).toNat
    let r := steps k m τ ε
    1 ≤ k ∧
    ‖NormedSpace.exp ((-(Complex.I * (t : ℂ))) • ∑ j, H j) - wordOp H (fullWord k m t r)‖ ≤ ε ∧
    ((fullWord k m t r).length : ℝ) ≤
      4 * m ^ 2 * τ * Real.exp (2 * √(Real.log 5 * Real.log (m * τ / ε)))

/-! ## Lemma 2: the decomposition -/

/-- A classical query algorithm: an adaptive decision tree that asks addresses in `A`, receives
answers in `R` and outputs a value in `O`. -/
inductive QueryTree (A R O : Type) where
  /-- Stop with an output. -/
  | ret (o : O) : QueryTree A R O
  /-- Ask an address, and go on according to the answer. -/
  | ask (a : A) (k : R → QueryTree A R O) : QueryTree A R O

namespace QueryTree

variable {A R O : Type}

/-- The output of a tree when the black box is `f`. -/
def run (f : A → R) : QueryTree A R O → O
  | ret o => o
  | ask a k => run f (k (f a))

/-- The tree asks at most `T` queries on every path. -/
def DepthLE : QueryTree A R O → ℕ → Prop
  | ret _, _ => True
  | ask _ _, 0 => False
  | ask _ k, T + 1 => ∀ r, DepthLE (k r) T

end QueryTree

/-- The colours `(i, j, ν)` of BACS's labelling: `d` choices for `i` and for `j` and six for `ν`. -/
abbrev Colour (d : ℕ) : Type := Fin d × Fin d × Fin 6

/-- BACS's iterated logarithm `log* n ≡ min{r | log₂^{(r)} n < 2}`. -/
def logStar (n : ℕ) : ℕ :=
  sInf {r : ℕ | (Real.logb 2)^[r] (n : ℝ) < 2}

/-- The `1`-sparse matrix of BACS's black-box function `g`: row `x` has the entry `dec c` at position
`y`, where `g(x) = (y, c)`, and zeros elsewhere. -/
def rowPiece {n b : ℕ} (code : ValueCode b) (g : Qubits n → Qubits n × Qubits b) : Op n :=
  Matrix.of fun x y => if (g x).1 = y then code.dec (g x).2 else 0

/-- **BACS Lemma 2**: for `n`, `d` and a code, there are query algorithms `q c x`, one for each colour
`c` and row `x`, chosen before the black box, each asking at most `4(log* n + 5)` queries (which is
`O(log* n)` for `n ≥ 2`), such that for every Hermitian `H` with a black-box function `f` of sparsity
`d` the `m = 6d²` matrices `H_c = rowPiece (x ↦ run f (q c x))` satisfy `H = ∑_c H_c`, and each `H_c`
is Hermitian, `1`-sparse, with `‖H_c‖ ≤ ‖H‖`, and its row `x` is given by `q c x`, returned as a
pair with a valid label. -/
def Lemma2 : Prop :=
  ∀ (n d b : ℕ) (code : ValueCode b),
    Fintype.card (Colour d) = 6 * d ^ 2 ∧
    ∃ q : Colour d → Qubits n →
        QueryTree (Qubits n × Fin d) (Qubits n × Qubits b) (Qubits n × Qubits b),
      (∀ c x, (q c x).DepthLE (4 * (logStar n + 5))) ∧
      ∀ (H : Op n) (f : Qubits n → Fin d → Qubits n × Qubits b),
        H.IsHermitian → IsRowFunction code H f →
        (∑ c, rowPiece code (fun x => (q c x).run (fun a => f a.1 a.2))) = H ∧
        ∀ c, (rowPiece code (fun x => (q c x).run (fun a => f a.1 a.2))).IsHermitian ∧
          IsRowSparse 1 (rowPiece code (fun x => (q c x).run (fun a => f a.1 a.2))) ∧
          IsColSparse 1 (rowPiece code (fun x => (q c x).run (fun a => f a.1 a.2))) ∧
          ‖rowPiece code (fun x => (q c x).run (fun a => f a.1 a.2))‖ ≤ ‖H‖ ∧
          ∀ x, code.Valid ((q c x).run (fun a => f a.1 a.2)).2

/-! ## Theorem 2 -/

/-- The alphabet of quantum query algorithms: any fixed unitary (`Sum.inl`), or a symbol of one box
of item `AA`'s query model (`Sum.inr`). -/
abbrev FSym (ι : Type) (size : ι → ℕ) (acc : ι → Access) (j : ℕ) : Type :=
  {V : Op j // V ∈ unitaryGroup (Qubits j) ℂ} ⊕ Σ i : ι, BoxSym (size i) (acc i) j

/-- A quantum query algorithm on `N` qubits: a circuit over `FSym`, in time order. -/
abbrev QAlg (ι : Type) (size : ι → ℕ) (acc : ι → Access) (N : ℕ) : Type :=
  Circuit (FSym ι size acc) N

namespace QAlg

variable {ι : Type} {size : ι → ℕ} {acc : ι → Access} {N : ℕ}

/-- The operators of the symbols when box `i` is the unitary `U i`. -/
def interp (U : ∀ i, Op (size i)) : ∀ j, FSym ι size acc j → Op j
  | _, .inl V => V.1
  | _, .inr s => s.2.mat (U s.1)

/-- The operator of a query algorithm when box `i` is `U i`. -/
def eval (U : ∀ i, Op (size i)) (P : QAlg ι size acc N) : Op N :=
  Circuit.eval (interp U) P

/-- The query count: the number of instructions that call a black box, from the same list. -/
def queries (P : QAlg ι size acc N) : ℕ :=
  Circuit.count (fun _ s => s.isRight) P

end QAlg

/-- BACS's access to `U_f`: "we may perform calls to both `U_f` and `U_f†`"; no controlled calls. -/
def fAccess : Access :=
  ⟨true, false⟩

/-- **BACS Theorem 2**, (3), on the query model. There is an absolute constant `C` such that for
`n ≥ 2`, a sparsity `d` with `d ≤ 2^l` index labels, any `g` work qubits of the oracle, a value code on
`b` qubits, an order `k ≥ 1`, a time `t`, and `τ` and `ε` with `0 < ε ≤ 1 ≤ 2(6d²)5^{k−1}τ`, there is a
query algorithm `P` with `a` ancilla qubits, chosen before the oracle, with
`N_bb ≤ C (log* n) d² 5^{2k} (d²τ)^{1+1/2k}/ε^{1/2k}` calls of `U_f` and `U_f†`, such that for every
`n`-qubit Hermitian `H` with `‖H‖|t| ≤ τ`, every black-box function `f` of sparsity `d` for `H` and every
oracle `U_f` for `f`, and every state `ψ`,
`‖P(|ψ⟩|0^a⟩) − (e^{−iHt}|ψ⟩)|0^a⟩‖ ≤ ε‖ψ‖`, and for a unit `ψ` the trace distance of the two final
states is at most `ε` (BACS Problem 2). -/
def Theorem2 : Prop :=
  ∃ C : ℝ, ∀ (n d l g b : ℕ) (code : ValueCode b) (k : ℕ) (t τ ε : ℝ),
    2 ≤ n → d ≤ 2 ^ l → 1 ≤ k → 0 ≤ τ → 0 < ε → ε ≤ 1 →
    1 ≤ 2 * (6 * (d : ℝ) ^ 2) * (5 : ℝ) ^ (k - 1) * τ →
    ∃ (a : ℕ) (P : QAlg Unit (fun _ => n + l + g + (n + b)) (fun _ => fAccess) (n + a)),
      (P.queries : ℝ) ≤
        C * logStar n * (d : ℝ) ^ 2 * (5 : ℝ) ^ (2 * k) *
          ((d : ℝ) ^ 2 * τ) ^ ((1 : ℝ) + 1 / (2 * k)) / ε ^ ((1 : ℝ) / (2 * k)) ∧
      ∀ (H : Op n) (f : Qubits n → Fin d → Qubits n × Qubits b)
        (U : Op (n + l + g + (n + b))),
        H.IsHermitian → ‖H‖ * |t| ≤ τ → IsRowFunction code H f → IsRowOracle f U →
        ∀ ψ : State n,
          ‖act (P.eval fun _ => U) (tensor ψ (ket 0)) -
              tensor (act (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) ψ) (ket 0)‖ ≤
            ε * ‖ψ‖ ∧
          (‖ψ‖ = 1 →
            TRACEDIST.traceDist (DENSITY.ketbra (act (P.eval fun _ => U) (tensor ψ (ket 0))))
              (DENSITY.ketbra
                (tensor (act (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) ψ) (ket 0))) ≤ ε)

/-! ## The block `sparse` and DHM's colouring -/

/-- **The block `sparse`**: "For Hermitian `A` row access also gives column access". For Hermitian
`A` on any finite index, row sparsity is column sparsity, and a listing `pos` of the nonzero positions
of each row lists those of the column with the same number, with values `A_{y,x} = conj A_{x,y}`. -/
def RowGivesColumn : Prop :=
  ∀ (ι : Type) [Fintype ι] (s : ℕ) (A : Matrix ι ι ℂ), A.IsHermitian →
    (IsRowSparse s A ↔ IsColSparse s A) ∧
    ∀ (x y : ι), (A x y ≠ 0 ↔ A y x ≠ 0) ∧ A y x = star (A x y)

/-- **DHM Lemma 1** (the colouring): in a bipartite graph with left vertices `L`, right vertices `R`
and adjacency `adj`, let `ia a b` be the index of `b` in the list of neighbours of `a`, and `ib b a`
the index of `a` in the list of neighbours of `b`, the indices of distinct neighbours being distinct.
Then `colour(ab) = (ia a b, ib b a)`, with at most `d²` values, gives adjacent edges different colours. -/
def DHMColouring : Prop :=
  ∀ (L R : Type) (d : ℕ) (adj : L → R → Prop) (ia : L → R → Fin d) (ib : R → L → Fin d),
    (∀ a b b', adj a b → adj a b' → ia a b = ia a b' → b = b') →
    (∀ b a a', adj a b → adj a' b → ib b a = ib b a' → a = a') →
    Fintype.card (Fin d × Fin d) = d ^ 2 ∧
    (∀ a b b', adj a b → adj a b' → (ia a b, ib b a) = (ia a b', ib b' a) → b = b') ∧
    (∀ a a' b, adj a b → adj a' b → (ia a b, ib b a) = (ia a' b, ib b a') → a = a')

/-- The statement of item `HAMSIM`. -/
def Statement : Prop :=
  Lemma1 ∧ TraceDistanceBound ∧ Theorem1 ∧ Eq2 ∧ Lemma2 ∧ Theorem2 ∧ RowGivesColumn ∧ DHMColouring

end

end QCertBench.HAMSIM
