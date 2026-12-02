import Mathlib

/-!
# MARKOV: reversible Markov chains: spectral gap, hitting times and effective resistance (statement)

Item `MARKOV` (`items/MARKOV/ITEM.md`), library block `markov`. This file states; it proves
nothing. `QCertBench.MARKOV.Main` states `statement : Statement`, which step 3 proves.

## Sources

* **MNRS07.** F. Magniez, A. Nayak, J. Roland, M. Santha, *Search via quantum walk*, SIAM J. Comput.
  40 (2011) 142, arXiv:quant-ph/0608026v4, §1.2, pp. 2–4: the definitions, Search Algorithms 1 and
  2, and **Proposition 1**, printed for an ergodic *symmetric* chain with the uniform start. Its
  proof cites Szegedy (FOCS 2004) and Broder–Karlin (1989) for the hitting-time bound.
* **Sze04.** M. Szegedy, arXiv:quant-ph/0401053v1, **Lemma 2** with its proof (pp. 12–13): the
  bound `1 − δε/2` for the symmetric chain with the marked rows and columns removed. The step from
  it to the hitting time is a local derivation.
* **AF.** D. Aldous, J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs* (monograph
  draft, Ch. 3 of 2002), Prop. 3.21 (3.70) `E_π T_A ≤ τ₂ π(Aᶜ)/π(A)`: the hitting bound for
  *reversible* chains, which is what the library block `markov` says (issue MKV-1).
* **Bel13.** A. Belovs, *Quantum walks and electric networks*, arXiv:1302.3143v1, §2.1, p. 2:
  definitions (1), (2) and **Theorem 1**, stated without proof ("easily obtained from" Chandra
  et al. 1996, which we could not read). The readable proofs are:
  * (a) AF Cor. 3.11 and Cor. 3.40, and Levin–Peres–Wilmer, *Markov Chains and Mixing Times*, 2nd
    ed., Thm 9.10 and Prop. 10.7;
  * (b) AF Prop. 3.41, in full for a singleton `A` and as a sketch for a general `A`.

Formulas checked against the rendered PDF pages on 2026-10-31.

## Model (each point is a reading choice listed in `ITEM.md`)

* The state space is a finite type. A chain is a row-stochastic real matrix.
* `IsChain μ Y σ P`: `Y` is a trajectory on any probability space whose finite paths have the law
  `σ(x₀) ∏ P(xᵢ, xᵢ₊₁)`. `Sanity.exists_chain` builds one for all `σ` and `P`.
* `hitTime`: the first `t` with `y t ∈ M`, in `ℕ∞`; start in `M` means `0`. `expectedHit`: its
  expectation in `ℝ≥0∞`. So finiteness is a conclusion (`ENNReal.ofReal _` is finite).
* `eigGap P = 1 − lam P`, `lam P` the largest modulus of a complex eigenvalue of `P` other than
  `1` (MNRS p. 2), and `0` when there is none (`|X| = 1`). Negative eigenvalues count.
* A search algorithm is the function `searchRun` of the trajectory, read from the printed box. Its
  output and its counts of set-ups, updates and checks come from that same program.
* "High probability" is `2/3` (AGENTS.md §5; MNRS: "at least some universal constant").
* `O(·)` is written with constants chosen before everything else.
* A weighted graph is a symmetric, nonnegative, loopless `w` on a finite type with at least two
  vertices, connected through positive weights. A zero weight is the same as no edge, so a flow
  vanishes there, and `0 / 0 = 0` in `energy` is the right reading of (2).
-/

namespace QCertBench.MARKOV

open Matrix MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

section Chains

variable {X : Type u} [Fintype X] [DecidableEq X]

/-! ## Chains -/

/-- A chain is aperiodic: at every state, the return times have greatest common divisor `1`
(MNRS p. 2 names the property). -/
def IsAperiodic (P : Matrix X X ℝ) : Prop :=
  ∀ x, ∀ d : ℕ, (∀ k : ℕ, 0 < (P ^ k) x x → d ∣ k) → d = 1

/-- MNRS p. 2: "an irreducible chain is ergodic if it is also aperiodic". Irreducibility is
Mathlib's `Matrix.IsIrreducible`: every state is reachable from every state. -/
def IsErgodic (P : Matrix X X ℝ) : Prop := P.IsIrreducible ∧ IsAperiodic P

/-- `π` is a stationary distribution of `P`: a probability vector with `πP = π`. -/
structure IsStationary (π : X → ℝ) (P : Matrix X X ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ π x
  sum_eq_one : ∑ x, π x = 1
  fixed : π ᵥ* P = π

/-- MNRS p. 2, with the time-reversed chain `π_x p*_{xy} = π_y p_{yx}` and `P* = P`:
detailed balance. -/
def IsReversible (π : X → ℝ) (P : Matrix X X ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

/-- MNRS p. 2: `λ(P) = max_{λ ∈ Λ} |λ|`, with `Λ` the set of eigenvalues of `P` different from `1`.
`sSup ∅ = 0` covers a chain with no other eigenvalue. -/
def lam (P : Matrix X X ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' (spectrum ℂ (P.map (algebraMap ℝ ℂ)) \ {1}))

/-- MNRS p. 2: the eigenvalue gap `δ(P) = 1 − λ(P)`. -/
def eigGap (P : Matrix X X ℝ) : ℝ := 1 - lam P

variable {Ω : Type v} [MeasurableSpace Ω]

/-- `Y` is a trajectory of the chain `P` with initial distribution `σ`, on the probability space
`(Ω, μ)`. -/
structure IsChain (μ : Measure Ω) (Y : ℕ → Ω → X) (σ : X → ℝ) (P : Matrix X X ℝ) : Prop where
  measurable : ∀ t x, MeasurableSet {ω | Y t ω = x}
  law : ∀ (t : ℕ) (x : Fin (t + 1) → X),
    μ.real {ω | ∀ i : Fin (t + 1), Y i ω = x i} = σ (x 0) * ∏ i : Fin t, P (x i.castSucc) (x i.succ)

/-- The hitting time of `M` along the path `y`: the first `t` with `y t ∈ M`, and `⊤` if there is
none. -/
def hitTime (M : Finset X) (y : ℕ → X) : ℕ∞ := ⨅ (t : ℕ) (_ : y t ∈ M), (t : ℕ∞)

/-- Bel13 p. 2: the hitting time `H_{σ,M}`, "the expected number of steps of the random walk
required to reach a vertex in `M`", for the trajectory `Y`. -/
def expectedHit (μ : Measure Ω) (Y : ℕ → Ω → X) (M : Finset X) : ℝ≥0∞ :=
  ∫⁻ ω, (hitTime M (fun t => Y t ω) : ℝ≥0∞) ∂μ

/-! ## The search algorithms -/

/-- What one run of a search algorithm does: its output (`none` is "no marked element exists") and
its counts of the three costs of MNRS p. 3. -/
structure Run (X : Type u) where
  output : Option X
  setups : ℕ
  updates : ℕ
  checks : ℕ

/-- Step 2 of Search Algorithm 1 (MNRS p. 2) along the path `y`, with `r` rounds left and the
current state `y k`:
(a) one check; if `y k` is marked, stop and output it; (b) else simulate `t₁` steps.
With no round left, stop (step 3). -/
def searchLoop (M : Finset X) (t₁ : ℕ) (y : ℕ → X) : ℕ → ℕ → Run X
  | 0, _ => ⟨none, 0, 0, 0⟩
  | r + 1, k =>
    if y k ∈ M then ⟨some (y k), 0, 0, 1⟩
    else
      let R := searchLoop M t₁ y r (k + t₁)
      ⟨R.output, 0, R.updates + t₁, R.checks + 1⟩

/-- **Search Algorithm 1** with parameters `t₁`, `t₂` (MNRS p. 2) along the path `y`: step 1 is one
set-up, then step 2 from `y 0`. **Search Algorithm 2** with parameter `t` (MNRS p. 3) has the same
text with "one step" for "`t₁` steps", so it is `searchRun M 1 t y`. -/
def searchRun (M : Finset X) (t₁ t₂ : ℕ) (y : ℕ → X) : Run X :=
  { searchLoop M t₁ y t₂ 0 with setups := 1 }

/-- The total cost of a run in MNRS's three cost parameters. -/
def Run.cost {X : Type u} (R : Run X) (S U C : ℝ) : ℝ := S * R.setups + U * R.updates + C * R.checks

/-- MNRS p. 3: "determines if a marked element exists and finds one such element with high
probability", with one-sided error. Every output is marked, so no output appears when `M` is empty;
and when `M` is non-empty, there is an output with probability at least `2/3`. -/
def SearchCorrect (μ : Measure Ω) (M : Finset X) (R : Ω → Run X) : Prop :=
  (∀ ω z, (R ω).output = some z → z ∈ M) ∧
    (M.Nonempty → (2 / 3 : ℝ) ≤ μ.real {ω | (R ω).output.isSome})

/-- What MNRS Proposition 1 and its proof say, on one trajectory `Y`. Constants `c₁`, `c₂`, `c`,
`h`, `K` come first in the claims that use this.
1. Search Algorithm 1 is correct for every `t₁ ≥ c₁/δ`, `t₂ ≥ c₂/ε`.
2. Search Algorithm 2 is correct for every `t ≥ c/(δε)`.
3. Every run has one set-up, at most `t₁t₂` updates and at most `t₂` checks.
4. With `t₁ = ⌈c₁/δ⌉`, `t₂ = ⌈c₂/ε⌉`, every run costs at most `K(S + (1/ε)((1/δ)U + C))`.
5. With `t = ⌈c/(δε)⌉`, every run costs at most `K(S + (1/(δε))(U + C))`.
6. When `M` is non-empty, the average hitting time is at most `h/(δε)`. -/
def SearchClaims (c₁ c₂ c h K δ ε : ℝ) (μ : Measure Ω) (Y : ℕ → Ω → X) (M : Finset X) : Prop :=
  (∀ t₁ t₂ : ℕ, c₁ / δ ≤ t₁ → c₂ / ε ≤ t₂ →
    SearchCorrect μ M (fun ω => searchRun M t₁ t₂ (fun t => Y t ω))) ∧
  (∀ t : ℕ, c / (δ * ε) ≤ t →
    SearchCorrect μ M (fun ω => searchRun M 1 t (fun t => Y t ω))) ∧
  (∀ (t₁ t₂ : ℕ) (ω : Ω), (searchRun M t₁ t₂ (fun t => Y t ω)).setups = 1 ∧
    (searchRun M t₁ t₂ (fun t => Y t ω)).updates ≤ t₁ * t₂ ∧
    (searchRun M t₁ t₂ (fun t => Y t ω)).checks ≤ t₂) ∧
  (∀ (S U C : ℝ) (ω : Ω), 0 ≤ S → 0 ≤ U → 0 ≤ C →
    (searchRun M ⌈c₁ / δ⌉₊ ⌈c₂ / ε⌉₊ (fun t => Y t ω)).cost S U C
      ≤ K * (S + (1 / ε) * ((1 / δ) * U + C))) ∧
  (∀ (S U C : ℝ) (ω : Ω), 0 ≤ S → 0 ≤ U → 0 ≤ C →
    (searchRun M 1 ⌈c / (δ * ε)⌉₊ (fun t => Y t ω)).cost S U C
      ≤ K * (S + (1 / (δ * ε)) * (U + C))) ∧
  (M.Nonempty → expectedHit μ Y M ≤ ENNReal.ofReal (h / (δ * ε)))

/-- The hypotheses of the block's sentence: an ergodic reversible chain `P` with stationary
distribution `π`, gap at least `δ > 0`, and marked mass at least `ε > 0` whenever `M` is non-empty.
`ε ≤ 1` is implicit in the source: it is what makes the condition satisfiable by a non-empty `M`,
and the cost forms 4 and 5 need it when `M` is empty. -/
structure ChainHyps (P : Matrix X X ℝ) (π : X → ℝ) (δ ε : ℝ) (M : Finset X) : Prop where
  stochastic : P ∈ rowStochastic ℝ X
  ergodic : IsErgodic P
  stationary : IsStationary π P
  reversible : IsReversible π P
  δ_pos : 0 < δ
  δ_le : δ ≤ eigGap P
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  mass : M.Nonempty → ε ≤ ∑ x ∈ M, π x

/-- The hypotheses of MNRS Proposition 1 as printed: an ergodic symmetric chain with eigenvalue gap
at least `δ > 0`, and `|M|/|X| ≥ ε > 0` whenever `M` is non-empty. -/
structure SymmetricHyps (P : Matrix X X ℝ) (δ ε : ℝ) (M : Finset X) : Prop where
  stochastic : P ∈ rowStochastic ℝ X
  ergodic : IsErgodic P
  symmetric : Pᵀ = P
  δ_pos : 0 < δ
  δ_le : δ ≤ eigGap P
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  mass : M.Nonempty → ε ≤ (M.card : ℝ) / (Fintype.card X : ℝ)

end Chains

/-- **The block's first sentence** (library block `markov`; MNRS Prop. 1 for reversible chains, see
MKV-1): for an ergodic reversible chain started from `π`. -/
def ReversibleSearch : Prop :=
  ∃ c₁ c₂ c h K : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ 0 < h ∧ 0 < K ∧
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (π : X → ℝ) (δ ε : ℝ)
      (M : Finset X), ChainHyps P π δ ε M →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X),
        IsChain μ Y π P → SearchClaims c₁ c₂ c h K δ ε μ Y M

/-- **MNRS Proposition 1 as printed**: for an ergodic symmetric chain started from the uniform
distribution. -/
def Proposition1 : Prop :=
  ∃ c₁ c₂ c h K : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c ∧ 0 < h ∧ 0 < K ∧
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (δ ε : ℝ) (M : Finset X),
      SymmetricHyps P δ ε M →
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X),
        IsChain μ Y (fun _ => 1 / (Fintype.card X : ℝ)) P → SearchClaims c₁ c₂ c h K δ ε μ Y M

section Graphs

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## Weighted graphs (Bel13 §2.1) -/

/-- Bel13 p. 2: a simple undirected graph with weights `w_e ≥ 0`, with a zero weight read as no edge;
connected, which Belovs leaves implicit (MKV-3). -/
structure IsWeightedGraph (w : V → V → ℝ) : Prop where
  symm : ∀ u v, w u v = w v u
  nonneg : ∀ u v, 0 ≤ w u v
  loopless : ∀ u, w u u = 0
  connected : ∀ u v, Relation.ReflTransGen (fun a b => 0 < w a b) u v

/-- The total weight at a vertex: `∑_{uv ∈ E} w_{uv}`. -/
def deg (w : V → V → ℝ) (u : V) : ℝ := ∑ v, w u v

/-- Bel13 p. 2: the total weight `W = ∑_{e ∈ E} w_e`, each unordered edge once. -/
def totalWeight (w : V → V → ℝ) : ℝ := (∑ u, ∑ v, w u v) / 2

/-- Bel13 p. 2: the random walk moves from `u` to `v` with probability `w_{uv} / ∑_{ux ∈ E} w_{ux}`. -/
def walk (w : V → V → ℝ) : Matrix V V ℝ := fun u v => w u v / deg w u

/-- Bel13 p. 2: the stationary distribution `π_u = ∑_{uv ∈ E} w_{uv} / (2W)`. -/
def statDist (w : V → V → ℝ) (u : V) : ℝ := deg w u / (2 * totalWeight w)

/-- Bel13 p. 2: a flow on `G` from `σ` to `M`: antisymmetric, living on the edges of `G`, with
`σ_u = ∑_{uv ∈ E} p_{uv}` at each non-marked vertex (1). -/
structure IsFlow (w : V → V → ℝ) (σ : V → ℝ) (M : Finset V) (p : V → V → ℝ) : Prop where
  antisymm : ∀ u v, p u v = -p v u
  on_edges : ∀ u v, w u v = 0 → p u v = 0
  node : ∀ u, u ∉ M → σ u = ∑ v, p u v

/-- Bel13 (2): the energy `∑_{e ∈ E} p_e² / w_e`, each unordered edge once. -/
def energy (w p : V → V → ℝ) : ℝ := (∑ u, ∑ v, p u v ^ 2 / w u v) / 2

/-- Bel13 p. 2: the effective resistance `R_{σ,M}`, "the minimal energy of a flow from `σ` to `M`".
The claim `ResistanceAttained` shows that the minimum exists. -/
def effRes (w : V → V → ℝ) (σ : V → ℝ) (M : Finset V) : ℝ :=
  sInf (energy w '' {p | IsFlow w σ M p})

/-- The point distribution at `s`. -/
def pointDist (s : V) : V → ℝ := fun u => if u = s then 1 else 0

end Graphs

/-- Bel13 p. 2, first paragraph: the walk is a chain and `π` is a stationary probability distribution
("one step of the random walk leaves `π` unchanged"); it is also reversible. -/
def WalkFacts : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    walk w ∈ rowStochastic ℝ V ∧ IsStationary (statDist w) (walk w) ∧
      IsReversible (statDist w) (walk w)

/-- Bel13 p. 2: `R_{σ,M}` is a minimum, for every `σ` and every non-empty `M`. -/
def ResistanceAttained : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    ∀ (σ : V → ℝ) (M : Finset V), M.Nonempty →
      IsLeast (energy w '' {p | IsFlow w σ M p}) (effRes w σ M)

/-- Bel13 p. 2: `H_{σ,M} = ∑_u σ_u H_{u,M}`. -/
def AverageForm : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    ∀ (σ : V → ℝ) (M : Finset V), M.Nonempty → (∀ u, 0 ≤ σ u) → ∑ u, σ u = 1 →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → V),
      IsChain μ Y σ (walk w) →
    ∀ (Ω' : V → Type v) [∀ u, MeasurableSpace (Ω' u)] (μ' : ∀ u, Measure (Ω' u))
      [∀ u, IsProbabilityMeasure (μ' u)] (Y' : ∀ u, ℕ → Ω' u → V),
      (∀ u, IsChain (μ' u) (Y' u) (pointDist u) (walk w)) →
      expectedHit μ Y M = ∑ u, ENNReal.ofReal (σ u) * expectedHit (μ' u) (Y' u) M

/-- **Bel13 Theorem 1 (a).** The commute time between `s` and `t` equals `2W R_{s,t}`, where
`R_{s,t}` is the resistance of flows from the point distribution at `s` to `{t}`. -/
def Commute : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    ∀ s t : V,
    ∀ (Ω₁ : Type v) [MeasurableSpace Ω₁] (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
      (Y₁ : ℕ → Ω₁ → V), IsChain μ₁ Y₁ (pointDist s) (walk w) →
    ∀ (Ω₂ : Type v) [MeasurableSpace Ω₂] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
      (Y₂ : ℕ → Ω₂ → V), IsChain μ₂ Y₂ (pointDist t) (walk w) →
      expectedHit μ₁ Y₁ {t} + expectedHit μ₂ Y₂ {s}
        = ENNReal.ofReal (2 * totalWeight w * effRes w (pointDist s) {t})

/-- **Bel13 Theorem 1 (b).** The average hitting time `H_{π,M}` equals `2W R_{π,M}`, for non-empty
`M`. -/
def AverageHitting : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nontrivial V] (w : V → V → ℝ), IsWeightedGraph w →
    ∀ M : Finset V, M.Nonempty →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → V),
      IsChain μ Y (statDist w) (walk w) →
      expectedHit μ Y M = ENNReal.ofReal (2 * totalWeight w * effRes w (statDist w) M)

/-- The target of item `MARKOV`. -/
def Statement : Prop :=
  ReversibleSearch.{u, v} ∧ Proposition1.{u, v} ∧ WalkFacts.{u} ∧ ResistanceAttained.{u} ∧
    AverageForm.{u, v} ∧ Commute.{u, v} ∧ AverageHitting.{u, v}

end

end QCertBench.MARKOV
