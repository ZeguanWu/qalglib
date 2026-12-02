import QCertBench.ELECWALK.Statement

/-!
# BACKTRACK: detecting a marked vertex in a tree (Montanaro Lemma 6, Algorithm 2) (statement)

Item `BACKTRACK` (`items/BACKTRACK/ITEM.md`), library block `backtrack`, the target of the family
`BACKTRACK`. This file defines and states; it proves nothing. `QCertBench.BACKTRACK.Main` states
`statement : Statement`, which step 3 proves.

## Source

A. Montanaro, *Quantum walk speedup of backtracking algorithms*, arXiv:1509.02374v2 (`Mon18`; Theory
Comput. 14, 2018): §2, pp. 7–8: the walk, **Algorithm 2** and **Lemma 6** with its proof. Theorem 1
(p. 3) is Lemma 6 together with §3, which builds `R_A`, `R_B` from `P` and `h`; §3 stays out (issue
BT-1), so Theorem 1 is covered in uses of `R_A` and `R_B`, not in evaluations of `P` and `h`.
Theorem 2 stays out (issues BT-2, BT-3). Every formula was checked against rendered pages (pp. 3, 7,
8) on 2026-11-07.

## Model (each point is a reading choice in `ITEM.md`)

* **The tree** (R1). A finite rooted tree is given by parent pointers and the distance `ℓ(x)` from the
  root (`IsRootedTree`): `ℓ(r) = 0`, and `ℓ(x) = ℓ(parent x) + 1` for `x ≠ r`; the parent of the root is
  not used. `y` is a child of `x` when `y ≠ r` and `parent y = x`. `n` and `T` are the algorithm's inputs,
  "upper bounds on the depth `n` and the number of vertices `T`": every `ℓ(x) ≤ n`, and `|V| ≤ T`.
  `n ≥ 1`, as `β/√(Tn)` must be defined.
* **The walk** (R2), as printed on p. 7. `H` has the basis `{|x⟩ : x ∈ V}`. `ψ_x` is printed with its
  normalization: `d_x` is the number of children plus one for `x ≠ r`, and the number of children for
  `r`. `A` is the set of vertices at even distance from the root, `B` the rest. `D_x = I − 2|ψ_x⟩⟨ψ_x|`
  on `H_x = span({x} ∪ children)`, the identity if `x` is marked. `R_A = ⊕_{x ∈ A} D_x` and
  `R_B = |r⟩⟨r| + ⊕_{x ∈ B} D_x`. The spaces `H_x`, `x ∈ A`, split `H`, and `ψ_x ∈ H_x`, so the direct sum
  acts as `v ↦ v − 2 ∑_{x ∈ A ∖ M} ⟨ψ_x, v⟩ ψ_x` (`reflA`); likewise `reflB`, where `|r⟩` is orthogonal to
  every `ψ_x`, `x ∈ B`. `Sanity.lean` checks both on each `H_x`.
* **The boxes** (R3). Algorithm 2's input is "Operators `R_A`, `R_B`". The marked set is unknown, so each
  is a black box of AA's query model: a unitary on `q` qubits that acts as `R_A` (or `R_B`) on the tree
  encoded by any injection `enc` (`IsReflBox`), with any action on unused codes. Theorem 4 uses the
  controlled operator, so the access is controlled only, not inverse.
* **One round** (R4) is Step 1(a)–(b): QPE (Theorem 4, item `QPE`) on `R_B R_A` with `s` estimate qubits,
  each controlled `R_B R_A` written as controlled `R_A`, then controlled `R_B` (`roundProgram`), started on
  `|0^s⟩|r⟩` (p. 7: "starts in the state `|r⟩`"). "If the eigenvalue is 1, accept" means the estimate
  register reads `0^s`, the outcome a 1-eigenvector gives with certainty.
* **Precision** (R5). "Precision `β/√(Tn)`" is Theorem 4's `2^{−s}` (p. 6: "Call `2^{−s}` the precision"):
  the least `s` with `2^{−s} ≤ β/√(Tn)` (`precisionBits`).
* **Rounds** (R6). `K = ⌈γ log(1/δ)⌉`, natural logarithm (another base changes `γ`). The rounds are
  independent runs: `K` independent outcomes, each with the law of one round (the convention of items
  `AE` and `JORDANGRAD`). Step 2 answers "marked vertex exists" when at least `3K/8` rounds accept.
* **Success** (R7). "Fails with probability at most `δ`": the answer "no marked vertex" has probability at
  most `δ` when a marked vertex exists, and the answer "marked vertex exists" has probability at most `δ`
  when none does. The root is unmarked: the printed promise ("the root is promised not to be marked").
* **The constants** (R8). "There exist universal constants `β, γ`": `∃ β γ`, then `∃ C` for the use count,
  all chosen before the data.
* **The use count** (R9). The count of the program itself, for every run: each round calls controlled
  `R_A` and controlled `R_B` `2^s − 1` times each. Algorithm 2 makes at least `2^s − 1 ≥ 1` uses in its
  one round when `δ` is close to `1`, so the printed `O(√(Tn) log(1/δ))` fails for it as `δ → 1` (issue
  BT-6). The statement gives `C√(Tn)(1 + log(1/δ))` for every `0 < δ < 1`, and the printed form
  `C√(Tn) log(1/δ)` for `δ ≤ 1/2`. Gates are not counted (Theorem 4's `O(s²)` other gates are not in
  Lemma 6).
* **The rounds' claims** (R10). The proof's two displayed claims are stated too: with a marked vertex,
  a round accepts with probability at least `1/2`, at every precision (§2.1 uses this "whether or not
  our guess for `T` is large enough"); with none, at most `1/4` at precision `β/√(Tn)`.
-/

namespace QCertBench.BACKTRACK

open scoped InnerProductSpace Classical
open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.QPE
open MeasureTheory Matrix

universe u

noncomputable section

section Tree

variable {V : Type u} [Fintype V]

/-- `Mon18` §2, p. 7: a rooted tree with root `root`, given by the parent of each vertex and the distance
`ℓ(x)` (`depth x`) of `x` from the root. -/
structure IsRootedTree (root : V) (parent : V → V) (depth : V → ℕ) : Prop where
  depth_root : depth root = 0
  depth_parent : ∀ x, x ≠ root → depth x = depth (parent x) + 1

variable (root : V) (parent : V → V) (depth : V → ℕ)

/-- The children of `x`: the vertices `y ≠ r` with parent `x` (`x → y`). -/
def children (x : V) : Finset V :=
  Finset.univ.filter fun y => y ≠ root ∧ parent y = x

/-- `d_x`, the degree of `x`: the children and the parent, for `x ≠ r`; the children, for `r`. -/
def degree (x : V) : ℕ :=
  if x = root then (children root parent x).card else (children root parent x).card + 1

/-- The basis vector `|x⟩` of `H`. -/
def bvec (x : V) : EuclideanSpace ℂ V := EuclideanSpace.single x 1

/-- `Mon18` p. 7: `|ψ_x⟩ = (|x⟩ + ∑_{x → y} |y⟩)/√d_x` for `x ≠ r`, and
`|ψ_r⟩ = (|r⟩ + √n ∑_{r → y} |y⟩)/√(1 + d_r n)`. -/
def psi (n : ℕ) (x : V) : EuclideanSpace ℂ V :=
  if x = root then
    (((Real.sqrt (1 + degree root parent root * n))⁻¹ : ℝ) : ℂ) •
      (bvec root + ((Real.sqrt n : ℝ) : ℂ) • ∑ y ∈ children root parent root, bvec y)
  else
    (((Real.sqrt (degree root parent x))⁻¹ : ℝ) : ℂ) •
      (bvec x + ∑ y ∈ children root parent x, bvec y)

/-- `A`: the vertices at even distance from the root (the root included). -/
def partA : Finset V := Finset.univ.filter fun x => Even (depth x)

/-- `R_A = ⊕_{x ∈ A} D_x`, with `D_x = I − 2|ψ_x⟩⟨ψ_x|` on `H_x` for unmarked `x` and `D_x = I` for marked
`x`: `v ↦ v − 2 ∑_{x ∈ A, x ∉ M} ⟨ψ_x, v⟩ ψ_x`. -/
def reflA (n : ℕ) (M : Finset V) (v : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  v - (2 : ℂ) • ∑ x ∈ Finset.univ.filter (fun x => Even (depth x) ∧ x ∉ M),
    ⟪psi root parent n x, v⟫_ℂ • psi root parent n x

/-- `R_B = |r⟩⟨r| + ⊕_{x ∈ B} D_x`: `v ↦ v − 2 ∑_{x ∈ B, x ∉ M} ⟨ψ_x, v⟩ ψ_x`. -/
def reflB (n : ℕ) (M : Finset V) (v : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  v - (2 : ℂ) • ∑ x ∈ Finset.univ.filter (fun x => ¬ Even (depth x) ∧ x ∉ M),
    ⟪psi root parent n x, v⟫_ℂ • psi root parent n x

variable {root parent depth}

/-- The encoding of `H` in `q` qubits: `|x⟩ ↦ |enc x⟩`. -/
def encode {q : ℕ} (enc : V ↪ Qubits q) (v : EuclideanSpace ℂ V) : State q :=
  ∑ x, v x • ket (enc x)

/-- The box `U` is the reflection `R` on the encoded space (any action on the codes not in use). -/
def IsReflBox (R : EuclideanSpace ℂ V → EuclideanSpace ℂ V) {q : ℕ} (enc : V ↪ Qubits q)
    (U : Op q) : Prop :=
  U ∈ unitaryGroup (Qubits q) ℂ ∧ ∀ v, act U (encode enc v) = encode enc (R v)

end Tree

/-! ## The program -/

/-- The two black boxes of Algorithm 2. -/
inductive Refl
  | A
  | B
  deriving DecidableEq

/-- Both boxes are on `q` qubits; a program may call them controlled, and not inverted. -/
abbrev ReflProgram (s q : ℕ) : Type :=
  Program Refl (fun _ => q) (fun _ => ⟨false, true⟩) (s + q)

/-- The boxes `R_A ↦ UA`, `R_B ↦ UB`. -/
def reflBoxes {q : ℕ} (UA UB : Op q) : Refl → Op q
  | .A => UA
  | .B => UB

/-- One controlled call of box `i`, with its control on the wire of QPE's device `j`. -/
def ctrlRefl (s q : ℕ) (i : Refl) (j : Fin s) :
    Instr (QSym Refl (fun _ => q) (fun _ => ⟨false, true⟩)) (s + q) :=
  ⟨Sum.inr ⟨i, BoxSym.ctrl rfl⟩, devWires s q j⟩

/-- One controlled walk step `R_B R_A`: controlled `R_A`, then controlled `R_B` (time order). -/
def ctrlStep (s q : ℕ) (j : Fin s) : ReflProgram s q :=
  [ctrlRefl s q .A j, ctrlRefl s q .B j]

/-- Step 1(a), one round: QPE's program on `R_B R_A` with `s` estimate qubits, its device `j` written out
as `2^j` controlled walk steps: QPE's Hadamards, the controlled powers, QPE's inverse QFT. -/
def roundProgram (s q : ℕ) : ReflProgram s q :=
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb q) (hadamards s)) ++
    (List.finRange s).flatMap (fun j : Fin s => (List.replicate (2 ^ (j : ℕ)) (ctrlStep s q j)).flatten) ++
    Program.ofCircuit
      (Circuit.mapWires (Fin.castAddEmb q) ((qftCircuit s).inverse fun _ g => g.adjoint))

/-- The probability of the estimate `y` in one round on `|0^s⟩|r⟩`, with the boxes `UA`, `UB`. -/
def roundProb {V : Type u} [Fintype V] (s q : ℕ) (enc : V ↪ Qubits q) (root : V) (UA UB : Op q)
    (y : Qubits s) : ℝ :=
  prob (measProj (Fin.castAddEmb q))
    ((roundProgram s q).run (reflBoxes UA UB) (tensor (ket 0) (encode enc (bvec root)))) y

/-- The precision `β/√(Tn)` as a number of estimate qubits: the least `s` with `2^{−s} ≤ β/√(Tn)`. -/
def precisionBits (β : ℝ) (T n : ℕ) : ℕ :=
  ⌈Real.logb 2 (Real.sqrt (T * n) / β)⌉₊

/-- `K = ⌈γ log(1/δ)⌉`. -/
def rounds (γ δ : ℝ) : ℕ := ⌈γ * Real.log (1 / δ)⌉₊

/-- Step 2: "marked vertex exists" when at least `3K/8` of the `K` rounds accept (estimate `0^s`). -/
def answersMarked {K s : ℕ} (y : Fin K → Qubits s) : Prop :=
  3 * K ≤ 8 * (Finset.univ.filter fun i => y i = 0).card

/-! ## The claims -/

/-- **The two claims on one round** (`Mon18`, proof of Lemma 6, p. 8): for every tree as in Lemma 6, every
encoding, every marked set `M` not containing the root and every pair of boxes for `M`:
1. if `M` is not empty, a round accepts with probability at least `1/2`, at every number `s` of estimate
   qubits;
2. if `M` is empty, a round at precision `β/√(Tn)` accepts with probability at most `1/4`. -/
def RoundClaims (β : ℝ) : Prop :=
  ∀ (n T : ℕ), 1 ≤ n →
  ∀ (V : Type u) [Fintype V] (root : V) (parent : V → V) (depth : V → ℕ),
    IsRootedTree root parent depth → (∀ x, depth x ≤ n) → Fintype.card V ≤ T →
    ∀ (q : ℕ) (enc : V ↪ Qubits q) (M : Finset V) (UA UB : Op q), root ∉ M →
      IsReflBox (reflA root parent depth n M) enc UA →
      IsReflBox (reflB root parent depth n M) enc UB →
      (M.Nonempty → ∀ s : ℕ, 1 / 2 ≤ roundProb s q enc root UA UB 0) ∧
      (M = ∅ → roundProb (precisionBits β T n) q enc root UA UB 0 ≤ 1 / 4)

/-- **`Mon18` Lemma 6** ("Algorithm 2 uses `R_A` and `R_B` `O(√(Tn) log(1/δ))` times. There exist universal
constants `β, γ` such that it fails with probability at most `δ`."), for the constants `β`, `γ` of
Algorithm 2 and `C` of the use count. For every `n ≥ 1`, `T`, `0 < δ < 1`, every tree of depth at most `n`
with at most `T` vertices and every encoding:
* one round calls controlled `R_A` and controlled `R_B` `2^s − 1` times each and makes no other call, and
  the `K` rounds together use each at most `C√(Tn)(1 + log(1/δ))` times, and at most `C√(Tn) log(1/δ)`
  times when `δ ≤ 1/2`;
* for every marked set `M` not containing the root and every pair of boxes for `M`, if `Y 0, …, Y (K−1)`
  are independent outcomes of a round, then the answer is wrong with probability at most `δ`. -/
def Lemma6 (β γ C : ℝ) : Prop :=
  ∀ (n T : ℕ) (δ : ℝ), 1 ≤ n → 0 < δ → δ < 1 →
  ∀ (V : Type u) [Fintype V] (root : V) (parent : V → V) (depth : V → ℕ),
    IsRootedTree root parent depth → (∀ x, depth x ≤ n) → Fintype.card V ≤ T →
    ∀ (q : ℕ) (enc : V ↪ Qubits q),
      (roundProgram (precisionBits β T n) q).calls Refl.A Call.ctrl = 2 ^ precisionBits β T n - 1 ∧
      (roundProgram (precisionBits β T n) q).calls Refl.B Call.ctrl = 2 ^ precisionBits β T n - 1 ∧
      (roundProgram (precisionBits β T n) q).queries = 2 * (2 ^ precisionBits β T n - 1) ∧
      ((rounds γ δ * (2 ^ precisionBits β T n - 1) : ℕ) : ℝ) ≤
        C * Real.sqrt (T * n) * (1 + Real.log (1 / δ)) ∧
      (δ ≤ 1 / 2 → ((rounds γ δ * (2 ^ precisionBits β T n - 1) : ℕ) : ℝ) ≤
        C * Real.sqrt (T * n) * Real.log (1 / δ)) ∧
      ∀ (M : Finset V) (UA UB : Op q), root ∉ M →
        IsReflBox (reflA root parent depth n M) enc UA →
        IsReflBox (reflB root parent depth n M) enc UB →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Y : Fin (rounds γ δ) → Ω → Qubits (precisionBits β T n)),
          (∀ i, Measurable (Y i)) → ProbabilityTheory.iIndepFun Y P →
          (∀ i y, P.real {ω | Y i ω = y} = roundProb (precisionBits β T n) q enc root UA UB y) →
          (M.Nonempty → P.real {ω | ¬ answersMarked fun i => Y i ω} ≤ δ) ∧
          (M = ∅ → P.real {ω | answersMarked fun i => Y i ω} ≤ δ)

/-- The statement of item `BACKTRACK`: universal constants `β, γ > 0` and `C`, chosen first, for which the
claims on one round and Lemma 6 hold. -/
def Statement : Prop :=
  ∃ β γ C : ℝ, 0 < β ∧ 0 < γ ∧ RoundClaims.{u} β ∧ Lemma6.{u} β γ C

end

end QCertBench.BACKTRACK
