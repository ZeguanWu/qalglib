import QAlgLib.LIUUSYN.Statement
import QAlgLib.LIUUSYN.StatementPart2

/-!
# LIUUSYN, part 3: the parameters and the refinement (statement)

Item `LIUUSYN` (`items/LIUUSYN/ITEM.md`), library block `liuusyn`. The target, Liu et al.
Theorem 4, is frozen in `Statement.lean`; part 1 froze the steps of its accuracy argument that hold
for any parameters, and part 2 the good data at one refinement level and at one correction. This
file freezes part 3: App. E1's parameter values and the two loops of Algorithm 4, which reach an
ideal product within `ε/8` of `U` with `l_* = O(n)` levels and `J = O(1 + L/n)` corrections. Part 4
(the circuit of Algorithm 4's Stage III, the budget `5ε/8`, the resources (E13) and Theorem 4) is
not stated here. This file defines and states; it proves nothing. Every definition below is part of
the frozen statement.

## Source (formulas checked on rendered pages 21–24 on 2026-12-14, restated here in our words)

Liu et al., arXiv:2610.18589v1 (registry key `arxiv:2610.18589`, library label `Liu26`).

* **(E1), p. 21.** `B = 3n + ⌈log₂(9216π²C_A log(8N))⌉`; "Since `b√D = √(Nb) ≤ N`, this choice gives
  `9216π²C_A b√D log(8N) 2^{−B} ≤ N^{−2}` with `B = O(n)`."
* **The block size, p. 21.** `L₀ = c₀N^{1/4}n^{−7/8}`, "with `c₀` small enough for the level stage
  to be nonempty when `L ≤ L₀`". If `L ≤ L₀`, `b` is "a power of two in the range
  `[1/2, 2]·N^{3/7}L^{2/7}`" and `D = N/b`; if `L > L₀`, `D` is "the least power of two at least
  `min{N, n²L²}`", `b = N/D`, and only the corrections run.
* **(E2), p. 21.** `ε_l = 2^{−l}/4`, `a₀ = 2π`, `a_l = 4ε_{l−1}` for `l ≥ 1`,
  `s_l = ⌊c_s√D a_l/(nL)⌋`; "`a_l` bounds the level's generator norm, with `a_l ≤ 8πε_l`". "When
  `L ≤ L₀`, let `l_*` be the first index with `s_{l_*} = 0`; then `1 ≤ l_* = O(n)`. When `L > L₀`, set
  `l_* = 0`, so the level loop is empty."
* **Algorithm 4, p. 23.** Stage I: `W_{−1} = I`; for `l = 0, …, l_* − 1`, the level's data and
  `W_l = e^{iφ_l}P_lᵀV_lP_lW_{l−1}` (line 17). Stage II: `W^{(0)} = W_{l_*−1}`; correction `j`
  (lines 21–28), `W^{(j)} = e^{iχ_j}(P^c_j)ᵀe^{iG̃_j}P^c_jW^{(j−1)}`, "until `ρ_j ≤ ε/8`"; lines
  22–23: "if `G_{0,j} = 0` then" … "Set `P^c_j = I`, `G̃_j = 0`, and `α_j = ρ_j = 0`." (p. 22: "Then
  the scalar phase alone gives `W^{(j)} = U`".)
* **App. E2, pp. 22–24.** "Level contraction": by induction, level `l` gives
  `‖U − W_l‖ = ‖R_{l+1} − I‖ ≤ ε_l` ("Initially `‖H₀^{(0)}‖ ≤ 2π = a₀`; for `l ≥ 1` … `< a_l`"; p. 23:
  "For sampled levels, `λ_l ≥ ε_l/4` and `s_l ≤ N`"; "The bounds `s_l = O(√D/(nL))` and
  `√D = Ω(N^{1/4})` give `s_lζ log²(8N) ≤ D/C_A²` and `s_lζ ≤ D`"). "Corrections and stopping"
  (p. 24): "If levels were used, `s_{l_*} = 0` gives `‖G_{0,1}‖ ≤ a_{l_*} < nL/(c_s√D)`; otherwise
  `‖G_{0,1}‖ ≤ 2π` and `√D ≤ √2 nL`. In both cases, the flattening bound gives `α₁ = O(n²L)`. By
  Eq. (E1), `ρ_j ≤ N^{−2}α_j`"; (E12) `α_{j+1} ≤ 32π²C_A b√D log(8N) 2^{−B}α_j ≤ N^{−2}α_j`;
  "induction gives `α_j ≤ N^{−2(j−1)}α₁` and `ρ_j ≤ N^{−2j}α₁`"; "Together with `α₁ ≤ Cn²N` and
  `L = n + log₂(1/ε)`, this gives `J = O(1 + L/n)`". "Error analysis": "The ideal-product error is at
  most `ε/8`".

## How the statement reads it (reading choices T1–T7 in `ITEM.md`)

* **Constants** (T1). `C_A ≥ 1` (any constant at least 1; the proof takes part 2's, which is
  Lemma 5's) and `c` (the `O(·)` of part 2's bounds), the paper's
  absolute constants `c₀ > 0` of `L₀` and `c_s > 0` of (E2), one constant `C` for every `O(·)` of this
  part, and `n₀` are chosen before `n`, `ε` and `U`.
* **The parameters** (T2). From `n` and `ε` alone (Algorithm 4's "Setup: From `N` and `ϵ`"), with
  `L = n + log₂(1/ε)`: the word length (E1) (`wordLength`); `D = 2^β` and `b = 2^τ`, `β + τ = n`, as
  printed for both regimes (`BlockSize`; when `L ≤ L₀`, some power of two in the range, chosen by
  the proof, not every one); `ε_l`, `a_l`,
  `s_l` (`epsL`, `aL`, `sL`); `l_*` as printed (`LevelCount`), with `1 ≤ l_*` when `L ≤ L₀` and
  `l_* ≤ Cn`.
* **One stage** (T3, `Stage`): a phase `φ`, a real `Q`, and `N_q` segments, segment `u` evolving the
  Hermitian `K_u` for the time `t_u`, with an `(α, a, 0)`-block encoding `Ub u` of `K_u`. Its update
  is part 1's `nextProd`: `W ↦ e^{iφ}QᵀVQW` with `V = ∏_u e^{it_uK_u}` (part 2's `segProd`).
  `planProd` applies a list of stages in order from `W_{−1} = I`.
* **The levels** (T4). Level `l < l_*` has part 2's data (`LevelStep`'s conclusion) at `e = ε_l`,
  `a = a_l`, `s = s_l` and `B` of (E1) (`LevelGoodStage`); a level without segments is allowed
  (`H₀ = 0` or `λ_l < ε_l/4`).
* **The corrections** (T5). `J ≤ C(1 + L/n)` corrections follow the levels (`J = 0` is allowed,
  which is weaker than Algorithm 4's loop, run at least once). Each has part 2's data
  (`CorrectionStep`'s conclusion) or no segment (for `G_{0,j} = 0` the paper takes `P^c_j = I` and the
  phase alone; the statement allows any real orthogonal `Q` with `BasisCircuits`), and its factor is
  at most `Cn²L·N^{−2j}` (`j = 0, 1, …`; the paper's `α₁ = O(n²L)` and `α_j ≤ N^{−2(j−1)}α₁`, counted
  from 1).
* **The ideal product** (T6): `‖U − W^{(J)}‖ ≤ ε/8` for the product of the `l_*` levels and the `J`
  corrections.
* **Not claimed here** (T7): the stopping test `ρ_j ≤ ε/8`, `ρ_j` and the intermediate bounds
  `‖U − W_l‖ ≤ ε_l` (used inside the proof only); the phases' values; what part 2 gives and this
  part drops: `0 < α` (each segment's `IsBlockEncoding` contains it), the unitarity of each
  intermediate product, the per-stage bounds `‖U − W′‖ ≤ e` and `≤ ρ`, and `φ = scalarPhase H`; the
  circuit, the budget `5ε/8`, the resources (E13) and Theorem 4 (part 4); the classical trials (the
  target's R1).

Auto-approved 2026-12-14 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The parameters (App. E1, p. 21) -/

/-- **(E1)** (p. 21): the word length `B = 3n + ⌈log₂(9216π²C_A log(8N))⌉`, `N = 2^n`. -/
def wordLength (CA : ℝ) (n : ℕ) : ℕ :=
  3 * n + ⌈Real.logb 2 (9216 * Real.pi ^ 2 * CA * Real.log (8 * 2 ^ n))⌉₊

/-- **`L₀ = c₀N^{1/4}n^{−7/8}`** (p. 21), `N = 2^n`. -/
def bigL0 (c0 : ℝ) (n : ℕ) : ℝ :=
  c0 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(7 : ℝ) / 8)

/-- **The block size** (p. 21), `D = 2^β`, `b = 2^τ`, `N = 2^n = Db`. If `L ≤ L₀`, `b` is a power of
two in `[1/2, 2]·N^{3/7}L^{2/7}`; if `L > L₀`, `D` is the least power of two at least
`min{N, n²L²}`. -/
def BlockSize (c0 : ℝ) (n : ℕ) (L : ℝ) (β τ : ℕ) : Prop :=
  β + τ = n ∧
    ((L ≤ bigL0 c0 n ∧
        1 / 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7) ≤ 2 ^ τ ∧
        (2 : ℝ) ^ τ ≤ 2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / 7) * L ^ ((2 : ℝ) / 7)) ∨
      (bigL0 c0 n < L ∧ min ((2 : ℝ) ^ n) ((n : ℝ) ^ 2 * L ^ 2) ≤ 2 ^ β ∧
        ∀ β' : ℕ, β' < β → (2 : ℝ) ^ β' < min ((2 : ℝ) ^ n) ((n : ℝ) ^ 2 * L ^ 2)))

/-- **The level tolerances** `ε_l = 2^{−l}/4` (p. 21). -/
def epsL (l : ℕ) : ℝ :=
  1 / (4 * 2 ^ l)

/-- **The generator-norm bounds** `a₀ = 2π` and `a_l = 4ε_{l−1}` for `l ≥ 1` (p. 21). -/
def aL : ℕ → ℝ
  | 0 => 2 * Real.pi
  | l + 1 => 4 * epsL l

/-- **(E2)** (p. 21): the piece count `s_l = ⌊c_s√D a_l/(nL)⌋`, `D = 2^β`. -/
def sL (cs : ℝ) (β n : ℕ) (L : ℝ) (l : ℕ) : ℕ :=
  ⌊cs * Real.sqrt (2 ^ β) * aL l / (n * L)⌋₊

/-- **The number of levels `l_*`** (p. 21): when `L ≤ L₀`, the first index with `s_{l_*} = 0`; when
`L > L₀`, zero. -/
def LevelCount (cs c0 : ℝ) (n : ℕ) (L : ℝ) (β lstar : ℕ) : Prop :=
  (L ≤ bigL0 c0 n → sL cs β n L lstar = 0 ∧ ∀ l : ℕ, l < lstar → sL cs β n L l ≠ 0) ∧
    (bigL0 c0 n < L → lstar = 0)

/-! ## Stages and the ideal product (Algorithm 4, p. 23) -/

/-- **One stage of Algorithm 4** on `n` qubits: a level (lines 3–17) or a correction (lines 21–28).
`N_q` segments, segment `u` evolving the Hermitian `K u` for the time `t u`; `Ub u` is the block
encoding of `K u`, with `a` ancillas and factor `α`, whose queries the compiled segment uses. -/
structure Stage (n : ℕ) where
  /-- the phase `φ_l` or `χ_j` -/
  φ : ℝ
  /-- the change of basis `P_l` or `P^c_j` -/
  Q : Matrix (Qubits n) (Qubits n) ℝ
  /-- the number of ancillas of the block encodings -/
  a : ℕ
  /-- the subnormalization factor of the block encodings -/
  α : ℝ
  /-- the number of segments -/
  Nq : ℕ
  /-- the generators of the segments -/
  K : Fin Nq → Op n
  /-- the times of the segments -/
  t : Fin Nq → ℝ
  /-- the block encodings of the generators -/
  Ub : Fin Nq → Op (a + n)

/-- The update of one stage (line 17 and (E7)): `W ↦ e^{iφ}QᵀVQW`, `V = ∏_u e^{it_uK_u}`. -/
def Stage.update {n : ℕ} (st : Stage n) (W : Op n) : Op n :=
  nextProd st.φ st.Q (segProd st.K st.t) W

/-- **The ideal product** of a list of stages, the first stage applied first, from `W_{−1} = I`. -/
def planProd {n : ℕ} (sts : List (Stage n)) : Op n :=
  sts.foldl (fun W st => st.update W) 1

/-- **The good data of a stage** (part 2): `Q` real orthogonal with exact circuits (`BasisCircuits`),
and for each segment a Hermitian generator, a nonnegative time, an exact `(α, a, 0)`-block encoding
of the generator and its four queries at most `c · bnd` T gates and ancillas each, given the
catalyst on `B + 1` qubits (`QueryCost`). -/
def StageGood (c : ℝ) (B : ℕ) (bnd : ℝ) {n : ℕ} (st : Stage n) : Prop :=
  st.Qᵀ * st.Q = 1 ∧ BasisCircuits c st.Q ∧
    ∀ u, (st.K u).IsHermitian ∧ 0 ≤ st.t u ∧
      BLOCKENC.IsBlockEncoding st.α st.a 0 (st.K u) (st.Ub u) ∧ QueryCost c bnd B (st.Ub u)

/-- **A level's data** (`LevelStep`'s conclusion at `s` and `a_l`): `a = σ + 1` with `2^σ s ≤ 9D`,
`N_q ≤ cs(n + 1)²`, each query at most `c(N√(B/s) + b²B)`, and `∑_u αt_u ≤ 36C_Aa_l√D log(8N)`. -/
def LevelGoodStage (CA c : ℝ) (n β τ B s : ℕ) (al : ℝ) (st : Stage n) : Prop :=
  StageGood c B (2 ^ n * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) st ∧
    (∃ σ : ℕ, st.a = σ + 1 ∧ (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β) ∧
    (st.Nq : ℝ) ≤ c * s * ((n : ℝ) + 1) ^ 2 ∧
    ∑ u, st.α * st.t u ≤ 36 * CA * al * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ n)

/-- **A correction's data** (`CorrectionStep`'s conclusion, or no segment, as the paper does when
`G_{0,j} = 0`; then any real orthogonal `Q` with `BasisCircuits` is allowed, the paper's `P^c_j = I`
among them): `a = β + 2` (Lemma 9 with `m = 2D`), at most one segment, for time `1`, each query at
most `c(N√B + b²B)`. -/
def CorrGoodStage (c : ℝ) (n β τ B : ℕ) (st : Stage n) : Prop :=
  StageGood c B (2 ^ n * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) st ∧
    st.a = (β + 1) + 1 ∧ st.Nq ≤ 1 ∧ ∀ u, st.t u = 1

/-! ## The statement of part 3 -/

/-- **The statement of part 3 of item `LIUUSYN`** (App. E1 "Parameters"; Algorithm 4, Stages I and
II; App. E2 "Level contraction", "Corrections and stopping" and the first clause of "Error
analysis"): with the paper's parameters, every target `U` has `l_* = O(n)` levels and
`J = O(1 + L/n)` corrections with part 2's data whose ideal product is within `ε/8` of `U`. -/
def StatementPart3 : Prop :=
  ∃ (CA c c0 cs C : ℝ) (n₀ : ℕ), 1 ≤ CA ∧ 0 < c0 ∧ 0 < cs ∧
    ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → bigL n ε ≤ 2 ^ n →
      ∃ β τ lstar : ℕ, BlockSize c0 n (bigL n ε) β τ ∧ LevelCount cs c0 n (bigL n ε) β lstar ∧
        (bigL n ε ≤ bigL0 c0 n → 1 ≤ lstar) ∧ (lstar : ℝ) ≤ C * n ∧
        ∀ U ∈ unitaryGroup (Qubits n) ℂ,
          ∃ (lv cr : ℕ → Stage n) (J : ℕ),
            (J : ℝ) ≤ C * (1 + bigL n ε / n) ∧
            (∀ l : ℕ, l < lstar →
              LevelGoodStage CA c n β τ (wordLength CA n) (sL cs β n (bigL n ε) l) (aL l) (lv l)) ∧
            (∀ j : ℕ, j < J →
              CorrGoodStage c n β τ (wordLength CA n) (cr j) ∧
                (cr j).α ≤ C * (n : ℝ) ^ 2 * bigL n ε / (((2 : ℝ) ^ n) ^ 2) ^ j) ∧
            ‖U - planProd ((List.range lstar).map lv ++ (List.range J).map cr)‖ ≤ ε / 8

end

end QAlgLib.LIUUSYN
