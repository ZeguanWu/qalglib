import QAlgLib.LIUUSYN.StatementPart1

/-!
# LIUUSYN, part 2: one refinement level and one correction (statement)

Item `LIUUSYN` (`items/LIUUSYN/ITEM.md`), library block `liuusyn`. The target, Liu et al.
Theorem 4, is frozen in `Statement.lean`; part 1 (`StatementPart1.lean`) froze the steps of its
accuracy argument that hold for any parameters. This file freezes part 2: the good data that
Algorithm 4 finds at one refinement level and at one correction, with the bounds App. E1 and E2
prove for them. They are stated in the generality in which the printed argument proves them; the
parameter values (E1)–(E2), the loops over levels and corrections, the circuit and its count are
part 3's. This file defines and states; it proves nothing. Every definition below is part of the
frozen statement.

## Source (formulas checked on rendered pages 21–25 on 2026-12-10, restated here in our words)

Liu et al., arXiv:2610.18589v1 (registry key `arxiv:2610.18589`, library label `Liu26`).

* **App. E1, first paragraph, p. 21.** "For the pieces of Lemma 6, `sm ≤ s(2m₀ + 2) ≤ 9D` when
  `sℓ ≤ D`. So the subnormalization factors satisfy `∑_k α_k ≤ 9Dg`, and each query to the block
  encoding of a rounded piece costs `O(N√(B/s) + b²B)`, as in Corollary 1, whenever
  `b²B ≥ log(2Dm)`. The word length below satisfies this condition."
* **(E1), p. 21.** `B = 3n + ⌈log₂(9216π²C_A log(8N))⌉`; "this choice gives
  `9216π²C_A b√D log(8N) 2^{−B} ≤ N^{−2}` with `B = O(n)`". `D = N/b`, `b` and `D` powers of two.
* **"Residual data", pp. 21–22, and Algorithm 4, lines 3–17 (p. 23).** At level `l`,
  `R_l = UW_{l−1}^{−1}`, `Residual(R_l) = (H^{(l)}, φ_l, H₀^{(l)})`. "If `H₀^{(l)} = 0`, set
  `P_l = V_l = I`, `H′^{(l)} = 0`, and `λ_l = 0`." Otherwise choose a real orthogonal `P_l` and a
  split "satisfying the bounds of Lemmas 5 and 6, each with failure parameter 1/8";
  `H′^{(l)} = P_lH₀^{(l)}P_lᵀ = ∑_{k∈𝓘_l} H_k^{(l)}` (nonzero pieces, `|𝓘_l| ≤ s_l`);
  `g_l = max_{I,J}‖(H′^{(l)})_{IJ}‖`; `α_k^{(l)} = m_lg_l` with `m_l` the least power of two at least
  `m_{0,l} + 1`; `K̃_k^{(l)}` the rounded pieces of Lemma 9; Lemma 7 encodes the unrounded pieces with
  the same factors, so Lemma 8 applies to them. If `λ_l ≥ ε_l/4`: the sampling law and durations
  (E3), `τ_{l,u} = λ_l/(N_q^{(l)}‖H_{K_{l,u}}^{(l)}‖)`; the products (E4), `V_l^true` with the
  unrounded and `V_l` with the rounded pieces, "products act from right to left"; sample until both
  tests (E5) pass, `‖V_l^true − e^{iH′(l)}‖ ≤ ε_l/2` and `∑_u α_{K_{l,u}}^{(l)}τ_{l,u} ≤ 4∑_kα_k^{(l)}`
  (Lemma 8 with `ε = ε_l/2` and `p = 1/2`). If `λ_l < ε_l/4`, `V_l = I`. Then
  `W_l = e^{iφ_l}P_lᵀV_lP_lW_{l−1}` (line 17).
* **App. E2, "Level contraction", pp. 22–24.** "If `H₀^{(l)} ≠ 0` but `λ_l < ε_l/4`, setting `V_l = I`
  gives `‖V_l − e^{iH′(l)}‖ ≤ ‖H′^{(l)}‖ ≤ λ_l < ε_l/4`. For sampled levels, `λ_l ≥ ε_l/4` and
  `s_l ≤ N`, so `ζ = log(64N²) = O(n)` bounds the logarithmic factor in Lemma 6 at failure parameter
  1/8. The bounds … give `s_lζ log²(8N) ≤ D/C_A²` and `s_lζ ≤ D`, so the accepted flattening and
  splitting bounds yield `λ_l ≤ 4a_l√(s_lζ)` and `∑_kα_k^{(l)} ≤ 9C_Aa_l√D log(8N)` (E8)." "Lemma 8
  … uses `N_q^{(l)} = O(s_ln²)` segments"; "`‖K̃_k^{(l)} − H_k^{(l)}‖ ≤ 16πα_k^{(l)}b2^{−B}`"; (E9)
  `‖V_l − e^{iH′(l)}‖ ≤ ε_l/2 + 16πb2^{−B}∑_uα_{K_{l,u}}^{(l)}τ_{l,u} ≤ ε_l`, "by bounding the
  weighted-time sum by `4∑_kα_k^{(l)}` and applying Eqs. (E1) and (E8) with `a_l ≤ 8πε_l`"; with
  (E10), `‖U − W_l‖ = ‖R_{l+1} − I‖ = ‖e^{iH′(l)} − V_l‖ ≤ ε_l`.
* **Corrections, p. 22, Algorithm 4 lines 21–28, and App. E2 "Corrections and stopping", p. 24.**
  `R^{(j)} = U(W^{(j−1)})^{−1}`, `Residual(R^{(j)}) = (G_j, χ_j, G_{0,j})`. "For `G_{0,j} ≠ 0`, choose a
  real orthogonal matrix `P_j^c` satisfying the flattening bound of Lemma 5" (failure parameter
  1/4); `G′_j = P_j^cG_{0,j}(P_j^c)ᵀ`, `g_j = max_{I,J}‖(G′_j)_{IJ}‖`, bounded by
  `C_A‖G_{0,j}‖log(4N)/√D`; "Apply Lemma 9 to the full matrix `G′_j`, using word length `B` and
  `m = 2D`, to obtain a Hermitian matrix `G̃_j` and an exact block encoding of `G̃_j`";
  `α_j = 2Dg_j`, `ρ_j = ‖G̃_j − G′_j‖` (E6); `W^{(j)} = e^{iχ_j}(P_j^c)ᵀe^{iG̃_j}P_j^cW^{(j−1)}` (E7).
  "Lemmas 5 and 9 give `α_j ≤ 2C_A√D‖G_{0,j}‖log(8N)`, `ρ_j ≤ 16πα_jb2^{−B}`", and, with (E11),
  `‖U − W^{(j)}‖ = ‖e^{iG′_j} − e^{iG̃_j}‖ ≤ ρ_j`. "If `G_{0,j} = 0`, set `P_j^c = I`, `G̃_j = 0`, and
  `α_j = ρ_j = 0`. Then the scalar phase alone gives `W^{(j)} = U`."
* **Per-query cost of a correction**, pp. 21 and 25: "each query to the block encoding of a full
  rounded correction generator costs `O(N√B)`" (for `L > L₀`); "At `O(N√B + b²B)` per query".
* **Lemma 5**, p. 7 (item `LIUQDRIFT`, part 2): `P = FS_τFS_σF` is real orthogonal,
  `e^{iPHPᵀ} = Pe^{iH}Pᵀ`, Eq. (12), and "`P` and `Pᵀ` have exact Clifford+T implementations with
  `O(√N)` T gates". **Lemma 6**, p. 7, **Lemma 4**, p. 4, **Lemma 8**, p. 9 (item `LIUQDRIFT`, part 1).
  **Lemma 7**, p. 8, and **Lemma 9**, p. 10 (item `LIUSELECT`, part 2). **Lemma 1**, p. 3, and the
  proof of Lemma 5, App. B1, p. 15 (the T gates and ancillas of the sign layers).

## How the statement reads it (reading choices Q1–Q8 in `ITEM.md`)

* **Generality** (Q1). As in part 1, each step is stated for any data the printed argument allows:
  `n = β + τ` qubits, `D = 2^β`, `b = 2^τ`, `N = 2^n`; any word length `B ≥ 3n + 3` that satisfies
  (E1)'s inequality (for the level); any tolerance `e ∈ (0, 1/4]` (the `ε_l = 2^{−l}/4`) and norm bound
  `a ≤ 8πe` with `‖H₀‖ ≤ a`; any piece count `s ≥ 1` with `s ≤ N`, `sζ log²(8N) ≤ D/C_A²` and
  `sζ ≤ D`. `B ≥ 3n + 3` is what (E1) gives when `C_A ≥ 1`; it covers Lemma 9's `B ≥ log₂(2b) + 2`
  and the condition `b²B ≥ log(2Dm)` of the first paragraph.
* **Good data exist** (Q2, the target's R8). Each test of Algorithm 4 passes with positive
  probability; the statement asserts that data passing all of them exist. Probabilities are not
  restated.
* **Constants** (Q3). One constant `C_A ≥ 1` (Lemma 5's, Eq. (12), at failure parameters 1/8 and
  1/4; any larger constant also satisfies Eq. (12)) and one constant `c` for the `O(·)` of
  `N_q = O(sn²)`, of the per-query cost and of Lemma 5's circuits, both chosen first.
* **The change of basis** (Q4) is a real orthogonal `Q` (`realOp Q` is the complex matrix) such that
  `realOp Q` and its transpose have exact Clifford+T implementations with clean ancillas (item
  `CTMODEL`'s `HasExactImpl`), each with at most `c√N` T gates and at most `c√N` ancillas. The T
  gates are Lemma 5's last sentence. The ancillas come from the proof of Lemma 5 (App. B1, p. 15:
  "the two sign layers cost `O(√N)` T gates by Lemma 1, for either `P` or `Pᵀ`") with Lemma 1 (p. 3:
  `S_σ` "has an exact implementation with `O(2^{m/2})` T gates and ancillas"; item `BOOLORCL`).
* **The level's product** (Q5) is listed segment by segment: segment `u` evolves the rounded
  generator `K_u = K̃_{K_{l,u}}` (Hermitian) for the duration `t_u = τ_{l,u} ≥ 0` of (E3);
  `segProd K t = ∏_u e^{it_uK_u}`, segment `0` acting first (item `LIUQDRIFT`'s `orderedProd`). All
  pieces of a level share `α = m g` and `m = 2^σ`; each `K_u` has Lemma 9's exact
  `(α, σ + 1, 0)`-block encoding, whose four queries (`U`, `U†` and their singly controlled versions)
  are implemented exactly given the catalyst (`QueryCost`). A level with `H₀ = 0` or `λ < e/4` has no
  segment (`V = I`).
* **The level's bounds** (Q6): `ms ≤ 9D`; `N_q ≤ cs(n + 1)²` ("`N_q^{(l)} = O(s_ln²)`"); per query at
  most `c(N√(B/s) + b²B)` T gates and ancillas; the weighted time `∑_u αt_u ≤ 36C_Aa√D log(8N)`
  ((E5)'s second test with (E8)); the next ideal product `W′ = e^{iφ}QᵀVQW` (`nextProd`) is unitary
  and `‖U − W′‖ ≤ e` ((E9), (E10)). The phase is `φ = scalarPhase H` (part 1).
* **One correction** (Q7), for `G₀ ≠ 0`: `Q` as in Q4; Lemma 9's `G̃` with `m = 2D`, so `σ = β + 1`
  and `β + 2` ancillas in the encoding; `0 < α ≤ 2C_A√D‖G₀‖log(8N)`, `ρ = ‖G̃ − QG₀Qᵀ‖ ≤ 16παb2^{−B}`,
  per query at most `c(N√B + b²B)` T gates and ancillas, `W′ = e^{iχ}Qᵀe^{iG̃}QW` unitary and
  `‖U − W′‖ ≤ ρ`. The case `G₀ = 0` (`W′ = e^{iχ}W = U`) is part 1's `ResidualData` and is not
  restated.
* **Not claimed here** (Q8): the values (E1)–(E2) and `l_*`; the loops; the termination (E12) and
  `J = O(1 + L/n)`, which follow from this step and part 1's `ResidualData` (part 3); the classical
  trials ("Classical trials", p. 24, excluded by the target's R1).

Auto-approved 2026-12-10 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **`ζ = log(64N²)`** (App. E2, p. 23), `N = 2^n`. -/
def zeta (n : ℕ) : ℝ :=
  Real.log (64 * ((2 : ℝ) ^ n) ^ 2)

/-- **The four queries of a block encoding** (Definition 2, p. 3: `U`, `U†` and the singly
controlled versions of both) are each implemented exactly given the catalyst `|Ψ⟩` on `B + 1`
qubits with at most `c · bnd` T gates and ancillas (item `LIUSELECT`'s `CostExactOp`, the form of
Lemma 9). -/
def QueryCost (c bnd : ℝ) {k : ℕ} (B : ℕ) (U : Op k) : Prop :=
  LIUSELECT.CostExactOp c bnd B U ∧ LIUSELECT.CostExactOp c bnd B Uᴴ ∧
    LIUSELECT.CostExactOp c bnd B (controlled U) ∧ LIUSELECT.CostExactOp c bnd B (controlled Uᴴ)

/-- **The change of basis has exact circuits** (Lemma 5, last sentence, p. 7): `realOp Q` and its
transpose each have an exact Clifford+T implementation with clean ancillas, with at most `c√N` T
gates and at most `c√N` ancillas, `N = 2^n`. -/
def BasisCircuits (c : ℝ) {n : ℕ} (Q : Matrix (Qubits n) (Qubits n) ℝ) : Prop :=
  (∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧ (m : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧
      HasExactImpl (realOp Q) ℓ m) ∧
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧ (m : ℝ) ≤ c * Real.sqrt (2 ^ n) ∧
      HasExactImpl (realOp Q)ᵀ ℓ m

/-- **The level's product** `V = ∏_u e^{it_uK_u}` (E4), segment `0` acting first. -/
def segProd {n Nq : ℕ} (K : Fin Nq → Op n) (t : Fin Nq → ℝ) : Op n :=
  LIUQDRIFT.orderedProd (fun u => QDRIFT.expI (K u) (t u)) id

/-- **One refinement level** (App. E1, pp. 21–22; Algorithm 4, lines 3–17, p. 23; App. E2 "Level
contraction", pp. 22–24). Let `n = β + τ`, `D = 2^β`, `b = 2^τ`, `N = 2^n`, let `U` and `W` be
unitary, and let `H` be a principal Hermitian logarithm of the residual `UW†` with
`‖H₀‖ ≤ a ≤ 8πe`, `0 < e ≤ 1/4` (`H₀ = H − φI`, `φ = tr H/N`). Let the piece count `s` satisfy
`1 ≤ s ≤ N`, `sζ log²(8N) ≤ D/C_A²` and `sζ ≤ D`, and the word length `B` satisfy `B ≥ 3n + 3` and
(E1)'s inequality `9216π²C_A b√D log(8N) 2^{−B} ≤ N^{−2}`. Then there are a real orthogonal `Q` with
exact circuits (Lemma 5), a power of two `2^σ` with `2^σ s ≤ 9D`, a factor `α > 0`, at most
`cs(n + 1)²` segments, and for each segment `u` a Hermitian generator `K_u` with Lemma 9's exact
`(α, σ + 1, 0)`-block encoding (each query at most `c(N√(B/s) + b²B)` T gates and ancillas) and a
duration `t_u ≥ 0`, such that `∑_u αt_u ≤ 36C_Aa√D log(8N)` and the next ideal product
`W′ = e^{iφ}QᵀVQW`, `V = ∏_u e^{it_uK_u}`, is unitary with `‖U − W′‖ ≤ e`. -/
def LevelStep (CA c : ℝ) : Prop :=
  ∀ (β τ B s : ℕ) (U W H : Op (β + τ)) (a e : ℝ),
    U ∈ unitaryGroup (Qubits (β + τ)) ℂ → W ∈ unitaryGroup (Qubits (β + τ)) ℂ →
    H.IsHermitian → PrincipalRange H → QDRIFT.expI H 1 = U * Wᴴ →
    ‖traceless H‖ ≤ a → 0 < e → e ≤ 1 / 4 → a ≤ 8 * Real.pi * e →
    1 ≤ s → (s : ℝ) ≤ 2 ^ (β + τ) →
    (s : ℝ) * zeta (β + τ) * Real.log (8 * 2 ^ (β + τ)) ^ 2 ≤ 2 ^ β / CA ^ 2 →
    (s : ℝ) * zeta (β + τ) ≤ 2 ^ β →
    3 * (β + τ) + 3 ≤ B →
    9216 * Real.pi ^ 2 * CA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) / 2 ^ B ≤
      1 / ((2 : ℝ) ^ (β + τ)) ^ 2 →
    ∃ (Q : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ) (σ Nq : ℕ) (α : ℝ)
      (K : Fin Nq → Op (β + τ)) (t : Fin Nq → ℝ) (Ub : Fin Nq → Op ((σ + 1) + (β + τ))),
      Qᵀ * Q = 1 ∧ BasisCircuits c Q ∧
      0 < α ∧ (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β ∧
      (Nq : ℝ) ≤ c * s * (((β + τ : ℕ) : ℝ) + 1) ^ 2 ∧
      (∀ u, (K u).IsHermitian ∧ 0 ≤ t u ∧ BLOCKENC.IsBlockEncoding α (σ + 1) 0 (K u) (Ub u) ∧
        QueryCost c (2 ^ (β + τ) * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) B (Ub u)) ∧
      ∑ u, α * t u ≤ 36 * CA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) ∧
      nextProd (scalarPhase H) Q (segProd K t) W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧
      ‖U - nextProd (scalarPhase H) Q (segProd K t) W‖ ≤ e

/-- **One correction** (p. 22, (E6)–(E7); Algorithm 4, lines 21–28, p. 23; App. E2 "Corrections and
stopping", p. 24). Let `n = β + τ`, `D = 2^β`, `b = 2^τ`, `N = 2^n`, let `U` and `W` be unitary, let
`G` be a principal Hermitian logarithm of the residual `UW†` with `G₀ = G − χI ≠ 0`
(`χ = tr G/N`), and let `B ≥ 3n + 3`. Then there are a real orthogonal `Q` with exact circuits
(Lemma 5), a factor `0 < α ≤ 2C_A√D‖G₀‖log(8N)`, and a Hermitian `G̃` with Lemma 9's exact
`(α, β + 2, 0)`-block encoding (`m = 2D`; each query at most `c(N√B + b²B)` T gates and ancillas)
such that `ρ = ‖G̃ − QG₀Qᵀ‖ ≤ 16παb2^{−B}` and the next ideal product `W′ = e^{iχ}Qᵀe^{iG̃}QW` is
unitary with `‖U − W′‖ ≤ ρ`. -/
def CorrectionStep (CA c : ℝ) : Prop :=
  ∀ (β τ B : ℕ) (U W G : Op (β + τ)),
    U ∈ unitaryGroup (Qubits (β + τ)) ℂ → W ∈ unitaryGroup (Qubits (β + τ)) ℂ →
    G.IsHermitian → PrincipalRange G → QDRIFT.expI G 1 = U * Wᴴ → traceless G ≠ 0 →
    3 * (β + τ) + 3 ≤ B →
    ∃ (Q : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ) (α : ℝ) (Gt : Op (β + τ))
      (Ub : Op (((β + 1) + 1) + (β + τ))),
      Qᵀ * Q = 1 ∧ BasisCircuits c Q ∧
      0 < α ∧ α ≤ 2 * CA * Real.sqrt (2 ^ β) * ‖traceless G‖ * Real.log (8 * 2 ^ (β + τ)) ∧
      Gt.IsHermitian ∧ BLOCKENC.IsBlockEncoding α ((β + 1) + 1) 0 Gt Ub ∧
      QueryCost c (2 ^ (β + τ) * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) B Ub ∧
      ‖Gt - realOp Q * traceless G * (realOp Q)ᵀ‖ ≤ 16 * Real.pi * α * 2 ^ τ / 2 ^ B ∧
      nextProd (scalarPhase G) Q (QDRIFT.expI Gt 1) W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧
      ‖U - nextProd (scalarPhase G) Q (QDRIFT.expI Gt 1) W‖ ≤
        ‖Gt - realOp Q * traceless G * (realOp Q)ᵀ‖

/-- **The statement of part 2 of item `LIUUSYN`**: one constant `C_A ≥ 1` (Lemma 5's) and one
constant `c` such that every refinement level and every correction has good data. -/
def StatementPart2 : Prop :=
  ∃ CA c : ℝ, 1 ≤ CA ∧ LevelStep CA c ∧ CorrectionStep CA c

end

end QAlgLib.LIUUSYN
