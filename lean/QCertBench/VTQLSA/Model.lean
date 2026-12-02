import QCertBench.MATPOWER.Main
import QCertBench.GAPPEDPE.Model
import QCertBench.VTAAPORT.Statement
import QCertBench.HAMSIM.Theorem2

/-!
# VTQLSA: the variable-time linear-systems algorithm of CGJ Theorem 30 (definitions)

Item `VTQLSA` (`items/VTQLSA/ITEM.md`), library block `vtqlsa`. This file only defines; it states and proves
nothing. `QCertBench.VTQLSA.Statement` states the item's claims, which are cost lines only (scope option A).

## Source

S. Chakraborty, A. Gilyén, S. Jeffery, arXiv:1804.01973**v2** (`CGJ`), §4.3, checked on rendered pages 32–37
(600 dpi crops of pp. 32, 33, 36, 37):
* p. 33, **Corollary 29** (the inversion `W(λ, ε)`) and its proof (Lemma 9 at `c = 1`, `κ = λ⁻¹`; a flip of `F`
  controlled on `Q` in `|0⟩`; a rotation of `F` controlled on `Q` in `|0⟩` that replaces `λ/2` by `α_max⁻¹`);
* p. 34, the **variable-time algorithm** `A = A_m ⋯ A_1` with `m = ⌈log₂ κ⌉ + 1`, `ε′ = ε/(m α_max)`, the registers
  `C`, `I`, `F`, `P`, `Q`, the stages `A_j` (GPE of Lemma 28 on `e^{iA}` with precision `2^{-j}` and accuracy `ε′`
  writing into `C_j`, then `W(2^{-j}, ε′)` controlled on `C_j`), the stages `A′_j` (with `W′`, a flip of `F`), and
  **Theorem 30**;
* pp. 35–36, the cost lines: GPE with precision `2^{-j}` and error `ε′`, `W(2^{-j}, ε′)` by (12), `A_j`, `t_j` and
  `T_max` (14).

CGJ refer to CKS (arXiv:1511.02306v2) §5 for details; CKS (113) is the source of the simulation precision (R6).

## The construction (each point is a reading choice listed in `ITEM.md`)

* **Model.** Programs are item MATPOWER's `Alg`: algorithms calling the `(α, a, δ)`-block-encoding `U` (a unitary on
  `a + s` qubits, the ancilla first), with its inverse and controls, chosen before `U`; `Alg.uses` counts the uses of
  `U` from the same term. Fixed unitaries are free: gate counts and the `+ a` of CGJ's costs are not claimed.
* **Sub-algorithms.** `e^{iH}` is the algorithm that MATPOWER's proved **Theorem 7** gives at time `1` and precision
  `η` (`simAlg`); the block-encoding of `H^{-1}` in Corollary 29's proof is the algorithm that MATPOWER's proved
  **Lemma 9** gives at `c = 1`, `κ = λ⁻¹` (`invPair`). Both are chosen (`Classical.choose`) from MATPOWER's
  `statement`, so they are fixed before `H` and `U`, as there.
* **GPE** is item GAPPEDPE's `gpeProgram` (CKS Lemma 22 = CGJ Lemma 28) with its controlled-`U` calls served by the
  controlled simulation (`ofUProgram`); its system register is the simulation's `a + 3` ancillas and `I`.
* **Corollary 29's `W(λ, ε)`** (`corW`): Lemma 9's algorithm on `Q ⊗ I`, then `X` on `F` controlled on `Q` in
  `|0⟩`, then `R_y(θ)` on `F` controlled on `Q` in `|0⟩` with `|1⟩_F ↦ (2/(λα_max))|1⟩_F + √(1 − 4/(λα_max)²)|0⟩_F`.
* **Registers.** One stage acts on `C_j`, `F` and the work register `W = Q ⊗ P_1 ⊗ ⋯ ⊗ P_m ⊗ I`, in this wire order:
  `Q` has as many qubits as the largest Lemma 9 ancilla count over the stages, each `P_j` as many as the largest GPE
  register over the stages (estimate qubits and the simulation's `a + 3` ancillas), `I` has `s`.
* **Stages.** Stage `j : Fin m` is CGJ's `A_{j+1}` (precision `2^{-(j+1)}`), as in item VTAAPORT. Its local
  operator on `C_j ⊗ F ⊗ W` is GPE into `C_j`, then `W(2^{-(j+1)}, ε′)` controlled on `C_j`; the control on the
  earlier clocks being `|0⟩` is VTAAPORT's `stageOp`. `A′_j` has `X` on `F` controlled on `C_j` in place of `W`.
* **The bridge to VTAAPORT** (`vtaaOracle`, `vtaaTimes`): the local operators reindexed to VTAAPORT's
  `LocalIdx W = Fin 2 × Fin 2 × W`; the preparation `B` of `|ψ⟩` on `I` is applied first inside stage `0`, because
  VTAAPORT's runs start in `|0⟩`; `t_j` is `T_U` times the uses of `U` by stages `0, …, j` plus `T_ψ`.
-/

namespace QCertBench.VTQLSA

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## Parameters (CGJ p. 34) -/

/-- `m = ⌈log₂ κ⌉ + 1`, the number of stages. -/
def numStages (κ : ℝ) : ℕ :=
  ⌈Real.logb 2 κ⌉₊ + 1

/-- `α_max = 2^{m+1}`: CGJ leave `α_max` free with `α_max = O(κ)` and `λα_max ≥ 2` (p. 33, footnote 19); this is
the smallest power of two with `2^{-k} α_max ≥ 2` at every stage `k ≤ m` (R5). -/
def alphaMax (κ : ℝ) : ℝ :=
  2 ^ (numStages κ + 1)

/-- `ε′ = ε/(m α_max)`. -/
def epsPrime (κ ε : ℝ) : ℝ :=
  ε / (numStages κ * alphaMax κ)

/-- The precision `2^{-k}` of CGJ's stage `k` (`k ≥ 1`). -/
def prec (k : ℕ) : ℝ :=
  1 / 2 ^ k

/-- The number of controlled-`U` calls of item GAPPEDPE's `gpeProgram φ ε` (its `queries`). -/
def gpeCalls (φ ε : ℝ) : ℕ :=
  GAPPEDPE.reps ε * (2 ^ GAPPEDPE.estBits φ - 1)

/-- The precision of each simulation of `e^{iH}` inside GPE at stage `k`: `ε′` divided by the number of calls
(CKS (113), R6). -/
def simPrec (κ ε : ℝ) (k : ℕ) : ℝ :=
  epsPrime κ ε / gpeCalls (prec k) (epsPrime κ ε)

/-! ## The algorithms of MATPOWER's Theorem 7 and Lemma 9 -/

/-- **`e^{iH}` with precision `η`**: the algorithm of MATPOWER's Theorem 7 at time `t = 1`, on `(a + 3) + s` qubits
(ancillas first), chosen from MATPOWER's `statement`. (Outside `0 < α`, `0 < η < 1` it is the identity; the stages
never use that case.) -/
def simAlg (a s : ℕ) (α η : ℝ) : MATPOWER.Alg (a + s) ((a + 3) + s) :=
  if h : 0 < α ∧ 0 < η ∧ η < 1 then
    (MATPOWER.statement.2.1.choose_spec.2 a s α 1 η h.1 h.2.1 h.2.2).choose
  else
    .free 1 (one_mem _)

/-- **A block-encoding of `H^{-1}`**: the ancilla count `b` and the algorithm of MATPOWER's Lemma 9 at `c = 1`, on
`b + s` qubits, chosen from MATPOWER's `statement`. (Outside `2 ≤ κ`, `0 < α`, `0 < ε < 1` it is the identity on
`s` qubits; the stages never use that case.) -/
def invPair (a s : ℕ) (κ α ε : ℝ) : Σ b : ℕ, MATPOWER.Alg (a + s) (b + s) :=
  if h : 2 ≤ κ ∧ 0 < α ∧ 0 < ε ∧ ε < 1 then
    ⟨(MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.2.2 a s 1 κ α ε one_pos h.1 h.2.1 h.2.2.1
        h.2.2.2).choose,
      (MATPOWER.statement.2.2.2.2.2.1.choose_spec.choose_spec.2.2 a s 1 κ α ε one_pos h.1 h.2.1 h.2.2.1
        h.2.2.2).choose_spec.choose⟩
  else
    ⟨0, .free 1 (one_mem _)⟩

/-! ## Fixed unitaries and GAPPEDPE's programs as algorithms -/

/-- A circuit of item CIRCUIT's gates as a fixed (free) unitary. -/
def circAlg {k n : ℕ} (c : Circuit Gate n) : MATPOWER.Alg k n :=
  .free (Circuit.eval (fun _ g => Gate.mat g) c)
    (Circuit.eval_mem_unitaryGroup (fun _ g => Gate.mat g)
      (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) c)

/-- A symbol of GAPPEDPE's programs (a gate, or a call of the box with GAPPEDPE's access), the box implemented by
`G`. -/
def ofQSym {k q : ℕ} (G : MATPOWER.Alg k q) {j : ℕ} :
    QSym Unit (fun _ => q) GAPPEDPE.uAccess j → MATPOWER.Alg k j
  | .inl g => .free g.mat (gate_mat_mem_unitaryGroup_and_adjoint g).1
  | .inr b => MATPOWER.Alg.ofBox G b.2

/-- **A program of item GAPPEDPE with its box implemented by `G`**: each instruction in time order. -/
def ofUProgram {k q : ℕ} (G : MATPOWER.Alg k q) {N : ℕ} : GAPPEDPE.UProgram q N → MATPOWER.Alg k N
  | [] => .free 1 (one_mem _)
  | i :: P => .seq (.place (ofQSym G i.gate) i.wires) (ofUProgram G P)

/-! ## Corollary 29: `W(λ, ε)` on `F ⊗ Q ⊗ I` -/

/-- A one-qubit gate with `b` controls, as a gate symbol of arity `b + 1` (`mctl_arity`); the target is the last
wire. -/
def mctl (g : Gate 1) : ℕ → Σ k, Gate k
  | 0 => ⟨1, g⟩
  | b + 1 => ⟨1 + (mctl g b).1, Gate.ctrl (mctl g b).2⟩

theorem mctl_arity (g : Gate 1) : ∀ b : ℕ, (mctl g b).1 = b + 1
  | 0 => rfl
  | b + 1 => by
    show 1 + (mctl g b).1 = b + 1 + 1
    rw [mctl_arity g b, Nat.add_comm]

/-- The `i`-th qubit of `Q` in `F ⊗ Q ⊗ I` (`F` is wire `0`). -/
def qWire (b s : ℕ) (i : Fin b) : Fin (1 + (b + s)) :=
  ⟨1 + i.val, by omega⟩

/-- The wires of `mctl g b` in `F ⊗ Q ⊗ I`: the controls on `Q`, the target on `F`. -/
def fqWires (b s : ℕ) : Fin (b + 1) ↪ Fin (1 + (b + s)) where
  toFun i := if h : i.val < b then ⟨1 + i.val, by omega⟩ else ⟨0, by omega⟩
  inj' i j hij := by
    simp only at hij
    split_ifs at hij with h1 h2 h2 <;> simp only [Fin.mk.injEq] at hij <;> apply Fin.ext <;> omega

/-- The one-qubit gate `g` on `F`, controlled on `Q` being `|0⟩`: `X` on every qubit of `Q`, `g` with the qubits of
`Q` as controls, `X` on every qubit of `Q`. -/
def onZeroQ (g : Gate 1) (b s : ℕ) : Circuit Gate (1 + (b + s)) :=
  ((List.finRange b).map fun i => ⟨Gate.X, AA.wire (qWire b s i)⟩) ++
    [⟨(mctl g b).2, (finCongr (mctl_arity g b)).toEmbedding.trans (fqWires b s)⟩] ++
      ((List.finRange b).map fun i => ⟨Gate.X, AA.wire (qWire b s i)⟩)

/-- The angle of the rotation of Corollary 29's proof: `R_y(θ)|1⟩ = (2/(λα_max))|1⟩ + √(1 − (2/(λα_max))²)|0⟩` for
`θ = −2 arccos(2/(λα_max))` (item CIRCUIT's `R_y(θ)|1⟩ = −sin(θ/2)|0⟩ + cos(θ/2)|1⟩`). -/
def rotAngle (αmax lam : ℝ) : ℝ :=
  -2 * Real.arccos (2 / (lam * αmax))

/-- **CGJ Corollary 29's `W(λ, ε)`** on `1 + (b + s)` qubits (`F`, `Q`, `I`), with `b` Lemma 9's ancilla count:
Lemma 9's algorithm at `κ = λ⁻¹` and precision `ε` on `Q ⊗ I`, then `X` on `F` controlled on `Q` in `|0⟩`, then the
rotation of `F` controlled on `Q` in `|0⟩`. -/
def corW (a s : ℕ) (α αmax lam ε : ℝ) : Σ b : ℕ, MATPOWER.Alg (a + s) (1 + (b + s)) :=
  ⟨(invPair a s lam⁻¹ α ε).1,
    .seq
      (.seq (.place (invPair a s lam⁻¹ α ε).2 (Fin.natAddEmb 1))
        (circAlg (onZeroQ Gate.X (invPair a s lam⁻¹ α ε).1 s)))
      (circAlg (onZeroQ (Gate.Ry (rotAngle αmax lam)) (invPair a s lam⁻¹ α ε).1 s))⟩

/-! ## GPE on `e^{iH}` -/

/-- **GPE with precision `2^{-k}` and accuracy `ε′` on `e^{iH}`**: GAPPEDPE's `gpeProgram` on the system of
`(a + 3) + s` qubits, each controlled-`U` call served by the controlled simulation `simAlg` at precision
`simPrec κ ε k`. Wires: the output qubit, the estimate qubits, the simulation's ancillas, `I`. -/
def gpeAlg (a s : ℕ) (κ α ε : ℝ) (k : ℕ) :
    MATPOWER.Alg (a + s)
      (1 + (GAPPEDPE.reps (epsPrime κ ε) * GAPPEDPE.estBits (prec k) + ((a + 3) + s))) :=
  ofUProgram (simAlg a s α (simPrec κ ε k)) (GAPPEDPE.gpeProgram (prec k) (epsPrime κ ε) ((a + 3) + s))

/-! ## Registers -/

section Layout

variable (a s : ℕ) (κ α ε : ℝ)

/-- The size of `P_k`: GPE's estimate qubits at stage `k` and the simulation's `a + 3` ancillas. -/
def pLen (k : ℕ) : ℕ :=
  GAPPEDPE.reps (epsPrime κ ε) * GAPPEDPE.estBits (prec k) + (a + 3)

/-- The size of each block `P_j` of the work register: the largest `pLen` over the stages. -/
def pMax : ℕ :=
  Finset.univ.sup fun j : Fin (numStages κ) => pLen a κ ε (j.val + 1)

/-- Corollary 29's `W(2^{-k}, ε′)` at stage `k`. -/
def stageW (k : ℕ) : Σ b : ℕ, MATPOWER.Alg (a + s) (1 + (b + s)) :=
  corW a s α (alphaMax κ) (prec k) (epsPrime κ ε)

/-- The size of `Q`: the largest Lemma 9 ancilla count over the stages. -/
def qLen : ℕ :=
  Finset.univ.sup fun j : Fin (numStages κ) => (stageW a s κ α ε (j.val + 1)).1

/-- The size of the work register `W = Q ⊗ P_1 ⊗ ⋯ ⊗ P_m ⊗ I`. -/
def workLen : ℕ :=
  qLen a s κ α ε + (numStages κ * pMax a κ ε + s)

end Layout

/-- The wires `o, o + 1, …, o + k − 1` of `n`. -/
def seg (o k n : ℕ) (h : o + k ≤ n) : Fin k ↪ Fin n where
  toFun i := ⟨o + i.val, by omega⟩
  inj' i j hij := by
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (by omega)

/-- Two blocks: `k₁` wires from `o₁`, then `k₂` wires from `o₂`. -/
def blocks2 (k₁ k₂ o₁ o₂ n : ℕ) (h₁ : o₁ + k₁ ≤ o₂) (h₂ : o₂ + k₂ ≤ n) : Fin (k₁ + k₂) ↪ Fin n where
  toFun i := if h : i.val < k₁ then ⟨o₁ + i.val, by omega⟩ else ⟨o₂ + (i.val - k₁), by omega⟩
  inj' i j hij := by
    simp only at hij
    split_ifs at hij with h1 h2 h2 <;> simp only [Fin.mk.injEq] at hij <;> apply Fin.ext <;> omega

/-- Three blocks: `k₁` wires from `o₁`, `k₂` from `o₂`, `k₃` from `o₃`. -/
def blocks3 (k₁ k₂ k₃ o₁ o₂ o₃ n : ℕ) (h₁ : o₁ + k₁ ≤ o₂) (h₂ : o₂ + k₂ ≤ o₃) (h₃ : o₃ + k₃ ≤ n) :
    Fin (k₁ + (k₂ + k₃)) ↪ Fin n where
  toFun i :=
    if h : i.val < k₁ then ⟨o₁ + i.val, by omega⟩
    else if h' : i.val < k₁ + k₂ then ⟨o₂ + (i.val - k₁), by omega⟩
    else ⟨o₃ + (i.val - k₁ - k₂), by omega⟩
  inj' i j hij := by
    simp only at hij
    split_ifs at hij <;> simp only [Fin.mk.injEq] at hij <;> apply Fin.ext <;> omega

/-- `j p + k ≤ m p` for `j < m` and `k ≤ p` (the block `P_{j+1}` ends inside `P`). -/
theorem block_le {j m p k : ℕ} (hj : j < m) (hk : k ≤ p) : j * p + k ≤ m * p := by
  have h1 : (j + 1) * p ≤ m * p := Nat.mul_le_mul_right p hj
  rw [Nat.succ_mul] at h1
  omega

section Stages

variable (a s : ℕ) (κ α ε : ℝ)

theorem pLen_le (j : Fin (numStages κ)) : pLen a κ ε (j.val + 1) ≤ pMax a κ ε :=
  Finset.le_sup (f := fun j : Fin (numStages κ) => pLen a κ ε (j.val + 1)) (Finset.mem_univ j)

theorem stageW_le (j : Fin (numStages κ)) : (stageW a s κ α ε (j.val + 1)).1 ≤ qLen a s κ α ε :=
  Finset.le_sup (f := fun j : Fin (numStages κ) => (stageW a s κ α ε (j.val + 1)).1) (Finset.mem_univ j)

/-- The wires of stage `j`'s GPE in `C_j ⊗ F ⊗ W`: the output qubit on `C_j` (wire `0`), the estimate qubits and the
simulation's ancillas on `P_{j+1}`, the system on `I`. -/
def gpeWires (j : Fin (numStages κ)) :
    Fin (1 + (GAPPEDPE.reps (epsPrime κ ε) * GAPPEDPE.estBits (prec (j.val + 1)) + ((a + 3) + s))) ↪
      Fin (1 + (1 + workLen a s κ α ε)) :=
  (finCongr (by simp only [pLen]; ring)).toEmbedding.trans
    (blocks3 1 (pLen a κ ε (j.val + 1)) s 0 (2 + qLen a s κ α ε + j.val * pMax a κ ε)
      (2 + qLen a s κ α ε + numStages κ * pMax a κ ε) (1 + (1 + workLen a s κ α ε)) (by omega)
      (by have := block_le j.isLt (pLen_le a κ ε j); omega)
      (by simp only [workLen]; omega))

/-- The wires of the controlled `W(2^{-(j+1)}, ε′)` in `C_j ⊗ F ⊗ W`: the control on `C_j`, then `F`, the first
qubits of `Q`, and `I`. -/
def wWires (j : Fin (numStages κ)) :
    Fin (1 + (1 + ((stageW a s κ α ε (j.val + 1)).1 + s))) ↪ Fin (1 + (1 + workLen a s κ α ε)) :=
  (finCongr (by ring)).toEmbedding.trans
    (blocks2 (1 + (1 + (stageW a s κ α ε (j.val + 1)).1)) s 0
      (2 + qLen a s κ α ε + numStages κ * pMax a κ ε) (1 + (1 + workLen a s κ α ε))
      (by have := stageW_le a s κ α ε j; omega) (by simp only [workLen]; omega))

/-- The wires `C_j`, `F` (wires `0`, `1`). -/
def cfWires : Fin (1 + 1) ↪ Fin (1 + (1 + workLen a s κ α ε)) :=
  Fin.castLEEmb (by omega)

/-- The wires of `I` in `C_j ⊗ F ⊗ W`. -/
def iWires : Fin s ↪ Fin (1 + (1 + workLen a s κ α ε)) :=
  seg (2 + qLen a s κ α ε + numStages κ * pMax a κ ε) s (1 + (1 + workLen a s κ α ε))
    (by simp only [workLen]; omega)

/-- **Stage `j` (CGJ's `A_{j+1}`) on `C_j ⊗ F ⊗ W`**: GPE with precision `2^{-(j+1)}` and accuracy `ε′` into `C_j`,
then `W(2^{-(j+1)}, ε′)` on `F ⊗ Q ⊗ I` controlled on `C_j`. -/
def stageAlg (j : Fin (numStages κ)) : MATPOWER.Alg (a + s) (1 + (1 + workLen a s κ α ε)) :=
  .seq (.place (gpeAlg a s κ α ε (j.val + 1)) (gpeWires a s κ α ε j))
    (.place (.ctrl (stageW a s κ α ε (j.val + 1)).2) (wWires a s κ α ε j))

/-- **Stage `j` of `A′` (CGJ's `A′_{j+1}`)**: the same GPE, then `W′`, a flip of `F`, controlled on `C_j`. -/
def stagePrimeAlg (j : Fin (numStages κ)) : MATPOWER.Alg (a + s) (1 + (1 + workLen a s κ α ε)) :=
  .seq (.place (gpeAlg a s κ α ε (j.val + 1)) (gpeWires a s κ α ε j))
    (.place (circAlg [⟨Gate.ctrl Gate.X, Fin.castLEEmb (le_refl _)⟩]) (cfWires a s κ α ε))

/-- `t_k` in uses of `U`: the uses of `U` by the stages `A_1, …, A_k`. `T_max` is `cumUses … m`. -/
def cumUses (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (numStages κ) => j.val < k), (stageAlg a s κ α ε j).uses

end Stages

/-! ## The bridge to item VTAAPORT -/

/-- `C_j ⊗ F ⊗ W` as VTAAPORT's local labels `Fin 2 × Fin 2 × W`. -/
def splitEquiv (w : ℕ) : Qubits (1 + (1 + w)) ≃ Fin 2 × Fin 2 × Qubits w where
  toFun x := (x ⟨0, by omega⟩, x ⟨1, by omega⟩, fun i => x ⟨2 + i.val, by omega⟩)
  invFun y i :=
    if h : i.val = 0 then y.1 else if h' : i.val = 1 then y.2.1 else y.2.2 ⟨i.val - 2, by omega⟩
  left_inv x := by
    funext i
    simp only
    split_ifs with h h'
    · exact congrArg x (Fin.ext h.symm)
    · exact congrArg x (Fin.ext h'.symm)
    · exact congrArg x (Fin.ext (by simp only; omega))
  right_inv y := by
    obtain ⟨c, f, w'⟩ := y
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp
    · funext i
      have h0 : ¬ (2 + i.val = 0) := by omega
      have h1 : ¬ (2 + i.val = 1) := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact congrArg w' (Fin.ext (by simp))

section Bridge

variable (a s : ℕ) (κ α ε : ℝ)

/-- The local operator of stage `j` on `C_j ⊗ F ⊗ W`; stage `0` first prepares `|ψ⟩ = B|0⟩` on `I`. -/
def localOp (U : Op (a + s)) (B : Op s) (j : Fin (numStages κ)) : Op (1 + (1 + workLen a s κ α ε)) :=
  (stageAlg a s κ α ε j).eval U * (if j.val = 0 then embed (iWires a s κ α ε) B else 1)

theorem localOp_mem {U : Op (a + s)} {B : Op s} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (hB : B ∈ unitaryGroup (Qubits s) ℂ) (j : Fin (numStages κ)) :
    localOp a s κ α ε U B j ∈ unitaryGroup (Qubits (1 + (1 + workLen a s κ α ε))) ℂ := by
  refine mul_mem (MATPOWER.Alg.eval_mem hU _) ?_
  split_ifs
  · exact embed_mem_unitaryGroup _ hB
  · exact one_mem _

/-- **VTAAPORT's stage oracle `j`**: stage `j`'s local operator as a unitary on `Fin 2 × Fin 2 × W` (clock `C_j`,
flag `F`, work `W`). -/
def vtaaOracle (U : unitaryGroup (Qubits (a + s)) ℂ) (B : unitaryGroup (Qubits s) ℂ) (j : Fin (numStages κ)) :
    unitaryGroup (VTAAPORT.LocalIdx (Qubits (workLen a s κ α ε))) ℂ :=
  ⟨reindex (splitEquiv _) (splitEquiv _) (localOp a s κ α ε U B j),
    HAMSIM.reindex_mem_unitary _ (localOp_mem a s κ α ε U.2 B.2 j)⟩

/-- The local operator of stage `j` of `A′` on `C_j ⊗ F ⊗ W`. -/
def localOpPrime (U : Op (a + s)) (j : Fin (numStages κ)) : Op (1 + (1 + workLen a s κ α ε)) :=
  (stagePrimeAlg a s κ α ε j).eval U

theorem localOpPrime_mem {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ)
    (j : Fin (numStages κ)) :
    localOpPrime a s κ α ε U j ∈ unitaryGroup (Qubits (1 + (1 + workLen a s κ α ε))) ℂ :=
  MATPOWER.Alg.eval_mem hU _

/-- **The stage oracles of `A′`** (no preparation). -/
def vtaaOraclePrime (U : unitaryGroup (Qubits (a + s)) ℂ) (j : Fin (numStages κ)) :
    unitaryGroup (VTAAPORT.LocalIdx (Qubits (workLen a s κ α ε))) ℂ :=
  ⟨reindex (splitEquiv _) (splitEquiv _) (localOpPrime a s κ α ε U j),
    HAMSIM.reindex_mem_unitary _ (localOpPrime_mem a s κ α ε U.2 j)⟩

/-- **VTAAPORT's stage costs** `t_j`: `T_U` per use of `U` by stages `0, …, j`, plus `T_ψ` for the preparation. -/
def vtaaTimes (TU Tψ : ℕ) (j : Fin (numStages κ)) : ℕ :=
  TU * cumUses a s κ α ε (j.val + 1) + Tψ

end Bridge

end

end QCertBench.VTQLSA
