import QCertBench.QPE.Defs
import QCertBench.AA.Statement

/-!
# GAPPEDPE: gapped phase estimation (definitions)

Item `GAPPEDPE` (`items/GAPPEDPE/ITEM.md`), library block `gappedpe` (families LSQ, CKS, VTAA), using the block
`qpe` (item `QPE`). This file only defines; it states and proves nothing. `QCertBench.GAPPEDPE.Statement` states the
item's claims.

## Source

A. M. Childs, R. Kothari, R. D. Somma, arXiv:1511.02306v2 (library source `CKS`), §5, p. 24, **Lemma 22** (gapped
phase estimation) and its proof. The statement is restated in `QCertBench.GAPPEDPE.Statement`. Checked on a rendered
page on 2026-11-14.

## Model (each point is a reading choice listed in `items/GAPPEDPE/ITEM.md`)

* **The box.** `U` is a black box of item `AA`'s query model on the `q` system qubits, with controlled access only
  (`uAccess`): the program may call controlled-`U` (control on the call's first wire), forward. A query is one such
  call.
* **Phase estimation.** Item `QPE`'s program `qpeProgram m q` (CEMM's network), with each device `j` (CEMM's
  controlled-`U^{2^j}`) replaced by `2^j` calls of controlled-`U` on the device's wires (`substDev`, `qpeU`).
* **Registers.** Wire `0` is `C`; then `P`, made of `R` estimate registers of `m` qubits each (run `r` on the wires
  `1 + r m, …, 1 + r m + m − 1`); then the `q` system qubits (`runWires`).
* **Parameters**, fixed from `φ` and `ε` before the box: `n = ⌈log₂(8π/φ)⌉` bits of precision (`2^{-n} ≤ φ/(8π)`, an
  eighth of `φ/π`: CKS's "precision `φ/2`" in radians is `φ/(4π)` of a turn, with a margin), `m = n + 2` estimate
  qubits (item `QPE`'s `Amplified` for failure probability `1/4`), and `R = ⌈16 log(1/ε)⌉ + 1` runs.
* **The vote.** An estimate `x` of `m` bits says "large" when its distance from `0` on the circle is at least
  `3φ/(4π)` (`isLarge`); `vote` is `1` when at least half of the `R` estimates say "large". `voteCircuit` writes it
  into `C` from elementary gates: `H` on `C`, then for each pattern `w` of `P` with vote `1` a phase `−1` on
  `|1⟩_C|w⟩_P` (item `AA`'s `mcz` between `X` layers), then `H` on `C`.
* **GPE** is `gpeProgram φ ε q`: the `R` runs, then the vote. No measurement: a unitary procedure.
-/

namespace QCertBench.GAPPEDPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QPE

noncomputable section

/-! ## Parameters -/

/-- The bits of precision: `n = ⌈log₂(8π/φ)⌉`, so that `2^{-n} ≤ φ/(8π)`. -/
def precBits (φ : ℝ) : ℕ :=
  ⌈Real.logb 2 (8 * Real.pi / φ)⌉₊

/-- The estimate qubits of one run: `m = n + ⌈log₂(1/(2·(1/4)) + 1/2)⌉`, item `QPE`'s `Amplified` with failure
probability `1/4` (the second term is `2`). -/
def estBits (φ : ℝ) : ℕ :=
  precBits φ + ⌈Real.logb 2 (1 / (2 * (1 / 4 : ℝ)) + 1 / 2)⌉₊

/-- The number of runs: `R = ⌈16 log(1/ε)⌉ + 1`. -/
def reps (ε : ℝ) : ℕ :=
  ⌈16 * Real.log (1 / ε)⌉₊ + 1

/-! ## Registers -/

lemma block_lt {R m : ℕ} (r : Fin R) (i : Fin m) : (r : ℕ) * m + i < R * m := by
  have h1 : (r : ℕ) * m + i < (r + 1) * m := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left i.2 _
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m r.2)

/-- Run `r`'s estimate within `P`: the bits `r m, …, r m + m − 1`. -/
def block {R m : ℕ} (r : Fin R) (w : Qubits (R * m)) : Qubits m :=
  fun i => w ⟨r * m + i, block_lt r i⟩

/-- The wires of run `r`: its estimate register `1 + r m + i`, then the system `1 + R m + j`. -/
def runWires (R m q : ℕ) (r : Fin R) : Fin (m + q) ↪ Fin (1 + (R * m + q)) :=
  ⟨Fin.addCases (fun i : Fin m => ⟨1 + ((r : ℕ) * m + i), by have := block_lt r i; omega⟩)
      (fun j : Fin q => ⟨1 + (R * m + j), by omega⟩), by
    intro a b h
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.mk.injEq] at h
        exact congrArg _ (Fin.ext (by omega))
      | right b =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.mk.injEq] at h
        have := block_lt r a
        omega
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simp only [Fin.addCases_left, Fin.addCases_right, Fin.mk.injEq] at h
        have := block_lt r b
        omega
      | right b =>
        simp only [Fin.addCases_right, Fin.mk.injEq] at h
        exact congrArg _ (Fin.ext (by omega))⟩

/-- The wire of `C`. -/
def cWire (R m q : ℕ) : Fin (1 + (R * m + q)) :=
  ⟨0, by omega⟩

/-- The wires of `P`: `1, …, R m`. -/
def pWire (R m q : ℕ) (i : Fin (R * m)) : Fin (1 + (R * m + q)) :=
  ⟨1 + i, by omega⟩

/-- The wires of the multi-controlled phase: `P` in order, then `C`. -/
def pcWires (R m q : ℕ) : Fin (R * m + 1) ↪ Fin (1 + (R * m + q)) :=
  ⟨fun i => if h : (i : ℕ) < R * m then pWire R m q ⟨i, h⟩ else cWire R m q, by
    intro a b hab
    simp only [pWire, cWire] at hab
    split_ifs at hab with ha hb hb <;> simp only [Fin.mk.injEq] at hab <;> apply Fin.ext <;> omega⟩

/-! ## The decision and the vote -/

/-- An estimate `x` of `m` bits says "large" when `x/2^m` is at least `3φ/(4π)` from `0` on the circle. -/
def isLarge (φ : ℝ) {m : ℕ} (x : Qubits m) : Prop :=
  3 * φ / (4 * Real.pi) ≤ circDist (toNat x / 2 ^ m)

open Classical in
/-- The number of the `R` estimates in `P` that say "large". -/
def largeCount (φ : ℝ) {R m : ℕ} (w : Qubits (R * m)) : ℕ :=
  (Finset.univ.filter fun r : Fin R => isLarge φ (block r w)).card

/-- The majority vote: `1` when at least half of the `R` estimates say "large". -/
def vote (φ : ℝ) {R m : ℕ} (w : Qubits (R * m)) : Fin 2 :=
  if R ≤ 2 * largeCount φ w then 1 else 0

/-! ## The box and the programs -/

/-- The access to `U`: controlled calls only, forward. -/
def uAccess : Unit → Access :=
  fun _ => ⟨false, true⟩

/-- Programs that may call controlled-`U` (`U` on `q` qubits). -/
abbrev UProgram (q n : ℕ) : Type :=
  Program Unit (fun _ => q) uAccess n

/-- Item `QPE`'s symbols with each device `j` replaced by `2^j` calls of controlled-`U` (its first wire the
control); gates are kept. The devices have forward access only, so the other cases do not occur. -/
def substDev (m q : ℕ) :
    ∀ k, QSym (Fin m) (devSize m q) (devAccess m) k → Circuit (QSym Unit (fun _ => q) uAccess) k
  | _, Sum.inl g => [⟨Sum.inl g, Function.Embedding.refl _⟩]
  | _, Sum.inr ⟨j, BoxSym.fwd⟩ =>
    List.replicate (2 ^ (j : ℕ)) ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩
  | _, Sum.inr ⟨_, BoxSym.inv h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrl h⟩ => absurd h Bool.false_ne_true
  | _, Sum.inr ⟨_, BoxSym.ctrlInv h _⟩ => absurd h Bool.false_ne_true

/-- Item `QPE`'s program with controlled-`U` calls: every instruction replaced, on its wires, by `substDev`. -/
def qpeU (m q : ℕ) : UProgram q (m + q) :=
  (qpeProgram m q).flatMap fun i => Circuit.mapWires i.wires (substDev m q _ i.gate)

/-- The `R` runs of phase estimation, run `r` on its estimate register and the system, `r = 0, 1, …, R − 1`. -/
def runs (R m q : ℕ) : UProgram q (1 + (R * m + q)) :=
  (List.finRange R).flatMap fun r => Circuit.mapWires (runWires R m q r) (qpeU m q)

/-- `X` on the wires of `P` where the pattern `w` has a `0`. -/
def xPattern {R m q : ℕ} (w : Qubits (R * m)) : Circuit Gate (1 + (R * m + q)) :=
  ((List.finRange (R * m)).filter fun i => w i = 0).map fun i => ⟨Gate.X, AA.wire (pWire R m q i)⟩

/-- The phase `−1` on `|1⟩_C|w⟩_P`: item `AA`'s `mcz` on `P` and `C` between two `X` layers for `w`. -/
def patternPhase {R m q : ℕ} (w : Qubits (R * m)) : Circuit Gate (1 + (R * m + q)) :=
  xPattern w ++
    [⟨(AA.mcz (R * m)).2, (finCongr (AA.mcz_arity (R * m))).toEmbedding.trans (pcWires R m q)⟩] ++
      xPattern w

/-- The vote into `C`: `H` on `C`, the phase `−1` on `|1⟩_C|w⟩_P` for every pattern `w` with vote `1`, `H` on `C`. -/
def voteCircuit (φ : ℝ) (R m q : ℕ) : Circuit Gate (1 + (R * m + q)) :=
  [⟨Gate.H, AA.wire (cWire R m q)⟩] ++
    ((Finset.univ.filter fun w : Qubits (R * m) => vote φ w = 1).toList.flatMap patternPhase) ++
      [⟨Gate.H, AA.wire (cWire R m q)⟩]

/-- **GPE(φ, ε)** on `1 + (R m + q)` wires (`C`, `P`, the system): the `R` runs, then the vote. -/
def gpeProgram (φ ε : ℝ) (q : ℕ) : UProgram q (1 + (reps ε * estBits φ + q)) :=
  runs (reps ε) (estBits φ) q ++ Program.ofCircuit (voteCircuit φ (reps ε) (estBits φ) q)

end

end QCertBench.GAPPEDPE
