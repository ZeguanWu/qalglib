import QCertBench.ABHSP.Algorithm

/-!
# ABHSP: the statement

Item `ABHSP` (`items/ABHSP/ITEM.md`), library block `abhsp`, the target of family `HSP`: **Lomont
Theorem 3.13** (C. Lomont, arXiv:quant-ph/0411037v1, §3.5.2, p. 23), with the results of §3.5 and
Appendix D its proof uses. This file only states; it is frozen. The definitions are in
`QCertBench.ABHSP.Defs` and `QCertBench.ABHSP.Algorithm`, also frozen.

## Theorem 3.13, as printed (p. 23, checked on a render)

"Given a finite abelian group `G`, a finite set `X`, and a function `f : G → X` that separates
cosets of `H` for some subgroup `H < G`, then there exists a quantum algorithm that outputs a subset
`S ⊆ H` such that `S` is a generating set for `H` with probability at least `1 − 1/|G|`. The
algorithm uses `O(log |G|)` evaluations of `f`, and runs in time polynomial in `log |G|` and in the
time required to compute `f`, using a quantum circuit of size `O(log |G| log log |G|)`."

## What is stated (reading choices R1–R12 in `ITEM.md`)

* `Theorem313`: the success and query clauses, with `∃ C` first, then the public data (`N`, `Y`),
  then the algorithm, then `H` and the oracle `f`. The algorithm ranges over `SamplingAlg`:
  independent runs of one `ADVPOS` query program and a classical randomized post-processing.
  `O(log |G|)` is `queries ≤ C log₂ |G|` for `|G| ≥ 2` (for `|G| = 1` the bound `C log₂ 1 = 0`
  cannot count the one run Lomont's algorithm makes; R9).
* `LomontAlgorithm`, `AlgorithmBound`: Lomont's own algorithm, with the exact query count
  `T = t₁ + ⌈log₂ |G|⌉` and the bound `(1 − 2^{−t₁})(1 − 2^{−t₂})` printed before the theorem, and
  `t₁ = t₂ = ⌈log₂ |G|⌉ + 1`.
* The results the proof uses, each in Lomont's form: the characters (46), (49)–(50); Theorems 3.9,
  3.10, 3.11 and 3.12 (69) for `G`; `F_G = ⊗_j F_{N_j}`; the run's states and its uniform output on
  `H^⊥` (steps (1)–(4)); (70); the Smith-normal-form sentence; Theorem D.1 and Lemmas D.3, D.4.
* **Not stated** (R10, R11): the running time, the circuit size `O(log |G| log log |G|)`, the
  existence and computation of the Smith normal form, (55) as a group isomorphism, Theorem 3.12
  (67)–(68).
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT QCertBench.ADVPOS QCertBench.HELSTROM QCertBench.DENSITY

noncomputable section

/-! ## Characters and the Fourier transform over `G` (Lomont §3.5.1–3.5.2) -/

/-- **Lomont (46), (49), (50)**: `χ_g` is a character, `χ_g(h) = χ_h(g)` and `χ_g(−h) = 1/χ_g(h)`. -/
def CharacterLaws : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (g h h' : Grp N),
    chi N g (h + h') = chi N g h * chi N g h' ∧ chi N g h = chi N h g ∧
      chi N g (-h) = (chi N g h)⁻¹

/-- **Lomont §3.5.2, p. 23**: "`F_G = ⊗_{j=1}^k F_{N_j}`", with DFT's `F_N` (item `DFT`); and `F_G`
is unitary. -/
def TensorQFT : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)],
    fourier N = piKron N (fun j => dft (N j)) ∧ fourier N ∈ unitaryGroup (Grp N) ℂ

/-- **Lomont Theorem 3.9, (52)**, for the character `χ = χ_h`: `∑_{g∈G} χ_h(g)` is `|G|` if `χ_h` is
the trivial character (`h = 0`) and `0` otherwise. -/
def Theorem39 : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (h : Grp N),
    ∑ g, chi N h g = if h = 0 then (Fintype.card (Grp N) : ℂ) else 0

/-- **Lomont §3.5.1 (after (51)) and Theorem 3.10**: `H^⊥` is a subgroup; (55) in the form its proof
and Lomont's later uses need, `|H^⊥| = |G/H|`; and (56) `H^⊥⊥ = H`. -/
def Theorem310 : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (H : AddSubgroup (Grp N)),
    (∃ K : AddSubgroup (Grp N), (K : Set (Grp N)) = orth N H) ∧
      Nat.card (orth N H) = Nat.card (Grp N ⧸ H) ∧
      orth N (orth N H) = H

/-- **Lomont Theorem 3.11, (60)**: `F_G |H⟩ = |H^⊥⟩`. -/
def Theorem311 : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (H : AddSubgroup (Grp N)),
    fourier N *ᵥ setKet N H = setKet N (orth N H)

/-- **Lomont Theorem 3.12, (69)**: `F_G τ_t = φ_t F_G` for every `t ∈ G`. -/
def ShiftLaw : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (t : Grp N),
    fourier N * transl N t = phaseOp N t * fourier N

/-! ## One run (Lomont §3.5.2, steps (1)–(4)) -/

/-- **Lomont §3.5.2, steps (1)–(4)**, for `f` separating the cosets of `H`:
* (1) after `F_G` on the first register, `(1/√|G|) ∑_{g∈G} |g⟩|0⟩`;
* (2) after the query, `(1/√|T|) ∑_{t∈T} τ_t|H⟩|f(t)⟩` for every transversal `T`;
* (3) after `F_G` again, `(1/√|H^⊥|) ∑_{t∈T} φ_t|H^⊥⟩|f(t)⟩`;
* (4) measuring the first register gives each element of `H^⊥` with probability `1/|H^⊥|`, and
  nothing else.

States are compared label by label; the query is `ADVPOS`'s `xorQuery Unit f`. -/
def FourierSampling : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type) [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (H : AddSubgroup (Grp N)) (f : Grp N → Y),
    SeparatesCosets N f H →
      (∀ w : Grp N × Y × Unit, (run N Y).stateAfter (xorQuery Unit f) 0 w =
        if w.2.1 = 0 then ((Real.sqrt (Fintype.card (Grp N)) : ℝ) : ℂ)⁻¹ else 0) ∧
      (∀ T : Finset (Grp N), IsTransversal N H T →
        (∀ w : Grp N × Y × Unit,
          (xorQuery Unit f *ᵥ WithLp.ofLp ((run N Y).stateAfter (xorQuery Unit f) 0)) w =
            ∑ t ∈ T, ((Real.sqrt T.card : ℝ) : ℂ)⁻¹ *
              ((transl N t *ᵥ setKet N H) w.1 * if w.2.1 = f t then 1 else 0)) ∧
        (∀ w : Grp N × Y × Unit, (run N Y).finalState (xorQuery Unit f) w =
            ∑ t ∈ T, ((Real.sqrt (Nat.card (orth N H)) : ℝ) : ℂ)⁻¹ *
              ((phaseOp N t *ᵥ setKet N (orth N H)) w.1 * if w.2.1 = f t then 1 else 0))) ∧
      ∀ g : Grp N,
        outcomeProb (labelMeasurement fun w : Grp N × Y × Unit => w.1)
            (ketbra ((run N Y).finalState (xorQuery Unit f))) g =
          (orth N H).indicator (fun _ => 1 / (Nat.card (orth N H) : ℝ)) g

/-! ## The classical step (Lomont §3.5.2, p. 23) -/

/-- **Lomont §3.5.2, p. 23**: `χ_h(g^j) = 1` for every `j` iff `h` solves (70); so the solutions of
(70) are the elements orthogonal to the samples. -/
def System70 : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (T : ℕ) (ω : Fin T → Grp N) (x : Grp N),
    x ∈ sol N ω ↔ ∀ j, chi N x (ω j) = 1

/-- **Lomont §3.5.2, p. 23**, the sentence on the Smith normal form: if `D = U A V` with `U`, `V`
invertible, then `X = V Y` maps the solutions of `D Y ≡ 0 (mod d)` bijectively onto those of
`A X ≡ 0 (mod d)`; for diagonal `D` these are "simple linear congruences", one per coordinate; and a
uniformly random solution `Y` gives a uniformly random element of the solution set of (70) in `G`
(each element is hit by the same number of `Y`). The existence of `U`, `D`, `V` and the time to find
them (Lomont's [120]) are not stated. -/
def SmithSampling : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (T : ℕ) (ω : Fin T → Grp N)
    (U : Matrix (Fin T) (Fin T) (ZMod (lcmN N))) (V : Matrix (Fin k) (Fin k) (ZMod (lcmN N)))
    (D : Matrix (Fin T) (Fin k) (ZMod (lcmN N))),
    IsUnit U.det → IsUnit V.det → D = U * sysMatrix N ω * V →
      Set.BijOn (fun Y => V *ᵥ Y) {Y | D *ᵥ Y = 0} {X | sysMatrix N ω *ᵥ X = 0} ∧
      ((∀ (i : Fin T) (l : Fin k), (i : ℕ) ≠ l → D i l = 0) →
        ∀ Y, D *ᵥ Y = 0 ↔ ∀ (i : Fin T) (l : Fin k), (i : ℕ) = l → D i l * Y l = 0) ∧
      ∀ x : Grp N,
        (Fintype.card {Y // D *ᵥ Y = 0 ∧ reduce N (V *ᵥ Y) = x} : ℝ) =
          if x ∈ sol N ω then
            (Fintype.card {Y // D *ᵥ Y = 0} : ℝ) / (#(sol N ω) : ℝ)
          else 0

/-! ## Random generation (Lomont Appendix D) -/

/-- **Lomont Theorem D.1, (229)**: for every finite group `K` and integer `t ≥ 0`,
`t + ⌈log₂ |K|⌉` uniformly random elements generate `K` with probability at least `1 − 1/2^t`. -/
def TheoremD1 : Prop :=
  ∀ (K : Type) [AddGroup K] [Fintype K] (t : ℕ),
    1 - 1 / (2 : ℝ) ^ t ≤ genProb K (t + Nat.clog 2 (Fintype.card K))

/-- **Lomont Lemma D.3**: if `|K| ≤ 2^r`, `r ≥ 1`, then `ψ_t(K) ≥ ψ_t(ℤ₂^r)` for all `t ≥ 1`, where
`ℤ₂^r` is the additive group of binary `r`-tuples. -/
def LemmaD3 : Prop :=
  ∀ (K : Type) [AddGroup K] [Fintype K] (r : ℕ), 1 ≤ r → Fintype.card K ≤ 2 ^ r →
    ∀ t : ℕ, 1 ≤ t → genProb (Fin r → ZMod 2) t ≤ genProb K t

/-- **Lomont Lemma D.4** with the product in its proof:
`ψ_{r+t}(ℤ₂^r) = (1 − 1/2^{t+r})(1 − 1/2^{t+r−1}) ⋯ (1 − 1/2^{t+1}) ≥ 1 − 1/2^t` for `t ≥ 0`. -/
def LemmaD4 : Prop :=
  ∀ r t : ℕ,
    genProb (Fin r → ZMod 2) (r + t) = ∏ i : Fin r, (1 - 1 / (2 : ℝ) ^ (t + (i : ℕ) + 1)) ∧
      1 - 1 / (2 : ℝ) ^ t ≤ genProb (Fin r → ZMod 2) (r + t)

/-! ## Theorem 3.13 -/

/-- **Lomont §3.5.2, p. 23**, before Theorem 3.13: Lomont's algorithm with parameters `t₁, t₂` makes
`T = t₁ + ⌈log₂ |G|⌉` queries and outputs a generating set of `H` with probability at least
`(1 − 1/2^{t₁})(1 − 1/2^{t₂})`. -/
def AlgorithmBound : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type) [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (t₁ t₂ : ℕ),
    (hspAlg N Y t₁ t₂).queries = t₁ + logG N ∧
      ∀ (H : AddSubgroup (Grp N)) (f : Grp N → Y), SeparatesCosets N f H →
        (1 - 1 / (2 : ℝ) ^ t₁) * (1 - 1 / (2 : ℝ) ^ t₂) ≤
          (hspAlg N Y t₁ t₂).outProb (xorQuery Unit f) (Generates N H)

/-- **Lomont §3.5.2, p. 23**: "Choosing `t₁ = t₂ = ⌈log |G|⌉ + 1` gives a probability of success at
least `1 − 1/|G|`", with `2⌈log₂ |G|⌉ + 1` queries. -/
def LomontAlgorithm : Prop :=
  ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type) [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y],
    (lomontAlg N Y).queries = 2 * logG N + 1 ∧
      ∀ (H : AddSubgroup (Grp N)) (f : Grp N → Y), SeparatesCosets N f H →
        1 - 1 / (Fintype.card (Grp N) : ℝ) ≤
          (lomontAlg N Y).outProb (xorQuery Unit f) (Generates N H)

/-- **Lomont Theorem 3.13**, the success and query clauses: there is a constant `C` such that for
every `G = ℤ_{N₁} ⊕ ⋯ ⊕ ℤ_{N_k}` and register `Y` for the values of `f` there is a quantum algorithm
that, for every subgroup `H` and every `f` separating the cosets of `H`, outputs a subset of `H`
generating `H` with probability at least `1 − 1/|G|`, using at most `C log₂ |G|` evaluations of `f`
(`|G| ≥ 2`). -/
def Theorem313 : Prop :=
  ∃ C : ℝ, ∀ (k : ℕ) (N : Fin k → ℕ) [∀ j, NeZero (N j)] (Y : Type) [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y],
    ∃ A : SamplingAlg (Grp N × Y × Unit) (Grp N) (Finset (Grp N)),
      (2 ≤ Fintype.card (Grp N) →
        (A.queries : ℝ) ≤ C * Real.logb 2 (Fintype.card (Grp N))) ∧
      ∀ (H : AddSubgroup (Grp N)) (f : Grp N → Y), SeparatesCosets N f H →
        1 - 1 / (Fintype.card (Grp N) : ℝ) ≤ A.outProb (xorQuery Unit f) (Generates N H)

/-- **The item's statement**: Theorem 3.13 with Lomont's algorithm and every result its proof uses. -/
def Statement : Prop :=
  Theorem313 ∧ LomontAlgorithm ∧ AlgorithmBound ∧ FourierSampling ∧ TheoremD1 ∧ LemmaD3 ∧
    LemmaD4 ∧ System70 ∧ SmithSampling ∧ CharacterLaws ∧ TensorQFT ∧ Theorem39 ∧ Theorem310 ∧
    Theorem311 ∧ ShiftLaw

end

end QCertBench.ABHSP
