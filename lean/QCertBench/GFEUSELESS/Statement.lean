import QCertBench.GFEUSELESS.Model

/-!
# GFEUSELESS: the statement (GFE09 Theorem 1, as its proof supports it)

Item `GFEUSELESS` (`items/GFEUSELESS/ITEM.md`), library block `gfeuseless`. The definitions are in
`QCertBench.GFEUSELESS.Model`. Source: Gross, Flammia, Eisert, arXiv:0810.4331v3 (`GFE09`), p. 2.

* `KeyStep` (GFE09 p. 2: "The probability of the event associated with `|α⟩` to occur is
  `|⟨α|Ψ⟩|² ≤ 2^{-E_g(|Ψ⟩)}`"): for every event, the probability on `|Ψ⟩` is at most
  `2^n · 2^{-E_g(|Ψ⟩)}` times its probability with fair coins in place of the measurements. For a
  branch that measures all `n` qubits and flips no coin, the coin probability is `2^{-n}`, and this
  is the printed bound.
* `Eq1` (GFE09 Eq. (1), `|G|/2^n > 2^{-δ-1}`): if the joint system succeeds with probability at
  least `1/2` and `E_g(|Ψ⟩) > n - δ`, the same computer with fair coins succeeds with probability
  more than `2^{-δ-1}`.
* `Theorem1` (GFE09 Theorem 1, with the time its proof supports): the coin-flip algorithm with
  `k = ⌈2^{δ+1} ln(1/p_f)⌉` trials outputs a certified solution with probability at least `1 - p_f`,
  and runs at most `k · (t + C)` steps on every run.

  The printed bound is "`C(n) 2^{δ+1} ln(1/p_f)` time steps": it leaves out the `t` steps of the
  computer in each trial (issue MBR-5). Here `t` counts the measurements as steps, so a computer
  with `t'` classical steps and at most `n` measurements has `t ≤ t' + n`, and the bound is MBR-5's
  `O((t' + n + C(n)) 2^{δ+1} ln(1/p_f))`.

Not claimed: GFE09 Theorem 2 (its printed proof has arithmetic errors, issue MBR-5, rule 5), the
`ε`-net it cites (Hayden–Leung–Shor–Winter), the paragraphs on CQ-universality, PostBQP, MERA and
critical states (sketches), and the remark after Theorem 1 that `E_g = n - O(log₂ n)` rules out a
super-polynomial speed-up.
-/

namespace QCertBench.GFEUSELESS

open QCertBench.CIRCUIT

/-- **The key step** (GFE09 p. 2): for an `n`-qubit state `|Ψ⟩`, a computer that measures each
qubit at most once on each branch, and any event `E` on its output and running time,
`Pr_Ψ[E] ≤ 2^n · 2^{-E_g(|Ψ⟩)} · Pr_coins[E]`. -/
def KeyStep : Prop :=
  ∀ (n : ℕ) (Ψ : State n) (Y : Type) (S : Ctrl n Y) (E : Y → ℕ → Prop),
    ‖Ψ‖ = 1 → S.Valid ∅ →
      S.qprob Ψ E ≤ 2 ^ n * (2 : ℝ) ^ (-geomMeasure Ψ) * S.coins.cprob E

/-- **GFE09 Eq. (1)**: if `E_g(|Ψ⟩) > n - δ` and the computer's success event `E` has probability
at least `1/2` on `|Ψ⟩`, then with fair coins in place of the measurements it has probability more
than `2^{-δ-1}` (the "good" outcomes are more than a `2^{-δ-1}` fraction). -/
def Eq1 : Prop :=
  ∀ (n : ℕ) (Ψ : State n) (δ : ℝ) (Y : Type) (S : Ctrl n Y) (E : Y → ℕ → Prop),
    ‖Ψ‖ = 1 → (n : ℝ) - δ < geomMeasure Ψ → S.Valid ∅ → 1 / 2 ≤ S.qprob Ψ E →
      (2 : ℝ) ^ (-δ - 1) < S.coins.cprob E

/-- **GFE09 Theorem 1** (uselessness of quantum states for MBQC), with the time its proof
supports. Let `|Ψ⟩` be an `n`-qubit state with `E_g(|Ψ⟩) > n - δ`. Consider a classical computer
that can perform local measurements on `|Ψ⟩` (`S`), and an NP problem given by its verifier `V`,
whose checks take at most `C` steps. If the computer finds and certifies a solution within `t`
steps with probability at least `1/2`, then for every `p_f > 0` the purely classical coin-flip
algorithm with `k = ⌈2^{δ+1} ln(1/p_f)⌉` trials identifies a solution with probability at least
`1 - p_f`, and takes at most `k · (t + C)` steps on every run. -/
def Theorem1 : Prop :=
  ∀ (n : ℕ) (Ψ : State n) (δ : ℝ) (Y : Type) (V : Verifier Y) (C : ℕ) (S : Ctrl n Y) (t : ℕ)
    (p_f : ℝ),
    ‖Ψ‖ = 1 → (n : ℝ) - δ < geomMeasure Ψ → (∀ y, V.cost y ≤ C) →
    S.Valid ∅ → 1 / 2 ≤ S.qprob Ψ (solvedWithin V t) → 0 < p_f →
      1 - p_f ≤ (coinSim V t S (trials δ p_f)).cprob (outputsSolution V) ∧
      (coinSim V t S (trials δ p_f)).time ≤ trials δ p_f * (t + C)

/-- **The statement of item `GFEUSELESS`.** -/
def Statement : Prop :=
  KeyStep ∧ Eq1 ∧ Theorem1

end QCertBench.GFEUSELESS
