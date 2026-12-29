import QAlgLib.RECURSIVECSD.Statement

/-!
# RECURSIVECSD: the target, second reading (statement)

`Statement.lean` is frozen and stays as it was (AGENTS.md §2 rule 1). An internal pre-review of
2026-12-08 (three checkers and adversarial verifiers in this item's session; not the independent
review of AGENTS.md §3 step 4) found two things in its reading. This file gives the new reading
(R12 and R13 in `ITEM.md`, auto-approved 2026-12-08, owner check pending).

* **The factors of Eqs. (3)–(4) come before `k` (R12).** `Grouping` in `Statement.lean` chooses
  the factors after `c` and `k`, so they may depend on `k`. In Tan25 (arXiv:2509.25702v1) the
  factors are fixed first: by Theorem 3.5, "any `U ∈ U(2ⁿ)` can be written as … `U = U₁U₂ ⋯
  U_{2ⁿ−1}`" (end of §3.1, p. 6), and only then does §4 say "Let `k ∈ [n − 1]` be a parameter that
  we will optimize later" (p. 6). The argument for Eqs. (3)–(4) (pp. 6–7) uses only the targets
  `t(i)` of the factors, so it holds for every factorization as in Theorem 3.5 and every `k`.
  `GroupingAll` states exactly that.
* **Claims the source does not prove stay out of the target (R13).** Tan prints Proposition 3.4
  without proof (p. 5), and the facts `t(1), …, t(2^k − 1) ∈ {n − k + 1, …, n}` (p. 6) and
  `t(2^k + i) = t(i)` (p. 7) only as reasons ("since"). By the default of AGENTS.md §3 step 2
  (rule 5) they are not part of the target. They are proved as the lemmas `prop34` and
  `tposBlocks` (issue USYN-11), which the proof uses, and they remain conjuncts of `Statement`.

`Statement2` is `Statement` with `Grouping` replaced by `GroupingAll` and without `Prop34` and
`TposBlocks`. `TposRange` (the range `t_n(i) ∈ [n]` of Definition 3.3), `TanTheorem35` and
`Converse` (block `recursivecsd` (d); Tan's proof of Lemma 4.3, p. 9: it "follows from the
recursive CS decomposition in Theorem 3.5 (see also Equation (3))") are unchanged. Every
definition used here is in `Statement.lean`: `tpos`, `IsMCSingle`, `IsMCLast`, `oprod`.
`QAlgLib.RECURSIVECSD.Main` states `statement2 : Statement2`.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT

/-- **Eqs. (3)–(4) for every factorization of Theorem 3.5** (Tan25 §4, pp. 6–7), with `n = c + k`
and Tan's `k ∈ [n − 1]` (`c, k ≥ 1`). Let `U ∈ U(2ⁿ)` and `U = U₁U₂ ⋯ U_{2ⁿ−1}` with each `U_i`
unitary and a multi-controlled single-qubit unitary targeting `t_n(i)`, as Theorem 3.5 gives.
Then for every `j ∈ {0, …, 2^c − 1}`, `W_j := U_{j·2^k+1} ⋯ U_{j·2^k+2^k−1}` is a `c`-fold
controlled `k`-qubit unitary on the last `k` qubits (Eq. (3)), and
`U = W₀ ∏_{j=1}^{2^c−1} (U_{j·2^k} W_j)` (Eq. (4), the product in order of increasing `j`). -/
def GroupingAll : Prop :=
  ∀ c k : ℕ, 1 ≤ c → 1 ≤ k → ∀ U ∈ unitaryGroup (Qubits (c + k)) ℂ, ∀ F : ℕ → Op (c + k),
    (∀ i, 1 ≤ i → i < 2 ^ (c + k) →
      F i ∈ unitaryGroup (Qubits (c + k)) ℂ ∧ IsMCSingle (tpos (c + k) i) (F i)) →
    U = oprod F 1 (2 ^ (c + k) - 1) →
      (∀ j, j < 2 ^ c → IsMCLast c k (oprod F (j * 2 ^ k + 1) (2 ^ k - 1))) ∧
      U = oprod F 1 (2 ^ k - 1) *
        oprod (fun j => F (j * 2 ^ k) * oprod F (j * 2 ^ k + 1) (2 ^ k - 1)) 1 (2 ^ c - 1)

/-- **The target of item `RECURSIVECSD`, since 2026-12-08** (reading choices R12 and R13). -/
def Statement2 : Prop := TposRange ∧ TanTheorem35 ∧ GroupingAll ∧ Converse

end QAlgLib.RECURSIVECSD
