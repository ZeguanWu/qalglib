import QAlgLib.BOOLORCL.Statement

/-!
# BOOLORCL: the second statement, limited to what the cited proof proves

`Statement.lean` (frozen 2026-12-08, unchanged) claims the bound `c √(r · 2^n)` for every `r ≥ 1`.
The printed proofs reach that bound only for `r ≤ 2^n`; for larger `r` it rested on a derivation
supplied by the item. Owner's instruction of 2026-12-08 (Dongwei): no derivations of our own. This
file states what the cited proof gives (`items/BOOLORCL/ITEM.md`, R9). The definitions
`boolOracle`, `signOracle` and the claim `SignOracle` are those of `Statement.lean`; the model is
item `CTMODEL`'s `HasExactImpl` (clean ancillas, returned jointly; T-count of the same program).

## Source (rendered pages read on 2026-12-08)

Low–Kliuchnikov–Schaeffer, arXiv:1812.00954v2 (`LKS18`), App. C, proof of Theorem 2 (p. 16), for
`f : {0,1}^n → {0,1}^b` and `N = 2^n`:

* "Divide the input into `n − k` and `k` bit pieces, where `k` is to be determined later."
* "Computing `f̂(x_hi)` uses ... `O(2^{n−k})` T gates ... The rest of the circuit has `O(b2^k)`
  ancillas ... and uses `O(b2^k)` T gates"; "We only need `O(2^{n−k})` qubits to store
  `e^{(n−k)}(x_hi)`", computing the parities one at a time.
* "Since the T gate count is `O(2^{n−k} + b2^k)`, we set `k` such that `2^k ≈ √(N/b)`, and it
  becomes `O(√(bN))`." This choice of `k` needs `b ≤ N`.

## Claims

* `LookupSplit`: the count before `k` is chosen, for every `k ≤ n`.
* `BooleanOracleLe`: Tan25 Lemma 2.3 (= GKW24 Lemma 2.1 = Liu26 Lemma 1, first paragraph), for
  `1 ≤ r ≤ 2^n`. **Excluded:** the printed lemma's case `r > 2^n`, which the cited proof does not
  cover (AGENTS.md §2 rule 5). There `LookupSplit` at `k = 0` gives `c (2^n + r)`.
* `SignOracle` (YZZ26 Lemma II.3 = Liu26 Lemma 1, second paragraph), unchanged: it needs only
  `r = 1`.
-/

namespace QAlgLib.BOOLORCL

open QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- **LKS18 App. C, proof of Theorem 2, before `k` is chosen**: there is an absolute constant `c`
such that for all `n`, `k ≤ n`, `r ≥ 1` and every `f : {0,1}^n → {0,1}^r`, the oracle `U_f` has an
exact Clifford+T implementation with at most `c (2^{n−k} + r 2^k)` T gates and at most
`c (2^{n−k} + r 2^k)` clean ancillas. -/
def LookupSplit : Prop :=
  ∃ c : ℝ, ∀ (n r k : ℕ), k ≤ n → 1 ≤ r → ∀ f : Qubits n → Qubits r,
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * (2 ^ (n - k) + (r : ℝ) * 2 ^ k) ∧
      (m : ℝ) ≤ c * (2 ^ (n - k) + (r : ℝ) * 2 ^ k) ∧ HasExactImpl (boolOracle f) ℓ m

/-- **Tan25 Lemma 2.3 in the range its cited proof covers**, `1 ≤ r ≤ 2^n`: at most
`c √(r · 2^n)` T gates and at most `c √(r · 2^n)` ancillas. -/
def BooleanOracleLe : Prop :=
  ∃ c : ℝ, ∀ (n r : ℕ), 1 ≤ r → r ≤ 2 ^ n → ∀ f : Qubits n → Qubits r,
    ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ c * Real.sqrt ((r : ℝ) * 2 ^ n) ∧
      (m : ℝ) ≤ c * Real.sqrt ((r : ℝ) * 2 ^ n) ∧ HasExactImpl (boolOracle f) ℓ m

/-- **The second statement of item `BOOLORCL`**. -/
def Statement2 : Prop :=
  LookupSplit ∧ BooleanOracleLe ∧ SignOracle

end

end QAlgLib.BOOLORCL
