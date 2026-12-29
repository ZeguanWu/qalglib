import QAlgLib.LIUQDRIFT.Statement
import QAlgLib.LIUQSVTSIM.Statement

/-!
# LIUQDRIFT, part 3: Liu et al. Lemma 8, the QSVT clause (statement)

Item `LIUQDRIFT` (`items/LIUQDRIFT/ITEM.md`), part 3. This file defines and states; it proves
nothing. The qDRIFT sample, its product and the weighted time come from part 1 (`Statement.lean`,
frozen); the circuits, their query count and "implements" come from item LIUQSVTSIM
(`LIUQSVTSIM/Statement.lean`, frozen).

## Source (formulas checked on rendered pages, 2026-12-09)

`Liu26`: Liu et al., arXiv:2610.18589v1, Lemma 8 (p. 9); proof App. D (p. 19).

* **Lemma 8, second clause** (p. 9). In the setting of Lemma 8 (part 1: `A = ∑_k A_k` with nonzero
  Hermitian `A_k ∈ ℂ^{N×N}`, exact block encodings `U_{A_k}` with subnormalization factors `α_k > 0`,
  `0 < ε ≤ 4λ`, `p ∈ (0, 1)`, `N_q` chosen by Lemma 4 at error `ε` and failure probability `p/2`):
  "For any sample satisfying both inequalities above [`‖V − e^{iA}‖ ≤ ε` and `𝒯 ≤ (2/p)∑_k α_k`] and
  any `ξ ∈ (0, 1/2)`, QSVT implements `V` to error `ξ` using a total of
  `Q = O((1/p)∑_k α_k + N_q log(N_q/ξ))` queries to the block encodings `U_{A_k}` in total over all
  `N_q` segments, counting their inverses and singly controlled versions as well."
* **Proof** (p. 19). Lemma 3 for each segment `e^{iτ_jA_{K_j}}` with queries to `U_{A_{K_j}}` at error
  `ξ/N_q ∈ (0, 1/2)`; a common clean ancilla register, unused ancillas added where needed; the
  composition rule of Sec. II (errors add, `∑_j ξ/N_q = ξ`); `Q_j = O(α_{K_j}τ_j + log(N_q/ξ))`, so
  `Q = O(𝒯 + N_q log(N_q/ξ)) = O((1/p)∑_k α_k + N_q log(N_q/ξ))`.

## Modeling choices (reading choices R15–R17 in `ITEM.md`)

* **The circuit** (R15). QSVT "implements `V`" by one circuit per segment, run one after the other on
  `n` data qubits and a common register of `M` clean ancillas: segment `j` is a circuit `S_j` of item
  LIUQSVTSIM over the gate symbols of the block encoding `U_{A_{K_j}}` (queries `U`, `U†` and their
  singly controlled versions; Clifford, Toffoli and rotation gates), on `n + m_j` qubits with
  `m_j ≤ M`, padded with the identity on the other ancillas (item CTMODEL's `pad`). The whole circuit is
  the product of the padded segments, segment `0` first (part 1's `orderedProd` over `id`), and
  "implements `V` to error `ξ`" is item LIUQSVTSIM's `Implements` (`Liu26` Definition 1).
* **The query count** (R16). `Q = ∑_j queries(S_j)`, the number of query symbols of the same circuits
  whose product implements `V`; `O(·)` is one constant `C` chosen before everything else.
* **Order of choice** (R17). The circuits are chosen from the classical data of the source's
  preprocessing only: `n`, the norms `ν_k = ‖A_k‖` (Eq. (5) needs them, for the probabilities `ν_k/λ`
  and the times `τ_j = λ/(N_q ν_{K_j})`), the `α_k > 0` and `a_k`, `ε`, `p`, `N_q`, the sample `K` and
  `ξ`. The claim then holds for every family of `A_k` with these norms in the setting of Lemma 8 for
  which the sample meets both inequalities, and for every family of exact block encodings `U_{A_k}`
  of them: the circuits see the `A_k` only through queries (oracles stay oracles). If the `A_k`
  themselves were known before the circuits, the exact rotations of item LIUQSVTSIM's gate set would
  implement every segment with no query, and the query bound would say nothing. The two inequalities
  on the sample are hypotheses as printed, although the proof uses only the second.
-/

namespace QAlgLib.LIUQDRIFT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Lemma 8, second clause** (`Liu26` p. 9; proof p. 19). There is a constant `C` such that for all
public data (`n`, norms `ν_k`, `α_k > 0`, `a_k`, `ε > 0`, `p ∈ (0, 1)`, `N_q > 0`, a sample `K` and
`ξ ∈ (0, 1/2)`) there are circuits `S_j`, one per segment, on `n + m_j` qubits with `m_j ≤ M`, such
that for all nonzero Hermitian `A_k` with `‖A_k‖ = ν_k`, `ε ≤ 4λ` and (A1), for which `K` has
`‖V − e^{iA}‖ ≤ ε` and `𝒯 ≤ (2/p)∑_k α_k`: the circuits have at most
`C((1/p)∑_k α_k + N_q log(N_q/ξ))` queries in total, and their padded product, segment `0` first,
implements `V` to error `ξ` for all exact block encodings `U_{A_k}` with the factors `α_k`. -/
def Lemma8QSVT : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (ι : Type) [Fintype ι] (ν α : ι → ℝ) (a : ι → ℕ), (∀ k, 0 < α k) →
    ∀ ε p : ℝ, 0 < ε → 0 < p → p < 1 → ∀ Nq : ℕ, 0 < Nq → ∀ K : Fin Nq → ι,
      ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 2 →
        ∃ (M : ℕ) (m : Fin Nq → ℕ) (hm : ∀ j, m j ≤ M)
          (S : (j : Fin Nq) → Circuit (LIUQSVTSIM.Sym (a (K j)) n) (n + m j)),
          ∀ A : ι → Op n, (∀ k, (A k).IsHermitian) → (∀ k, A k ≠ 0) → (∀ k, ‖A k‖ = ν k) →
            ε ≤ 4 * lam A → MeetsA1 (lam A) (2 ^ n) ε (p / 2) Nq →
            K ∈ Accurate A ε Nq → weightedTime α A Nq K ≤ 2 / p * ∑ k, α k →
              (∑ j, LIUQSVTSIM.queries (S j) : ℝ) ≤
                  C * (1 / p * ∑ k, α k + Nq * Real.log (Nq / ξ)) ∧
                ∀ U : (k : ι) → Op (a k + n),
                  (∀ k, BLOCKENC.IsBlockEncoding (α k) (a k) 0 (A k) (U k)) →
                  LIUQSVTSIM.Implements
                    (orderedProd (fun j => CTMODEL.pad (Nat.add_le_add_left (hm j) n)
                      (Circuit.eval (LIUQSVTSIM.Sym.mat (U (K j))) (S j))) id)
                    (orderedProd (segment A Nq) K) ξ

/-- **The target, part 3**: the second clause of Lemma 8. -/
structure StatementPart3 : Prop where
  lemma8QSVT : Lemma8QSVT

end

end QAlgLib.LIUQDRIFT
