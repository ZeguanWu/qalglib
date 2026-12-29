import QAlgLib.BOOLORCL.Statement2
import QAlgLib.BOOLORCL.Sanity

/-!
# BOOLORCL: sanity checks for the second statement

* `statement2_hyps`: for every `n` and `k ≤ n` the hypotheses hold together with a nonzero `f`, at
  both ends of the range of `r` (`r = 1` and `r = 2^n`). The empty program does not implement `U_f`
  for a nonzero `f` (`Sanity.lean`, `not_exactImpl_nil_bool`), so the claims are not trivial.
* `booleanOracleLe_of_booleanOracle`: `BooleanOracleLe` says no more than the printed lemma.
-/

namespace QAlgLib.BOOLORCL

open QAlgLib.CIRCUIT QAlgLib.CTMODEL

theorem statement2_hyps (n : ℕ) :
    (1 ≤ 1 ∧ 1 ≤ 2 ^ n ∧ ∃ f : Qubits n → Qubits 1, f ≠ 0) ∧
      (1 ≤ 2 ^ n ∧ 2 ^ n ≤ 2 ^ n ∧ ∃ f : Qubits n → Qubits (2 ^ n), f ≠ 0) := by
  have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  refine ⟨⟨le_rfl, h, fun _ _ => 1, fun e => ?_⟩, ⟨h, le_rfl, fun _ _ => 1, fun e => ?_⟩⟩
  · exact absurd (congrFun (congrFun e 0) 0) (by simp)
  · exact absurd (congrFun (congrFun e 0) ⟨0, h⟩) (by simp)

theorem booleanOracleLe_of_booleanOracle (h : BooleanOracle) : BooleanOracleLe := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n r hr _ f => hc n r hr f⟩

end QAlgLib.BOOLORCL
