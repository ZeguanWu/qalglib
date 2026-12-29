import QAlgLib.RECURSIVECSD.Recursion
import QAlgLib.RECURSIVECSD.Statement2

/-!
# RECURSIVECSD: main theorem

`statement2 : Statement2` (`QAlgLib.RECURSIVECSD.Statement2`, the target since 2026-12-08) and
`statement : Statement` (`QAlgLib.RECURSIVECSD.Statement`, the first reading):
* `tposRange`, `prop34`, `tposBlocks` (`Tpos.lean`): Definition 3.3's range, Proposition 3.4
  (issue USYN-11) and the facts about `t` before Eq. (3);
* `tanTheorem35`: Tan25 Theorem 3.5, `recursive` at `c = 0`, `k = n`;
* `groupingAll`: Eqs. (3)–(4) for every factorization as in Theorem 3.5: each factor of `W_j`
  targets a qubit `t_n(j·2^k + i) = t_n(i) ≥ c + 1` (`supp_of_isMCSingle`), so `W_j` has
  `Supp {j ≥ c}` and is `ucOp V` (`isMCLast_of_supp`); the equation is `oprod_regroup` at
  `m = 2^c`;
* `grouping`: the first reading's form, `groupingAll` at the factors of `tanTheorem35`;
* `converse`: `recursive` at `c`, `k` for `W = ucOp V`, with `t_n(i) = c + t_k(i)` (`tpos_add`).

For later items (`tanucu`, `tanusyn`, `liuselect`) the claims are used through `statement` or
its parts; `tpos_mul_two_pow` (`Tpos.lean`) adds that `U_{j·2^k}` of Eq. (4) targets one of the
first `c` qubits.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT

noncomputable section

/-- The factors of `recursive` are multi-controlled single-qubit unitaries in Tan's indexing. -/
lemma factors_isMCSingle {n c k : ℕ} (hn : c + k = n) {F : ℕ → Op n}
    (hF : ∀ i, 1 ≤ i → i < 2 ^ k → F i ∈ unitaryGroup (Qubits n) ℂ ∧
      Supp (fun j => (j : ℕ) = c + tpos k i - 1) (F i)) :
    ∀ i, 1 ≤ i → i < 2 ^ k → F i ∈ unitaryGroup (Qubits n) ℂ ∧
      IsMCSingle (tpos n i) (F i) := by
  subst hn
  intro i hi hik
  obtain ⟨hu, hs⟩ := hF i hi hik
  have hr := tposRange k i hi hik
  rw [tpos_add hi hik]
  exact ⟨hu, isMCSingle_of_supp (by omega) (by omega) hu hs⟩

/-- **Tan25 Theorem 3.5** (the claim `TanTheorem35`). -/
theorem tanTheorem35 : TanTheorem35 := by
  intro n hn U hU
  obtain ⟨F, hF, hU'⟩ := recursive (n := n) n (by omega) 0 (Nat.zero_add n) U hU
    (fun x y j hj _ => absurd (Nat.zero_le _) hj)
  exact ⟨F, factors_isMCSingle (Nat.zero_add n) hF, hU'⟩

/-- A multi-controlled single-qubit unitary on Tan's qubit `q` has `Supp {q − 1}`. -/
lemma supp_of_isMCSingle {n q : ℕ} {U : Op n} (h : IsMCSingle q U) :
    Supp (fun j => (j : ℕ) = q - 1) U := by
  obtain ⟨t, ht, V, -, rfl⟩ := h
  intro x y j hj hxy
  refine mcOne_apply_of_not_agree _ _ fun hag => hxy (hag j fun hjt => hj ?_)
  rw [hjt]
  omega

/-- **Eqs. (3)–(4) for every factorization of Theorem 3.5** (the claim `GroupingAll`). -/
theorem groupingAll : GroupingAll := by
  intro c k _ _ U _ F hF hU'
  refine ⟨fun j hj => ?_, ?_⟩
  · have hk2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : ∀ i, j * 2 ^ k + 1 ≤ i → i < j * 2 ^ k + 1 + (2 ^ k - 1) → i < 2 ^ (c + k) := by
      intro i _ hi
      have : (j + 1) * 2 ^ k ≤ 2 ^ c * 2 ^ k := Nat.mul_le_mul_right _ hj
      rw [pow_add]; rw [add_mul, one_mul] at this; omega
    refine isMCLast_of_supp ?_ ?_
    · exact oprod_induction (one_mem _) (fun a b ha hb => mul_mem ha hb) F _ _
        fun i hi hi' => (hF i (by omega) (hlt i hi hi')).1
    · refine oprod_induction (supp_one _) (fun a b ha hb => ha.mul hb) F _ _ fun i hi hi' => ?_
      refine (supp_of_isMCSingle (hF i (by omega) (hlt i hi hi')).2).mono fun w hw => ?_
      obtain ⟨i', rfl⟩ : ∃ i', i = j * 2 ^ k + i' := ⟨i - j * 2 ^ k, by omega⟩
      have hb := tposBlocks c k j i' (by omega) (by omega) hj
      rw [hw, hb.1]
      omega
  · have := oprod_regroup F k (m := 2 ^ c) Nat.one_le_two_pow
    rw [← pow_add] at this
    rw [← this]
    exact hU'

/-- **Eqs. (3)–(4)** for the factors of Theorem 3.5 (the claim `Grouping`). -/
theorem grouping : Grouping := by
  intro c k hc hk U hU
  obtain ⟨F, hF, hU'⟩ := tanTheorem35 (c + k) (by omega) U hU
  exact ⟨F, hF, hU', groupingAll c k hc hk U hU F hF hU'⟩

/-- **The converse, block `recursivecsd` (d)** (the claim `Converse`). -/
theorem converse : Converse := by
  rintro c k - hk W ⟨V, hV, rfl⟩
  obtain ⟨F, hF, hW⟩ := recursive k hk c rfl (ucOp V) (ucOp_mem_unitaryGroup hV) (supp_ucOp V)
  exact ⟨F, factors_isMCSingle rfl hF, hW⟩

/-- **The target of item `RECURSIVECSD`** (second reading, since 2026-12-08). -/
theorem statement2 : Statement2 :=
  ⟨tposRange, tanTheorem35, groupingAll, converse⟩

/-- **The first reading's statement of item `RECURSIVECSD`.** -/
theorem statement : Statement :=
  ⟨tposRange, prop34, tposBlocks, tanTheorem35, grouping, converse⟩

end

end QAlgLib.RECURSIVECSD
