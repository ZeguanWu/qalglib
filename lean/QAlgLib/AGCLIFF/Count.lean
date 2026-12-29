import QAlgLib.AGCLIFF.Lemma5
import QAlgLib.GKWLOWER.Main

/-!
# AGCLIFF: the counts

Item `AGCLIFF` (`items/AGCLIFF/ITEM.md`). Routine consequences of AG04 Lemma 5:

* `circuitCount`, the target (AG04's count, §VI p. 10, in its upper half): one circuit for each final
  tableau that occurs. By Lemma 5 every circuit is equivalent to the chosen circuit with its final
  tableau, and there are `2^{2n(2n+1)}` tableaus (AG04 §III, p. 4; item `STABSIM`'s `tableauBits`).
* `cliffordUnitaryCount`: the operators of the chosen circuits. Every element of item `PAULI`'s
  Clifford group is a global phase times the operator of a circuit (`PAULI`'s
  `exists_circuit_of_clifford`, Got98 §III), and that circuit is equivalent to a chosen one.
* `cliffordCount`: item `GKWLOWER`'s `CliffordCount`, with the constant `6`: `2K(2K + 1) ≤ 6K²`.
* `theorem_4_3_restricted`: item `GKWLOWER`'s target, from its `theorem_4_3_of_cliffordCount`.
-/

namespace QAlgLib.AGCLIFF

open Matrix QAlgLib.CIRCUIT QAlgLib.PAULI
open QAlgLib.STABSIM (Tableau)

noncomputable section

/-- **The target: at most `2^{2n(2n+1)}` unitary stabilizer circuits up to equivalence** (the upper
half of AG04's `2^{Θ(n²)}`, p. 10). -/
theorem circuitCount : CircuitCount := by
  intro n
  classical
  let R := {T : Tableau n // ∃ C : Circuit CliffordGate n, finalTableau C = T}
  let e := Fintype.equivFin R
  refine ⟨Fintype.card R, fun i => (e.symm i).2.choose, ?_, fun C => ?_⟩
  · calc Fintype.card R ≤ Fintype.card (Tableau n) := Fintype.card_subtype_le _
      _ = 2 ^ (2 * n * (2 * n + 1)) := STABSIM.tableauBits n
  · refine ⟨e ⟨finalTableau C, C, rfl⟩, (lemma5 n C _).2 ?_⟩
    have h1 := (e.symm (e ⟨finalTableau C, C, rfl⟩)).2.choose_spec
    rw [h1, e.symm_apply_apply]

/-- **At most `2^{2K(2K+1)}` Clifford unitaries up to a scalar factor.** -/
theorem cliffordUnitaryCount : CliffordUnitaryCount := by
  intro K
  classical
  obtain ⟨m, D, hm, hD⟩ := circuitCount K
  refine ⟨Finset.univ.image fun i => uC (D i), ?_, fun U hU => ?_⟩
  · calc (Finset.univ.image fun i => uC (D i)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_image_le
      _ = m := by simp
      _ ≤ 2 ^ (2 * K * (2 * K + 1)) := hm
  · obtain ⟨C, c, -, hUC⟩ := exists_circuit_of_clifford hU
    obtain ⟨i, hi⟩ := hD C
    obtain ⟨c', -, hop⟩ := op_eq_of_equivalent hi
    refine ⟨uC (D i), Finset.mem_image_of_mem _ (Finset.mem_univ i), c * c', ?_⟩
    rw [hUC, hop, smul_smul, coe_uC]

/-- `2K(2K + 1) ≤ 6K²`. -/
lemma tableau_bits_le (K : ℕ) : 2 * K * (2 * K + 1) ≤ 6 * K ^ 2 := by
  have hK : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  calc 2 * K * (2 * K + 1) = 4 * K ^ 2 + 2 * K := by ring
    _ ≤ 4 * K ^ 2 + 2 * K ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hK) _
    _ = 6 * K ^ 2 := by ring

/-- **Item `GKWLOWER`'s condition `CliffordCount`**, with the constant `6`. -/
theorem cliffordCount : QAlgLib.GKWLOWER.CliffordCount := by
  refine ⟨6, by norm_num, fun K => ?_⟩
  obtain ⟨S, hS, hcov⟩ := cliffordUnitaryCount K
  refine ⟨S, ?_, hcov⟩
  have h1 : (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * K * (2 * K + 1)) := by exact_mod_cast hS
  have h2 : ((2 * K * (2 * K + 1) : ℕ) : ℝ) ≤ 6 * (K : ℝ) ^ 2 := by
    exact_mod_cast tableau_bits_le K
  calc (S.card : ℝ) ≤ (2 : ℝ) ^ (2 * K * (2 * K + 1)) := h1
    _ = (2 : ℝ) ^ ((2 * K * (2 * K + 1) : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (6 * (K : ℝ) ^ 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- **Item `GKWLOWER`'s target**, GKW24 Theorem 4.3 in the range of `GKWLOWER`'s R3, with no
condition. -/
theorem theorem_4_3_restricted : QAlgLib.GKWLOWER.Theorem_4_3_restricted :=
  QAlgLib.GKWLOWER.theorem_4_3_of_cliffordCount cliffordCount

end

end QAlgLib.AGCLIFF
