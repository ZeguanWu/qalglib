import QCertBench.HUBBARDEND.Statement
import QCertBench.KITAEVCHAIN.Decomp

/-!
# HUBBARDEND: rotations on wires (proof helpers for Eq. (S57))

* Pauli rotations commute when, on every wire, one letter is `I` or the letters agree
  (`pauliRot_commute`), in particular on disjoint wires and for `Z`-type strings; `R_xzx` and `R_yzy` on the
  same three wires commute too, since their letters anticommute on two wires (`xzx_comm_yzy`).
* The on-site factors commute with each other and with the hopping factors on later wires.
* One-qubit gates as layers (`lay`): a product of one-qubit gates on wires is one tensor product.
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.KITAEVMBQC QCertBench.HUBBARDMBQC
open QCertBench.KITAEVCHAIN (onW rzzW onW_eq onW_mul prodOp_comm)

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable {n : ℕ}

/-! ## Commuting rotations -/

lemma pauliRot_commute_of {s t : PauliIndex n} (hP : Commute (pauliString s) (pauliString t))
    (θ θ' : ℝ) : Commute (pauliRot s θ) (pauliRot t θ') := by
  rw [pauliRot_closedForm, pauliRot_closedForm]
  have h1 := ((Commute.one_right (pauliString s)).smul_right ((Real.cos (θ' / 2) : ℂ))).sub_right
    (hP.smul_right (Complex.I * Real.sin (θ' / 2)))
  exact ((Commute.one_left _).smul_left _).sub_left (h1.smul_left _)

/-- Rotations commute when on every wire one letter is `I` or the two letters agree. -/
lemma pauliRot_commute {s t : PauliIndex n} (h : ∀ k, s k = 0 ∨ t k = 0 ∨ s k = t k) (θ θ' : ℝ) :
    Commute (pauliRot s θ) (pauliRot t θ') := by
  refine pauliRot_commute_of ?_ θ θ'
  show pauliString s * pauliString t = pauliString t * pauliString s
  rw [pauliString_eq, pauliString_eq]
  refine prodOp_comm _ _ fun k => ?_
  rcases h k with hk | hk | hk
  · rw [hk, pauliMat_zero, Matrix.one_mul, Matrix.mul_one]
  · rw [hk, pauliMat_zero, Matrix.one_mul, Matrix.mul_one]
  · rw [hk]

/-- Rotations on disjoint wires, `s` below `m` and `t` from `m` on, commute. -/
lemma pauliRot_commute_split {s t : PauliIndex n} (m : ℕ) (hs : ∀ i : Fin n, ¬ (i : ℕ) < m → s i = 0)
    (ht : ∀ i : Fin n, (i : ℕ) < m → t i = 0) (θ θ' : ℝ) : Commute (pauliRot s θ) (pauliRot t θ') :=
  pauliRot_commute (fun k => by
    by_cases hk : (k : ℕ) < m
    · exact Or.inr (Or.inl (ht k hk))
    · exact Or.inl (hs k hk)) θ θ'

/-- `Z`-type rotations commute. -/
lemma pauliRot_commute_z {s t : PauliIndex n} (hs : ∀ i, s i = 0 ∨ s i = 3) (ht : ∀ i, t i = 0 ∨ t i = 3)
    (θ θ' : ℝ) : Commute (pauliRot s θ) (pauliRot t θ') :=
  pauliRot_commute (fun k => by
    rcases hs k with h1 | h1
    · exact Or.inl h1
    · rcases ht k with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (h1.trans h2.symm))) θ θ'

/-! ## The letters of the strings -/

lemma str1_z (j i : Fin n) : str1 j 3 i = 0 ∨ str1 j 3 i = 3 := by
  rw [str1_apply]; split_ifs <;> simp

lemma str2_z (j k i : Fin n) : str2 j k 3 3 i = 0 ∨ str2 j k 3 3 i = 3 := by
  rw [str2_apply]; split_ifs <;> simp

lemma str1_below (j : Fin n) (a : Fin 4) {m : ℕ} (hj : (j : ℕ) < m) (i : Fin n) (hi : ¬ (i : ℕ) < m) :
    str1 j a i = 0 := by
  rw [str1_apply, ite_eq_right]
  rintro rfl
  exact hi hj

lemma str2_below (j k : Fin n) (a b : Fin 4) {m : ℕ} (hj : (j : ℕ) < m) (hk : (k : ℕ) < m) (i : Fin n)
    (hi : ¬ (i : ℕ) < m) : str2 j k a b i = 0 := by
  rw [str2_apply, ite_eq_right, ite_eq_right]
  · rintro rfl; exact hi hj
  · rintro rfl; exact hi hk

lemma str3_above (j k l : Fin n) (a b c : Fin 4) {m : ℕ} (hj : m ≤ (j : ℕ)) (hk : m ≤ (k : ℕ))
    (hl : m ≤ (l : ℕ)) (i : Fin n) (hi : (i : ℕ) < m) : str3 j k l a b c i = 0 := by
  rw [str3_apply, ite_eq_right, ite_eq_right, ite_eq_right]
  · rintro rfl; omega
  · rintro rfl; omega
  · rintro rfl; omega

/-- `R_xzx` and `R_yzy` on the same three wires commute: their letters anticommute on two wires. -/
lemma xzx_comm_yzy (j k l : Fin n) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (θ θ' : ℝ) :
    Commute (pauliRot (str3 j k l 1 3 1) θ) (pauliRot (str3 j k l 2 3 2) θ') := by
  refine pauliRot_commute_of ((pauliString_commute_iff _ _).2 ?_) θ θ'
  have hf : (Finset.univ.filter fun i =>
      Anticommuting (str3 j k l 1 3 1 i) (str3 j k l 2 3 2 i)) = {j, l} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      str3_apply]
    by_cases hl : i = l
    · subst hl
      simp [Anticommuting]
    · by_cases hk : i = k
      · subst hk
        simp [Anticommuting, hl, Ne.symm hjk]
      · by_cases hj : i = j
        · subst hj
          simp [Anticommuting, hl, hk]
        · simp [Anticommuting, hl, hk, hj]
  unfold anticommCount
  rw [hf, Finset.card_pair hjl]
  exact ⟨1, rfl⟩

/-! ## The on-site and hopping factors -/

/-- On-site factors commute. -/
lemma siteW_comm_siteW (n j j' : ℕ) (θ θ' : ℝ) : Commute (siteW n j θ) (siteW n j' θ') := by
  unfold siteW
  split_ifs with h h'
  · refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_ <;>
      refine Commute.mul_right (Commute.mul_right ?_ ?_) ?_ <;>
      exact pauliRot_commute_z (fun i => by first | exact str2_z _ _ i | exact str1_z _ i)
        (fun i => by first | exact str2_z _ _ i | exact str1_z _ i) _ _
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- The on-site factor of site `j` (wires `2j − 2`, `2j − 1`) commutes with the hopping factor `k`
(wires `k, k + 1, k + 2`) when `2j ≤ k`. -/
lemma siteW_comm_hopW (n j k : ℕ) (hjk : 2 * j ≤ k) (θ θ' : ℝ) :
    Commute (siteW n j θ) (hopW n k θ') := by
  unfold siteW hopW
  split_ifs with h h'
  · have sp := fun (s t : PauliIndex n) (hs : ∀ i : Fin n, ¬ (i : ℕ) < k → s i = 0)
        (ht : ∀ i : Fin n, (i : ℕ) < k → t i = 0) => pauliRot_commute_split k hs ht θ θ'
    have hb2 := str2_below (⟨2 * j - 2, by omega⟩ : Fin n) ⟨2 * j - 1, h.1⟩ 3 3
      (m := k) (show 2 * j - 2 < k by omega) (show 2 * j - 1 < k by omega)
    have hb1 := str1_below (⟨2 * j - 2, by omega⟩ : Fin n) 3 (m := k) (show 2 * j - 2 < k by omega)
    have hb1' := str1_below (⟨2 * j - 1, h.1⟩ : Fin n) 3 (m := k) (show 2 * j - 1 < k by omega)
    have ha := fun a b c : Fin 4 => str3_above (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ ⟨k + 2, h'⟩
      a b c (m := k) (show k ≤ k by omega) (show k ≤ k + 1 by omega) (show k ≤ k + 2 by omega)
    refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_ <;>
      refine Commute.mul_right ?_ ?_
    all_goals first
      | exact sp _ _ hb2 (ha _ _ _)
      | exact sp _ _ hb1 (ha _ _ _)
      | exact sp _ _ hb1' (ha _ _ _)
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-! ## One-qubit layers -/

/-- A layer of one-qubit gates, `A k` on wire `k`. -/
def lay (n : ℕ) (A : ℕ → M2) : Op n :=
  prodOp fun k : Fin n => A k

lemma onW_lay (i : ℕ) (B : M2) : onW n i B = lay n (fun k => if k = i then B else 1) := by
  rw [lay, onW_eq]

lemma lay_mul (A B : ℕ → M2) : lay n A * lay n B = lay n (fun k => A k * B k) := by
  rw [lay, lay, lay, prodOp_mul]

lemma lay_mul_assoc (A B : ℕ → M2) (X : Op n) :
    lay n A * (lay n B * X) = lay n (fun k => A k * B k) * X := by
  rw [← Matrix.mul_assoc, lay_mul]

end

end QCertBench.HUBBARDEND
