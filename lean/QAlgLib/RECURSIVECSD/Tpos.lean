import QAlgLib.RECURSIVECSD.Statement

/-!
# RECURSIVECSD: the position of the rightmost 1 (Definition 3.3, Proposition 3.4)

`tpos n i` is `n − b` for `b` the lowest set bit of `i` (`tpos_eq`); from this:
* `tposRange`: Definition 3.3's `t_n(i) ∈ [n]`;
* `prop34`: Tan25 Proposition 3.4, stated there without proof (issue USYN-11), from
  `testBit (2^{n−1} + i) b = testBit i b` for `b < n − 1`;
* `tposBlocks`: `t(j·2^k + i) = t(i) ∈ {n − k + 1, …, n}` (Tan25 §4, p. 6), from
  `testBit (2^k·j + i) b = testBit i b` for `b < k`;
* `tpos_two_pow`, `tpos_add`: `t_k(2^{k−1}) = 1` (the target of `D`) and
  `t_{c+k}(i) = c + t_k(i)` for `i ∈ [2^k − 1]`, used by the recursion.
-/

namespace QAlgLib.RECURSIVECSD

/-- The lowest set bit of a nonzero number. -/
lemma exists_lowest {i : ℕ} (hi : i ≠ 0) :
    ∃ b, i.testBit b = true ∧ ∀ b', b' < b → i.testBit b' = false := by
  classical
  have h := Nat.exists_testBit_of_ne_zero hi
  refine ⟨Nat.find h, Nat.find_spec h, fun b' hb' => ?_⟩
  have := Nat.find_min h hb'
  simpa using this

/-- A set bit of `i < 2ⁿ` is below `n`. -/
lemma lt_of_testBit {n i b : ℕ} (hi : i < 2 ^ n) (hb : i.testBit b = true) : b < n := by
  by_contra h
  have : i < 2 ^ b := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_lt_two_pow this] at hb
  exact absurd hb (by simp)

/-- **`t_n(i) = n − b`** for `b` the lowest set bit of `i`, when `b < n`. -/
lemma tpos_eq {n i b : ℕ} (hb : i.testBit b = true) (hbn : b < n)
    (hlow : ∀ b', b' < b → i.testBit b' = false) : tpos n i = n - b := by
  unfold tpos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ => ⟨by omega, by rwa [show n - (n - b) = b by omega]⟩, ?_⟩
  rintro p hp hpn ⟨-, hP⟩
  rw [hlow (n - p) (by omega)] at hP
  exact absurd hP (by simp)

/-- **Definition 3.3's range** (the claim `TposRange`). -/
theorem tposRange : TposRange := by
  intro n i hi hin
  obtain ⟨b, hb, hlow⟩ := exists_lowest (by omega : i ≠ 0)
  have hbn := lt_of_testBit hin hb
  rw [tpos_eq hb hbn hlow]
  omega

/-- **Tan25 Proposition 3.4** (the claim `Prop34`), stated there without proof (issue USYN-11). -/
theorem prop34 : Prop34 := by
  intro n i hi hin
  obtain ⟨b, hb, hlow⟩ := exists_lowest (by omega : i ≠ 0)
  have hbn := lt_of_testBit hin hb
  have hn : 2 ≤ n := by
    by_contra h
    interval_cases n <;> simp at hin <;> omega
  have hsame : ∀ b', b' < n - 1 → (i + 2 ^ (n - 1)).testBit b' = i.testBit b' := by
    intro b' hb'
    rw [add_comm]
    exact Nat.testBit_two_pow_add_gt hb' i
  have h₁ : tpos n i = n - b := tpos_eq hb (by omega) hlow
  have h₂ : tpos n (i + 2 ^ (n - 1)) = n - b :=
    tpos_eq (by rw [hsame b hbn]; exact hb) (by omega)
      (fun b' hb' => by rw [hsame b' (by omega)]; exact hlow b' hb')
  have h₃ : tpos (n - 1) i = n - 1 - b := tpos_eq hb hbn hlow
  refine ⟨by rw [h₁, h₂], by rw [h₂, h₃]; omega, by rw [h₃]; omega⟩

/-- `testBit (j·2^k + i) b = testBit i b` for `b < k` and `i < 2^k`. -/
lemma testBit_block {k j i b : ℕ} (hi : i < 2 ^ k) (hb : b < k) :
    (j * 2 ^ k + i).testBit b = i.testBit b := by
  rw [mul_comm, Nat.testBit_two_pow_mul_add j hi, ite_eq_left hb]

/-- **The facts about `t` before Eq. (3)** (the claim `TposBlocks`). -/
theorem tposBlocks : TposBlocks := by
  intro c k j i hi hik _hj
  obtain ⟨b, hb, hlow⟩ := exists_lowest (by omega : i ≠ 0)
  have hbk := lt_of_testBit hik hb
  have h₁ : tpos (c + k) i = c + k - b := tpos_eq hb (by omega) hlow
  have h₂ : tpos (c + k) (j * 2 ^ k + i) = c + k - b :=
    tpos_eq (by rw [testBit_block hik hbk]; exact hb) (by omega)
      (fun b' hb' => by rw [testBit_block hik (by omega)]; exact hlow b' hb')
  refine ⟨by rw [h₁, h₂], by rw [h₁]; omega, by rw [h₁]; omega⟩

/-- `t_k(2^{k−1}) = 1`: the target of Theorem 3.2's `D` is the first qubit. -/
lemma tpos_two_pow {k : ℕ} (hk : 1 ≤ k) : tpos k (2 ^ (k - 1)) = 1 := by
  rw [tpos_eq (b := k - 1) (by simp) (by omega)
    (fun b' hb' => by simp [Nat.testBit_two_pow]; omega)]
  omega

/-- `t_{c+k}(i) = c + t_k(i)` for `i ∈ [2^k − 1]`. -/
lemma tpos_add {c k i : ℕ} (hi : 1 ≤ i) (hik : i < 2 ^ k) : tpos (c + k) i = c + tpos k i := by
  obtain ⟨b, hb, hlow⟩ := exists_lowest (by omega : i ≠ 0)
  have hbk := lt_of_testBit hik hb
  rw [tpos_eq hb (by omega) hlow, tpos_eq hb hbk hlow]
  omega

/-- `t_{j·2^k}` for `j ∈ [2^c − 1]`: `t_{c+k}(j·2^k) = t_c(j) ∈ [c]`, so `U_{j·2^k}` of Eq. (4)
targets one of the first `c` qubits (a consequence, not part of the frozen statement). -/
lemma tpos_mul_two_pow {c k j : ℕ} (hj : 1 ≤ j) (hjc : j < 2 ^ c) :
    tpos (c + k) (j * 2 ^ k) = tpos c j := by
  obtain ⟨b, hb, hlow⟩ := exists_lowest (by omega : j ≠ 0)
  have hbc := lt_of_testBit hjc hb
  have hbit : ∀ b', (j * 2 ^ k).testBit (b' + k) = j.testBit b' := fun b' => by
    rw [Nat.testBit_mul_two_pow]; simp
  rw [tpos_eq hb hbc hlow, tpos_eq (b := b + k) (by rw [hbit]; exact hb) (by omega)]
  · omega
  · intro b' hb'
    rw [Nat.testBit_mul_two_pow]
    by_cases h : k ≤ b'
    · simp only [h, decide_true, Bool.true_and]
      exact hlow _ (by omega)
    · simp [h]

end QAlgLib.RECURSIVECSD
