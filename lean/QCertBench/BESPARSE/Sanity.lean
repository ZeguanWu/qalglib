import QCertBench.BESPARSE.Statement
import QCertBench.BESPARSE.Basic
import QCertBench.BESPARSE.Main

/-!
# BESPARSE: non-vacuity and reading checks

Not part of the proof. Written with the statement, before the freeze. The hypotheses of `Lemma48`
hold together, with oracles given as permutation matrices, in these cases:
* `zero_hyps`: the zero matrix, for every `w` and all `s_r, s_c < 2^w`, every `b`;
* `identity_hyps`: the identity matrix (a permutation matrix), `s_r = s_c = 1`, for every `w`,
  including `w = 0`;
* `dense_hyps`: the sparsity and index-oracle hypotheses for any matrix with no zero entry,
  `s_r = s_c = 2^w`, for every `w`; `explicit_hyps` is all hypotheses for the `2 × 2` matrix
  `[[1/2, i/2], [−1/2, 1/4]]`, which is neither symmetric nor real;
* `ones_hyps` (added after the review, Astra's note N1): all hypotheses for the matrix with every entry
  `1`, `s_r = s_c = 2^w`, for every `w` and `b`.

Reading checks:
* `sparsity_le_of_row`, `sparsity_le_of_col`: the printed oracles force `s_r, s_c ≤ 2^w`;
* `no_row_oracle_of_overflow`: for `s_r = 2^w` the printed padding `k + 2^w` does not fit the
  `(w + 1)`-qubit register, so no `O_r` exists when a row has fewer than `2^w` nonzero entries
  (issue BE-8);
* `entry_of_value`: HAMSIM's value oracle is an entry oracle;
* `not_blockEncoding_zero`: `α = √(s_r s_c) = 0` is never a block-encoding, so `1 ≤ s_r, s_c`.

Added after the proof, since they use it (the import of `Main` was added then; nothing above
changed):
* `printed_eps`: the printed `(√(s_r s_c), w + 3, ε)` for every `ε ≥ 0` (reading R8);
* `explicit_block`: on `[[1/2, i/2], [−1/2, 1/4]]` the block is `A/2`, with entry `(0, 1)` equal to
  `i/4` and entry `(1, 0)` equal to `−1/4`: the block is `A`, not its transpose (`−1/4` at `(0, 1)`)
  or its conjugate (`−i/4` at `(0, 1)`) (reading R12).
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT QCertBench.Sparse QCertBench.BLOCKENC Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {w : ℕ}

/-! ## Labels used by the examples -/

lemma append_add {m n : ℕ} (a c : Qubits m) (b d : Qubits n) :
    Fin.append a b + Fin.append c d = Fin.append (a + c) (b + d) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun j => ?_) t <;> simp

lemma qadd_cancel3 {n : ℕ} (a b c : Qubits n) : a + b + c + b + c = a := by
  funext t
  simp only [Pi.add_apply]
  generalize a t = p
  generalize b t = q
  generalize c t = r
  revert p q r
  decide

/-- The label of the number `2^w` in a `(1 + w)`-qubit register: the first bit `1`, then `0`. -/
def hiBit : Qubits (1 + w) :=
  Fin.append (1 : Qubits 1) 0

lemma toNat_append_one (t : Qubits w) : toNat (Fin.append (1 : Qubits 1) t) = 2 ^ w + toNat t := by
  rw [toNat_append, toNat_one_qubit]
  simp

lemma idx_add_hiBit (t : Qubits w) : idx t + hiBit = Fin.append (1 : Qubits 1) t := by
  rw [idx, hiBit, append_add]
  simp

lemma toNat_idx_add_hiBit (t : Qubits w) : toNat (idx t + hiBit) = toNat t + 2 ^ w := by
  rw [idx_add_hiBit, toNat_append_one, add_comm]

/-- The label of the number `1` in a `(1 + w)`-qubit register. -/
def oneL : Qubits (1 + w) :=
  ofNat (1 + w) 1

lemma toNat_oneL : toNat (oneL (w := w)) = 1 :=
  toNat_ofNat (Nat.one_lt_two_pow (by omega))

/-! ## The zero matrix, `s_r, s_c < 2^w` -/

lemma nnz_zero (v : Qubits w → ℂ) (hv : ∀ j, v j = 0) : nnz v = 0 := by
  simp [nnz, hv]

lemma listsNonzeros_zero (v : Qubits w → ℂ) (hv : ∀ j, v j = 0) (pos : ℕ → Qubits w) :
    ListsNonzeros v pos := by
  refine ⟨fun k h1 h2 => ?_, fun k k' h1 h2 _ _ _ => ?_, fun j hj => absurd (hv j) hj⟩ <;>
    rw [nnz_zero v hv] at h2 <;> omega

/-- **The zero matrix**: for every `w`, `b` and `s_r, s_c < 2^w`, the hypotheses of `Lemma48` hold,
with `O_r` and `O_c` flipping the first bit of the position register (`k ↦ k + 2^w`) and `O_A = I`
for the decoding `0`. -/
theorem zero_hyps (w b sr sc : ℕ) (hr : sr < 2 ^ w) (hc : sc < 2 ^ w) :
    (∀ i j, ‖(0 : Op w) i j‖ ≤ 1) ∧ IsRowSparse sr (0 : Op w) ∧ IsColSparse sc (0 : Op w) ∧
      IsRowIndexOracle sr (0 : Op w) (perm fun z => z + Fin.append 0 hiBit) ∧
      IsColIndexOracle sc (0 : Op w) (perm fun z => z + Fin.append hiBit 0) ∧
      IsEntryOracle (fun _ : Qubits b => (0 : ℂ)) (0 : Op w) 1 := by
  refine ⟨fun i j => by simp, fun j => by simp, fun k => by simp, ⟨?_, fun _ _ => 0,
    fun i => listsNonzeros_zero _ (fun j => rfl) _, fun i k hk1 hk2 => ?_⟩, ⟨?_, fun _ _ => 0,
    fun j => listsNonzeros_zero _ (fun i => rfl) _, fun j l hl1 hl2 => ?_⟩,
    ⟨one_mem _, fun i j => ⟨0, rfl, by rw [act_one]; rfl⟩⟩⟩
  · exact perm_mem_unitaryGroup fun z => qadd_cancel_right _ _
  · have hk : k < 2 ^ w := by omega
    refine ⟨idx (ofNat w k), idx (ofNat w k) + hiBit, by rw [toNat_idx, toNat_ofNat hk], ?_, ?_⟩
    · rw [toNat_idx_add_hiBit, toNat_ofNat hk, gslwIndex, nnz_zero (fun j => (0 : Op w) i j) (fun j => rfl),
        if_neg (by omega)]
    · rw [act_perm_ket, append_add, add_zero]
  · exact perm_mem_unitaryGroup fun z => qadd_cancel_right _ _
  · have hl : l < 2 ^ w := by omega
    refine ⟨idx (ofNat w l), idx (ofNat w l) + hiBit, by rw [toNat_idx, toNat_ofNat hl], ?_, ?_⟩
    · rw [toNat_idx_add_hiBit, toNat_ofNat hl, gslwIndex, nnz_zero (fun i => (0 : Op w) i j) (fun i => rfl),
        if_neg (by omega)]
    · rw [act_perm_ket, append_add, add_zero]

/-! ## The identity matrix, `s_r = s_c = 1` -/

lemma nnz_one_row (i : Qubits w) : nnz (fun j => (1 : Op w) i j) = 1 := by
  have h : (Finset.univ.filter fun j => (1 : Op w) i j ≠ 0) = {i} := by
    ext j
    simp [Matrix.one_apply, eq_comm]
  rw [nnz, h, Finset.card_singleton]

lemma nnz_one_col (j : Qubits w) : nnz (fun i => (1 : Op w) i j) = 1 := by
  have h : (Finset.univ.filter fun i => (1 : Op w) i j ≠ 0) = {j} := by
    ext i
    simp [Matrix.one_apply]
  rw [nnz, h, Finset.card_singleton]

lemma listsNonzeros_one_row (i : Qubits w) : ListsNonzeros (fun j => (1 : Op w) i j) fun _ => i := by
  rw [ListsNonzeros, nnz_one_row]
  refine ⟨fun k _ _ => by simp, fun k k' _ _ _ _ _ => by omega, fun j hj => ⟨1, le_rfl, le_rfl, ?_⟩⟩
  by_contra h
  exact hj (by simp [Matrix.one_apply, h])

lemma listsNonzeros_one_col (j : Qubits w) : ListsNonzeros (fun i => (1 : Op w) i j) fun _ => j := by
  rw [ListsNonzeros, nnz_one_col]
  refine ⟨fun k _ _ => by simp, fun k k' _ _ _ _ _ => by omega, fun i hi => ⟨1, le_rfl, le_rfl, ?_⟩⟩
  by_contra h
  exact hi (by simp [Matrix.one_apply, Ne.symm h])

/-- The bit `1` when the two halves of a label of `w + w` qubits are equal, else `0`. -/
def eqBit (z : Qubits (w + w)) : Qubits 1 :=
  if lft z = rgt z then 1 else 0

/-- The decoding of one bit: `|0⟩` is `0`, `|1⟩` is `1`. -/
def bitDec (c : Qubits 1) : ℂ :=
  ((c 0 : ℕ) : ℂ)

/-- **The identity matrix** (a permutation matrix), `s_r = s_c = 1`, for every `w`: the hypotheses of
`Lemma48` hold with `O_r : |x⟩|y⟩ ↦ |x⟩|y + x + 1⟩`, `O_c : |x⟩|y⟩ ↦ |x + y + 1⟩|y⟩` (bitwise sums,
`1` the label of the number `1`) and `O_A : |i⟩|j⟩|z⟩ ↦ |i⟩|j⟩|z + [i = j]⟩`. -/
theorem identity_hyps (w : ℕ) :
    (∀ i j, ‖(1 : Op w) i j‖ ≤ 1) ∧ IsRowSparse 1 (1 : Op w) ∧ IsColSparse 1 (1 : Op w) ∧
      IsRowIndexOracle 1 (1 : Op w) (perm fun z => Fin.append (lft z) (rgt z + lft z + oneL)) ∧
      IsColIndexOracle 1 (1 : Op w) (perm fun z => Fin.append (lft z + rgt z + oneL) (rgt z)) ∧
      IsEntryOracle bitDec (1 : Op w) (perm fun z => Fin.append (lft z) (rgt z + eqBit (lft z))) := by
  refine ⟨fun i j => ?_, fun j => (nnz_one_row j).le, fun k => (nnz_one_col k).le,
    ⟨?_, fun i _ => i, listsNonzeros_one_row, fun i k hk1 hk2 => ?_⟩,
    ⟨?_, fun j _ => j, listsNonzeros_one_col, fun j l hl1 hl2 => ?_⟩, ⟨?_, fun i j => ?_⟩⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · exact perm_mem_unitaryGroup fun z => by simp [qadd_cancel3, append_lft_rgt]
  · have hk : k = 1 := by omega
    subst hk
    refine ⟨oneL, idx i, toNat_oneL, ?_, ?_⟩
    · rw [toNat_idx, gslwIndex, nnz_one_row, if_pos le_rfl]
    · rw [act_perm_ket, lft_append, rgt_append, qadd_cancel]
  · exact perm_mem_unitaryGroup fun z => by simp [qadd_cancel3, append_lft_rgt]
  · have hl : l = 1 := by omega
    subst hl
    refine ⟨oneL, idx j, toNat_oneL, ?_, ?_⟩
    · rw [toNat_idx, gslwIndex, nnz_one_col, if_pos le_rfl]
    · rw [act_perm_ket, lft_append, rgt_append, qadd_cancel]
  · exact perm_mem_unitaryGroup fun z => by simp [qadd_cancel_right, append_lft_rgt]
  · refine ⟨eqBit (Fin.append i j), ?_, ?_⟩
    · by_cases h : i = j <;> simp [eqBit, bitDec, Matrix.one_apply, h]
    · rw [act_perm_ket, lft_append, rgt_append, zero_add]

/-! ## Matrices with no zero entry, `s_r = s_c = 2^w` -/

/-- The `k`-th position of a full row or column: the label of `k` for `k < 2^w`, and `0` for
`k = 2^w`. -/
def fullPos (w k : ℕ) : Qubits w :=
  if k < 2 ^ w then ofNat w k else 0

lemma toNat_fullPos {k : ℕ} (hk : k ≤ 2 ^ w) : toNat (fullPos w k) = if k < 2 ^ w then k else 0 := by
  rw [fullPos]
  split_ifs with h
  · exact toNat_ofNat h
  · exact toNat_zero

/-- The position register's map for full rows: the label of `2^w` and the label `0` are swapped,
every other label is kept. -/
def fullSwap (y : Qubits (1 + w)) : Qubits (1 + w) :=
  if tl y = 0 then y + hiBit else y

lemma tl_add_hiBit (y : Qubits (1 + w)) : tl (y + hiBit) = tl y := by
  funext j
  simp [tl, hiBit]

lemma fullSwap_fullSwap (y : Qubits (1 + w)) : fullSwap (fullSwap y) = y := by
  unfold fullSwap
  by_cases h : tl y = 0
  · rw [if_pos h, if_pos (by rw [tl_add_hiBit, h]), qadd_cancel_right]
  · rw [if_neg h, if_neg h]

lemma nnz_full (v : Qubits w → ℂ) (hv : ∀ j, v j ≠ 0) : nnz v = 2 ^ w := by
  simp [nnz, hv]

lemma listsNonzeros_full (v : Qubits w → ℂ) (hv : ∀ j, v j ≠ 0) :
    ListsNonzeros v (fullPos w) := by
  rw [ListsNonzeros, nnz_full v hv]
  refine ⟨fun k _ _ => hv _, fun k k' h1 h2 h1' h2' h => ?_, fun j _ => ?_⟩
  · have e := congrArg toNat h
    rw [toNat_fullPos h2, toNat_fullPos h2'] at e
    split_ifs at e <;> omega
  · by_cases h0 : toNat j = 0
    · refine ⟨2 ^ w, Nat.one_le_two_pow, le_rfl, toNat_injective ?_⟩
      rw [toNat_fullPos le_rfl, if_neg (lt_irrefl _), h0]
    · have hj := toNat_lt j
      refine ⟨toNat j, by omega, hj.le, toNat_injective ?_⟩
      rw [toNat_fullPos hj.le, if_pos hj]

/-- The full row's position map gives the printed `r_ik`: the label of `toNat (fullPos w k)`. -/
lemma toNat_fullSwap {κ : Qubits (1 + w)} (h1 : 1 ≤ toNat κ) (h2 : toNat κ ≤ 2 ^ w) :
    toNat (fullSwap κ) = toNat (fullPos w (toNat κ)) := by
  rw [toNat_fullPos h2]
  rcases Nat.lt_or_ge (toNat κ) (2 ^ w) with hlt | hge
  · rw [if_pos hlt, fullSwap, if_neg]
    intro ht
    have e := toNat_eq_hd_tl κ
    rw [ht, toNat_zero, add_zero] at e
    have h0 : (hd κ 0 : ℕ) = 0 := by
      rcases Nat.lt_or_ge (hd κ 0 : ℕ) 1 with h | h
      · omega
      · have : 2 ^ w ≤ (hd κ 0 : ℕ) * 2 ^ w := Nat.le_mul_of_pos_left _ h
        omega
    rw [h0, zero_mul] at e
    omega
  · have he : toNat κ = 2 ^ w := le_antisymm h2 hge
    rw [if_neg (by omega)]
    have e := toNat_eq_hd_tl κ
    have htl : toNat (tl κ) < 2 ^ w := toNat_lt _
    have hhd : (hd κ 0 : ℕ) < 2 := (hd κ 0).isLt
    have h1' : (hd κ 0 : ℕ) = 1 := by
      rcases Nat.lt_or_ge (hd κ 0 : ℕ) 1 with h | h
      · have : (hd κ 0 : ℕ) = 0 := by omega
        rw [this, zero_mul, zero_add] at e
        omega
      · omega
    rw [h1', one_mul] at e
    have ht0 : tl κ = 0 := toNat_injective (by rw [toNat_zero]; omega)
    have hk : κ = hiBit := by
      rw [← append_hd_tl κ, ht0, hiBit]
      congr 1
      funext i
      fin_cases i
      exact Fin.ext h1'
    rw [fullSwap, if_pos ht0, hk, qadd_self, toNat_zero]

/-- **Matrices with no zero entry**, `s_r = s_c = 2^w`, for every `w`: the row and column hypotheses
of `Lemma48` hold, with `O_r : |x⟩|y⟩ ↦ |x⟩|fullSwap y⟩` and `O_c : |x⟩|y⟩ ↦ |fullSwap x⟩|y⟩`,
listing the entries of each row and column as `1, 2, …, 2^w − 1, 0`. -/
theorem dense_hyps (A : Op w) (hA : ∀ i j, A i j ≠ 0) :
    IsRowSparse (2 ^ w) A ∧ IsColSparse (2 ^ w) A ∧
      IsRowIndexOracle (2 ^ w) A (perm fun z => Fin.append (lft z) (fullSwap (rgt z))) ∧
      IsColIndexOracle (2 ^ w) A (perm fun z => Fin.append (fullSwap (lft z)) (rgt z)) := by
  refine ⟨fun j => nnz_le _, fun k => nnz_le (fun j => A j k),
    ⟨?_, fun _ => fullPos w, fun i => listsNonzeros_full _ (hA i), fun i k hk1 hk2 => ?_⟩,
    ⟨?_, fun _ => fullPos w, fun j => listsNonzeros_full _ (fun i => hA i j),
      fun j l hl1 hl2 => ?_⟩⟩
  · exact perm_mem_unitaryGroup fun z => by simp [fullSwap_fullSwap, append_lft_rgt]
  · obtain ⟨κ, hκ⟩ := exists_toNat_eq (show k < 2 ^ (1 + w) by
      rw [pow_add, pow_one]; have := Nat.one_le_two_pow (n := w); omega)
    refine ⟨κ, fullSwap κ, hκ, ?_, ?_⟩
    · rw [toNat_fullSwap (by omega) (by omega), gslwIndex, nnz_full _ (hA i), if_pos (by omega), hκ]
    · rw [act_perm_ket, lft_append, rgt_append]
  · exact perm_mem_unitaryGroup fun z => by simp [fullSwap_fullSwap, append_lft_rgt]
  · obtain ⟨κ, hκ⟩ := exists_toNat_eq (show l < 2 ^ (1 + w) by
      rw [pow_add, pow_one]; have := Nat.one_le_two_pow (n := w); omega)
    refine ⟨κ, fullSwap κ, hκ, ?_, ?_⟩
    · rw [toNat_fullSwap (by omega) (by omega), gslwIndex, nnz_full _ (fun i => hA i j),
        if_pos (by omega), hκ]
    · rw [act_perm_ket, lft_append, rgt_append]

/-- The matrix with every entry `1`. -/
def onesA (w : ℕ) : Op w :=
  Matrix.of fun _ _ => 1

/-- **All hypotheses at `s_r = s_c = 2^w`, for every `w` and `b`** (added after the review, Astra's
note N1): the matrix with every entry `1`, the decoding `1` and `O_A = I`, with the oracles of
`dense_hyps`. -/
theorem ones_hyps (w b : ℕ) :
    (∀ i j, ‖onesA w i j‖ ≤ 1) ∧ IsRowSparse (2 ^ w) (onesA w) ∧ IsColSparse (2 ^ w) (onesA w) ∧
      IsRowIndexOracle (2 ^ w) (onesA w) (perm fun z => Fin.append (lft z) (fullSwap (rgt z))) ∧
      IsColIndexOracle (2 ^ w) (onesA w) (perm fun z => Fin.append (fullSwap (lft z)) (rgt z)) ∧
      IsEntryOracle (fun _ : Qubits b => (1 : ℂ)) (onesA w) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := dense_hyps (onesA w) fun _ _ => one_ne_zero
  exact ⟨fun _ _ => by simp [onesA], h1, h2, h3, h4, one_mem _,
    fun i j => ⟨0, rfl, by rw [act_one]; rfl⟩⟩

/-- The `2 × 2` matrix `[[1/2, i/2], [−1/2, 1/4]]`. -/
def exM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2, Complex.I / 2; -1 / 2, 1 / 4]

/-- `exM` as a one-qubit operator. -/
def exA : Op 1 :=
  Matrix.of fun i j => exM (i 0) (j 0)

/-- The decoding of two bits `c₀c₁` as the entry `exM c₀ c₁`. -/
def exDec (c : Qubits 2) : ℂ :=
  exM (c 0) (c 1)

lemma exM_ne_zero (a b : Fin 2) : exM a b ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [exM]

lemma exM_norm_le (a b : Fin 2) : ‖exM a b‖ ≤ 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [exM]

/-- **An explicit example**: `A = [[1/2, i/2], [−1/2, 1/4]]` (`w = 1`, `s_r = s_c = 2`) with `b = 2`,
the entry `A_ij` described by the two bits `ij`, and `O_A : |i⟩|j⟩|z⟩ ↦ |i⟩|j⟩|z + ij⟩`. All
hypotheses of `Lemma48` hold. -/
theorem explicit_hyps :
    (∀ i j, ‖exA i j‖ ≤ 1) ∧ IsRowSparse 2 exA ∧ IsColSparse 2 exA ∧
      IsRowIndexOracle 2 exA (perm fun z => Fin.append (lft z) (fullSwap (rgt z))) ∧
      IsColIndexOracle 2 exA (perm fun z => Fin.append (fullSwap (lft z)) (rgt z)) ∧
      IsEntryOracle exDec exA
        (perm fun z : Qubits (1 + 1 + 2) => Fin.append (lft z) (rgt z + lft z)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dense_hyps exA fun i j => exM_ne_zero _ _
  refine ⟨fun i j => exM_norm_le _ _, h1, h2, h3, h4,
    perm_mem_unitaryGroup fun z => by simp [qadd_cancel_right, append_lft_rgt],
    fun i j => ⟨Fin.append i j, ?_, ?_⟩⟩
  · simp only [exDec, exA, Matrix.of_apply]
    rfl
  · rw [act_perm_ket, lft_append, rgt_append, zero_add]

/-! ## Reading checks -/

/-- The printed row oracle forces `s_r ≤ 2^w`: for `k = s_r > 2^w` the row has fewer than `k` nonzero
entries, and no `(w + 1)`-qubit label has the number `k + 2^w`. -/
theorem sparsity_le_of_row {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))}
    (h : IsRowIndexOracle s A O) : s ≤ 2 ^ w := by
  by_contra hs
  obtain ⟨-, pos, -, hO⟩ := h
  obtain ⟨-, ρ, -, hρ, -⟩ := hO 0 s (by have := Nat.one_le_two_pow (n := w); omega) le_rfl
  have hn := nnz_le (fun j => A 0 j)
  rw [gslwIndex, if_neg (by omega)] at hρ
  have := toNat_lt ρ
  rw [hρ, pow_add, pow_one] at this
  omega

/-- The same for the column oracle: `s_c ≤ 2^w`. -/
theorem sparsity_le_of_col {s : ℕ} {A : Op w} {O : Op ((1 + w) + (1 + w))}
    (h : IsColIndexOracle s A O) : s ≤ 2 ^ w := by
  by_contra hs
  obtain ⟨-, pos, -, hO⟩ := h
  obtain ⟨-, ρ, -, hρ, -⟩ := hO 0 s (by have := Nat.one_le_two_pow (n := w); omega) le_rfl
  have hn := nnz_le (fun i => A i 0)
  rw [gslwIndex, if_neg (by omega)] at hρ
  have := toNat_lt ρ
  rw [hρ, pow_add, pow_one] at this
  omega

/-- **Issue BE-8, the padding overflows**: for `s_r = 2^w`, a row with fewer than `2^w` nonzero
entries needs the index `2^w + 2^w = 2^{w+1}`, which no `(w + 1)`-qubit label has, so no `O_r` has
the printed action. -/
theorem no_row_oracle_of_overflow {A : Op w} (i : Qubits w) (hi : nnz (fun j => A i j) < 2 ^ w)
    (O : Op ((1 + w) + (1 + w))) : ¬ IsRowIndexOracle (2 ^ w) A O := by
  rintro ⟨-, pos, -, hO⟩
  obtain ⟨-, ρ, -, hρ, -⟩ := hO i (2 ^ w) Nat.one_le_two_pow le_rfl
  rw [gslwIndex, if_neg (by omega)] at hρ
  have := toNat_lt ρ
  rw [hρ, pow_add, pow_one] at this
  omega

/-- In particular the zero matrix with `w = 1` and `s_r = 2` has no printed row oracle. -/
example (O : Op ((1 + 1) + (1 + 1))) : ¬ IsRowIndexOracle 2 (0 : Op 1) O :=
  no_row_oracle_of_overflow 0 (by rw [nnz_zero (fun j => (0 : Op 1) 0 j) fun j => rfl]; norm_num) O

/-- HAMSIM's value oracle (de Wolf; a `ValueCode`) is an entry oracle for the code's decoding. -/
theorem entry_of_value {b : ℕ} (code : ValueCode b) {A : Op w} {O : Op (w + w + b)}
    (h : IsValueOracle code A O) : IsEntryOracle code.dec A O := by
  obtain ⟨hU, hO⟩ := h
  refine ⟨hU, fun i j => ?_⟩
  obtain ⟨c, -, hc, hact⟩ := hO i j
  exact ⟨c, hc, hact⟩

/-- `α = √(s_r s_c) = 0` (for `s_r = 0` or `s_c = 0`) is never a block-encoding, since Definition 43
has `α > 0`; so `1 ≤ s_r, s_c` is needed. -/
theorem not_blockEncoding_zero {s a : ℕ} (ε : ℝ) (A : Op s) (U : Op (a + s)) (sc : ℕ) :
    ¬ IsBlockEncoding (Real.sqrt ((0 : ℕ) * (sc : ℝ))) a ε A U := by
  rintro ⟨-, h, -⟩
  simp at h

/-! ## After the proof -/

/-- **The printed form** (reading R8): the algorithm of `Lemma48` is a `(√(s_r s_c), w + 3, ε)`-block-
encoding for every `ε ≥ 0`. -/
theorem printed_eps (w sr sc b : ℕ) (dec : Qubits b → ℂ) (hsr : 1 ≤ sr) (hsc : 1 ≤ sc) :
    ∃ P : QCertBench.HAMSIM.QAlg Box (size w b) access (w + 3 + w + b),
      (∀ i c, calls i c P = lemma48Calls i c) ∧ P.queries = 4 ∧
      ∀ (A : Op w) (Or Oc : Op ((1 + w) + (1 + w))) (OA : Op (w + w + b)),
        (∀ i j, ‖A i j‖ ≤ 1) → IsRowSparse sr A → IsColSparse sc A →
        IsRowIndexOracle sr A Or → IsColIndexOracle sc A Oc → IsEntryOracle dec A OA →
        ∀ ε : ℝ, 0 ≤ ε → ∃ U : Op (w + 3 + w),
          IsBlockEncoding (Real.sqrt ((sr : ℝ) * sc)) (w + 3) ε A U ∧
          ∀ x : State (w + 3 + w),
            act (P.eval (boxes Or Oc OA)) (tensor x (ket (0 : Qubits b))) =
              tensor (act U x) (ket (0 : Qubits b)) := by
  obtain ⟨P, hc, hq, hP⟩ := lemma48 w sr sc b dec hsr hsc
  refine ⟨P, hc, hq, fun A Or Oc OA hA h1 h2 h3 h4 h5 ε hε => ?_⟩
  obtain ⟨U, ⟨hU, hα, -, hn⟩, hx⟩ := hP A Or Oc OA hA h1 h2 h3 h4 h5
  exact ⟨U, ⟨hU, hα, hε, hn.trans hε⟩, hx⟩

/-- **The explicit example's block** (reading R12): `Lemma48` applied to `explicit_hyps` gives a
`(2, 4, 0)`-block-encoding of `A = [[1/2, i/2], [−1/2, 1/4]]`, and every such `U` has block entry
`i/4` at `(0, 1)` and `−1/4` at `(1, 0)`. -/
theorem explicit_block :
    ∃ U : Op (1 + 3 + 1), IsBlockEncoding 2 (1 + 3) 0 exA U ∧
      block U ![0] ![1] = Complex.I / 4 ∧ block U ![1] ![0] = -1 / 4 := by
  obtain ⟨P, -, -, hP⟩ := lemma48 1 2 2 2 exDec (by norm_num) (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := explicit_hyps
  obtain ⟨U, hU, -⟩ := hP exA _ _ _ h1 h2 h3 h4 h5 h6
  have hα : Real.sqrt (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  rw [hα] at hU
  have hb : block U = (2 : ℂ)⁻¹ • exA := by
    have h0 : exA - ((2 : ℝ) : ℂ) • block U = 0 := norm_le_zero_iff.1 hU.2.2.2
    rw [sub_eq_zero] at h0
    rw [h0, smul_smul]
    norm_num
  refine ⟨U, hU, ?_, ?_⟩ <;> rw [hb, Matrix.smul_apply] <;> simp [exA, exM] <;> ring

end

end QCertBench.BESPARSE
