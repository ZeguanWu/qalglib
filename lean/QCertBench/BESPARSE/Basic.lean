import QCertBench.BESPARSE.Model
import QCertBench.CIRCUIT.Basic
import QCertBench.ADVPOS.Basic

/-!
# BESPARSE: labels, numbers and permutation operators (helper lemmas)

Facts about CIRCUIT's labels and their numbers (`toNat`) for the index registers of GSLW Lemma 48,
and permutation matrices of maps on labels. Used by `Sanity` and by the proof.
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {w n m : ℕ}

/-! ## Numbers of labels -/

lemma toNat_zero : toNat (0 : Qubits n) = 0 := by
  unfold CIRCUIT.toNat
  simp

lemma toNat_injective : Function.Injective (toNat (n := n)) := fun _ _ h =>
  toNat_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h

lemma exists_toNat_eq {k : ℕ} (hk : k < 2 ^ n) : ∃ x : Qubits n, toNat x = k := by
  obtain ⟨x, -, hx⟩ := toNat_bijOn.surjOn (Set.mem_Iio.2 hk)
  exact ⟨x, hx⟩

/-- The label with number `k`, for `k < 2^n` (and `0` otherwise). -/
def ofNat (n k : ℕ) : Qubits n :=
  if h : k < 2 ^ n then Classical.choose (exists_toNat_eq h) else 0

lemma toNat_ofNat {k : ℕ} (hk : k < 2 ^ n) : toNat (ofNat n k) = k := by
  simp only [ofNat, hk, ↓reduceDIte]
  exact Classical.choose_spec (exists_toNat_eq hk)

lemma toNat_one_qubit (x : Qubits 1) : toNat x = (x 0 : ℕ) := by
  unfold CIRCUIT.toNat
  simp

lemma toNat_idx (i : Qubits w) : toNat (idx i) = toNat i := by
  rw [idx, toNat_append, toNat_zero, zero_mul, zero_add]

lemma toNat_idx_lt (i : Qubits w) : toNat (idx i) < 2 ^ w := by
  rw [toNat_idx]
  exact toNat_lt i

lemma idx_injective : Function.Injective (idx (w := w)) := fun i j h => by
  have h' := congrArg toNat h
  rw [toNat_idx, toNat_idx] at h'
  exact toNat_injective h'

lemma nnz_le (v : Qubits w → ℂ) : nnz v ≤ 2 ^ w :=
  (Finset.card_le_univ _).trans (by simp)

/-- The first wire of a `(1 + w)`-qubit label. -/
def hd (κ : Qubits (1 + w)) : Qubits 1 :=
  fun i => κ (Fin.castAdd w i)

/-- The last `w` wires of a `(1 + w)`-qubit label. -/
def tl (κ : Qubits (1 + w)) : Qubits w :=
  fun j => κ (Fin.natAdd 1 j)

lemma append_hd_tl (κ : Qubits (1 + w)) : Fin.append (hd κ) (tl κ) = κ :=
  Fin.append_castAdd_natAdd

lemma toNat_eq_hd_tl (κ : Qubits (1 + w)) :
    toNat κ = (hd κ 0 : ℕ) * 2 ^ w + toNat (tl κ) := by
  conv_lhs => rw [← append_hd_tl κ]
  rw [toNat_append, toNat_one_qubit]

lemma qubit1_eq_zero {x : Qubits 1} (h : (x 0 : ℕ) = 0) : x = 0 := by
  funext i
  fin_cases i
  exact Fin.ext h

/-- A label whose number is below `2^w` is an index label. -/
lemma eq_idx_of_toNat_lt {κ : Qubits (1 + w)} (h : toNat κ < 2 ^ w) : κ = idx (tl κ) := by
  rw [toNat_eq_hd_tl] at h
  have h0 : (hd κ 0 : ℕ) = 0 := by
    rcases Nat.lt_or_ge (hd κ 0 : ℕ) 1 with h1 | h1
    · omega
    · have : 2 ^ w ≤ (hd κ 0 : ℕ) * 2 ^ w := Nat.le_mul_of_pos_left _ h1
      omega
  conv_lhs => rw [← append_hd_tl κ, qubit1_eq_zero h0]
  rfl

/-! ## Labels as a group of bit strings -/

lemma qadd_self (a : Qubits n) : a + a = 0 := by
  funext t
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize a t = p
  revert p
  decide

lemma qadd_cancel (a b : Qubits n) : a + b + a = b := by
  rw [add_comm a b, add_assoc, qadd_self, add_zero]

lemma qadd_cancel_right (a b : Qubits n) : a + b + b = a := by
  rw [add_assoc, qadd_self, add_zero]

/-! ## Two registers side by side -/

/-- The first register of a label of `m + n` qubits. -/
def lft (z : Qubits (m + n)) : Qubits m :=
  fun i => z (Fin.castAdd n i)

/-- The second register of a label of `m + n` qubits. -/
def rgt (z : Qubits (m + n)) : Qubits n :=
  fun j => z (Fin.natAdd m j)

@[simp] lemma lft_append (x : Qubits m) (y : Qubits n) : lft (Fin.append x y) = x := by
  funext i
  simp [lft]

@[simp] lemma rgt_append (x : Qubits m) (y : Qubits n) : rgt (Fin.append x y) = y := by
  funext j
  simp [rgt]

lemma append_lft_rgt (z : Qubits (m + n)) : Fin.append (lft z) (rgt z) = z :=
  Fin.append_castAdd_natAdd

/-! ## Permutation operators -/

/-- The permutation matrix of a map `f` on labels: `|z⟩ ↦ |f z⟩`. -/
def perm (f : Qubits n → Qubits n) : Op n :=
  Matrix.of fun u v => if u = f v then 1 else 0

lemma act_perm_ket (f : Qubits n → Qubits n) (z : Qubits n) : act (perm f) (ket z) = ket (f z) := by
  ext u
  rw [act_ket, ket_apply]
  rfl

lemma perm_mem_unitaryGroup {f : Qubits n → Qubits n} (hf : ∀ z, f (f z) = z) :
    perm f ∈ unitaryGroup (Qubits n) ℂ :=
  ADVPOS.perm_mem_unitaryGroup (Function.LeftInverse.injective hf)

end

end QCertBench.BESPARSE
