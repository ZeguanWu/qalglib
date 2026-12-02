import QCertBench.LKSPREP.LookupArith

/-!
# LKSPREP: the layout of the state preparation

The lookup of level `w` as `LookupWires` (`lw`), so that `levelLookup` is its `dirtyProg`
(`levelLookup_eq`); its index is the value of the first `w` target wires (`lw_idx`). Labels of the
whole register (`lab`) and how the steps change them.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

/-! ## `toNat` split into a prefix and a suffix -/

lemma toNat_fun_eq_range {m : ℕ} (x : Qubits m) (f : ℕ → ℕ) (hf : ∀ ℓ (h : ℓ < m), (x ⟨ℓ, h⟩ : ℕ) = f ℓ) :
    toNat x = ∑ ℓ ∈ Finset.range m, f ℓ * 2 ^ (m - 1 - ℓ) := by
  unfold CIRCUIT.toNat
  rw [← Fin.sum_univ_eq_sum_range (fun ℓ => f ℓ * 2 ^ (m - 1 - ℓ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hf ℓ ℓ.isLt]

lemma sum_split_aux (f : ℕ → ℕ) (P Q : ℕ) :
    ∑ ℓ ∈ Finset.range (P + Q), f ℓ * 2 ^ (P + Q - 1 - ℓ) =
      (∑ ℓ ∈ Finset.range P, f ℓ * 2 ^ (P - 1 - ℓ)) * 2 ^ Q +
        ∑ ℓ ∈ Finset.range Q, f (P + ℓ) * 2 ^ (Q - 1 - ℓ) := by
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hℓ' := Finset.mem_range.1 hℓ
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    congr 2
    omega

section Layout

variable (n b k e : ℕ)

lemma kAt_le (w : ℕ) : kAt k w ≤ w :=
  Nat.min_le_right _ _

lemma numQ_level (w : ℕ) : numQ (2 ^ w) (kAt k w) = 2 ^ (w - kAt k w) := by
  have hk := kAt_le k w
  have hd : 0 < 2 ^ kAt k w := by positivity
  have e1 : 2 ^ w = 2 ^ (w - kAt k w) * 2 ^ kAt k w := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [numQ, e1]
  have e2 : 2 ^ (w - kAt k w) * 2 ^ kAt k w + 2 ^ kAt k w - 1 =
      (2 ^ kAt k w - 1) + 2 ^ (w - kAt k w) * 2 ^ kAt k w := by omega
  rw [e2, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]

lemma clog_level (w : ℕ) : Nat.clog 2 (numQ (2 ^ w) (kAt k w)) = w - kAt k w := by
  rw [numQ_level, Nat.clog_pow 2 _ one_lt_two]

lemma lt_of_level {w : ℕ} (j : Fin (Nat.clog 2 (numQ (2 ^ w) (kAt k w)))) :
    (j : ℕ) < w - kAt k w :=
  lt_of_lt_of_eq j.isLt (clog_level k w)

variable {n b k e}

lemma val_tgtW (i : ℕ) (h : i < n) : (tgtW n b k e i h : ℕ) = i := rfl
lemma val_angW (j : Fin b) : (angW n b k e j : ℕ) = n + j := rfl
lemma val_ctrlW : (ctrlW n b k e : ℕ) = n + b := rfl
lemma val_ancW (j : ℕ) (h : j < n - k) : (ancW n b k e j h : ℕ) = n + b + 1 + j := rfl
lemma val_bufW (t : ℕ) (h : t < 2 ^ k * b) : (bufW n b k e t h : ℕ) = cleanSize n b k + t := rfl

variable (n b k e)

/-- **The lookup of level `w ≤ n` as `LookupWires`**: quotient on the first `w - min(k, w)` target
wires, remainder on the next `min(k, w)`, ancillas, data on the borrowed register, output on the angle
register. -/
def lw (w : ℕ) (hw : w ≤ n) : LookupWires (allSize n b k e) (2 ^ w) (kAt k w) b where
  sel :=
    { ctrl := ctrlW n b k e
      idx := fun j => tgtW n b k e j (by have := lt_of_level k j; omega)
      anc := fun j => ancW n b k e j (by have := lt_of_level k j; unfold kAt at this; omega)
      sys := sysAt n b k e w
      idx_inj := fun i j h => Fin.ext (by simpa [tgtW, Fin.ext_iff] using h)
      anc_inj := fun i j h => Fin.ext (by simpa [ancW, Fin.ext_iff] using h)
      sys_inj := fun i j h => Fin.ext (by simpa [sysAt, bufW, Fin.ext_iff] using h)
      ctrl_idx := fun j => by
        have := lt_of_level k j; have := hw
        simp only [ne_eq, Fin.ext_iff, tgtW, ctrlW, kAt, Fin.val_mk] at *; omega
      ctrl_anc := fun j => by
        simp only [ne_eq, Fin.ext_iff, ancW, ctrlW, Fin.val_mk]; omega
      ctrl_sys := fun j => by
        simp only [ne_eq, Fin.ext_iff, sysAt, bufW, ctrlW, cleanSize, Fin.val_mk]; omega
      idx_anc := fun i j => by
        have := lt_of_level k i; have := hw
        simp only [ne_eq, Fin.ext_iff, tgtW, ancW, kAt, Fin.val_mk] at *; omega
      idx_sys := fun i j => by
        have := lt_of_level k i; have := hw
        simp only [ne_eq, Fin.ext_iff, tgtW, sysAt, bufW, cleanSize, kAt, Fin.val_mk] at *; omega
      anc_sys := fun i j => by
        have := lt_of_level k i; have := hw
        simp only [ne_eq, Fin.ext_iff, ancW, sysAt, bufW, cleanSize, kAt, Fin.val_mk] at *; omega }
  rb := rbAt n b k e w hw
  out := angW n b k e
  rb_inj := fun i j h => Fin.ext (by simpa [rbAt, tgtW, Fin.ext_iff] using h)
  out_inj := fun i j h => Fin.ext (by simpa [angW, Fin.ext_iff] using h)
  rb_out := fun i j => by
    have := i.isLt; have := hw
    simp only [ne_eq, Fin.ext_iff, rbAt, tgtW, angW, kAt, Fin.val_mk] at *; omega
  rb_ctrl := fun i => by
    have := i.isLt; have := hw
    simp only [ne_eq, Fin.ext_iff, rbAt, tgtW, ctrlW, kAt, Fin.val_mk] at *; omega
  rb_idx := fun i j => by
    have := lt_of_level k j; have := i.isLt; have := hw
    simp only [ne_eq, Fin.ext_iff, rbAt, tgtW, kAt, Fin.val_mk] at *; omega
  rb_anc := fun i j => by
    have := i.isLt; have := hw
    simp only [ne_eq, Fin.ext_iff, rbAt, tgtW, ancW, kAt, Fin.val_mk] at *; omega
  rb_sys := fun i j => by
    have := i.isLt; have := hw
    simp only [ne_eq, Fin.ext_iff, rbAt, tgtW, sysAt, bufW, cleanSize, kAt, Fin.val_mk] at *; omega
  out_ctrl := fun j => by
    simp only [ne_eq, Fin.ext_iff, angW, ctrlW, Fin.val_mk]; omega
  out_idx := fun i j => by
    have := lt_of_level k j; have := hw
    simp only [ne_eq, Fin.ext_iff, angW, tgtW, kAt, Fin.val_mk] at *; omega
  out_anc := fun i j => by
    simp only [ne_eq, Fin.ext_iff, angW, ancW, Fin.val_mk]; omega
  out_sys := fun i j => by
    simp only [ne_eq, Fin.ext_iff, angW, sysAt, bufW, cleanSize, Fin.val_mk]; omega

lemma lw_levels (w : ℕ) (hw : w ≤ n) : (lw n b k e w hw).sel.levels = levelsAt n b k e w hw := by
  simp only [IterWires.levels, levelsAt, lw]
  rw [List.ofFn_congr (clog_level k w)]
  rfl

lemma levelLookup_eq (w : ℕ) (hw : w ≤ n) (d : ℕ → Qubits b) :
    levelLookup n b k e w hw d = (lw n b k e w hw).dirtyProg d := by
  rw [LookupWires.dirtyProg, lw_levels]
  unfold levelLookup
  congr 1 <;> first | exact (numQ_level k w).symm | rfl

/-- The index of the lookup of level `w` is the value of the first `w` target wires. -/
lemma lw_idx (w : ℕ) (hw : w ≤ n) (z : Qubits (allSize n b k e)) :
    (lw n b k e w hw).idx z = toNat fun j : Fin w => z (tgtW n b k e j (by omega)) := by
  set f : ℕ → ℕ := fun ℓ => if h : ℓ < n then (z (tgtW n b k e ℓ h) : ℕ) else 0 with hf
  have hP := clog_level k w
  have hQ := kAt_le k w
  rw [toNat_fun_eq_range _ f (fun ℓ h => by
    have h' : ℓ < n := by omega
    simp only [hf, dite_eq_left h'])]
  simp only [LookupWires.idx, IterWires.val, lw, rbAt]
  rw [toNat_fun_eq_range _ f (fun ℓ h => by
      have h' : ℓ < n := by have := lt_of_lt_of_eq h hP; omega
      simp only [hf, dite_eq_left h']),
    toNat_fun_eq_range _ (fun ℓ => f (w - kAt k w + ℓ)) (fun ℓ h => by
      have h' : w - kAt k w + ℓ < n := by omega
      simp only [hf, dite_eq_left h'])]
  rw [hP]
  have hw' : w = (w - kAt k w) + kAt k w := by omega
  conv_rhs => rw [hw']
  rw [sum_split_aux]

end Layout

end

end QCertBench.LKSPREP
