import QCertBench.JORDANWIGNER.Reduce

/-!
# JORDANWIGNER: the JW operators and the two chains (proof, block `jordanwigner`)

* The product of `-σ_z` over distinct wires is `(-1)^m` times the `Z`-string on them
  (`prod_neg_Z_list`); with the site factor this is the claim `JWOperators`.
* The qubit Hamiltonians are Hermitian, and the on-site factor of `H_H` expands into Pauli strings
  (`QubitHamiltonians`).
* Each term's exponential over one time step is the factor of Eq. (2) or Eq. (6)
  (`TrotterFactors`), from `exp_term` and `pauliRot_id`.
-/

namespace QCertBench.JORDANWIGNER

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV

noncomputable section

variable {n : ℕ}

/-! ## JW strings -/

/-- The product of `-σ_z^{(k)}` over a list of distinct wires is `(-1)^{length}` times the `Z`-string
on those wires. -/
lemma prod_neg_Z_list (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun k => -pauliString (str1 k 3)).prod =
      (-1 : ℂ) ^ l.length • pauliString (fun i => if i ∈ l then 3 else 0) := by
  induction l with
  | nil => simp [pauliString_zero']
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2, neg_mul, Matrix.mul_smul, List.length_cons,
      pow_succ, mul_neg_one, neg_smul]
    congr 2
    rw [pauliString_mul_prod, pauliString_eq]
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi
      simp [str1_apply, hl.1, pauliMat_zero]
    · simp [str1_apply, hi, pauliMat_zero]

/-- The JW string of `c_j†`: `∏_{k<j} [-σ_z^{(k)}] = (-1)^j P_{Z⋯Z}`. -/
lemma jwString_eq (j : Fin n) :
    ((List.finRange (j : ℕ)).map fun k => -pauliString (str1 (Fin.castLE j.isLt.le k) 3)).prod =
      (-1 : ℂ) ^ (j : ℕ) • pauliString (fun i => if i < j then 3 else 0) := by
  have hnd : ((List.finRange (j : ℕ)).map (Fin.castLE j.isLt.le)).Nodup :=
    (List.nodup_finRange _).map (Fin.castLE_injective _)
  have hmem : ∀ i : Fin n, i ∈ (List.finRange (j : ℕ)).map (Fin.castLE j.isLt.le) ↔ i < j := by
    intro i
    simp only [List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact k.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have h := prod_neg_Z_list _ hnd
  rw [List.map_map, List.length_map, List.length_finRange] at h
  have hfun : (fun i : Fin n =>
      if i ∈ (List.finRange (j : ℕ)).map (Fin.castLE j.isLt.le) then (3 : Fin 4) else 0) =
      fun i => if i < j then 3 else 0 := by
    funext i
    simp only [hmem i]
  rw [hfun] at h
  exact h

lemma zString_mul_str1 (j : Fin n) (a : Fin 4) :
    pauliString (fun i => if i < j then 3 else 0) * pauliString (str1 j a) =
      pauliString (fun k => if k < j then 3 else if k = j then a else 0) := by
  rw [pauliString_mul_prod, pauliString_eq]
  congr 1
  funext i
  by_cases hij : i < j
  · simp [hij, str1_apply, ne_of_lt hij, pauliMat_zero]
  · by_cases hi : i = j
    · subst hi
      simp [str1_apply, pauliMat_zero]
    · simp [hij, hi, str1_apply, pauliMat_zero]

lemma jwCreate_eq (j : Fin n) :
    jwCreate j = ((-1 : ℂ) ^ (j : ℕ) / 2) •
      (pauliString (fun k => if k < j then 3 else if k = j then 1 else 0) +
        Complex.I • pauliString (fun k => if k < j then 3 else if k = j then 2 else 0)) := by
  rw [jwCreate, jwString_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
    zString_mul_str1, zString_mul_str1, smul_smul]
  congr 1
  ring

lemma jwAnnihilate_eq (j : Fin n) :
    jwAnnihilate j = ((-1 : ℂ) ^ (j : ℕ) / 2) •
      (pauliString (fun k => if k < j then 3 else if k = j then 1 else 0) -
        Complex.I • pauliString (fun k => if k < j then 3 else if k = j then 2 else 0)) := by
  rw [jwAnnihilate, jwCreate_eq, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
    pauliString_conjTranspose, pauliString_conjTranspose]
  congr 1
  · rw [show ((-1 : ℂ) ^ (j : ℕ) / 2) = (((-1 : ℝ) ^ (j : ℕ) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.star_def, Complex.conj_ofReal]
  · rw [Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

/-- **The claim `JWOperators`.** -/
theorem jwOperators : JWOperators := by
  refine ⟨fun _ j => ⟨jwCreate_eq j, jwAnnihilate_eq j⟩, ?_⟩
  apply ext2 <;> simp [pauliXMat, pauliYMat]
  ring_nf

/-! ## The qubit Hamiltonians -/

lemma isHermitian_ofReal_smul {A : Op n} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  show ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

lemma isHermitian_finsum {ι : Type*} (s : Finset ι) (f : ι → Op n)
    (h : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f (fun A => A.IsHermitian) (fun _ _ ha hb => ha.add hb) isHermitian_zero h

lemma isHermitian_pauliString (s : PauliIndex n) : (pauliString s).IsHermitian :=
  pauliString_conjTranspose s

lemma kitaevQubit_isHermitian (N : ℕ) (w μ : ℝ) : (kitaevQubit N w μ).IsHermitian := by
  have hw : (-(w : ℂ)) = ((-w : ℝ) : ℂ) := by push_cast; ring
  have hμ : ((μ : ℂ) / 2) = ((μ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [kitaevQubit, hw, hμ]
  refine (isHermitian_ofReal_smul (isHermitian_finsum _ _ fun j _ =>
    isHermitian_finsum _ _ fun k _ => ?_) _).sub
    (isHermitian_ofReal_smul (isHermitian_finsum _ _ fun j _ => isHermitian_pauliString _) _)
  split_ifs
  · exact isHermitian_pauliString _
  · exact isHermitian_zero

lemma spinWire_ne {N : ℕ} (j : Fin N) : spinWire j 0 ≠ spinWire j 1 := by
  simp [spinWire, Fin.ext_iff]

/-- `(I + Z_a)(I + Z_b) = I + Z_a + Z_b + Z_a Z_b` for the wires of `(j, ↑)` and `(j, ↓)`. -/
lemma onsite_expand {N : ℕ} (j : Fin N) :
    (1 + pauliString (str1 (spinWire j 0) 3)) * (1 + pauliString (str1 (spinWire j 1) 3)) =
      1 + pauliString (str1 (spinWire j 0) 3) + pauliString (str1 (spinWire j 1) 3) +
        pauliString (str2 (spinWire j 0) (spinWire j 1) 3 3) := by
  have hne := spinWire_ne j
  have hZZ : pauliString (str1 (spinWire j 0) 3) * pauliString (str1 (spinWire j 1) 3) =
      pauliString (str2 (spinWire j 0) (spinWire j 1) 3 3) := by
    rw [pauliString_mul_prod, pauliString_eq]
    congr 1
    funext i
    by_cases h1 : i = spinWire j 1
    · subst h1
      simp [str1_apply, str2_apply, Ne.symm hne, pauliMat_zero]
    · by_cases h0 : i = spinWire j 0
      · subst h0
        simp [str1_apply, str2_apply, h1, pauliMat_zero]
      · simp [str1_apply, str2_apply, h0, h1, pauliMat_zero]
  rw [← hZZ]
  noncomm_ring

lemma hubbardQubit_eq (N : ℕ) (w U : ℝ) :
    hubbardQubit N w U =
      ((w : ℂ) / 2) • (∑ j : Fin (2 * N), ∑ k : Fin (2 * N), ∑ l : Fin (2 * N),
          if (k : ℕ) = (j : ℕ) + 1 ∧ (l : ℕ) = (j : ℕ) + 2 then
            pauliString (str3 j k l 1 3 1) + pauliString (str3 j k l 2 3 2)
          else 0) +
        ((U : ℂ) / 4) • ∑ j : Fin N,
          (1 + pauliString (str1 (spinWire j 0) 3) + pauliString (str1 (spinWire j 1) 3) +
            pauliString (str2 (spinWire j 0) (spinWire j 1) 3 3)) := by
  rw [hubbardQubit, Finset.sum_congr rfl fun j _ => onsite_expand j]

lemma hubbardQubit_isHermitian (N : ℕ) (w U : ℝ) : (hubbardQubit N w U).IsHermitian := by
  have hw : ((w : ℂ) / 2) = ((w / 2 : ℝ) : ℂ) := by push_cast; ring
  have hU : ((U : ℂ) / 4) = ((U / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hubbardQubit_eq, hw, hU]
  refine (isHermitian_ofReal_smul (isHermitian_finsum _ _ fun j _ =>
    isHermitian_finsum _ _ fun k _ => isHermitian_finsum _ _ fun l _ => ?_) _).add
    (isHermitian_ofReal_smul (isHermitian_finsum _ _ fun j _ => ?_) _)
  · split_ifs
    · exact (isHermitian_pauliString _).add (isHermitian_pauliString _)
    · exact isHermitian_zero
  · exact ((isHermitian_one.add (isHermitian_pauliString _)).add (isHermitian_pauliString _)).add
      (isHermitian_pauliString _)

/-- **The claim `QubitHamiltonians`.** -/
theorem qubitHamiltonians : QubitHamiltonians :=
  ⟨kitaevQubit_isHermitian, fun N w U => ⟨hubbardQubit_isHermitian N w U, hubbardQubit_eq N w U⟩⟩

/-! ## The Trotter factors -/

/-- **The claim `TrotterFactors`.** -/
theorem trotterFactors : TrotterFactors := by
  intro n w μ U t M hw hM
  dsimp only
  have hM' : (M : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  refine ⟨fun j k => ?_, fun j => ?_, fun j k l a => ?_, fun j k => ?_, fun j => ?_, ?_⟩
  · exact exp_term _ _ (-w) _ _ (by norm_num) (by ring)
  · exact exp_term _ _ (-(μ / 2)) _ _ (by norm_num) (by field_simp)
  · exact exp_term _ _ (w / 2) _ _ (by norm_num) (by ring)
  · exact exp_term _ _ (U / 4) _ _ (by norm_num) (by field_simp; ring)
  · exact exp_term _ _ (U / 4) _ _ (by norm_num) (by field_simp; ring)
  · have h1 := exp_term (n := n) (fun _ => 0) ((U : ℂ) / 4) (U / 4) (t / M) (2 * (U / 4) * (t / M))
      (by norm_num) rfl
    rw [pauliString_zero', pauliRot_id] at h1
    rw [h1]
    congr 2
    push_cast
    ring

end

end QCertBench.JORDANWIGNER
