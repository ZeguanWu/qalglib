import QCertBench.LINDGIBBS.Basic
import QCertBench.QFT.Basic

/-!
# LINDGIBBS: `QFT_N` and item QFT (the library edge `lindgibbs → qft`)

* `QFT_N = F_N†` (`qftN_eq`): `e^{−iω̄t̄} = e^{−2πi sgn(j) sgn(k)/N} = ω_N^{−jk}`, since `sgn ≡ id (mod N)`.
* For `N = 2^m`, `QFT_N` is item QFT's `F_{2^m}†` with the labels read through `labelEquiv`
  (`qftN_two_pow`).
* The labels are two's complement: the first qubit is the sign bit (`sgn_labelEquiv`).
-/

namespace QCertBench.LINDGIBBS

open Matrix

noncomputable section

/-- `e^{−iω̄_j t̄_k} = conj(ω_N)^{kj}`. -/
theorem exp_wbar_tbar (N : ℕ) (t₀ : ℝ) (ht : t₀ ≠ 0) (j k : Fin N) :
    Complex.exp (-(Complex.I * ((wbar N t₀ j * tbar N t₀ k : ℝ) : ℂ))) =
      (starRingEnd ℂ) (DFT.root N) ^ ((k : ℕ) * (j : ℕ)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  have ht' : (t₀ : ℂ) ≠ 0 := by exact_mod_cast ht
  obtain ⟨c, hc⟩ := sgn_eq N j
  obtain ⟨d, hd⟩ := sgn_eq N k
  rw [DFT.root, ← Complex.exp_conj, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨c * k + d * j - N * c * d, ?_⟩
  simp only [wbar, tbar, omega0, hc, hd, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast]
  push_cast
  field_simp
  ring

/-- **`QFT_N = F_N†`.** -/
theorem qftN_eq (N : ℕ) (t₀ : ℝ) (ht : t₀ ≠ 0) : qftN N t₀ = (DFT.dft N)ᴴ := by
  ext j k
  simp only [qftN, of_apply, conjTranspose_apply, DFT.dft, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, map_pow, exp_wbar_tbar N t₀ ht]

theorem qftN_mem_unitaryGroup (N : ℕ) (t₀ : ℝ) (ht : t₀ ≠ 0) :
    qftN N t₀ ∈ unitaryGroup (Fin N) ℂ := by
  rw [qftN_eq N t₀ ht, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose,
    ← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.1 (DFT.dft_mem_unitaryGroup N)

/-- **For `N = 2^m`, `QFT_N` is item QFT's `F_{2^m}†`.** -/
theorem qftN_two_pow (m : ℕ) (t₀ : ℝ) (ht : t₀ ≠ 0) :
    qftN (2 ^ m) t₀ =
      ((QFT.qftOp m)ᴴ).submatrix (QFT.labelEquiv m).symm (QFT.labelEquiv m).symm := by
  rw [qftN_eq _ _ ht]
  unfold QFT.qftOp
  rw [conjTranspose_submatrix, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- The integer of a label, split at the first (most significant) qubit. -/
theorem toNat_succ (m : ℕ) (x : CIRCUIT.Qubits (m + 1)) :
    CIRCUIT.toNat x = (x 0 : ℕ) * 2 ^ m + CIRCUIT.toNat (fun i : Fin m => x i.succ) := by
  unfold CIRCUIT.toNat
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  simp only [Fin.val_succ]
  omega

/-- **Two's complement** (p. 23's signed binary representation): for `N = 2^m`, `m ≥ 1`, the
first qubit is the sign bit. -/
theorem sgn_labelEquiv (m : ℕ) (hm : 0 < m) (x : CIRCUIT.Qubits m) :
    sgn (2 ^ m) (QFT.labelEquiv m x) = (CIRCUIT.toNat x : ℤ) - 2 ^ m * (x ⟨0, hm⟩ : ℤ) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hv := QFT.labelEquiv_apply x
  have hsplit := toNat_succ m' x
  have hlt := CIRCUIT.toNat_lt (fun i : Fin m' => x i.succ)
  have hP : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
  have hpow : (2 : ℕ) ^ (m' + 1) = 2 * 2 ^ m' := by ring
  have h0 : (⟨0, hm⟩ : Fin (m' + 1)) = 0 := rfl
  rw [h0]
  unfold sgn
  rw [hv, hsplit]
  generalize CIRCUIT.toNat (fun i : Fin m' => x i.succ) = r at hlt ⊢
  rcases hx : x 0 with ⟨v, hv2⟩
  push_cast
  rw [hpow] at *
  generalize (2 : ℕ) ^ m' = P at hlt hP ⊢
  interval_cases v <;> split_ifs <;> push_cast <;> omega

end

end QCertBench.LINDGIBBS
