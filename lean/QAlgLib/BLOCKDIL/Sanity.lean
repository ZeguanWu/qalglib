import QAlgLib.BLOCKDIL.Setup
import QAlgLib.BLOCKFLAT.Main
import QAlgLib.BLOCKFLAT.Sanity

/-!
# BLOCKDIL: sanity checks

* **The hypotheses can hold.** `isBlockFlat_walsh`: `V = H_d` is a block-flattened unitary for all
  `r` and `k`, so no claim is vacuous for any parameters of the source.
* **The `V` of the source.** `exists_isBlockFlat`: for every `U ∈ U(d)`, Lemma III.1 gives phase
  oracles `D₁`, `D₂` such that `H_d D₁ U D₂ H_d` is block-flattened. `isBlockFlat_iff`: every
  block-flattened `V` arises this way, so `IsBlockFlat` is no wider than the source's choice of `V`.
* **The definitions.** `cleanEmb_ket` is (49) as printed. `select_ket` is the action that (48)
  describes, and `swap_ket` that of `SWAP(X, B)`, on basis states of `X`, `B`, `f`, `Y`. `iota_ket`
  pins the meaning of `ι`, which item `EXACTUNIV` defines in a module that no item freezes.
* **The conclusion is not trivial.** `two_le_rho`: `ρ ≥ 2` when `r ≥ 1`. `empty_circuit`: so the
  empty circuit never satisfies (65), for any block-flattened `V` and any workspace.
-/

namespace QAlgLib.BLOCKDIL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-! ## The hypotheses -/

/-- `H^{⊗(r+k)} = H^{⊗r} ⊗ H^{⊗k}`, entry by entry. -/
lemma walsh_append (I J : Qubits r) (y y' : Qubits k) :
    COUNT.walsh (r + k) (Fin.append I y) (Fin.append J y') =
      COUNT.walsh r I J * COUNT.walsh k y y' := by
  simp only [BLOCKFLAT.walsh_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right, pow_add]
  rw [Real.sqrt_mul (by positivity)]
  push_cast
  rw [mul_inv]
  ring

/-- `√(b/d) = 1/√D`. -/
lemma sqrt_div_eq (r k : ℕ) : √((2 : ℝ) ^ k / 2 ^ (r + k)) = (√((2 : ℝ) ^ r))⁻¹ := by
  rw [← Real.sqrt_inv]
  congr 1
  rw [pow_add]
  field_simp

/-- `C_flat log₂(2d) ≥ 2`. -/
lemma two_le_Cflat_mul (n : ℕ) : 2 ≤ BLOCKFLAT.Cflat * Real.logb 2 (2 * 2 ^ n) := by
  have h1 := Real.log_two_gt_d9
  have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [BLOCKFLAT.Cflat, logb_two_mul_two_pow]
  nlinarith

/-- **The hypotheses of all claims can hold, for every `r` and `k`**: `V = H_d` is a block-flattened
unitary. Its blocks are `± H_b/√D`, of norm `1/√D = √(b/d) ≤ g`. -/
theorem isBlockFlat_walsh (r k : ℕ) : IsBlockFlat (COUNT.walsh (r + k)) := by
  refine ⟨BLOCKFLAT.walsh_unitary _, fun I J => ?_⟩
  have e : BLOCKFLAT.blockIJ (COUNT.walsh (r + k)) I J = COUNT.walsh r I J • COUNT.walsh k := by
    ext y y'
    rw [BLOCKFLAT.blockIJ_apply, walsh_append, Matrix.smul_apply, smul_eq_mul]
  have h1 : ‖COUNT.walsh r I J‖ = (√((2 : ℝ) ^ r))⁻¹ := by
    rw [BLOCKFLAT.walsh_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have h2 := norm_le_one_of_unitary (BLOCKFLAT.walsh_unitary k)
  have h3 : 0 ≤ (√((2 : ℝ) ^ r))⁻¹ := by positivity
  have h4 : ‖BLOCKFLAT.blockIJ (COUNT.walsh (r + k)) I J‖ ≤ (√((2 : ℝ) ^ r))⁻¹ := by
    rw [e, norm_smul, h1]
    exact mul_le_of_le_one_right h3 h2
  refine h4.trans (le_min ?_ ?_)
  · exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (one_le_pow₀ one_le_two))
  · have h5 := two_le_Cflat_mul (r + k)
    rw [sqrt_div_eq]
    nlinarith

/-! ## The `V` of the source -/

/-- **YZZ26 Lemma III.1** (item `BLOCKFLAT`) gives a block-flattened unitary for every
`U ∈ U(d)`. -/
theorem exists_isBlockFlat (hk : 1 ≤ k) {U : Op (r + k)}
    (hU : U ∈ unitaryGroup (Qubits (r + k)) ℂ) :
    ∃ D₁ D₂ : Op (r + k), BLOCKFLAT.IsPhaseOracle D₁ ∧ BLOCKFLAT.IsPhaseOracle D₂ ∧
      IsBlockFlat (BLOCKFLAT.flattened D₁ U D₂) := by
  obtain ⟨D₁, D₂, h1, h2, h⟩ := BLOCKFLAT.lemmaIII1 r k hk U hU
  have hH := BLOCKFLAT.walsh_unitary (r + k)
  exact ⟨D₁, D₂, h1, h2, mul_mem (mul_mem (mul_mem (mul_mem hH h1.mem_unitaryGroup) hU)
    h2.mem_unitaryGroup) hH, h⟩

/-- **`IsBlockFlat V` is the source's choice of `V`**: `V = H_d D₁ U D₂ H_d` (14) for a unitary `U`
and phase oracles `D₁`, `D₂`, with every block bounded as in (15). -/
theorem isBlockFlat_iff (V : Op (r + k)) :
    IsBlockFlat V ↔ ∃ U D₁ D₂ : Op (r + k), U ∈ unitaryGroup (Qubits (r + k)) ℂ ∧
      BLOCKFLAT.IsPhaseOracle D₁ ∧ BLOCKFLAT.IsPhaseOracle D₂ ∧ V = BLOCKFLAT.flattened D₁ U D₂ ∧
      ∀ I J : Qubits r, ‖BLOCKFLAT.blockIJ V I J‖ ≤ BLOCKFLAT.flatBound (r + k) k := by
  have hH := BLOCKFLAT.walsh_unitary (r + k)
  have hHH := BLOCKFLAT.walsh_mul_self (r + k)
  constructor
  · rintro ⟨hV, h⟩
    have h1 : BLOCKFLAT.IsPhaseOracle (1 : Op (r + k)) :=
      ⟨fun _ => 1, fun _ => Or.inl rfl, diagonal_one.symm⟩
    refine ⟨COUNT.walsh (r + k) * V * COUNT.walsh (r + k), 1, 1, mul_mem (mul_mem hH hV) hH, h1,
      h1, ?_, h⟩
    rw [BLOCKFLAT.flattened, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, hHH, Matrix.mul_one, ← Matrix.mul_assoc, hHH, Matrix.one_mul]
  · rintro ⟨U, D₁, D₂, hU, h1, h2, rfl, h⟩
    exact ⟨mul_mem (mul_mem (mul_mem (mul_mem hH h1.mem_unitaryGroup) hU) h2.mem_unitaryGroup) hH,
      h⟩

/-! ## The definitions -/

/-- **YZZ26 Eq. (49) as printed**: `J₀(|J⟩_B|y⟩_Y) = |0^r⟩_X|J⟩_B|0⟩_f|y⟩_Y`. `Pi.single x 1` is the
basis vector `|x⟩`. -/
theorem cleanEmb_ket (J : Qubits r) (y : Qubits k) :
    cleanEmb r k *ᵥ Pi.single (Fin.append J y) 1 = Pi.single (label 0 J 0 y) 1 := by
  ext z
  rw [mulVec_single_one, col_apply, cleanEmb_apply, Pi.single_apply]

/-- **`SELECT`** (48) on basis states of `X` and `B`: it applies `Hal(C_{IJ})` to `f` and `Y`. -/
theorem select_ket (C : Qubits r → Qubits r → Op k) (I J : Qubits r) (φ : State (1 + k)) :
    act (selectOp C) (tensor (ket (Fin.append I J)) φ) =
      tensor (ket (Fin.append I J)) (act (HALMOSDIL.halOp (C I J)) φ) := by
  rw [← tensor_ket, act_selectOp]

/-- **`SWAP(X, B)`**: `|I⟩_X|J⟩_B|c⟩_f|y⟩_Y ↦ |J⟩_X|I⟩_B|c⟩_f|y⟩_Y`. -/
theorem swap_ket (I J : Qubits r) (c : Qubits 1) (y : Qubits k) :
    act (embed (regXB r k) (swapReg r)) (ket (label I J c y)) = ket (label J I c y) := by
  rw [ket_label, act_swap, ket_label]

/-- **`ι`** (YZZ26 p. 6) appends the all-zero state of the workspace: `|z⟩ ↦ |z⟩|0^m⟩`. -/
theorem iota_ket (n m : ℕ) (z : Qubits n) :
    EXACTUNIV.J n m *ᵥ Pi.single z 1 = Pi.single (Fin.append z 0) 1 := by
  ext w
  rw [mulVec_single_one, col_apply, J_apply, Pi.single_apply]

/-! ## The conclusion is not trivial -/

/-- `ρ ≥ 2` when `k < n`. -/
theorem two_le_rho (hr : 1 ≤ r) : 2 ≤ rho r k := by
  have hD : (2 : ℝ) ≤ 2 ^ r := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hr
  have hs : (2 : ℝ) ^ r * (√((2 : ℝ) ^ r))⁻¹ = √((2 : ℝ) ^ r) := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  have hs1 : 1 ≤ √((2 : ℝ) ^ r) := Real.one_le_sqrt.2 (one_le_pow₀ one_le_two)
  have h := two_le_Cflat_mul (r + k)
  have e : (2 : ℝ) ^ r * (BLOCKFLAT.Cflat * (√((2 : ℝ) ^ r))⁻¹ * Real.logb 2 (2 * 2 ^ (r + k))) =
      √((2 : ℝ) ^ r) * (BLOCKFLAT.Cflat * Real.logb 2 (2 * 2 ^ (r + k))) := by
    linear_combination (BLOCKFLAT.Cflat * Real.logb 2 (2 * 2 ^ (r + k))) * hs
  rw [rho, BLOCKFLAT.flatBound, mul_min_of_nonneg _ _ (by positivity), mul_one, sqrt_div_eq, e]
  exact le_min hD (by nlinarith)

/-- **The empty circuit never satisfies (65)** when `k < n`: for every block-flattened `V`, every
workspace and every `δ < 1/2`, `‖J†J − ρ⁻¹V‖ ≥ 1 − 1/ρ > δ`. -/
theorem empty_circuit (hr : 1 ≤ r) {V : Op (r + k)} (hV : IsBlockFlat V) (m : ℕ) {δ : ℝ}
    (hδ : δ < 1 / 2) :
    ¬ ‖(cleanEmbWork r k m)ᴴ * progOp ([] : Program (r + r + (1 + k) + m)) * cleanEmbWork r k m -
        ((rho r k : ℝ) : ℂ)⁻¹ • V‖ ≤ δ := by
  have hρ := two_le_rho (k := k) hr
  have e : (cleanEmbWork r k m)ᴴ * progOp ([] : Program (r + r + (1 + k) + m)) *
      cleanEmbWork r k m = 1 := by
    rw [show progOp ([] : Program (r + r + (1 + k) + m)) = 1 from rfl, Matrix.mul_one, cleanEmbWork,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (cleanEmb r k), J_conj_mul_J,
      Matrix.one_mul, cleanEmb_conj_mul_self]
  have h1 : ‖((rho r k : ℝ) : ℂ)⁻¹ • V‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : (rho r k)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ two_pos hρ
    calc (rho r k)⁻¹ * ‖V‖ ≤ 1 / 2 * 1 :=
          mul_le_mul h2 (norm_le_one_of_unitary hV.1) (norm_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have h3 := norm_sub_norm_le (1 : Op (r + k)) (((rho r k : ℝ) : ℂ)⁻¹ • V)
  rw [CStarRing.norm_one] at h3
  rw [e, not_le]
  linarith

end

end QAlgLib.BLOCKDIL
