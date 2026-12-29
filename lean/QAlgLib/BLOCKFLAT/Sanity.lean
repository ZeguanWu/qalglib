import QAlgLib.BLOCKFLAT.Setup

/-!
# BLOCKFLAT: sanity checks

* `hyps`: for every `r ≥ 0` and `k ≥ 1` there is a unitary `U`, so `LemmaIII1` is not vacuous for
  any parameters of the source. It has no other hypothesis.
* `blockSel_ket`: Eq. (13) as printed, `P_I|J, y⟩ = δ_{IJ}|y⟩`. `label_toNat`: `|J, y⟩` encodes the
  integer `J·b + y` with `J < D` and `y < b`, so the blocks are the `D` consecutive blocks of `b`
  labels. `Setup.lean` has `P_I P_J† = δ_{IJ} I_b`, `∑_I P_I† P_I = I_d` and the entries of a block.
* `isPhaseOracle_iff`: `IsPhaseOracle D` is Lemma II.3's definition, a diagonal unitary whose
  diagonal entries are all `±1`.
* `flatBound_lt_one`: at `n = 20`, `k = 1` the bound `g` is below `1`. `without_oracles`: there the
  bound fails for `U = I` with `D₁ = D₂ = I`, so the claim needs the phase oracles.
* `natural_log_lt`: with a natural logarithm in (15) the second term of the minimum would be
  smaller, so that reading would claim more than the source (reading choice R6).
-/

namespace QAlgLib.BLOCKFLAT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n r k : ℕ}

/-- The hypotheses of `LemmaIII1` can hold, for every `r ≥ 0` and `k ≥ 1`. -/
theorem hyps (r k : ℕ) (_ : 1 ≤ k) : ∃ U : Op (r + k), U ∈ unitaryGroup (Qubits (r + k)) ℂ :=
  ⟨1, one_mem _⟩

/-! ## The definitions -/

/-- **Eq. (13) as printed**: `P_I|J, y⟩ = δ_{IJ}|y⟩`. `Pi.single x 1` is the basis vector `|x⟩`. -/
theorem blockSel_ket (I J : Qubits r) (y : Qubits k) :
    blockSel k I *ᵥ Pi.single (Fin.append J y) 1 = if I = J then Pi.single y 1 else 0 := by
  ext y'
  rw [mulVec_single_one, col_apply, blockSel_apply]
  by_cases h : I = J
  · subst h
    simp [DENSITY.append_inj, Pi.single_apply, eq_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (DENSITY.append_inj.1 h').1.symm]
    rfl

/-- The label `|J, y⟩` encodes the integer `J·b + y`, with `J < D = 2^r` and `y < b = 2^k`. -/
theorem label_toNat (J : Qubits r) (y : Qubits k) :
    toNat (Fin.append J y) = toNat J * 2 ^ k + toNat y ∧ toNat J < 2 ^ r ∧ toNat y < 2 ^ k :=
  ⟨toNat_append J y, toNat_lt J, toNat_lt y⟩

/-- **`IsPhaseOracle` is YZZ26 Lemma II.3's definition**: a diagonal unitary whose diagonal entries
are all `±1`. -/
theorem isPhaseOracle_iff (D : Op n) :
    IsPhaseOracle D ↔ D ∈ unitaryGroup (Qubits n) ℂ ∧ D.IsDiag ∧ ∀ x, D x x = 1 ∨ D x x = -1 := by
  constructor
  · intro h
    refine ⟨h.mem_unitaryGroup, ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := h
    exact ⟨isDiag_diagonal σ, fun x => by rw [diagonal_apply_eq]; exact hσ x⟩
  · rintro ⟨-, hd, hs⟩
    exact ⟨fun x => D x x, hs, (hd.diagonal_diag).symm⟩

/-! ## The bound -/

/-- At `n = 20` and `k = 1` the bound `g` is below `1`. -/
theorem flatBound_lt_one : flatBound 20 1 < 1 := by
  have h1 : √((2 : ℝ) ^ 1 / 2 ^ 20) ≤ 1 / 2 ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    norm_num
  have h2 : Real.logb 2 (2 * 2 ^ 20) = 21 := by
    rw [← pow_succ', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h3 := Real.log_two_lt_d9
  have h4 := Real.log_pos one_lt_two
  refine (min_le_right _ _).trans_lt ?_
  rw [h2, Cflat]
  calc 16 * Real.log 2 * √((2 : ℝ) ^ 1 / 2 ^ 20) * 21
      ≤ 16 * Real.log 2 * (1 / 2 ^ 9) * 21 := by gcongr
    _ < 1 := by linarith

/-- `H_d² = I`. -/
lemma walsh_mul_self (n : ℕ) : COUNT.walsh n * COUNT.walsh n = 1 := by
  have h : (COUNT.walsh n)ᴴ = COUNT.walsh n := by
    ext x y
    rw [conjTranspose_apply, walsh_apply, walsh_apply]
    simp [mul_comm]
  have h1 := (mem_unitaryGroup_iff).1 (walsh_unitary n)
  rwa [star_eq_conjTranspose, h] at h1

/-- **The phase oracles are needed**: for `U = I` and `D₁ = D₂ = I` (`n = 20`, `k = 1`) the diagonal
blocks of `V = H_d H_d = I` have norm `1 > g`. -/
theorem without_oracles (I : Qubits 19) :
    flatBound (19 + 1) 1 < ‖blockIJ (k := 1) (flattened 1 1 1) I I‖ := by
  have h : blockIJ (k := 1) (flattened 1 1 1) I I = 1 := by
    rw [blockIJ, flattened, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, walsh_mul_self,
      Matrix.mul_one, blockSel_mul_conjTranspose_self]
  rw [h, norm_one]
  exact flatBound_lt_one

/-- **The natural logarithm would claim more**: `C_flat √(b/d) ln(2d) < C_flat √(b/d) log₂(2d)`. -/
theorem natural_log_lt (n k : ℕ) :
    Cflat * √((2 : ℝ) ^ k / 2 ^ n) * Real.log (2 * 2 ^ n) <
      Cflat * √((2 : ℝ) ^ k / 2 ^ n) * Real.logb 2 (2 * 2 ^ n) := by
  have h0 := Real.log_pos one_lt_two
  have h1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h2 : (0 : ℝ) < Real.log (2 * 2 ^ n) :=
    Real.log_pos (by have := one_le_pow₀ (n := n) (one_le_two : (1 : ℝ) ≤ 2); linarith)
  have h3 : 0 < Cflat * √((2 : ℝ) ^ k / 2 ^ n) := by
    rw [Cflat]
    positivity
  refine mul_lt_mul_of_pos_left ?_ h3
  rw [Real.logb, lt_div_iff₀ h0]
  nlinarith

end

end QAlgLib.BLOCKFLAT
