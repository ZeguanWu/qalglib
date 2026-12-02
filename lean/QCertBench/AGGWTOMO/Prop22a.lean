import QCertBench.AGGWTOMO.Impl4
import QCertBench.KPTOMO.Tools

/-!
# AGGWTOMO: the amplitude encoding and one run of Proposition 22's algorithm

* `phiAmp x = d^{-1/2} ∑_{j∈[d]} x_j |j⟩` and `ampState x = |0⟩|φ_x⟩ + c|1⟩|0⟩` (a unit vector;
  the source's `|amp(x)⟩` with its flag qubit first and the `|1⟩` branch any completion);
  `ampU x` a fixed unitary preparing it (`U_amp`, exact, R6).
* `block_what`: `Ŵ` is a block-encoding of `diag(ℜ(ζ⟨φ_x, ψ⟩))` (Lemmas 6 and 3), and this diagonal is
  exactly linear in the grid point `x`, with gradient `g_j = ℜ(ζ α_j)/√d` (`f_eq_dot`).
* `runZ_bad_le`: one run of the inlined program misses `8 g_j` by more than `24/B` in coordinate `j`
  with probability at most `1/3` (Corollary 9's run bound, with `W = Ŵ`).
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ## Labels of `[d]` -/

/-- The label of the number `j < 2^m`. -/
def labelOf (m j : ℕ) : Qubits m :=
  if h : j < 2 ^ m then Classical.choose (toNat_bijOn.surjOn (Set.mem_Iio.2 h)) else 0

lemma toNat_labelOf {m j : ℕ} (h : j < 2 ^ m) : toNat (labelOf m j) = j := by
  rw [labelOf, dif_pos h]
  exact (Classical.choose_spec (toNat_bijOn.surjOn (Set.mem_Iio.2 h))).2

lemma labelOf_toNat {m : ℕ} (i : Qubits m) : labelOf m (toNat i) = i :=
  toNat_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (toNat_labelOf (toNat_lt i))

/-- A sum over the labels of `[d]` is a sum over `Fin d`. -/
lemma sum_dLabels {m d : ℕ} (hd : d ≤ 2 ^ m) (F : Fin d → ℝ) :
    ∑ i : Qubits m, (if h : toNat i < d then F ⟨toNat i, h⟩ else 0) = ∑ j : Fin d, F j := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Qubits m => toNat i < d)]
  rw [Finset.sum_eq_zero (s := univ.filter fun i => ¬ toNat i < d) fun i hi => by
    rw [dif_neg (Finset.mem_filter.1 hi).2], add_zero]
  refine Finset.sum_bij' (fun i hi => ⟨toNat i, (Finset.mem_filter.1 hi).2⟩)
    (fun j _ => labelOf m j) (fun _ _ => Finset.mem_univ _) (fun j _ => ?_) (fun i _ => ?_)
    (fun j _ => ?_) (fun i hi => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [toNat_labelOf (by omega)]; exact j.2⟩
  · exact labelOf_toNat i
  · exact Fin.ext (toNat_labelOf (by omega))
  · rw [dif_pos (Finset.mem_filter.1 hi).2]

/-! ## The amplitude encoding -/

section Amp

variable {m d b : ℕ}

/-- `x_j` for the label of `j ∈ [d]`, and `0` elsewhere. -/
def coef (x : Qubits (d * b)) (i : Qubits m) : ℝ :=
  if h : toNat i < d then gridVec x ⟨toNat i, h⟩ else 0

/-- `|φ_x⟩ = d^{-1/2} ∑_{j∈[d]} x_j |j⟩`. -/
def phiAmp (m : ℕ) (x : Qubits (d * b)) : State m :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ i, ((coef x i : ℝ) : ℂ) • ket i

lemma phiAmp_apply (x : Qubits (d * b)) (i : Qubits m) :
    phiAmp m x i = ((Real.sqrt d : ℝ) : ℂ)⁻¹ * (coef x i : ℂ) := by
  rw [phiAmp, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single i]
  · simp [ket_apply]
  · intro j _ hj
    simp [ket_apply, Ne.symm hj]
  · simp

lemma abs_coef_le (x : Qubits (d * b)) (i : Qubits m) : |coef x i| ≤ 1 / 2 := by
  unfold coef
  split_ifs
  · exact (abs_gridPt_le _).trans (gridOffset_lt b).le
  · simp

lemma norm_phiAmp_sq_le (hd : 1 ≤ d) (x : Qubits (d * b)) : ‖phiAmp m x‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [phiAmp_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← Finset.mul_sum]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : ∑ i : Qubits m, |coef x i| ^ 2 ≤ d := by
    calc ∑ i : Qubits m, |coef x i| ^ 2
        = ∑ i ∈ KPTOMO.dSet d, |coef x i| ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          simp only [KPTOMO.dSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [coef, hi]
      _ ≤ ∑ _i ∈ KPTOMO.dSet d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := abs_coef_le (m := m) x i
          nlinarith [abs_nonneg (coef x i)]
      _ = (KPTOMO.dSet d : Finset (Qubits m)).card := by simp
      _ ≤ d := by exact_mod_cast KPTOMO.card_dSet_le d
  rw [inv_mul_le_iff₀ hd0]
  simpa using hsum

/-- The amplitude-encoding state: `|0⟩|φ_x⟩ + √(1 − ‖φ_x‖²) |1⟩|0⟩`. -/
def ampState (m : ℕ) (x : Qubits (d * b)) : State (1 + m) :=
  tensor (ket 0) (phiAmp m x) +
    ((Real.sqrt (1 - ‖phiAmp m x‖ ^ 2) : ℝ) : ℂ) • tensor (ket ![1]) (ket 0)

lemma inner_tensor_zero_one (φ : State m) (v : State m) :
    inner ℂ (tensor (ket (0 : Qubits 1)) φ) (tensor (ket ![1]) v) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp only [tensor_apply, Pi.star_apply, ket_apply, star_mul']
  have h10 : (![1] : Qubits 1) ≠ 0 := by rw [qubits1_zero]; exact vec1_zero_ne_one.symm
  split_ifs with h1 h0
  · exact absurd (h1.symm.trans h0) h10
  · simp
  · simp
  · simp

lemma norm_ampState (hd : 1 ≤ d) (x : Qubits (d * b)) : ‖ampState m x‖ = 1 := by
  have hφ := norm_phiAmp_sq_le (m := m) hd x
  have hc : 0 ≤ 1 - ‖phiAmp m x‖ ^ 2 := by linarith
  have h0 : inner ℂ (tensor (ket (0 : Qubits 1)) (phiAmp m x))
      (((Real.sqrt (1 - ‖phiAmp m x‖ ^ 2) : ℝ) : ℂ) • tensor (ket ![1]) (ket (0 : Qubits m))) = 0 := by
    rw [inner_smul_right, inner_tensor_zero_one, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← ampState] at h
  rw [norm_tensor, norm_ket, one_mul, norm_smul, norm_tensor, norm_ket, norm_ket, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one] at h
  have h2 : ‖ampState m x‖ ^ 2 = 1 := by
    rw [sq, h, ← sq, ← sq, Real.sq_sqrt hc]
    ring
  have := norm_nonneg (ampState m x)
  nlinarith

/-- `U_amp`, for the grid point `x`: a fixed unitary with `U_amp|0⟩ = |amp(x)⟩` (exact, R6). -/
def ampU (m : ℕ) (hd : 1 ≤ d) (x : Qubits (d * b)) : Op (1 + m) :=
  Classical.choose (QLSP.exists_unitary_ket_zero (norm_ampState (m := m) hd x))

lemma ampU_spec (hd : 1 ≤ d) (x : Qubits (d * b)) :
    ampU m hd x ∈ unitaryGroup (Qubits (1 + m)) ℂ ∧ act (ampU m hd x) (ket 0) = ampState m x :=
  Classical.choose_spec (QLSP.exists_unitary_ket_zero (norm_ampState (m := m) hd x))

lemma branch0_tensor_zero (v : State m) : branch0 (tensor (ket (0 : Qubits 1)) v) = v := by
  ext t
  simp only [branch0, tensor_apply, Fin.append_left, Fin.append_right, ket_apply]
  rw [if_pos (by funext i; fin_cases i; rfl), one_mul]

lemma branch0_tensor_one (v : State m) : branch0 (tensor (ket (![1] : Qubits 1)) v) = 0 := by
  ext t
  simp only [branch0, tensor_apply]
  have hl : (fun i => Fin.append (![0] : Qubits 1) t (Fin.castAdd m i)) = (![0] : Qubits 1) := by
    funext i
    fin_cases i
    rfl
  rw [hl, ket_apply, if_neg (fun h => vec1_zero_ne_one h), zero_mul]
  rfl

lemma branch0_ampState (x : Qubits (d * b)) : branch0 (ampState m x) = phiAmp m x := by
  have hlin : ∀ u v : State (1 + m), branch0 (u + v) = branch0 u + branch0 v := fun u v => by
    ext t
    simp [branch0]
  have hsm : ∀ (c : ℂ) (u : State (1 + m)), branch0 (c • u) = c • branch0 u := fun c u => by
    ext t
    simp [branch0]
  rw [ampState, hlin, hsm, branch0_tensor_zero, branch0_tensor_one, smul_zero, add_zero]

lemma branch0_flagU (U : Op m) : branch0 (act (flagU U) (ket 0)) = act U (ket 0) := by
  rw [flagU, ket_zero_eq_tensor, act_embed_natAdd, branch0_tensor_zero]

end Amp

/-! ## The block of `Ŵ` -/

section Block

variable {m d b : ℕ}

/-- `⟨φ_x, ψ⟩ = d^{-1/2} ∑_{j∈[d]} x_j α_j`. -/
def cAmp (U : Op m) (x : Qubits (d * b)) : ℂ :=
  inner ℂ (phiAmp m x) (act U (ket 0))

/-- The diagonal of `Ŵ`: `ℜ(ζ⟨φ_x, ψ⟩)`. -/
def fAmp (ζ : ℂ) (U : Op m) (x : Qubits (d * b)) : ℝ :=
  (ζ * cAmp U x).re

theorem block_what (hd : 1 ≤ d) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {U : Op m}
    (hU : U ∈ unitaryGroup (Qubits m) ℂ) :
    IsBlockEncoding 1 (1 + (1 + (1 + m))) 0
      (Matrix.diagonal fun x : Qubits (d * b) => ((fAmp ζ U x : ℝ) : ℂ))
      (What ζ U (ampU m hd)) := by
  have hFU : ∀ _x : Qubits (d * b), flagU U ∈ unitaryGroup (Qubits (1 + m)) ℂ :=
    fun _ => embed_mem_unitaryGroup _ hU
  have h6 := lemma6 m (d * b) (fun _ => flagU U) (ampU m hd) hFU (fun x => (ampU_spec hd x).1)
  have h3 := lemma3 (1 + (1 + m)) (d * b) ζ _ _ hζ h6
  have hA : (ζ / 2) • (Matrix.diagonal fun x : Qubits (d * b) =>
        inner ℂ (branch0 (act (ampU m hd x) (ket 0))) (branch0 (act (flagU U) (ket 0)))) +
      (star ζ / 2) • (Matrix.diagonal fun x : Qubits (d * b) =>
        inner ℂ (branch0 (act (ampU m hd x) (ket 0))) (branch0 (act (flagU U) (ket 0))))ᴴ =
      Matrix.diagonal fun x : Qubits (d * b) => ((fAmp ζ U x : ℝ) : ℂ) := by
    rw [diagonal_conjTranspose, ← diagonal_smul, ← diagonal_smul, diagonal_add]
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, fAmp, cAmp,
      (ampU_spec hd x).2, branch0_ampState, branch0_flagU]
    set w := inner ℂ (phiAmp m x) (act U (ket 0))
    rw [Complex.re_eq_add_conj, ← Complex.star_def, star_mul']
    ring
  rw [← hA]
  exact h3

end Block

end

end QCertBench.AGGWTOMO
