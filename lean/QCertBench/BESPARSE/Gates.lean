import QCertBench.BESPARSE.Basic
import QCertBench.GR.Run
import QCertBench.QPE.Claims

/-!
# BESPARSE: the fixed unitaries of the construction

The fixed unitaries of the algorithm, chosen by the algorithm before the oracles (reading R7):
* `prepOp n s`, GSLW's `D_s : |0⟩ → ∑_{k=1}^s |k⟩/√s` on `n` qubits, as a Householder reflection
  `1 − |x⟩⟨x|` with `x = |0⟩ − ∑_k |k⟩/√s` (any unitary with this action will do; the source cites none);
* `rotGate a`, the single-qubit gate `|0⟩ → a|0⟩ + √(1 − |a|²)|1⟩` of the proof, as the matrix
  `[[a, −√(1 − |a|²)], [√(1 − |a|²), ā]]` (the identity when `|a| > 1`, which never occurs);
* `swapOp w`, the swap of two `(w + 1)`-qubit registers.

Also: gates on wires and controlled operators, on basis labels.
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT Matrix
open scoped ComplexConjugate

noncomputable section

variable {n k N : ℕ}

/-! ## Gates on wires and controlled operators, on basis labels -/

/-- If `M` maps the label on the wires `e` to `∑_t c_t |a_t⟩`, then `M` on the wires `e` maps `|z⟩` to
`∑_t c_t |z with a_t on the wires e⟩`. -/
lemma act_embed_eq_sum {ι : Type*} [Fintype ι] (e : Fin k ↪ Fin N) {M : Op k} {z : Qubits N}
    (c : ι → ℂ) (a : ι → Qubits k) (h : act M (ket (z ∘ e)) = ∑ t, c t • ket (a t)) :
    act (embed e M) (ket z) = ∑ t, c t • ket (fill e (a t) z) := by
  rw [GR.act_embed_sum, h]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_smul, ← Finset.smul_sum]
  rw [GR.sum_ket_smul]

/-- `|ψ⟩ = ∑_t ψ_t |t⟩`, for the state `U|u⟩`. -/
lemma act_ket_eq_sum (U : Op k) (u : Qubits k) : act U (ket u) = ∑ t, U t u • ket t := by
  ext x
  rw [act_ket, QPE.sum_smul_ket_apply]

lemma tensor_sum_right {m : ℕ} {ι : Type*} (s : Finset ι) (u : State m) (f : ι → State n) :
    tensor u (∑ i ∈ s, f i) = ∑ i ∈ s, tensor u (f i) :=
  map_sum (KICKBACK.tensorRight u) f s

/-- The controlled operator on a basis label: `|c⟩|u⟩ ↦ ∑_t (V_c)_{tu} |c⟩|t⟩`. -/
lemma act_condOp_ket (V : Qubits n → Op k) (c : Qubits n) (u : Qubits k) :
    act (KICKBACK.condOp V) (ket (Fin.append c u)) = ∑ t, V c t u • ket (Fin.append c t) := by
  rw [← tensor_ket, KICKBACK.act_condOp_tensor, act_ket_eq_sum, tensor_sum_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [tensor_smul_right, tensor_ket]

/-! ## The state preparation `D_s` -/

/-- The labels `κ` with `1 ≤ toNat κ ≤ s`: GSLW's `k ∈ [s]`. -/
def kset (n s : ℕ) : Finset (Qubits n) :=
  Finset.univ.filter fun κ => 1 ≤ toNat κ ∧ toNat κ ≤ s

/-- The amplitudes of `∑_{k=1}^s |k⟩/√s`. -/
def unif (n s : ℕ) (κ : Qubits n) : ℂ :=
  if κ ∈ kset n s then ((Real.sqrt s : ℝ) : ℂ)⁻¹ else 0

/-- The Householder vector `|0⟩ − ∑_{k=1}^s |k⟩/√s`. -/
def hhVec (n s : ℕ) (a : Qubits n) : ℂ :=
  (if a = 0 then 1 else 0) - unif n s a

/-- **GSLW's `D_s`** on `n` qubits: the Householder reflection `1 − |x⟩⟨x|` with `x = hhVec n s`, when
`1 ≤ s < 2^n`, and the identity otherwise. -/
def prepOp (n s : ℕ) : Op n :=
  if 1 ≤ s ∧ s < 2 ^ n then 1 - vecMulVec (hhVec n s) (star (hhVec n s)) else 1

lemma mem_kset {s : ℕ} {κ : Qubits n} : κ ∈ kset n s ↔ 1 ≤ toNat κ ∧ toNat κ ≤ s := by
  simp [kset]

lemma zero_not_mem_kset (s : ℕ) : (0 : Qubits n) ∉ kset n s := by
  rw [mem_kset, toNat_zero]
  omega

lemma card_kset {s : ℕ} (h : s < 2 ^ n) : (kset n s).card = s := by
  have : (kset n s).card = (Finset.Icc 1 s).card := by
    refine Finset.card_bij (fun κ _ => toNat κ) (fun κ hκ => ?_) (fun κ _ κ' _ e => ?_)
      (fun k hk => ?_)
    · rw [mem_kset] at hκ
      exact Finset.mem_Icc.2 hκ
    · exact toNat_injective e
    · rw [Finset.mem_Icc] at hk
      obtain ⟨κ, hκ⟩ := exists_toNat_eq (show k < 2 ^ n by omega)
      exact ⟨κ, mem_kset.2 (by rw [hκ]; exact hk), hκ⟩
  rw [this, Nat.card_Icc]
  omega

lemma unif_zero (s : ℕ) : unif n s 0 = 0 := by
  rw [unif, if_neg (zero_not_mem_kset s)]

lemma hhVec_zero (s : ℕ) : hhVec n s 0 = 1 := by
  rw [hhVec, unif_zero, if_pos rfl, sub_zero]

lemma star_hhVec_mul (s : ℕ) (hs : 1 ≤ s) (a : Qubits n) :
    star (hhVec n s a) * hhVec n s a =
      (if a = 0 then 1 else 0) + (if a ∈ kset n s then ((s : ℂ))⁻¹ else 0) := by
  by_cases h0 : a = 0
  · subst h0
    rw [hhVec_zero, if_pos rfl, if_neg (zero_not_mem_kset s)]
    simp
  · rw [hhVec, unif, if_neg h0, zero_add]
    split_ifs with hk
    · have hsq : ((Real.sqrt s : ℝ) : ℂ) * ((Real.sqrt s : ℝ) : ℂ) = (s : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg s)]
        push_cast
        rfl
      have hstar : star (((Real.sqrt s : ℝ) : ℂ))⁻¹ = ((Real.sqrt s : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [zero_sub, star_neg, hstar, neg_mul_neg, ← mul_inv, hsq]
    · simp

lemma sum_star_hhVec (s : ℕ) (hs : 1 ≤ s) (h : s < 2 ^ n) :
    ∑ a, star (hhVec n s a) * hhVec n s a = 2 := by
  simp only [star_hhVec_mul s hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_kset h, nsmul_eq_mul]
  have : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rw [mul_inv_cancel₀ this]
  norm_num

lemma householder_mul_self {x : Qubits n → ℂ} (hx : ∑ a, star (x a) * x a = 2) :
    (1 - vecMulVec x (star x)) * (1 - vecMulVec x (star x)) = 1 := by
  have hX : vecMulVec x (star x) * vecMulVec x (star x) = (2 : ℂ) • vecMulVec x (star x) := by
    rw [vecMulVec_mul_vecMulVec]
    have hd : star x ⬝ᵥ x = 2 := hx
    rw [hd]
    ext a c
    simp [vecMulVec_apply]
    ring
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hX, two_smul]
  abel

lemma householder_conjTranspose (x : Qubits n → ℂ) :
    (1 - vecMulVec x (star x))ᴴ = 1 - vecMulVec x (star x) := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

lemma prepOp_mem_unitaryGroup (n s : ℕ) : prepOp n s ∈ unitaryGroup (Qubits n) ℂ := by
  rw [prepOp]
  split_ifs with h
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, householder_conjTranspose]
    exact householder_mul_self (sum_star_hhVec s h.1 h.2)
  · exact one_mem _

/-- **`D_s|0⟩ = ∑_{k=1}^s |k⟩/√s`**, for `1 ≤ s < 2^n`. -/
lemma act_prepOp_zero {s : ℕ} (h1 : 1 ≤ s) (h2 : s < 2 ^ n) :
    act (prepOp n s) (ket 0) = ∑ κ, unif n s κ • ket κ := by
  ext a
  rw [act_ket, QPE.sum_smul_ket_apply, prepOp, if_pos ⟨h1, h2⟩]
  show (1 - vecMulVec (hhVec n s) (star (hhVec n s))) a 0 = unif n s a
  rw [Matrix.sub_apply, vecMulVec_apply, Pi.star_apply, hhVec_zero, star_one, mul_one, hhVec,
    Matrix.one_apply]
  split_ifs <;> ring

/-! ## The rotation -/

/-- `[[a, −√(1 − |a|²)], [√(1 − |a|²), ā]]`: the single-qubit gate `|0⟩ → a|0⟩ + √(1 − |a|²)|1⟩` of
GSLW's proof. -/
def rotMat (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a, -((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ); ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ), conj a]

lemma rotMat_mul_conjTranspose {a : ℂ} (ha : ‖a‖ ≤ 1) : rotMat a * (rotMat a)ᴴ = 1 := by
  set c : ℂ := ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) with hcdef
  have hc : c * c = 1 - a * conj a := by
    rw [hcdef, ← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a]),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hcc : conj c = c := by rw [hcdef, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hcc, ← hcdef]
  · linear_combination hc
  · ring
  · ring
  · linear_combination hc

/-- **The rotation of GSLW's proof** for an entry `a`: `rotMat a` when `|a| ≤ 1`, else the identity. -/
def rotGate (a : ℂ) : Op 1 :=
  if ‖a‖ ≤ 1 then op1 (rotMat a) else 1

lemma rotGate_mem_unitaryGroup (a : ℂ) : rotGate a ∈ unitaryGroup (Qubits 1) ℂ := by
  rw [rotGate]
  split_ifs with h
  · exact op1_mem_unitaryGroup (rotMat_mul_conjTranspose h)
  · exact one_mem _

lemma rotGate_zero_zero {a : ℂ} (ha : ‖a‖ ≤ 1) : rotGate a ![0] ![0] = a := by
  rw [rotGate, if_pos ha, op1_apply]
  simp [rotMat]

/-! ## The swap of two index registers -/

/-- `|x⟩|y⟩ ↦ |y⟩|x⟩` on two `m`-qubit registers. -/
def swapOp (m : ℕ) : Op (m + m) :=
  perm fun z => Fin.append (rgt z) (lft z)

lemma swapOp_mem_unitaryGroup (m : ℕ) : swapOp m ∈ unitaryGroup (Qubits (m + m)) ℂ :=
  perm_mem_unitaryGroup fun z => by simp [append_lft_rgt]

lemma act_swapOp (m : ℕ) (x y : Qubits m) :
    act (swapOp m) (ket (Fin.append x y)) = ket (Fin.append y x) := by
  rw [swapOp, act_perm_ket, lft_append, rgt_append]

end

end QCertBench.BESPARSE
