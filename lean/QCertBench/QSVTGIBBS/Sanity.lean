import QCertBench.QSVTGIBBS.Statement
import QCertBench.BLOCKENC.Main
import QCertBench.DENSITY.Main
import QCertBench.FPAA.Program
import QCertBench.QSVTGIBBS.Core

/-!
# QSVTGIBBS: sanity checks

Written with the statement, before any proof module (AGENTS.md §3 step 2).

* `hyps`: the hypotheses of `Gibbs` on `H`, `U`, `z` and `η` hold together: `H = σ_z` on one qubit with
  its trivial block-encoding (item BLOCKENC), `β = 1`, `z = 1/2 ≤ 𝒵/n = (1 + e^{−2})/2`, `ε = 1/10`.
* `exists_prep`: for all `a, s` a unitary prepares `|0⟩ ⊗ Φ` (a Householder reflection).
* `exists_oracle`: for all `m, s` an oracle in item FPAA's sense exists for the good subspace.
* `zero_zero`: for `H = 0` and `β = 0` the map is `I`, `𝒵 = n`, the state is `Φ`, and the Gibbs state is
  the maximally mixed state `I/n`.
* `printed_false` (added 2026-11-10 after the proof; it uses `Core`, hence the import of
  `QCertBench.QSVTGIBBS.Core`): issue QG-1. For `H = 0` and `β = 1` the first register does not hold
  the printed `e^{β(H+I)}`: its operator has trace `e^{−1}`, the printed one `n e`.
-/

namespace QCertBench.QSVTGIBBS.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.QSVTGIBBS QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ## The hypotheses hold together -/

/-- Pauli `Z` on one qubit. -/
def σz : Op 1 := op1 !![1, 0; 0, -1]

lemma qubit1_eq (x : Qubits 1) : x = ![x 0] := funext fun i => by fin_cases i; rfl

lemma qubit1_cases (x : Qubits 1) : x = ![0] ∨ x = ![1] := by
  rw [qubit1_eq x]
  rcases Fin.exists_fin_two.1 ⟨x 0, rfl⟩ with h | h <;> simp [h]

lemma sum_qubit1 {M : Type*} [AddCommMonoid M] (f : Qubits 1 → M) :
    ∑ x, f x = f ![0] + f ![1] := by
  rw [Fintype.sum_eq_add (![0] : Qubits 1) ![1] (by decide)]
  intro z hz
  exfalso
  rcases qubit1_cases z with h | h <;> simp [h] at hz

lemma σz_apply (x y : Qubits 1) :
    σz x y = if x = y then (if x 0 = 0 then 1 else -1) else 0 := by
  rcases qubit1_cases x with rfl | rfl <;> rcases qubit1_cases y with rfl | rfl <;>
    simp [σz, op1] <;> decide

lemma σz_hermitian : σz.IsHermitian := by
  ext x y
  rw [conjTranspose_apply, σz_apply, σz_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

lemma σz_mul_self : σzᴴ * σz = 1 := by
  rw [σz_hermitian.eq]
  ext x y
  rw [Matrix.mul_apply, sum_qubit1, σz_apply, σz_apply, σz_apply, σz_apply, Matrix.one_apply]
  rcases qubit1_cases x with rfl | rfl <;> rcases qubit1_cases y with rfl | rfl <;> simp <;> decide

lemma σz_unitary : σz ∈ unitaryGroup (Qubits 1) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact σz_mul_self

lemma norm_σz : ‖σz‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self σz
  rw [σz_mul_self, CStarRing.norm_one] at h
  have h0 := norm_nonneg σz
  nlinarith

/-- `σ_z + I = diag(2, 0)`. -/
lemma σz_add_one : σz + 1 = diagonal fun x : Qubits 1 => if x 0 = 0 then (2 : ℂ) else 0 := by
  ext x y
  rw [Matrix.add_apply, σz_apply, Matrix.one_apply, diagonal_apply]
  by_cases h : x = y
  · subst h
    rcases qubit1_cases x with rfl | rfl <;> simp <;> norm_num
  · simp [h]

/-- `𝒵 = Tr e^{−β(σ_z + I)} = 1 + e^{−2β}`. -/
lemma partZ_σz (β : ℝ) : partZ σz β = 1 + Real.exp (-(2 * β)) := by
  rw [partZ, shiftedBoltz, σz_add_one, ← diagonal_smul, Matrix.exp_diagonal, trace_diagonal,
    sum_qubit1, Pi.coe_exp, Pi.coe_exp]
  have h0 : ((-(β : ℝ) : ℂ) • fun x : Qubits 1 => if x 0 = 0 then (2 : ℂ) else 0) ![0] =
      ((-(2 * β) : ℝ) : ℂ) := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, if_true]
    push_cast
    ring
  have h1 : ((-(β : ℝ) : ℂ) • fun x : Qubits 1 => if x 0 = 0 then (2 : ℂ) else 0) ![1] = 0 := by
    simp
  rw [h0, h1, NormedSpace.exp_zero, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.add_re,
    Complex.ofReal_re, Complex.one_re]
  ring

/-- **The hypotheses of `Gibbs` hold together**: `H = σ_z` with its trivial block-encoding (`a = 0`,
`ε_U = 0`), `β = 1`, `z = 1/2`, `ε = 1/10`, any degree. -/
theorem hyps (d : ℕ) :
    BLOCKENC.IsBlockEncoding 1 0 0 σz (BLOCKENC.trivialEnc σz) ∧ σz.IsHermitian ∧ ‖σz‖ ≤ 1 ∧
      (1 / 2 : ℝ) ≤ partZ σz 1 / 2 ^ 1 ∧
      (1 / 10 : ℝ) + 8 * (1 + 1 / 10) * d * Real.sqrt 0 ≤ Real.sqrt (1 / 2) / 2 := by
  refine ⟨BLOCKENC.trivial 1 σz σz_unitary, σz_hermitian, norm_σz.le, ?_, ?_⟩
  · rw [partZ_σz, pow_one]
    have := Real.exp_pos (-(2 * (1 : ℝ)))
    gcongr
    linarith
  · rw [Real.sqrt_zero, mul_zero, add_zero]
    have h : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith

/-! ## Registers -/

section Regs

variable {m s : ℕ}

lemma anc_append (a : Qubits m) (x r : Qubits s) :
    anc m s (Fin.append (Fin.append a x) r) = a := by
  funext i
  simp only [anc, Fin.append_left]

lemma sysRef_append (a : Qubits m) (x r : Qubits s) :
    sysRef m s (Fin.append (Fin.append a x) r) = Fin.append x r := by
  simp only [sysRef, Fin.append_left, Fin.append_right]

lemma lift_apply (χ : State (s + s)) (z : Qubits (m + s + s)) :
    lift m s χ z = if anc m s z = 0 then χ (sysRef m s z) else 0 := rfl

lemma lift_append (χ : State (s + s)) (a : Qubits m) (x r : Qubits s) :
    lift m s χ (Fin.append (Fin.append a x) r) = if a = 0 then χ (Fin.append x r) else 0 := by
  rw [lift_apply, anc_append, sysRef_append]

/-- A sum over the whole register as a triple sum over ancillas, system and second register. -/
lemma sum_three {M : Type*} [AddCommMonoid M] (f : Qubits (m + s + s) → M) :
    ∑ z, f z = ∑ a : Qubits m, ∑ x : Qubits s, ∑ r : Qubits s, f (Fin.append (Fin.append a x) r) := by
  rw [sum_qubits_add]
  rw [show (∑ u : Qubits (m + s), ∑ r : Qubits s, f (Fin.append u r)) =
      ∑ a : Qubits m, ∑ x : Qubits s, ∑ r : Qubits s, f (Fin.append (Fin.append a x) r) from
    sum_qubits_add (fun u : Qubits (m + s) => ∑ r : Qubits s, f (Fin.append u r))]

lemma norm_lift (χ : State (s + s)) : ‖lift m s χ‖ = ‖χ‖ := by
  have h : ‖lift m s χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_three, sum_qubits_add]
    simp only [lift_append]
    rw [Fintype.sum_eq_single (0 : Qubits m)]
    · simp
    · intro a ha
      simp [ha]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma bell_apply (z : Qubits (s + s)) :
    bell s z = ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ) *
      ∑ x : Qubits s, tensor (ket x) (ket x) z := by
  simp only [bell, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]

lemma bell_append (x y : Qubits s) :
    bell s (Fin.append x y) = if x = y then ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ) else 0 := by
  rw [bell_apply]
  simp only [tensor_apply, Fin.append_left, Fin.append_right, ket_apply]
  rw [Fintype.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x' hx'
    simp [Ne.symm hx']

lemma norm_bell : ‖bell s‖ = 1 := by
  have h : ‖bell s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_qubits_add]
    simp only [bell_append]
    have hc : ‖((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ)‖ ^ 2 = ((2 : ℝ) ^ s)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by positivity)]
    have e : ∀ x : Qubits s, (∑ y : Qubits s,
        ‖if x = y then ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ) else 0‖ ^ 2) = ((2 : ℝ) ^ s)⁻¹ := by
      intro x
      rw [Fintype.sum_eq_single x]
      · rw [if_pos rfl, hc]
      · intro y hy; rw [if_neg (Ne.symm hy), norm_zero]; norm_num
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Fintype.card_fun]
  have h0 := norm_nonneg (bell s)
  nlinarith

end Regs

/-! ## The preparation of `|0⟩ ⊗ Φ` -/

section Prep

variable {N : ℕ}

lemma act_mul' (M M' : Op N) (x : State N) : act (M * M') x = act M (act M' x) := by
  rw [act_mul]
  rfl

lemma act_one' (x : State N) : act (1 : Op N) x = x := by
  rw [act_one]
  rfl

lemma act_sub' (M M' : Op N) (x : State N) : act (M - M') x = act M x - act M' x := by
  ext z
  rw [PiLp.sub_apply, act_apply, act_apply, act_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.sub_apply, sub_mul]

lemma act_smul' (c : ℂ) (M : Op N) (x : State N) : act (c • M) x = c • act M x := by
  rw [act_smul]
  rfl

lemma inner_eq_sum (w x : State N) : ⟪w, x⟫_ℂ = ∑ y, star (w y) * x y := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

lemma act_ketbra (w x : State N) : act (ketbra w) x = ⟪w, x⟫_ℂ • w := by
  ext z
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ketbra_apply]
  ring

lemma ketbra_mul_self (w : State N) :
    ketbra w * ketbra w = (((‖w‖ ^ 2 : ℝ)) : ℂ) • ketbra w := by
  have hs : ∑ k, star (w k) * w k = (((‖w‖ ^ 2 : ℝ)) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, ← hs, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ketbra_apply, ketbra_apply, ketbra_apply]
  ring

lemma ketbra_conjTranspose (w : State N) : (ketbra w)ᴴ = ketbra w := by
  ext x y
  rw [conjTranspose_apply, ketbra_apply, ketbra_apply, star_mul', star_star, mul_comm]

/-- **A Householder reflection**: for unit vectors `e`, `v` with real `⟪e, v⟫` there is a unitary
taking `e` to `v`. -/
lemma exists_unitary_map {e v : State N} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) {r : ℝ}
    (hr : ⟪e, v⟫_ℂ = (r : ℂ)) :
    ∃ P : Op N, P ∈ unitaryGroup (Qubits N) ℂ ∧ act P e = v := by
  by_cases hev : e = v
  · refine ⟨1, one_mem _, ?_⟩
    rw [hev, act_one']
  set w : State N := e - v with hw
  have hvr : ⟪v, e⟫_ℂ = (r : ℂ) := by
    rw [← inner_conj_symm, hr, Complex.conj_ofReal]
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  have hwe : ⟪w, e⟫_ℂ = ((1 - r : ℝ) : ℂ) := by
    rw [hw, inner_sub_left, hee, hvr]; push_cast; ring
  have hwwi : ⟪w, w⟫_ℂ = ((2 - 2 * r : ℝ) : ℂ) := by
    rw [hw, inner_sub_left, inner_sub_right, inner_sub_right, hee, hvv, hr, hvr]
    push_cast; ring
  have hww' : ‖w‖ ^ 2 = 2 - 2 * r := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [hwwi] at h
    simpa using h.symm
  have hww : (((‖w‖ ^ 2 : ℝ)) : ℂ) = ((2 - 2 * r : ℝ) : ℂ) := by rw [hww']
  have hr1 : 1 - r ≠ 0 := by
    intro h0
    apply hev
    have h2 : ‖w‖ ^ 2 = 0 := by rw [hww']; linarith
    have h3 : w = 0 := by rwa [sq_eq_zero_iff, norm_eq_zero] at h2
    rwa [hw, sub_eq_zero] at h3
  have hr1' : ((1 : ℂ) - r) ≠ 0 := by exact_mod_cast hr1
  set c : ℂ := (((1 - r)⁻¹ : ℝ) : ℂ) with hc
  set P : Op N := 1 - c • ketbra w with hP
  have hcw : c * (((‖w‖ ^ 2 : ℝ)) : ℂ) = 2 := by
    rw [hww, hc]
    push_cast
    field_simp
  have hPh : Pᴴ = P := by
    rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, ketbra_conjTranspose, hc,
      Complex.star_def, Complex.conj_ofReal]
  have hPP : P * P = 1 := by
    rw [hP, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, ketbra_mul_self, smul_smul, smul_smul, mul_assoc, hcw,
      mul_two, add_smul]
    abel
  refine ⟨P, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hPh, hPP]
  · have hact : act P e = e - c • act (ketbra w) e := by
      rw [hP, act_sub', act_one', act_smul']
    have hc1 : c * ((1 - r : ℝ) : ℂ) = 1 := by
      rw [hc]
      push_cast
      field_simp
    rw [hact, act_ketbra, hwe, smul_smul, hc1, one_smul, hw]
    abel

lemma zero_eq_append (m s : ℕ) :
    (0 : Qubits (m + s + s)) = Fin.append (Fin.append (0 : Qubits m) (0 : Qubits s)) (0 : Qubits s) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  · rw [Fin.append_right]; rfl

/-- **A preparation of `|0⟩ ⊗ Φ` exists** for all `m, s`. -/
theorem exists_prep (m s : ℕ) :
    ∃ P : Op (m + s + s), P ∈ unitaryGroup (Qubits (m + s + s)) ℂ ∧
      act P (ket 0) = lift m s (bell s) := by
  have hz : lift m s (bell s) 0 = ((Real.sqrt (2 ^ s : ℝ))⁻¹ : ℂ) := by
    rw [zero_eq_append m s, lift_append, if_pos rfl, bell_append, if_pos rfl]
  refine exists_unitary_map (norm_ket 0) (by rw [norm_lift, norm_bell])
    (r := (Real.sqrt (2 ^ s : ℝ))⁻¹) ?_
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul, hz]
  push_cast
  rfl

end Prep

/-! ## The oracle of the good subspace -/

section Oracle

variable {m s : ℕ}

/-- The projector onto the labels with the ancillas in `0`. -/
def projZ (m s : ℕ) : Op (m + s + s) :=
  diagonal fun z => if anc m s z = 0 then 1 else 0

/-- Pauli `X` on one qubit. -/
def σx : Op 1 := op1 !![0, 1; 1, 0]

/-- `|0⟩⟨0|_anc ⊗ X + (I − |0⟩⟨0|_anc) ⊗ I`. -/
def oracleOp (m s : ℕ) : Op (m + s + s + 1) :=
  kron (projZ m s) σx + kron (1 - projZ m s) 1

lemma act_add' {n : ℕ} (M M' : Op n) (x : State n) : act (M + M') x = act M x + act M' x := by
  rw [act_add]
  rfl

lemma act_kron_tensor {k : ℕ} (A : Op k) (B : Op 1) (u : State k) (v : State 1) :
    act (kron A B) (tensor u v) = tensor (act A u) (act B v) := by
  have h : kron A B = kron A 1 * kron 1 B := by rw [kron_mul_kron, Matrix.mul_one, Matrix.one_mul]
  rw [h, act_mul', ← embed_castAddEmb_eq_kron, ← embed_natAddEmb_eq_kron,
    FPAA.act_embed_natAdd, FPAA.act_embed_castAdd]

lemma tensor_zero_left {k : ℕ} (v : State 1) : tensor (0 : State k) v = 0 := by
  ext z
  rw [tensor_apply]
  simp

lemma act_σx_ket (b : Fin 2) : act σx (ket (![b] : Qubits 1)) = ket ![b + 1] := by
  ext z
  rw [act_apply, sum_qubit1]
  rcases qubit1_cases z with rfl | rfl <;> fin_cases b <;>
    simp [σx, op1, ket_apply]

lemma act_projZ_apply (v : State (m + s + s)) (z : Qubits (m + s + s)) :
    act (projZ m s) v z = if anc m s z = 0 then v z else 0 := by
  rw [projZ, FPAA.act_diagonal_apply]
  split_ifs <;> simp

lemma act_projZ_of_mem {v : State (m + s + s)} (hv : v ∈ goodSub m s) :
    act (projZ m s) v = v := by
  ext z
  rw [act_projZ_apply]
  split_ifs with h
  · rfl
  · exact (hv z h).symm

lemma ket_mem {z : Qubits (m + s + s)} (hz : anc m s z = 0) : ket z ∈ goodSub m s := by
  intro z' hz'
  rw [ket_apply, if_neg]
  rintro rfl
  exact hz' hz

lemma apply_eq_zero_of_mem_orth {v : State (m + s + s)} (hv : v ∈ (goodSub m s)ᗮ)
    {z : Qubits (m + s + s)} (hz : anc m s z = 0) : v z = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal (ket_mem hz) hv
  rwa [ket, EuclideanSpace.inner_single_left, map_one, one_mul] at h

lemma act_projZ_of_orth {v : State (m + s + s)} (hv : v ∈ (goodSub m s)ᗮ) :
    act (projZ m s) v = 0 := by
  ext z
  rw [act_projZ_apply]
  split_ifs with h
  · rw [apply_eq_zero_of_mem_orth hv h]; rfl
  · rfl

lemma act_one_sub_projZ (v : State (m + s + s)) :
    act (1 - projZ m s) v = v - act (projZ m s) v := by
  rw [act_sub', act_one']

/-- **An oracle for the good subspace exists**, in item FPAA's sense. -/
theorem exists_oracle (m s : ℕ) : FPAA.IsOracle (goodSub m s) (oracleOp m s) := by
  refine ⟨fun v hv b => ?_, fun v hv b => ?_⟩
  · rw [oracleOp, act_add', act_kron_tensor, act_kron_tensor, act_projZ_of_mem hv,
      act_one_sub_projZ, act_projZ_of_mem hv, sub_self, tensor_zero_left, add_zero, act_σx_ket]
  · rw [oracleOp, act_add', act_kron_tensor, act_kron_tensor, act_projZ_of_orth hv,
      tensor_zero_left, zero_add, act_one_sub_projZ, act_projZ_of_orth hv, sub_zero, act_one']

end Oracle

/-! ## `H = 0`, `β = 0` -/

/-- For `H = 0` and `β = 0`: the map is `I`, `𝒵 = n`, the state is `Φ`, and the Gibbs state is `I/n`. -/
lemma re_two_pow (s : ℕ) : ((2 : ℂ) ^ s).re = 2 ^ s := by
  rw [show (2 : ℂ) ^ s = ((2 ^ s : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

theorem zero_zero (s : ℕ) :
    gibbsMap (0 : Op s) 0 = 1 ∧ partZ (0 : Op s) 0 = 2 ^ s ∧ ideal (0 : Op s) 0 = bell s ∧
      PWGIBBS.gibbs (0 : Op s) 0 = (((2 ^ s : ℝ))⁻¹ : ℂ) • 1 := by
  have hm : gibbsMap (0 : Op s) 0 = 1 := by simp [gibbsMap]
  refine ⟨hm, ?_, ?_, ?_⟩
  · simp [partZ, shiftedBoltz, Matrix.trace_one, re_two_pow]
  · rw [ideal, hm, kron_one_one, act_one']
  · simp [PWGIBBS.gibbs, PWGIBBS.boltz, PWGIBBS.partZ, Matrix.trace_one, re_two_pow]

/-! ## QG-1: the printed `e^{β(H+I)}` (added 2026-11-10, after the proof) -/

lemma sum_const_qubits (s : ℕ) (c : ℝ) : ∑ _a : Qubits s, c = 2 ^ s * c := by
  rw [Finset.sum_const, Finset.card_univ, card_qubits, nsmul_eq_mul]
  push_cast
  ring

/-- `𝒵 = n e^{−β}` for `H = 0`. -/
lemma partZ_zero (s : ℕ) (β : ℝ) : partZ (0 : Op s) β = 2 ^ s * Real.exp (-β) := by
  have hE : ∀ a, act (0 : Op s) (EuclideanSpace.basisFun (Qubits s) ℂ a) =
      (((fun _ : Qubits s => (0 : ℝ)) a : ℝ) : ℂ) • EuclideanSpace.basisFun (Qubits s) ℂ a := by
    intro a
    ext z
    simp [act_apply]
  rw [partZ_eq_sum hE, ← sum_const_qubits]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

/-- **QG-1.** For `H = 0` and `β = 1` the first register does not hold the printed "subnormalized Gibbs
state `e^{β(H+I)}`": its operator `e^{−β(H+I)}/n` has trace `e^{−1} < 1`, the printed one `n e > 1`. -/
theorem printed_false (s : ℕ) :
    trB (ketbra (ideal (0 : Op s) 1)) ≠ NormedSpace.exp ((1 : ℂ) • ((0 : Op s) + 1)) := by
  intro h
  have hR : NormedSpace.exp ((1 : ℂ) • ((0 : Op s) + 1)) = shiftedBoltz (0 : Op s) (-1) := by
    rw [shiftedBoltz]
    congr 2
    norm_num
  have h1 := congrArg (fun M : Op s => (trace M).re) h
  rw [(core s 0 isHermitian_zero 1).2.1, hR, trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at h1
  change (2 ^ s : ℝ)⁻¹ * partZ (0 : Op s) 1 = partZ (0 : Op s) (-1) at h1
  rw [partZ_zero, partZ_zero, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, neg_neg] at h1
  have h2 : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have h3 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have h4 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith


end

end QCertBench.QSVTGIBBS.Sanity
