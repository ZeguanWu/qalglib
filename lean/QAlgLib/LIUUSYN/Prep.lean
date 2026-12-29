import QAlgLib.LIUUSYN.Compile
import QAlgLib.LIUSELECT.Catalyst

/-!
# LIUUSYN, part 1: preparing the catalyst (under the flagged hypothesis)

`catalystPrep : FLAGGED.SingleQubitCliffordTApprox → CatalystPrep` (p. 10: the catalyst is the
product state `|Ψ⟩ = ⊗_j (|0⟩ + e^{−2πi/2^j}|1⟩)/√2`, item LIUSELECT's `catalystProduct`;
p. 11: single-qubit synthesis "prepares the catalyst to error `δ_c`", and "we prepare it once
before the first query"; App. E2; corrected 2026-12-14: an earlier version of this header merged
the two sentences into one quotation).

Qubit `i` of the catalyst is `R_i|0⟩` for the `SU(2)` matrix `R_i = [[s, −s z̄], [s z, s]]`,
`s = 1/√2`, `z = e^{−2πi/2^{i+1}}` (`catR`). Each `R_i` is approximated within `δ/(B + 1)` by a
word of `H` and `T` gates with a phase `ω^j` (the flagged hypothesis, Eq. (3)); the words act on
distinct qubits, and the errors of a product state add (`prep_prod`). The T-count
`(B + 1) c₀ log₂(2(B + 1)/δ)` is at most `12|c₀| B ln(B/δ)` for `B ≥ 2` and `0 < δ < 1`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Product states -/

/-- The one-qubit state `A|0⟩`. -/
def colSt (A : Matrix (Fin 2) (Fin 2) ℂ) : State 1 :=
  act (op1 A) (ket 0)

/-- The product state `R_0|0⟩ ⊗ R_1|0⟩ ⊗ ⋯ ⊗ R_{N−1}|0⟩`, the first wire first. -/
def prodSt (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : (N : ℕ) → State N
  | 0 => ket 0
  | N + 1 => tensor (prodSt R N) (colSt (R N))

lemma prodSt_succ (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (N : ℕ) :
    prodSt R (N + 1) = tensor (prodSt R N) (colSt (R N)) :=
  rfl

lemma colSt_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (x : Qubits 1) : colSt A x = A (x 0) 0 := by
  rw [colSt, act_ket]
  rfl

lemma prodSt_apply (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (N : ℕ) (z : Qubits N), prodSt R N z = ∏ i : Fin N, R i (z i) 0
  | 0, z => by
    have hz : z = 0 := funext fun i => i.elim0
    simp [prodSt, ket_apply, hz]
  | N + 1, z => by
    rw [prodSt_succ, tensor_apply, prodSt_apply R N, Fin.prod_univ_castSucc, colSt_apply]
    have h1 : Fin.natAdd N (0 : Fin 1) = Fin.last N := Fin.ext (by simp)
    simp only [Fin.val_castSucc, Fin.val_last, h1]
    rfl

lemma act_castAdd_tensor {k c : ℕ} (U : Op k) (u : State k) (v : State c) :
    act (embed (Fin.castAddEmb c) U) (tensor u v) = tensor (act U u) v := by
  have h := (tensor_claim k c U 1).2.2 u v
  rw [embed_one, mul_one, act_one_apply] at h
  exact h

lemma act_natAdd_tensor {k c : ℕ} (P : Op c) (u : State k) (v : State c) :
    act (embed (Fin.natAddEmb k) P) (tensor u v) = tensor u (act P v) := by
  have h := (tensor_claim k c 1 P).2.2 u v
  rw [embed_one, one_mul, act_one_apply] at h
  exact h

lemma ket_zero_succ (N : ℕ) :
    ket (0 : Qubits (N + 1)) = tensor (ket (0 : Qubits N)) (ket (0 : Qubits 1)) := by
  rw [tensor_ket]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma norm_colSt_le {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ‖colSt A‖ ≤ 1 := by
  have hu : A ∈ unitaryGroup (Fin 2) ℂ := (mem_specialUnitaryGroup_iff.1 hA).1
  have h1 : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary hu
  calc ‖colSt A‖ ≤ ‖op1 A‖ * ‖ket (0 : Qubits 1)‖ := norm_act_le' _ _
    _ ≤ ‖A‖ * 1 := by
        rw [norm_ket]
        exact mul_le_mul_of_nonneg_right (EXACTAMP.norm_op1_le A) zero_le_one
    _ = 1 := by rw [h1, mul_one]

/-- The error of a product state is at most the sum of the errors of its factors. -/
lemma tensor_err {k c : ℕ} {a a' : State k} {b b' : State c} (ha : ‖a‖ = 1) (hb' : ‖b'‖ ≤ 1) :
    ‖tensor a b - tensor a' b'‖ ≤ ‖b - b'‖ + ‖a - a'‖ := by
  have hsplit : tensor a b - tensor a' b' = tensor a (b - b') + tensor (a - a') b' := by
    rw [tensor_sub_right', tensor_sub_left']
    abel
  rw [hsplit]
  calc ‖tensor a (b - b') + tensor (a - a') b'‖ ≤ ‖tensor a (b - b')‖ + ‖tensor (a - a') b'‖ :=
        norm_add_le _ _
    _ = ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ := by rw [norm_tensor, norm_tensor]
    _ ≤ ‖b - b'‖ + ‖a - a'‖ := by
        rw [ha, one_mul]
        have := mul_le_mul_of_nonneg_left hb' (norm_nonneg (a - a'))
        linarith

lemma wire_zero_one : AA.wire (0 : Fin 1) = Function.Embedding.refl (Fin 1) :=
  Function.Embedding.ext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-! ## Preparing a product state -/

section Prep

variable {c₀ : ℝ}
  (hc : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ R ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ (wd : List Bool) (j : ℕ),
        (wd.length : ℝ) ≤ c₀ * Real.logb 2 (2 / ε) ∧
          FLAGGED.omega ^ j • FLAGGED.htWord wd ∈ specialUnitaryGroup (Fin 2) ℂ ∧
          ‖R - FLAGGED.omega ^ j • FLAGGED.htWord wd‖ ≤ ε)
include hc

/-- **A product state** `⊗_i R_i|0⟩` prepared qubit by qubit, to error `N δ'`. -/
theorem prep_prod {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' < 1) (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ∀ i, R i ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∀ N : ℕ, ∃ P : Program N, (tCount P : ℝ) ≤ N * (c₀ * Real.logb 2 (2 / δ')) ∧
      ‖act (progOp P) (ket (0 : Qubits N)) - prodSt R N‖ ≤ N * δ'
  | 0 => by
    refine ⟨[], by simp [tCount_nil], ?_⟩
    rw [progOp_nil, act_one_apply, show prodSt R 0 = ket 0 from rfl, sub_self, norm_zero]
    simp
  | N + 1 => by
    obtain ⟨P, hP1, hP2⟩ := prep_prod h0 h1 R hR N
    obtain ⟨wd, j, hlen, -, hdist⟩ := hc δ' h0 h1 (R N) (hR N)
    obtain ⟨Q, hQt, hQop⟩ := EXACTAMP.exists_wordProg (0 : Fin 1) wd j
    rw [wire_zero_one, embed_refl] at hQop
    refine ⟨Circuit.mapWires (Fin.castAddEmb 1) P ++ Circuit.mapWires (Fin.natAddEmb N) Q, ?_, ?_⟩
    · rw [tCount_append, tCount_mapWires, tCount_mapWires, Nat.cast_add]
      have hq : (tCount Q : ℝ) ≤ wd.length := by exact_mod_cast hQt
      have e1 : ((N + 1 : ℕ) : ℝ) * (c₀ * Real.logb 2 (2 / δ')) =
          N * (c₀ * Real.logb 2 (2 / δ')) + c₀ * Real.logb 2 (2 / δ') := by
        push_cast
        ring
      rw [e1]
      linarith
    · rw [progOp_append, progOp_mapWires, progOp_mapWires, act_mul_apply, ket_zero_succ,
        act_castAdd_tensor, act_natAdd_tensor, hQop, prodSt_succ]
      have ha : ‖act (progOp P) (ket (0 : Qubits N))‖ = 1 := by
        rw [norm_act_of_unitary (progOp_mem_unitaryGroup P), norm_ket]
      refine (tensor_err ha (norm_colSt_le (hR N))).trans ?_
      have hb : ‖act (op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd)) (ket (0 : Qubits 1)) -
          colSt (R N)‖ ≤ δ' := by
        have e1 : act (op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd)) (ket (0 : Qubits 1)) -
            colSt (R N) =
            act (op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd - R N)) (ket (0 : Qubits 1)) := by
          rw [colSt, ← act_sub_apply]
          rfl
        rw [e1]
        calc _ ≤ ‖op1 (FLAGGED.omega ^ j • FLAGGED.htWord wd - R N)‖ * ‖ket (0 : Qubits 1)‖ :=
              norm_act_le' _ _
          _ ≤ ‖FLAGGED.omega ^ j • FLAGGED.htWord wd - R N‖ * 1 := by
              rw [norm_ket]
              exact mul_le_mul_of_nonneg_right (EXACTAMP.norm_op1_le _) zero_le_one
          _ ≤ δ' := by
              rw [mul_one, norm_sub_rev]
              exact hdist
      have e2 : ((N + 1 : ℕ) : ℝ) * δ' = δ' + N * δ' := by
        push_cast
        ring
      rw [e2]
      linarith

end Prep

/-! ## The catalyst's factors -/

/-- `[[s, −s z̄], [s z, s]]`, in `SU(2)` when `s` is real with `s² = 1/2` and `|z| = 1`. -/
def colRot (s z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![s, -(s * star z); s * z, s]

lemma colRot_mem {s z : ℂ} (hs : star s = s) (hss : s * s = 1 / 2) (hz : star z * z = 1) :
    colRot s z ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hs' : (starRingEnd ℂ) s = s := hs
  have hz' : (starRingEnd ℂ) z * z = 1 := hz
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [colRot, mul_apply, Fin.sum_univ_two, hs'] <;>
      first
        | ring1
        | linear_combination (s * s) * hz' + 2 * hss
  · rw [colRot, det_fin_two_of]
    linear_combination (s * s) * hz + 2 * hss

/-- `1/√2`. -/
def sq2inv : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma star_sq2inv : star sq2inv = sq2inv := by
  simp [sq2inv]

lemma sq2inv_mul_self : sq2inv * sq2inv = 1 / 2 := by
  rw [sq2inv, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `e^{−2πi/2^j}`. -/
def catZ (j : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I / 2 ^ j))

lemma star_catZ_mul (j : ℕ) : star (catZ j) * catZ j = 1 := by
  have e1 : catZ j = Complex.exp (((-(2 * Real.pi / 2 ^ j) : ℝ) : ℂ) * Complex.I) := by
    unfold catZ
    congr 1
    push_cast
    ring
  rw [e1, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, neg_add_cancel, Complex.exp_zero]

/-- The rotation that prepares qubit `i` of the catalyst. -/
def catR (i : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := colRot sq2inv (catZ (i + 1))

lemma catR_mem (i : ℕ) : catR i ∈ specialUnitaryGroup (Fin 2) ℂ :=
  colRot_mem star_sq2inv sq2inv_mul_self (star_catZ_mul (i + 1))

/-- The product of the `R_i|0⟩` is the catalyst (item LIUSELECT's `catalystProduct`). -/
lemma prodSt_catR (B : ℕ) : prodSt catR (B + 1) = LIUSELECT.catalyst B := by
  ext k
  show prodSt catR (B + 1) k = LIUSELECT.catalyst B k
  rw [prodSt_apply, LIUSELECT.catalystProduct B k]
  refine Finset.prod_congr rfl fun i _ => ?_
  generalize k i = b
  fin_cases b <;> simp [catR, colRot, sq2inv, catZ, LIUSELECT.factorAmp]

/-! ## The catalyst -/

/-- **Preparing the catalyst** (pp. 10–11; App. E2), under the flagged hypothesis. -/
theorem catalystPrep (hCT : FLAGGED.SingleQubitCliffordTApprox) : CatalystPrep := by
  obtain ⟨c₀, hc⟩ := hCT
  refine ⟨12 * |c₀|, fun B hB δ hδ0 hδ1 => ?_⟩
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB1 : (0 : ℝ) < B + 1 := by positivity
  have h0 : 0 < δ / (B + 1) := div_pos hδ0 hB1
  have h1 : δ / (B + 1) < 1 := by
    rw [div_lt_one hB1]
    linarith
  obtain ⟨P, hP1, hP2⟩ := prep_prod hc h0 h1 catR catR_mem (B + 1)
  refine ⟨P, ?_, ?_⟩
  · have hLBd : 0 ≤ Real.log (B / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hx : 2 / (δ / (B + 1)) = 2 * ((B : ℝ) + 1) / δ := by
      field_simp
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hpos2 : 0 < 2 * ((B : ℝ) + 1) / δ := by positivity
    have hB3 : 2 * ((B : ℝ) + 1) ≤ (B : ℝ) ^ 3 := by
      have h4 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
      have h5 : 4 * (B : ℝ) ≤ (B : ℝ) ^ 3 := by nlinarith
      linarith
    have hδ3 : δ ^ 3 ≤ δ := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      calc δ ^ 3 = δ * δ ^ 2 := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ2 hδ0.le
        _ = δ := mul_one δ
    have hcube : 2 * ((B : ℝ) + 1) / δ ≤ (B / δ) ^ 3 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (by positivity)]
      calc 2 * ((B : ℝ) + 1) * δ ^ 3 ≤ 2 * ((B : ℝ) + 1) * δ :=
            mul_le_mul_of_nonneg_left hδ3 (by positivity)
        _ ≤ (B : ℝ) ^ 3 * δ := mul_le_mul_of_nonneg_right hB3 hδ0.le
    have hlog : Real.log (2 * ((B : ℝ) + 1) / δ) ≤ 3 * Real.log (B / δ) := by
      calc Real.log (2 * ((B : ℝ) + 1) / δ) ≤ Real.log ((B / δ) ^ 3) :=
            Real.log_le_log hpos2 hcube
        _ = 3 * Real.log (B / δ) := by
            rw [Real.log_pow]
            push_cast
            ring
    have hlb : Real.logb 2 (2 / (δ / (B + 1))) ≤ 6 * Real.log (B / δ) := by
      rw [hx, Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    have hlb0 : 0 ≤ Real.logb 2 (2 / (δ / (B + 1))) := by
      refine Real.logb_nonneg one_lt_two ?_
      rw [hx, le_div_iff₀ hδ0]
      linarith
    calc (tCount P : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * (c₀ * Real.logb 2 (2 / (δ / (B + 1)))) := hP1
      _ ≤ ((B + 1 : ℕ) : ℝ) * (|c₀| * Real.logb 2 (2 / (δ / (B + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self c₀) hlb0)
            (Nat.cast_nonneg _)
      _ ≤ (2 * B) * (|c₀| * (6 * Real.log (B / δ))) := by
          refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hlb (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) hlb0) (by positivity)
          push_cast
          linarith
      _ = 12 * |c₀| * (B * Real.log (B / δ)) := by ring
  · rw [prodSt_catR] at hP2
    calc _ ≤ ((B + 1 : ℕ) : ℝ) * (δ / (B + 1)) := hP2
      _ = δ := by
          push_cast
          field_simp

end

end QAlgLib.LIUUSYN
