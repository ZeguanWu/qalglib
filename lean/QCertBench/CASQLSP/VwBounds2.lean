import QCertBench.CASQLSP.VwBounds

/-!
# CASQLSP: the walk's differences (`walk_diff1`, `walk_diff2`)
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one anc_mul)
open scoped Matrix.Norms.L2Operator

noncomputable section

section Abstract

variable {k : ℕ}

lemma norm_diff_prod {F1 A A' M B B' F2 : Op k} (h1 : ‖F1‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hM : ‖M‖ ≤ 1)
    (hB' : ‖B'‖ ≤ 1) (h2 : ‖F2‖ ≤ 1) :
    ‖F1 * A' * M * B' * F2 - F1 * A * M * B * F2‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
  have e : F1 * A' * M * B' * F2 - F1 * A * M * B * F2 =
      F1 * ((A' - A) * M * B' + A * M * (B' - B)) * F2 := by noncomm_ring
  rw [e]
  have hX : ‖(A' - A) * M * B' + A * M * (B' - B)‖ ≤ ‖A' - A‖ + ‖B' - B‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖(A' - A) * M * B'‖ ≤ ‖A' - A‖ * ‖M‖ * ‖B'‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖A' - A‖ * 1 * 1 := by gcongr
        _ = _ := by ring
    · calc ‖A * M * (B' - B)‖ ≤ ‖A‖ * ‖M‖ * ‖B' - B‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * 1 * ‖B' - B‖ := by gcongr
        _ = _ := by ring
  calc ‖F1 * ((A' - A) * M * B' + A * M * (B' - B)) * F2‖
      ≤ ‖F1‖ * ‖(A' - A) * M * B' + A * M * (B' - B)‖ * ‖F2‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖A' - A‖ + ‖B' - B‖) * 1 := by gcongr
    _ = _ := by ring

lemma norm_mul3_le {X Y Z : Op k} (hX : ‖X‖ ≤ 1) (hZ : ‖Z‖ ≤ 1) : ‖X * Y * Z‖ ≤ ‖Y‖ := by
  calc ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ‖Y‖ * 1 := by gcongr
    _ = ‖Y‖ := by ring

lemma norm_diff2_prod {F1 A₀ A₁ A₂ M B₀ B₁ B₂ F2 : Op k} (h1 : ‖F1‖ ≤ 1) (hA₁ : ‖A₁‖ ≤ 1)
    (hM : ‖M‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) (h2 : ‖F2‖ ≤ 1) :
    ‖(F1 * A₂ * M * B₂ * F2 - F1 * A₁ * M * B₁ * F2) - (F1 * A₁ * M * B₁ * F2 - F1 * A₀ * M * B₀ * F2)‖
      ≤ ‖A₂ - 2 • A₁ + A₀‖ + ‖B₂ - 2 • B₁ + B₀‖ + ‖A₂ - A₁‖ * ‖B₂ - B₁‖ +
        ‖A₀ - A₁‖ * ‖B₀ - B₁‖ := by
  have e : (F1 * A₂ * M * B₂ * F2 - F1 * A₁ * M * B₁ * F2) -
      (F1 * A₁ * M * B₁ * F2 - F1 * A₀ * M * B₀ * F2) =
      F1 * ((A₂ - 2 • A₁ + A₀) * M * B₁ + A₁ * M * (B₂ - 2 • B₁ + B₀) +
        (A₂ - A₁) * M * (B₂ - B₁) + (A₀ - A₁) * M * (B₀ - B₁)) * F2 := by
    simp only [two_smul]; noncomm_ring
  rw [e]
  refine (norm_mul3_le h1 h2).trans ?_
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · calc ‖(A₂ - 2 • A₁ + A₀) * M * B₁‖ ≤ ‖A₂ - 2 • A₁ + A₀‖ * ‖M‖ * ‖B₁‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖A₂ - 2 • A₁ + A₀‖ * 1 * 1 := by gcongr
      _ = _ := by ring
  · calc ‖A₁ * M * (B₂ - 2 • B₁ + B₀)‖ ≤ ‖A₁‖ * ‖M‖ * ‖B₂ - 2 • B₁ + B₀‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * 1 * ‖B₂ - 2 • B₁ + B₀‖ := by gcongr
      _ = _ := by ring
  · calc ‖(A₂ - A₁) * M * (B₂ - B₁)‖ ≤ ‖A₂ - A₁‖ * ‖M‖ * ‖B₂ - B₁‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖A₂ - A₁‖ * 1 * ‖B₂ - B₁‖ := by gcongr
      _ = _ := by ring
  · calc ‖(A₀ - A₁) * M * (B₀ - B₁)‖ ≤ ‖A₀ - A₁‖ * ‖M‖ * ‖B₀ - B₁‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖A₀ - A₁‖ * 1 * ‖B₀ - B₁‖ := by gcongr
      _ = _ := by ring

end Abstract

variable {s n : ℕ}

lemma Unest_factor (UA Bp : Op (s + n)) (φ : ℝ) :
    Unest UA Bp φ = (X4 * H3 * CUa Bp) * CRa φ * SEL UA * CRb φ * (CUb Bp * H3) := by
  simp only [Unest, mul_assoc]

section

variable {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
  (hb : ‖b'‖ = 1)
include hUA hb

lemma norm_F1_le : ‖(X4 * H3 * CUa (Bp s b') : Op (Kw s n))‖ ≤ 1 := by
  have h1 := norm_le_one_of_inv (X4_ct (s := s) (n := n)) X4_mul_X4
  have h2 := norm_le_one_of_inv (H3_ct (s := s) (n := n)) H3_mul_H3
  have h3 := norm_le_one_of_inv (CUa_ct (Bp_ct (s := s) b')) (CUa_mul_CUa (Bp_sq hb))
  calc _ ≤ ‖(X4 : Op (Kw s n))‖ * ‖(H3 : Op (Kw s n))‖ * ‖CUa (Bp s b')‖ := by
        refine (norm_mul_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by ring

lemma norm_F2_le : ‖(CUb (Bp s b') * H3 : Op (Kw s n))‖ ≤ 1 := by
  have h2 := norm_le_one_of_inv (H3_ct (s := s) (n := n)) H3_mul_H3
  have h3 := norm_le_one_of_inv (CUb_ct (Bp_ct (s := s) b')) (CUb_mul_CUb (Bp_sq hb))
  calc _ ≤ ‖CUb (Bp s b')‖ * ‖(H3 : Op (Kw s n))‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

lemma norm_SEL_le : ‖(SEL UA : Op (Kw s n))‖ ≤ 1 :=
  norm_le_one_of_inv SEL_ct (SEL_mul_SEL (Matrix.mem_unitaryGroup_iff.1 hUA)
    (Matrix.mem_unitaryGroup_iff'.1 hUA))

end

lemma norm_CRa_le (φ : ℝ) : ‖(CRa φ : Op (Kw s n))‖ ≤ 1 :=
  norm_le_one_of_inv (CRa_ct φ) (CRa_mul_CRa φ)
lemma norm_CRb_le (φ : ℝ) : ‖(CRb φ : Op (Kw s n))‖ ≤ 1 :=
  norm_le_one_of_inv (CRb_ct φ) (CRb_mul_CRb φ)

/-- **The first difference of `U_H`**: `‖U_H(φ') − U_H(φ)‖ ≤ 2|φ' − φ|`. -/
theorem norm_Unest_diff {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (hb : ‖b'‖ = 1) (φ φ' : ℝ) :
    ‖Unest UA (Bp s b') φ' - Unest UA (Bp s b') φ‖ ≤ 2 * |φ' - φ| := by
  rw [Unest_factor, Unest_factor]
  refine (norm_diff_prod (norm_F1_le hUA hb) (norm_CRa_le φ) (norm_SEL_le hUA hb) (norm_CRb_le φ')
    (norm_F2_le hUA hb)).trans ?_
  rw [CRa_diff, CRb_diff]
  have h1 := (norm_nest_rot (s := s) (n := n) P1 (Rm φ' - Rm φ) norm_op1_P1).trans (norm_Rm_diff φ φ')
  have h2 := (norm_nest_rot (s := s) (n := n) P0 (Rm φ' - Rm φ) norm_op1_P0).trans (norm_Rm_diff φ φ')
  linarith

/-- **The second difference of `U_H`.** -/
theorem norm_Unest_diff2 {UA : Op (s + n)} {b' : State n} (hUA : UA ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (hb : ‖b'‖ = 1) (φ₀ φ₁ φ₂ : ℝ) :
    ‖(Unest UA (Bp s b') φ₂ - Unest UA (Bp s b') φ₁) - (Unest UA (Bp s b') φ₁ - Unest UA (Bp s b') φ₀)‖
      ≤ 2 * |φ₂ - 2 * φ₁ + φ₀| + 3 * ((φ₂ - φ₁) ^ 2 + (φ₁ - φ₀) ^ 2) := by
  rw [Unest_factor, Unest_factor, Unest_factor]
  refine (norm_diff2_prod (norm_F1_le hUA hb) (norm_CRa_le φ₁) (norm_SEL_le hUA hb) (norm_CRb_le φ₁)
    (norm_F2_le hUA hb)).trans ?_
  rw [CRa_diff2, CRb_diff2, CRa_diff, CRb_diff, CRa_diff, CRb_diff]
  have d2a := (norm_nest_rot (s := s) (n := n) P1 _ norm_op1_P1).trans (norm_Rm_diff2 φ₀ φ₁ φ₂)
  have d2b := (norm_nest_rot (s := s) (n := n) P0 _ norm_op1_P0).trans (norm_Rm_diff2 φ₀ φ₁ φ₂)
  have a1 := (norm_nest_rot (s := s) (n := n) P1 _ norm_op1_P1).trans (norm_Rm_diff φ₁ φ₂)
  have b1 := (norm_nest_rot (s := s) (n := n) P0 _ norm_op1_P0).trans (norm_Rm_diff φ₁ φ₂)
  have a0 := (norm_nest_rot (s := s) (n := n) P1 _ norm_op1_P1).trans (norm_Rm_diff φ₁ φ₀)
  have b0 := (norm_nest_rot (s := s) (n := n) P0 _ norm_op1_P0).trans (norm_Rm_diff φ₁ φ₀)
  have e1 : |φ₂ - φ₁| * |φ₂ - φ₁| = (φ₂ - φ₁) ^ 2 := by rw [← sq, sq_abs]
  have e0 : |φ₀ - φ₁| * |φ₀ - φ₁| = (φ₁ - φ₀) ^ 2 := by rw [← sq, sq_abs]; ring
  have p1 := mul_le_mul a1 b1 (norm_nonneg _) (abs_nonneg _)
  have p0 := mul_le_mul a0 b0 (norm_nonneg _) (abs_nonneg _)
  nlinarith [p1, p0, e1, e0]

end

end QCertBench.CASQLSP
