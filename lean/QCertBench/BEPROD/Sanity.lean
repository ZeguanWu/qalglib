import QCertBench.BEPROD.Main
import QCertBench.BLOCKENC.Sanity

/-!
# BEPROD: sanity checks

**The hypotheses can hold together, for every parameter range.**
* `wires_val`: `wiresU` and `wiresV` are the wires the model says.
* `hyps_lemma53`: for every `s, a, b`, `α, β > 0`, `δ, ε ≥ 0`, with the identity as both encodings.
* `hyps_lemma53_printed`: the same with `‖B‖ ≤ β`, for `ε ≤ β`, so the added hypothesis does not
  force `ε = 0`.
* `exact_unitary`, `hyps_lemma54`, `hyps_corollary55`: any unitary `A` is encoded exactly by
  `I_a ⊗ A`, and each encoding may be weakened to any larger error.
* `ry_isBlockEncoding`, `hyps_lemma54_ry`: a genuine error on a genuine ancilla. `R_y(θ) ⊗ I_s` is a
  `(1, 1, 1 − cos(θ/2))`-block-encoding of `I_s`, for every `θ`, so both factors can carry an error.

**The printed error of Lemma 53 is false** (issue BE-1).
* `printed_bound_false`: for `δ, ε > 0`, no unitary at all has the printed parameters.
* `general_bound_tight`: in the same example, `(I_b ⊗ I)(I_a ⊗ I)` has error exactly `αε + βδ + δε`.
* `printed_bound_of_norm_le`: the printed error also holds under `‖A‖ ≤ α`, by the other split.

**Edge cases.** `lemma53_zero_errors`, `lemma54_zero_left`, `lemma54_zero_errors`, `corollary55_zero`,
`corollary55_one`.

**Lemma 54's extra term and its proof's chain** (issue BE-7).
* `block_ryEnc_mul`, `ry_product_error`: `R_y(θ)²` has error `2(1 − c)(1 + c)` against `I`, for
  `c = cos(θ/2)`, while `δ + ε + 2√(δε) = 4(1 − c)`: the bound is sharp as `c → 1`.
* `leak_term_needed`, `leak_term_needed_instance`: the term `2√(δε)` cannot be dropped.
* `printed_line_range`: for `1 < ε < 2` the printed line `≤ √(1 − (1 − ε)²)` fails.
-/

namespace QCertBench.BEPROD

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a b s : ℕ}

/-! ## The hypotheses hold together -/

/-- `wiresU` is the first `a` wires and the last `s` wires; `wiresV` is the wires from `a` on. -/
theorem wires_val (i : Fin (a + s)) (j : Fin (b + s)) :
    ((wiresU a b s i : Fin (a + b + s)) : ℕ) = (if i.val < a then i.val else i.val + b) ∧
      ((wiresV a b s j : Fin (a + b + s)) : ℕ) = a + j.val := by
  exact ⟨wiresU_val i, wiresV_val j⟩

/-- All hypotheses of `Lemma53` hold together, for every `s, a, b`, `α, β > 0` and `δ, ε ≥ 0`: the
identity encodes `(α + δ)I` and `(β + ε)I`. -/
theorem hyps_lemma53 (s a b : ℕ) {α β δ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    IsBlockEncoding α a δ (((α + δ : ℝ) : ℂ) • (1 : Op s)) 1 ∧
      IsBlockEncoding β b ε (((β + ε : ℝ) : ℂ) • (1 : Op s)) 1 :=
  ⟨isBlockEncoding_one s a hα hδ, isBlockEncoding_one s b hβ hε⟩

/-- The identity encodes `(β − ε)I` too, with the error `ε`. -/
theorem isBlockEncoding_one_sub (s b : ℕ) {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε) :
    IsBlockEncoding β b ε (((β - ε : ℝ) : ℂ) • (1 : Op s)) 1 := by
  refine ⟨one_mem _, hβ, hε, ?_⟩
  rw [block_one, Complex.ofReal_sub, sub_smul, sub_sub_cancel_left, norm_neg, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg hε, CStarRing.norm_one, mul_one]

/-- All hypotheses of `Lemma53Printed` hold together, for every `s, a, b`, `α, β > 0`, `δ ≥ 0` and
`0 ≤ ε ≤ β`: the added `‖B‖ ≤ β` does not force `ε = 0`. -/
theorem hyps_lemma53_printed (s a b : ℕ) {α β δ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (hεβ : ε ≤ β) :
    IsBlockEncoding α a δ (((α + δ : ℝ) : ℂ) • (1 : Op s)) 1 ∧
      IsBlockEncoding β b ε (((β - ε : ℝ) : ℂ) • (1 : Op s)) 1 ∧
      ‖((β - ε : ℝ) : ℂ) • (1 : Op s)‖ ≤ β := by
  refine ⟨isBlockEncoding_one s a hα hδ, isBlockEncoding_one_sub s b hβ hε, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), CStarRing.norm_one, mul_one]
  linarith

/-- `I_a ⊗ A` on the labels of the two registers. -/
lemma embed_natAdd_append (A : Op s) (t t' : Qubits a) (y y' : Qubits s) :
    embed (Fin.natAddEmb a) A (Fin.append t y) (Fin.append t' y') =
      (1 : Op a) t t' * A y y' := by
  rw [embed_natAddEmb, reindex_kronecker_apply]

/-- Any unitary `A` is encoded exactly by `I_a ⊗ A`. -/
theorem exact_unitary (a : ℕ) {A : Op s} (hA : A ∈ unitaryGroup (Qubits s) ℂ) :
    IsBlockEncoding 1 a 0 A (embed (Fin.natAddEmb a) A) := by
  refine ⟨embed_mem_unitaryGroup _ hA, one_pos, le_rfl, ?_⟩
  have hB : block (embed (Fin.natAddEmb a) A) = A := by
    ext x y
    rw [block_apply, embed_natAdd_append, Matrix.one_apply_eq, one_mul]
  rw [hB, Complex.ofReal_one, one_smul, sub_self, norm_zero]

/-- All hypotheses of `Lemma54` hold together, for every `s, a`, all unitaries `A, B` and all
`δ, ε ≥ 0`. -/
theorem hyps_lemma54 (a : ℕ) {A B : Op s} {δ ε : ℝ} (hA : A ∈ unitaryGroup (Qubits s) ℂ)
    (hB : B ∈ unitaryGroup (Qubits s) ℂ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    IsBlockEncoding 1 a δ A (embed (Fin.natAddEmb a) A) ∧
      IsBlockEncoding 1 a ε B (embed (Fin.natAddEmb a) B) :=
  ⟨isBlockEncoding_mono (exact_unitary a hA) hδ, isBlockEncoding_mono (exact_unitary a hB) hε⟩

/-- All hypotheses of `Corollary55` hold together, for every `s, a, K`, all unitaries `W_j` and all
`ε ≥ 0`. -/
theorem hyps_corollary55 (a : ℕ) {K : ℕ} {W : Fin K → Op s} {ε : ℝ}
    (hW : ∀ j, W j ∈ unitaryGroup (Qubits s) ℂ) (hε : 0 ≤ ε) :
    ∀ j, IsBlockEncoding 1 a ε (W j) (embed (Fin.natAddEmb a) (W j)) :=
  fun j => isBlockEncoding_mono (exact_unitary a (hW j)) hε

/-- `R_y(θ)` on the ancilla, `R_y(θ) ⊗ I_s`. -/
def ryEnc (s : ℕ) (θ : ℝ) : Op (1 + s) :=
  embed (Fin.castAddEmb s) (Gate.Ry θ).mat

/-- The block of `R_y(θ) ⊗ I_s` is `cos(θ/2) I_s`. -/
lemma block_ryEnc (s : ℕ) (θ : ℝ) :
    block (ryEnc s θ) = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Op s) := by
  ext x y
  rw [block_apply, ryEnc, embed_castAddEmb, reindex_kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  simp [Gate.mat, op1, ryMat]

/-- A genuine error on a genuine ancilla: `R_y(θ) ⊗ I_s` is a `(1, 1, 1 − cos(θ/2))`-block-encoding of
`I_s`, for every `θ`. -/
theorem ry_isBlockEncoding (s : ℕ) {θ : ℝ} :
    IsBlockEncoding 1 1 (1 - Real.cos (θ / 2)) (1 : Op s) (ryEnc s θ) := by
  have hc : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
  refine ⟨embed_mem_unitaryGroup _ (gates_unitary 1 (Gate.Ry θ)).1, one_pos, by linarith, ?_⟩
  have h : (1 : Op s) - ((1 : ℝ) : ℂ) • block (ryEnc s θ) =
      ((1 - Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Op s) := by
    rw [block_ryEnc, Complex.ofReal_one, one_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul,
      one_smul]
  rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), CStarRing.norm_one, mul_one]

/-- All hypotheses of `Lemma54`, with a genuine error in both factors. -/
theorem hyps_lemma54_ry (s : ℕ) (θ φ : ℝ) :
    (1 : Op s) ∈ unitaryGroup (Qubits s) ℂ ∧
      IsBlockEncoding 1 1 (1 - Real.cos (θ / 2)) (1 : Op s) (ryEnc s θ) ∧
      IsBlockEncoding 1 1 (1 - Real.cos (φ / 2)) (1 : Op s) (ryEnc s φ) :=
  ⟨one_mem _, ry_isBlockEncoding s, ry_isBlockEncoding s⟩

/-! ## The printed error of Lemma 53 (issue BE-1) -/

lemma smul_one_mul_smul_one (c d : ℝ) :
    ((c : ℂ) • (1 : Op s)) * ((d : ℂ) • (1 : Op s)) = ((c * d : ℝ) : ℂ) • (1 : Op s) := by
  rw [smul_mul_smul_comm, Matrix.mul_one, Complex.ofReal_mul]

lemma norm_smul_one {c : ℝ} (hc : 0 ≤ c) : ‖(c : ℂ) • (1 : Op s)‖ = c := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, CStarRing.norm_one, mul_one]

/-- **The printed error of GSLW Lemma 53 is false.** For `δ, ε > 0`, the hypotheses hold with
`U = V = I`, `A = (α + δ)I` and `B = (β + ε)I`, and no unitary at all, on any wires, is an
`(αβ, a + b, αε + βδ)`-block-encoding of `AB`: Definition 43 would force
`‖AB‖ ≤ αβ + αε + βδ`, and `‖AB‖ = αβ + αε + βδ + δε`. -/
theorem printed_bound_false (s a b : ℕ) {α β δ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ)
    (hε : 0 < ε) :
    IsBlockEncoding α a δ (((α + δ : ℝ) : ℂ) • (1 : Op s)) 1 ∧
      IsBlockEncoding β b ε (((β + ε : ℝ) : ℂ) • (1 : Op s)) 1 ∧
      ∀ W : Op (a + b + s), ¬ IsBlockEncoding (α * β) (a + b) (α * ε + β * δ)
        ((((α + δ : ℝ) : ℂ) • (1 : Op s)) * (((β + ε : ℝ) : ℂ) • (1 : Op s))) W := by
  refine ⟨isBlockEncoding_one s a hα hδ.le, isBlockEncoding_one s b hβ hε.le, fun W hW => ?_⟩
  have h := normBound _ _ _ _ _ _ hW
  rw [smul_one_mul_smul_one, norm_smul_one (by positivity)] at h
  have : (α + δ) * (β + ε) = α * β + α * ε + β * δ + δ * ε := by ring
  linarith [mul_pos hδ hε]

/-- In the same example, the operator of Lemma 53 has error exactly `αε + βδ + δε`. So the extra
`δε` in `Lemma53` cannot be lowered. -/
theorem general_bound_tight (s a b : ℕ) {α β δ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) :
    ‖((((α + δ : ℝ) : ℂ) • (1 : Op s)) * (((β + ε : ℝ) : ℂ) • (1 : Op s))) -
        ((α * β : ℝ) : ℂ) • block (prodOp (1 : Op (a + s)) (1 : Op (b + s)))‖ =
      α * ε + β * δ + δ * ε := by
  have hone : prodOp (1 : Op (a + s)) (1 : Op (b + s)) = 1 := by
    rw [prodOp, embed_one, embed_one, Matrix.one_mul]
  have hdiff : ((α + δ) * (β + ε)) - α * β = α * ε + β * δ + δ * ε := by ring
  rw [hone, block_one, smul_one_mul_smul_one, ← sub_smul, ← Complex.ofReal_sub, hdiff,
    norm_smul_one (by positivity)]

/-- The printed error also holds under `‖A‖ ≤ α`, by the split `(A − Ã)B̃ + A(B − B̃)`. The source's
proof does not use this split; it is recorded for later items. -/
theorem printed_bound_of_norm_le {α β δ ε : ℝ} {A B : Op s} {U : Op (a + s)} {V : Op (b + s)}
    (hA : IsBlockEncoding α a δ A U) (hB : IsBlockEncoding β b ε B V) (hn : ‖A‖ ≤ α) :
    IsBlockEncoding (α * β) (a + b) (α * ε + β * δ) (A * B) (prodOp U V) := by
  obtain ⟨hU, hα, hδ, hnA⟩ := hA
  obtain ⟨hV, hβ, hε, hnB⟩ := hB
  refine ⟨prodOp_mem_unitaryGroup hU hV, mul_pos hα hβ, by positivity, ?_⟩
  have hsplit : ((α * β : ℝ) : ℂ) • block (prodOp U V) =
      ((α : ℂ) • block U) * ((β : ℂ) • block V) := by
    rw [block_prodOp, smul_mul_smul_comm, Complex.ofReal_mul]
  have hBt : ‖(β : ℂ) • block V‖ ≤ β := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    calc β * ‖block V‖ ≤ β * 1 := mul_le_mul_of_nonneg_left (norm_block_le_one hV) hβ.le
      _ = β := mul_one β
  have halg : A * B - ((α : ℂ) • block U) * ((β : ℂ) • block V) =
      (A - (α : ℂ) • block U) * ((β : ℂ) • block V) + A * (B - (β : ℂ) • block V) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit, halg]
  calc _ ≤ ‖A - (α : ℂ) • block U‖ * ‖(β : ℂ) • block V‖ + ‖A‖ * ‖B - (β : ℂ) • block V‖ :=
        (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
    _ ≤ δ * β + α * ε := by
        gcongr
    _ = α * ε + β * δ := by ring

/-! ## Edge cases -/

/-- `δ = ε = 0` in Lemma 53: both forms have error `0`. -/
theorem lemma53_zero_errors {α β : ℝ} {A B : Op s} {U : Op (a + s)} {V : Op (b + s)}
    (hA : IsBlockEncoding α a 0 A U) (hB : IsBlockEncoding β b 0 B V) :
    IsBlockEncoding (α * β) (a + b) 0 (A * B) (prodOp U V) := by
  have h := lemma53 s a b α β 0 0 A B U V hA hB
  simpa using h

/-- `δ = 0` in Lemma 54: the error is `ε`, with no extra term. -/
theorem lemma54_zero_left {ε : ℝ} {A B : Op s} {U V : Op (a + s)}
    (hA : A ∈ unitaryGroup (Qubits s) ℂ) (hB : B ∈ unitaryGroup (Qubits s) ℂ)
    (hU : IsBlockEncoding 1 a 0 A U) (hV : IsBlockEncoding 1 a ε B V) :
    IsBlockEncoding 1 a ε (A * B) (U * V) := by
  have h := lemma54 s a 0 ε A B U V hA hB hU hV
  simpa using h

/-- `δ = ε = 0` in Lemma 54: the product of two exact encodings is exact. -/
theorem lemma54_zero_errors {A B : Op s} {U V : Op (a + s)}
    (hA : A ∈ unitaryGroup (Qubits s) ℂ) (hB : B ∈ unitaryGroup (Qubits s) ℂ)
    (hU : IsBlockEncoding 1 a 0 A U) (hV : IsBlockEncoding 1 a 0 B V) :
    IsBlockEncoding 1 a 0 (A * B) (U * V) :=
  lemma54_zero_left hA hB hU hV

/-- `K = 0` in Corollary 55: the empty product, `I` encoding `I` with error `0`. -/
theorem corollary55_zero (s a : ℕ) (ε : ℝ) (W : Fin 0 → Op s) (U : Fin 0 → Op (a + s)) :
    IsBlockEncoding 1 a 0 (1 : Op s) (1 : Op (a + s)) := by
  have h := corollary55 s a 0 ε W U (fun j => j.elim0) (fun j => j.elim0)
  simpa using h

/-- `K = 1` in Corollary 55: the error `4ε` for one factor, which is not sharp. -/
theorem corollary55_one {ε : ℝ} {W : Op s} {U : Op (a + s)}
    (hW : W ∈ unitaryGroup (Qubits s) ℂ) (hU : IsBlockEncoding 1 a ε W U) :
    IsBlockEncoding 1 a (4 * ε) W U := by
  have h := corollary55 s a 1 ε (fun _ => W) (fun _ => U) (fun _ => hW) (fun _ => hU)
  simpa using h

/-! ## Lemma 54's extra term, and the chain in its proof (issue BE-7) -/

/-- The block of `R_y(θ)² ⊗ I_s` is `(2c² − 1) I_s`, for `c = cos(θ/2)`: both factors act on the same
ancilla. -/
lemma block_ryEnc_mul (s : ℕ) (θ : ℝ) :
    block (ryEnc s θ * ryEnc s θ) =
      ((2 * Real.cos (θ / 2) ^ 2 - 1 : ℝ) : ℂ) • (1 : Op s) := by
  have hr : Real.cos (θ / 2) * Real.cos (θ / 2) + -Real.sin (θ / 2) * Real.sin (θ / 2) =
      2 * Real.cos (θ / 2) ^ 2 - 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hc : ((Real.cos (θ / 2) : ℝ) : ℂ) * (Real.cos (θ / 2) : ℝ) +
      -((Real.sin (θ / 2) : ℝ) : ℂ) * (Real.sin (θ / 2) : ℝ) =
      ((2 * Real.cos (θ / 2) ^ 2 - 1 : ℝ) : ℂ) := by
    rw [← hr]
    push_cast
    ring
  ext x y
  rw [block_apply, ryEnc, ← embed_mul, embed_castAddEmb, reindex_kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, Gate.mat, ← op1_mul]
  simp only [op1, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [ryMat, Pi.zero_apply]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hc]

/-- `R_y(θ)²` has error `2(1 − c)(1 + c)` against `I`, for `c = cos(θ/2)`. Both factors have error
`1 − c`, so the bound of `Lemma54` is `4(1 − c)`, and the ratio tends to `1` as `c → 1`. -/
theorem ry_product_error (s : ℕ) (θ : ℝ) :
    ‖(1 : Op s) * 1 - ((1 : ℝ) : ℂ) • block (ryEnc s θ * ryEnc s θ)‖ =
      2 * (1 - Real.cos (θ / 2)) * (1 + Real.cos (θ / 2)) := by
  have hc1 := Real.cos_le_one (θ / 2)
  have hc2 := Real.neg_one_le_cos (θ / 2)
  have h : (1 : Op s) * 1 - ((1 : ℝ) : ℂ) • block (ryEnc s θ * ryEnc s θ) =
      ((2 * (1 - Real.cos (θ / 2)) * (1 + Real.cos (θ / 2)) : ℝ) : ℂ) • (1 : Op s) := by
    rw [block_ryEnc_mul, Complex.ofReal_one, one_smul, Matrix.mul_one]
    have : (1 : Op s) = ((1 : ℝ) : ℂ) • (1 : Op s) := by rw [Complex.ofReal_one, one_smul]
    nth_rewrite 1 [this]
    rw [← sub_smul, ← Complex.ofReal_sub]
    congr 2
    ring
  rw [h, norm_smul_one]
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

/-- **The term `2√(δε)` of GSLW Lemma 54 cannot be dropped.** For `0 < c < 1`, `c = cos(θ/2)`, both
factors are `(1, 1, 1 − c)`-block-encodings of `I`, and their product is no
`(1, 1, δ + ε)`-block-encoding of `I`: the error is `2(1 − c)(1 + c) > 2(1 − c)`. -/
theorem leak_term_needed (s : ℕ) {θ : ℝ} (h0 : 0 < Real.cos (θ / 2)) (h1 : Real.cos (θ / 2) < 1) :
    ¬ IsBlockEncoding 1 1 ((1 - Real.cos (θ / 2)) + (1 - Real.cos (θ / 2))) ((1 : Op s) * 1)
      (ryEnc s θ * ryEnc s θ) := by
  intro h
  have hn := h.2.2.2
  rw [ry_product_error] at hn
  nlinarith [mul_pos (sub_pos.2 h1) h0]

/-- The case `θ = 2π/3`, where `c = 1/2`: `δ = ε = 1/2`, and the error is `3/2`. -/
theorem leak_term_needed_instance (s : ℕ) :
    ¬ IsBlockEncoding 1 1 ((1 - (1 / 2 : ℝ)) + (1 - (1 / 2 : ℝ))) ((1 : Op s) * 1)
      (ryEnc s (2 * Real.pi / 3) * ryEnc s (2 * Real.pi / 3)) := by
  have hc : Real.cos (2 * Real.pi / 3 / 2) = 1 / 2 := by
    rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have h := leak_term_needed s (θ := 2 * Real.pi / 3) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  rwa [hc] at h

/-- **The printed line `≤ √(1 − (1 − ε)²)` in the proof of GSLW Lemma 54 needs `ε ≤ 1`** (issue
BE-7). For `1 < ε < 2`, `R_y(π) ⊗ I_s` has block `0`, so it is a `(1, 1, ε)`-block-encoding of `I_s`, and
`‖QVJ‖ = 1 > √(1 − (1 − ε)²)`. The next line, `≤ √(2ε)`, still holds (`norm_leak_le`). -/
theorem printed_line_range (s : ℕ) {ε : ℝ} (h1 : 1 < ε) (h2 : ε < 2) :
    IsBlockEncoding 1 1 ε (1 : Op s) (ryEnc s Real.pi) ∧
      Real.sqrt (1 - (1 - ε) ^ 2) < ‖leakProj 1 s * ryEnc s Real.pi * zeroIn 1 s‖ := by
  have hb : block (ryEnc s Real.pi) = 0 := by
    rw [block_ryEnc, Real.cos_pi_div_two, Complex.ofReal_zero, zero_smul]
  have hE : IsBlockEncoding 1 1 ε (1 : Op s) (ryEnc s Real.pi) := by
    refine ⟨embed_mem_unitaryGroup _ (gates_unitary 1 (Gate.Ry Real.pi)).1, one_pos, by linarith, ?_⟩
    rw [hb, smul_zero, sub_zero, CStarRing.norm_one]
    exact h1.le
  refine ⟨hE, ?_⟩
  have hn : ‖leakProj 1 s * ryEnc s Real.pi * zeroIn 1 s‖ = 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (leakProj 1 s * ryEnc s Real.pi * zeroIn 1 s)
    rw [leak_conjTranspose_mul_self hE.1, hb, Matrix.mul_zero, sub_zero, CStarRing.norm_one] at h
    nlinarith [norm_nonneg (leakProj 1 s * ryEnc s Real.pi * zeroIn 1 s), h]
  rw [hn, Real.sqrt_lt' one_pos]
  nlinarith [sq_pos_of_pos (sub_pos.2 h1)]

end

end QCertBench.BEPROD
