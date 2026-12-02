import QCertBench.ROAA.Statement
import QCertBench.OAA.Sanity
import QCertBench.KICKBACK.Basic

/-!
# ROAA: the proof of BCCKS15 (11)–(15) and LW18 Lemma 14

The source's route (arXiv:1412.4687v1, PDF pp. 2–3):
* `ampA_eq`, `block_ampA`: `A = −W + 2PW + 2WP − 4WPW†PW`, from unitarity of `W` and `P² = P`, which is
  (13) and, with `PWP = (|0⟩⟨0| ⊗ Ũ)/s`, (14);
* `reflP_eq`, `ampA_eq_iterS`, `setup_oaa`, `eq12`: the block's edge to `oaa`, with `sin θ = ½`;
* `unitarity_error`: "`‖ŨŨ† − 𝟙‖ = O(δ)`";
* `polyM_sub_le`, `eq15`, `lemma14`: (15), with the explicit polynomial and the constants `14` and `3`.
  The step from `‖Ũ‖ ≤ s`, a local derivation, keeps the bound free of `1/s`.
-/

namespace QCertBench.ROAA

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {a n : ℕ}

/-! ## 1. `A` in terms of `W` and `P` -/

/-- The algebra of (13) in a ring. -/
lemma ring_expand {R : Type*} [Ring R] (W W' P : R) (h1 : W * W' = 1) (h2 : W' * W = 1) :
    -(W * (1 - (P + P)) * W' * (1 - (P + P)) * W) =
      -W + (P * W + P * W) + (W * P + W * P) -
        (W * P * W' * P * W + W * P * W' * P * W + W * P * W' * P * W + W * P * W' * P * W) := by
  have hQ : W * (1 - (P + P)) * W' = 1 - (W * P * W' + W * P * W') := by
    have h : W * (1 - (P + P)) * W' = W * W' - (W * P * W' + W * P * W') := by noncomm_ring
    rw [h, h1]
  have hQW : W * P * W' * W = W * P := by rw [mul_assoc (W * P), h2, mul_one]
  rw [hQ]
  have h : -((1 - (W * P * W' + W * P * W')) * (1 - (P + P)) * W) =
      -W + (P * W + P * W) + (W * P * W' * W + W * P * W' * W) -
        (W * P * W' * P * W + W * P * W' * P * W + W * P * W' * P * W + W * P * W' * P * W) := by
    noncomm_ring
  rw [h, hQW]

lemma mul_star_self {W : Op n} (hW : W ∈ unitaryGroup (Qubits n) ℂ) : W * Wᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.1 hW

lemma star_mul_self {W : Op n} (hW : W ∈ unitaryGroup (Qubits n) ℂ) : Wᴴ * W = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 hW

/-- `A = −W + 2PW + 2WP − 4WPW†PW` for a unitary `W`. -/
lemma ampA_eq {W : Op (a + n)} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ) :
    ampA W = -W + (2 : ℂ) • (zeroProj a n * W) + (2 : ℂ) • (W * zeroProj a n) -
      (4 : ℂ) • (W * zeroProj a n * Wᴴ * zeroProj a n * W) := by
  have h4 : ∀ x : Op (a + n), (4 : ℂ) • x = x + x + x + x := fun x => by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
    simp only [add_smul, one_smul]
  rw [ampA, reflP, two_smul, two_smul, two_smul, h4]
  exact ring_expand W Wᴴ _ (mul_star_self hW) (star_mul_self hW)

/-! ## 2. Blocks -/

lemma block_add (X Y : Op (a + n)) : block (X + Y) = block X + block Y := by
  simp only [block, Matrix.mul_add, Matrix.add_mul]

lemma block_sub (X Y : Op (a + n)) : block (X - Y) = block X - block Y := by
  simp only [block, Matrix.mul_sub, Matrix.sub_mul]

lemma block_neg (X : Op (a + n)) : block (-X) = -block X := by
  simp only [block, Matrix.mul_neg, Matrix.neg_mul]

lemma block_smul (c : ℂ) (X : Op (a + n)) : block (c • X) = c • block X := by
  simp only [block, Matrix.mul_smul, Matrix.smul_mul]

lemma block_zeroProj_mul (X : Op (a + n)) : block (zeroProj a n * X) = block X := by
  calc block (zeroProj a n * X)
      = ((zeroIn a n)ᴴ * zeroIn a n) * ((zeroIn a n)ᴴ * X * zeroIn a n) := by
        simp only [block, zeroProj, Matrix.mul_assoc]
    _ = block X := by rw [zeroIn_conjTranspose_mul_self, Matrix.one_mul, block]

lemma block_mul_zeroProj (X : Op (a + n)) : block (X * zeroProj a n) = block X := by
  calc block (X * zeroProj a n)
      = ((zeroIn a n)ᴴ * X * zeroIn a n) * ((zeroIn a n)ᴴ * zeroIn a n) := by
        simp only [block, zeroProj, Matrix.mul_assoc]
    _ = block X := by rw [zeroIn_conjTranspose_mul_self, Matrix.mul_one, block]

lemma block_conjTranspose (X : Op (a + n)) : block Xᴴ = (block X)ᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma block_chain (X Y Z : Op (a + n)) :
    block (X * zeroProj a n * Y * zeroProj a n * Z) = block X * block Y * block Z := by
  simp only [block, zeroProj, Matrix.mul_assoc]

/-- `(⟨0| ⊗ 𝟙)A(|0⟩ ⊗ 𝟙) = 3B − 4BB†B` for the top-left block `B` of a unitary `W`. -/
theorem block_ampA {W : Op (a + n)} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ) :
    block (ampA W) = (3 : ℂ) • block W - (4 : ℂ) • (block W * (block W)ᴴ * block W) := by
  rw [ampA_eq hW]
  simp only [block_sub, block_add, block_neg, block_smul, block_zeroProj_mul, block_mul_zeroProj,
    block_chain, block_conjTranspose]
  module

/-- `3B − 4BB†B` with `B = Ũ/s` is the operator of (14). -/
lemma poly_of_block (s : ℝ) (Ut : Op n) :
    (3 : ℂ) • (((s : ℝ) : ℂ)⁻¹ • Ut) -
        (4 : ℂ) • ((((s : ℝ) : ℂ)⁻¹ • Ut) * (((s : ℝ) : ℂ)⁻¹ • Ut)ᴴ * (((s : ℝ) : ℂ)⁻¹ • Ut)) =
      polyM s Ut := by
  have hstar : star (((s : ℝ) : ℂ)⁻¹) = ((s : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have h : (((s : ℝ) : ℂ)⁻¹ • Ut) * (((s : ℝ) : ℂ)⁻¹ • Ut)ᴴ * (((s : ℝ) : ℂ)⁻¹ • Ut) =
      (((s : ℝ) : ℂ)⁻¹) ^ 3 • (Ut * Utᴴ * Ut) := by
    rw [conjTranspose_smul, hstar]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  rw [h, smul_smul, smul_smul, polyM]
  congr 2
  · push_cast
    rw [div_eq_mul_inv]
  · push_cast
    rw [div_eq_mul_inv, inv_pow]

lemma Setup.block_ampA_eq {W : Op (a + n)} {Ut : Op n} {s : ℝ} (h : Setup W Ut s) :
    block (ampA W) = polyM s Ut := by
  rw [block_ampA h.1, h.2.2, poly_of_block]

/-- `P X |0⟩|ψ⟩ = |0⟩ (⟨0| ⊗ 𝟙)X(|0⟩ ⊗ 𝟙) |ψ⟩`. -/
lemma act_zeroProj_act (X : Op (a + n)) (ψ : State n) :
    act (zeroProj a n) (act X (tensor (ket 0) ψ)) = tensor (ket 0) (act (block X) ψ) := by
  rw [OAA2D.act_zeroProj, OAA2D.act_block]

/-! ## 3. Eqs. (11), (13), (14) and `SetupIff` -/

theorem setupIff : SetupIff := by
  intro a n W Ut s
  constructor
  · rintro ⟨hW, hs, hb⟩
    refine ⟨hW, hs, le_rfl, ?_⟩
    have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [hb, smul_smul, mul_inv_cancel₀ hs0, one_smul, sub_self, norm_zero]
  · rintro ⟨hW, hs, -, hb⟩
    refine ⟨hW, hs, ?_⟩
    have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h0 : Ut - ((s : ℝ) : ℂ) • block W = 0 := norm_le_zero_iff.1 hb
    rw [sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hs0, one_smul]

theorem eq11 : Eq11 := by
  intro a n W Ut s h
  refine ⟨fun ψ => ?_, ?_⟩
  · rw [act_zeroProj_act, h.2.2, act_smul, _root_.smul_apply, tensor_smul_right]
  · calc zeroProj a n * W * zeroProj a n = zeroIn a n * block W * (zeroIn a n)ᴴ := by
          simp only [zeroProj, block, Matrix.mul_assoc]
      _ = _ := by rw [h.2.2, Matrix.mul_smul, Matrix.smul_mul]

theorem eq13 : Eq13 := by
  intro a n W hW ψ
  have hfac : (3 : ℂ) • (zeroProj a n * W) -
      (4 : ℂ) • (zeroProj a n * W * zeroProj a n * Wᴴ * zeroProj a n * W) =
      zeroProj a n * ((3 : ℂ) • W - (4 : ℂ) • (W * zeroProj a n * Wᴴ * zeroProj a n * W)) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hfac, AA.act_mul_apply, act_zeroProj_act, act_zeroProj_act, block_ampA hW, block_sub,
    block_smul, block_smul, block_chain, block_conjTranspose]

theorem eq14 : Eq14 := by
  intro a n W Ut s h
  exact ⟨fun ψ => by rw [act_zeroProj_act, h.block_ampA_eq], h.block_ampA_eq⟩

/-! ## 4. The edge to `oaa` and Eq. (12) -/

lemma reflP_eq (a n : ℕ) : reflP a n = -OAA.reflR a n := by
  rw [reflP, OAA.reflR, neg_sub]

lemma ampA_eq_iterS (W : Op (a + n)) : ampA W = OAA.iterS W * W := by
  rw [ampA, OAA.iterS, reflP_eq]
  noncomm_ring

/-- `A` is unitary. -/
lemma ampA_mem {W : Op (a + n)} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ) :
    ampA W ∈ unitaryGroup (Qubits (a + n)) ℂ := by
  rw [ampA_eq_iterS]
  exact mul_mem (OAA.iterS_mem hW) hW

/-- For unitary `Ũ` and `s = 2`, BCCKS Lemma 3.6's hypotheses hold with `θ = π/6`. -/
theorem setup_oaa {W : Op (a + n)} {Ut : Op n} (h : Setup W Ut 2)
    (hU : Ut ∈ unitaryGroup (Qubits n) ℂ) : OAA.Setup W Ut (Real.pi / 6) := by
  have h0 : 0 < Real.pi / 6 := by positivity
  have h1 : Real.pi / 6 < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨h.1, hU, h0, h1, fun ψ hψ => ?_⟩
  have hsin : ((Real.sin (Real.pi / 6) : ℝ) : ℂ) = (((2 : ℝ) : ℂ))⁻¹ := by
    rw [Real.sin_pi_div_six]
    push_cast
    norm_num
  have hc : ((Real.cos (Real.pi / 6) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  set c : ℂ := ((Real.cos (Real.pi / 6) : ℝ) : ℂ) with hcdef
  set t : State (a + n) := tensor (ket 0) (act Ut ψ) with ht
  have hPt : act (zeroProj a n) t = t := by rw [OAA2D.act_zeroProj, OAA2D.down_tensor]
  set Φ : State (a + n) := c⁻¹ • (act W (tensor (ket 0) ψ) - (((2 : ℝ) : ℂ))⁻¹ • t) with hΦdef
  have hsplit : act W (tensor (ket 0) ψ) =
      ((Real.sin (Real.pi / 6) : ℝ) : ℂ) • tensor (ket 0) (act Ut ψ) + c • Φ := by
    rw [hsin, hΦdef, smul_smul, mul_inv_cancel₀ hc, one_smul, ← ht]
    abel
  have hPΦ : act (zeroProj a n) Φ = 0 := by
    rw [hΦdef, map_smul, map_sub, map_smul, hPt, (eq11 a n W Ut 2 h).1 ψ, sub_self, smul_zero]
  exact ⟨Φ, OAA.norm_of_split h.1 hU h0 h1 hψ hPΦ hsplit, hPΦ, hsplit⟩

theorem oaaBridge : OaaBridge := fun a n =>
  ⟨reflP_eq a n, ampA_eq_iterS, fun _ _ h hU => setup_oaa h hU⟩

theorem eq12 : Eq12 := by
  intro a n W Ut h hU ψ hψ
  rw [ampA_eq_iterS, AA.act_mul_apply]
  exact (OAA.one_round (setup_oaa h hU) hψ).2

/-! ## 5. "`‖ŨŨ† − 𝟙‖ = O(δ)`" -/

lemma norm_of_mem {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ‖U‖ = 1 :=
  CStarRing.norm_of_mem_unitary hU

lemma unitarity_aux {U E : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) {δ : ℝ} (hE : ‖E‖ ≤ δ) :
    ‖(U + E) * (U + E)ᴴ - 1‖ ≤ 2 * δ + δ ^ 2 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hE
  have hexp : (U + E) * (U + E)ᴴ - 1 = U * Eᴴ + E * Uᴴ + E * Eᴴ := by
    rw [conjTranspose_add]
    have h : (U + E) * (Uᴴ + Eᴴ) - 1 = (U * Uᴴ - 1) + (U * Eᴴ + E * Uᴴ + E * Eᴴ) := by noncomm_ring
    rw [h, mul_star_self hU, sub_self, zero_add]
  have hnU : ‖U‖ = 1 := norm_of_mem hU
  have hnUh : ‖Uᴴ‖ = 1 := by rw [l2_opNorm_conjTranspose, hnU]
  have hnEh : ‖Eᴴ‖ = ‖E‖ := l2_opNorm_conjTranspose E
  have h1 : ‖U * Eᴴ‖ ≤ δ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hnU, hnEh, one_mul]
    exact hE
  have h2 : ‖E * Uᴴ‖ ≤ δ := by
    refine (norm_mul_le _ _).trans ?_
    rw [hnUh, mul_one]
    exact hE
  have h3 : ‖E * Eᴴ‖ ≤ δ ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [hnEh, sq]
    exact mul_le_mul hE hE (norm_nonneg _) hδ
  rw [hexp]
  calc _ ≤ ‖U * Eᴴ‖ + ‖E * Uᴴ‖ + ‖E * Eᴴ‖ := norm_add₃_le
    _ ≤ _ := by linarith

theorem unitarity_error : UnitarityError := by
  intro n Ut U δ hU hE
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hE
  have h := unitarity_aux hU hE
  rw [add_sub_cancel] at h
  refine ⟨h, fun h1 => h.trans ?_⟩
  nlinarith

/-! ## 6. Eq. (15) -/

/-- The expansion of `(3/2)Ũ − (1/2)ŨŨ†Ũ` about `U`, in a ring, multiplied by `2`. -/
lemma ring_bracket {R : Type*} [Ring R] (U Uh E Eh : R) (h1 : U * Uh = 1) (h2 : Uh * U = 1) :
    (U + E) + (U + E) + (U + E) - (U + E) * (Uh + Eh) * (U + E) - (U + U) =
      E - U * Eh * U - U * Eh * E - E * Uh * E - E * Eh * U - E * Eh * E := by
  have hUUU : U * Uh * U = U := by rw [h1, one_mul]
  have hUUE : U * Uh * E = E := by rw [h1, one_mul]
  have hEUU : E * Uh * U = E := by rw [mul_assoc, h2, mul_one]
  have h : (U + E) + (U + E) + (U + E) - (U + E) * (Uh + Eh) * (U + E) - (U + U) =
      (U + E) + (U + E) + (U + E) -
        (U * Uh * U + U * Uh * E + E * Uh * U + U * Eh * U + U * Eh * E + E * Uh * E + E * Eh * U +
          E * Eh * E) - (U + U) := by
    noncomm_ring
  rw [h, hUUU, hUUE, hEUU]
  abel

lemma bracket_aux {U E : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) {δ : ℝ} (hE : ‖E‖ ≤ δ) :
    ‖(U + E) + (U + E) + (U + E) - (U + E) * (U + E)ᴴ * (U + E) - (U + U)‖ ≤
      2 * δ + 3 * δ ^ 2 + δ ^ 3 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hE
  rw [conjTranspose_add, ring_bracket U Uᴴ E Eᴴ (mul_star_self hU) (star_mul_self hU)]
  have hnU : ‖U‖ = 1 := norm_of_mem hU
  have hnUh : ‖Uᴴ‖ = 1 := by rw [l2_opNorm_conjTranspose, hnU]
  have hnEh : ‖Eᴴ‖ = ‖E‖ := l2_opNorm_conjTranspose E
  have hδ2 : ‖E‖ * ‖E‖ ≤ δ * δ := mul_le_mul hE hE (norm_nonneg _) hδ
  have hδ3 : ‖E‖ * ‖E‖ * ‖E‖ ≤ δ * δ * δ :=
    mul_le_mul hδ2 hE (norm_nonneg _) (mul_nonneg hδ hδ)
  have t1 : ‖U * Eᴴ * U‖ ≤ δ := by
    refine (norm_mul₃_le).trans ?_
    rw [hnU, hnEh, one_mul, mul_one]
    exact hE
  have t2 : ‖U * Eᴴ * E‖ ≤ δ * δ := by
    refine (norm_mul₃_le).trans ?_
    rw [hnU, hnEh, one_mul]
    exact hδ2
  have t3 : ‖E * Uᴴ * E‖ ≤ δ * δ := by
    refine (norm_mul₃_le).trans ?_
    rw [hnUh, mul_one]
    exact hδ2
  have t4 : ‖E * Eᴴ * U‖ ≤ δ * δ := by
    refine (norm_mul₃_le).trans ?_
    rw [hnU, hnEh, mul_one]
    exact hδ2
  have t5 : ‖E * Eᴴ * E‖ ≤ δ * δ * δ := by
    refine (norm_mul₃_le).trans ?_
    rw [hnEh]
    exact hδ3
  have hsum : ‖E - U * Eᴴ * U - U * Eᴴ * E - E * Uᴴ * E - E * Eᴴ * U - E * Eᴴ * E‖ ≤
      ‖E‖ + ‖U * Eᴴ * U‖ + ‖U * Eᴴ * E‖ + ‖E * Uᴴ * E‖ + ‖E * Eᴴ * U‖ + ‖E * Eᴴ * E‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact norm_sub_le _ _
  refine hsum.trans ?_
  nlinarith

/-- `‖Ũ‖ ≤ s`: the top-left block of a unitary has norm at most `1`. -/
lemma Setup.norm_le {W : Op (a + n)} {Ut : Op n} {s : ℝ} (h : Setup W Ut s) : ‖Ut‖ ≤ s := by
  have hs := h.2.1
  have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hUt : Ut = ((s : ℝ) : ℂ) • block W := by
    rw [h.2.2, smul_smul, mul_inv_cancel₀ hs0, one_smul]
  rw [hUt, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have := norm_block_le_one h.1
  nlinarith

/-- **The bound behind (15).** For `0 < s`, `‖Ũ‖ ≤ s`, `‖Ũ − U‖ ≤ δ` and `|s − 2| ≤ η`:
`‖(3/s)Ũ − (4/s³)ŨŨ†Ũ − U‖ ≤ (δ + (3/2)δ² + (1/2)δ³) + ((15/2)η + 3η² + (1/2)η³)`, for all `δ`, `η`. -/
theorem polyM_sub_le {Ut U : Op n} {s δ η : ℝ} (hs : 0 < s) (hUs : ‖Ut‖ ≤ s)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hE : ‖Ut - U‖ ≤ δ) (hη : |s - 2| ≤ η) :
    ‖polyM s Ut - U‖ ≤
      (δ + 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3) + (15 / 2 * η + 3 * η ^ 2 + 1 / 2 * η ^ 3) := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  have hdec : polyM s Ut - U =
      ((3 / s - 3 / 2 : ℝ) : ℂ) • Ut - ((4 / s ^ 3 - 1 / 2 : ℝ) : ℂ) • (Ut * Utᴴ * Ut) +
        ((1 / 2 : ℝ) : ℂ) • (Ut + Ut + Ut - Ut * Utᴴ * Ut - (U + U)) := by
    rw [polyM]
    push_cast
    module
  have hbr : ‖Ut + Ut + Ut - Ut * Utᴴ * Ut - (U + U)‖ ≤ 2 * δ + 3 * δ ^ 2 + δ ^ 3 := by
    have h := bracket_aux hU hE
    rwa [add_sub_cancel] at h
  have hsle : s ≤ 2 + η := by linarith [(abs_le.1 hη).2]
  have ht0 : 0 ≤ ‖Ut‖ := norm_nonneg _
  -- the first term
  have t1 : ‖((3 / s - 3 / 2 : ℝ) : ℂ) • Ut‖ ≤ 3 / 2 * η := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |3 / s - 3 / 2| * ‖Ut‖ ≤ |3 / s - 3 / 2| * s := by gcongr
      _ = |(3 / s - 3 / 2) * s| := by rw [abs_mul, abs_of_pos hs]
      _ = 3 / 2 * |s - 2| := by
          have h : (3 / s - 3 / 2) * s = -(3 / 2) * (s - 2) := by field_simp; ring
          rw [h, abs_mul]
          norm_num
      _ ≤ 3 / 2 * η := by gcongr
  -- the second term
  have hcube : ‖Ut * Utᴴ * Ut‖ ≤ s ^ 3 := by
    refine (norm_mul₃_le).trans ?_
    rw [l2_opNorm_conjTranspose]
    calc ‖Ut‖ * ‖Ut‖ * ‖Ut‖ ≤ s * s * s := by gcongr
      _ = s ^ 3 := by ring
  have t2 : ‖((4 / s ^ 3 - 1 / 2 : ℝ) : ℂ) • (Ut * Utᴴ * Ut)‖ ≤ 6 * η + 3 * η ^ 2 + 1 / 2 * η ^ 3 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hs3 : 0 < s ^ 3 := by positivity
    calc |4 / s ^ 3 - 1 / 2| * ‖Ut * Utᴴ * Ut‖ ≤ |4 / s ^ 3 - 1 / 2| * s ^ 3 := by gcongr
      _ = |(4 / s ^ 3 - 1 / 2) * s ^ 3| := by rw [abs_mul, abs_of_pos hs3]
      _ = 1 / 2 * (|s - 2| * (s ^ 2 + 2 * s + 4)) := by
          have h : (4 / s ^ 3 - 1 / 2) * s ^ 3 = -(1 / 2) * ((s - 2) * (s ^ 2 + 2 * s + 4)) := by
            field_simp
            ring
          rw [h, abs_mul, abs_mul, abs_of_pos (show 0 < s ^ 2 + 2 * s + 4 by positivity)]
          norm_num
      _ ≤ 1 / 2 * (η * ((2 + η) ^ 2 + 2 * (2 + η) + 4)) := by
          gcongr
      _ = 6 * η + 3 * η ^ 2 + 1 / 2 * η ^ 3 := by ring
  have t3 : ‖((1 / 2 : ℝ) : ℂ) • (Ut + Ut + Ut - Ut * Utᴴ * Ut - (U + U))‖ ≤
      δ + 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (((3 / s - 3 / 2 : ℝ) : ℂ) • Ut)
    (((4 / s ^ 3 - 1 / 2 : ℝ) : ℂ) • (Ut * Utᴴ * Ut))
  linarith

/-- `‖X − U‖ ≤ 2` for the top-left block `X` of `A`. -/
lemma block_sub_le_two {W : Op (a + n)} (hW : W ∈ unitaryGroup (Qubits (a + n)) ℂ) {U : Op n}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) : ‖block (ampA W) - U‖ ≤ 2 := by
  have h1 := norm_block_le_one (ampA_mem hW)
  have h2 := norm_of_mem hU
  have h3 := norm_sub_le (block (ampA W)) U
  linarith

lemma norm_act_le (M : Op n) (ψ : State n) : ‖act M ψ‖ ≤ ‖M‖ * ‖ψ‖ := by
  have := (act M).le_opNorm ψ
  rwa [act, Matrix.l2_opNorm_toEuclideanCLM] at this

/-- `‖(3/s)Ũ − (4/s³)ŨŨ†Ũ − U‖ ≤ 14δ` for all `δ`. -/
theorem polyM_sub_le_fourteen {W : Op (a + n)} {Ut U : Op n} {s δ : ℝ} (h : Setup W Ut s)
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hE : ‖Ut - U‖ ≤ δ) (hs : |s - 2| ≤ δ) :
    ‖polyM s Ut - U‖ ≤ 14 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hE
  rcases le_total δ 1 with h1 | h1
  · have hp := polyM_sub_le h.2.1 h.norm_le hU hE hs
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : δ ^ 3 ≤ δ := by nlinarith [pow_nonneg hδ 2]
    linarith
  · rw [← h.block_ampA_eq]
    linarith [block_sub_le_two h.1 hU]

theorem eq15 : Eq15 := by
  intro a n W Ut U s δ h hU hE hs
  have hM := polyM_sub_le_fourteen h hU hE hs
  refine ⟨hM, by rwa [h.block_ampA_eq], fun ψ hψ => ?_⟩
  rw [act_zeroProj_act, h.block_ampA_eq, ← KICKBACK.tensor_sub_right, ← _root_.sub_apply,
    ← AA.act_sub, norm_tensor, OAA2D.norm_ket_zero, one_mul]
  refine (norm_act_le _ _).trans ?_
  rw [hψ, mul_one]
  exact hM

theorem lemma14 : Lemma14 := by
  intro a n W Ut U δ h hU hE
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hE
  rcases le_total δ 1 with h1 | h1
  · have hp := polyM_sub_le (η := 0) h.2.1 h.norm_le hU hE (by simp)
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    have h3 : δ ^ 3 ≤ δ := by nlinarith [pow_nonneg hδ 2]
    rw [h.block_ampA_eq]
    norm_num at hp
    linarith
  · linarith [block_sub_le_two h.1 hU]

end

end QCertBench.ROAA
