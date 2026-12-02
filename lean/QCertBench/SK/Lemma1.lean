import QCertBench.SK.Basic

/-!
# SK: DN05 Lemma 1 (approximating a commutator)

DN05 §4.2, Eqs. (14)–(20). Write `Ṽ = V + Δ_V`, `W̃ = W + Δ_W`. The difference
`ṼW̃Ṽ†W̃† − VWV†W†` is the sum of the four first-order terms, six second-order, four third-order
and one fourth-order term (16). The first-order terms in `Δ_V` are, with `W = I + δ_W` (18),
`Δ_V V† + V Δ_V†` plus four terms of order `Δδ` and two of order `Δδ²`; and
`Δ_V V† + V Δ_V† = −Δ_V Δ_V†` by the unitarity of `V` and `V + Δ_V` (19)–(20). The terms in `Δ_W`
are handled the same way with `V = I + δ_V`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

theorem norm_mul3_le (A B C : Mat d) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem norm_mul4_le (A B C D : Mat d) : ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul3_le _ _ _) (norm_nonneg _))

theorem norm_add3_le' (A B C : Mat d) : ‖A + B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
  (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)

theorem norm_add4_le' (A B C D : Mat d) : ‖A + B + C + D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ :=
  (norm_add_le _ _).trans (by gcongr; exact norm_add3_le' _ _ _)

theorem norm_add5_le' (A B C D E : Mat d) :
    ‖A + B + C + D + E‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ :=
  (norm_add_le _ _).trans (by gcongr; exact norm_add4_le' _ _ _ _)

theorem norm_add6_le' (A B C D E F : Mat d) :
    ‖A + B + C + D + E + F‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ + ‖F‖ :=
  (norm_add_le _ _).trans (by gcongr; exact norm_add5_le' _ _ _ _ _)

/-- The unitarity of `V` and `V + a`: `a V† + V a† = −a a†` (DN05, before (20)). -/
theorem unitary_perturb {V a : Mat d} (hV : V ∈ unitaryGroup (Fin d) ℂ)
    (hV' : V + a ∈ unitaryGroup (Fin d) ℂ) : a * Vᴴ + V * aᴴ = -(a * aᴴ) := by
  have h1 := mul_conjTranspose_self hV
  have h2 := mul_conjTranspose_self hV'
  rw [conjTranspose_add] at h2
  have : a * Vᴴ + V * aᴴ = (V + a) * (Vᴴ + aᴴ) - V * Vᴴ - a * aᴴ := by noncomm_ring
  rw [this, h1, h2]; abel

/-- DN05 (18)–(20) for the terms in `Δ_V`: with `‖a‖ ≤ x` and `‖W − I‖ ≤ y`,
`‖a W V† W† + V W a† W†‖ ≤ x² + 4xy + 2xy²`. -/
theorem first_order_V {V W a : Mat d} (hV : V ∈ unitaryGroup (Fin d) ℂ)
    (hV' : V + a ∈ unitaryGroup (Fin d) ℂ) {x y : ℝ} (ha : ‖a‖ ≤ x) (hw : ‖W - 1‖ ≤ y) :
    ‖a * W * Vᴴ * Wᴴ + V * W * aᴴ * Wᴴ‖ ≤ x ^ 2 + 4 * x * y + 2 * x * y ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w, W = 1 + w := ⟨W - 1, by abel⟩
  have hw' : ‖w‖ ≤ y := by simpa using hw
  have hwh : ‖wᴴ‖ ≤ y := by rwa [l2_opNorm_conjTranspose]
  have hah : ‖aᴴ‖ ≤ x := by rwa [l2_opNorm_conjTranspose]
  have nV := norm_le_one_of_unitary hV
  have nVh := norm_conjTranspose_le_one hV
  have hx : 0 ≤ x := (norm_nonneg _).trans ha
  have hy : 0 ≤ y := (norm_nonneg _).trans hw'
  have key : a * (1 + w) * Vᴴ * (1 + w)ᴴ + V * (1 + w) * aᴴ * (1 + w)ᴴ =
      (a * Vᴴ + V * aᴴ) + (a * w * Vᴴ + a * Vᴴ * wᴴ + V * w * aᴴ + V * aᴴ * wᴴ) +
        (a * w * Vᴴ * wᴴ + V * w * aᴴ * wᴴ) := by
    rw [conjTranspose_add, conjTranspose_one]; noncomm_ring
  rw [key, unitary_perturb hV hV']
  have t0 : ‖-(a * aᴴ)‖ ≤ x * x := by
    rw [norm_neg]; exact (norm_mul_le _ _).trans (by gcongr)
  have t1 : ‖a * w * Vᴴ‖ ≤ x * y * 1 := (norm_mul3_le _ _ _).trans (by gcongr)
  have t2 : ‖a * Vᴴ * wᴴ‖ ≤ x * 1 * y := (norm_mul3_le _ _ _).trans (by gcongr)
  have t3 : ‖V * w * aᴴ‖ ≤ 1 * y * x := (norm_mul3_le _ _ _).trans (by gcongr)
  have t4 : ‖V * aᴴ * wᴴ‖ ≤ 1 * x * y := (norm_mul3_le _ _ _).trans (by gcongr)
  have t5 : ‖a * w * Vᴴ * wᴴ‖ ≤ x * y * 1 * y := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have t6 : ‖V * w * aᴴ * wᴴ‖ ≤ 1 * y * x * y := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have s1 := norm_add4_le' (a * w * Vᴴ) (a * Vᴴ * wᴴ) (V * w * aᴴ) (V * aᴴ * wᴴ)
  have s2 := norm_add_le (a * w * Vᴴ * wᴴ) (V * w * aᴴ * wᴴ)
  have s3 := norm_add3_le' (-(a * aᴴ))
    (a * w * Vᴴ + a * Vᴴ * wᴴ + V * w * aᴴ + V * aᴴ * wᴴ) (a * w * Vᴴ * wᴴ + V * w * aᴴ * wᴴ)
  nlinarith

/-- DN05 (18)–(20) for the terms in `Δ_W`, "with the roles of `V` and `W` interchanged": with
`‖b‖ ≤ x` and `‖V − I‖ ≤ y`, `‖V b V† W† + V W V† b†‖ ≤ x² + 4xy + 2xy²`. -/
theorem first_order_W {V W b : Mat d} (hW : W ∈ unitaryGroup (Fin d) ℂ)
    (hW' : W + b ∈ unitaryGroup (Fin d) ℂ) {x y : ℝ} (hb : ‖b‖ ≤ x) (hv : ‖V - 1‖ ≤ y) :
    ‖V * b * Vᴴ * Wᴴ + V * W * Vᴴ * bᴴ‖ ≤ x ^ 2 + 4 * x * y + 2 * x * y ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, V = 1 + v := ⟨V - 1, by abel⟩
  have hv' : ‖v‖ ≤ y := by simpa using hv
  have hvh : ‖vᴴ‖ ≤ y := by rwa [l2_opNorm_conjTranspose]
  have hbh : ‖bᴴ‖ ≤ x := by rwa [l2_opNorm_conjTranspose]
  have nW := norm_le_one_of_unitary hW
  have nWh := norm_conjTranspose_le_one hW
  have hx : 0 ≤ x := (norm_nonneg _).trans hb
  have hy : 0 ≤ y := (norm_nonneg _).trans hv'
  have key : (1 + v) * b * (1 + v)ᴴ * Wᴴ + (1 + v) * W * (1 + v)ᴴ * bᴴ =
      (b * Wᴴ + W * bᴴ) + (v * b * Wᴴ + b * vᴴ * Wᴴ + v * W * bᴴ + W * vᴴ * bᴴ) +
        (v * b * vᴴ * Wᴴ + v * W * vᴴ * bᴴ) := by
    rw [conjTranspose_add, conjTranspose_one]; noncomm_ring
  rw [key, unitary_perturb hW hW']
  have t0 : ‖-(b * bᴴ)‖ ≤ x * x := by
    rw [norm_neg]; exact (norm_mul_le _ _).trans (by gcongr)
  have t1 : ‖v * b * Wᴴ‖ ≤ y * x * 1 := (norm_mul3_le _ _ _).trans (by gcongr)
  have t2 : ‖b * vᴴ * Wᴴ‖ ≤ x * y * 1 := (norm_mul3_le _ _ _).trans (by gcongr)
  have t3 : ‖v * W * bᴴ‖ ≤ y * 1 * x := (norm_mul3_le _ _ _).trans (by gcongr)
  have t4 : ‖W * vᴴ * bᴴ‖ ≤ 1 * y * x := (norm_mul3_le _ _ _).trans (by gcongr)
  have t5 : ‖v * b * vᴴ * Wᴴ‖ ≤ y * x * y * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have t6 : ‖v * W * vᴴ * bᴴ‖ ≤ y * 1 * y * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have s1 := norm_add4_le' (v * b * Wᴴ) (b * vᴴ * Wᴴ) (v * W * bᴴ) (W * vᴴ * bᴴ)
  have s2 := norm_add_le (v * b * vᴴ * Wᴴ) (v * W * vᴴ * bᴴ)
  have s3 := norm_add3_le' (-(b * bᴴ))
    (v * b * Wᴴ + b * vᴴ * Wᴴ + v * W * bᴴ + W * vᴴ * bᴴ) (v * b * vᴴ * Wᴴ + v * W * vᴴ * bᴴ)
  nlinarith

/-- DN05 (16): `ṼW̃Ṽ†W̃† − VWV†W†` as the four first-order, six second-order, four third-order
and one fourth-order terms. -/
theorem comm_expansion (V W a b : Mat d) :
    groupComm V W - groupComm (V + a) (W + b) =
      -((a * W * Vᴴ * Wᴴ + V * W * aᴴ * Wᴴ) + (V * b * Vᴴ * Wᴴ + V * W * Vᴴ * bᴴ) +
        (a * b * Vᴴ * Wᴴ + a * W * aᴴ * Wᴴ + a * W * Vᴴ * bᴴ + V * b * aᴴ * Wᴴ +
          V * b * Vᴴ * bᴴ + V * W * aᴴ * bᴴ) +
        (a * b * aᴴ * Wᴴ + a * b * Vᴴ * bᴴ + a * W * aᴴ * bᴴ + V * b * aᴴ * bᴴ) +
        a * b * aᴴ * bᴴ) := by
  simp only [groupComm, conjTranspose_add]; noncomm_ring

/-- The bound (14) from the term bounds: `8x² + 8xy + 4xy² + 4x³ + x⁴` is below
`8Δδ + 4Δδ² + 8Δ² + 4Δ³ + Δ⁴` when `0 ≤ x < Δ` and `0 ≤ y < δ`. -/
theorem eq14_real {x y Δ δ : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxΔ : x < Δ) (hyδ : y < δ) :
    8 * x ^ 2 + 8 * x * y + 4 * x * y ^ 2 + 4 * x ^ 3 + x ^ 4 <
      8 * Δ * δ + 4 * Δ * δ ^ 2 + 8 * Δ ^ 2 + 4 * Δ ^ 3 + Δ ^ 4 := by
  have hΔ0 : 0 < Δ := hx0.trans_lt hxΔ
  have e1 : x ^ 2 < Δ ^ 2 := pow_lt_pow_left₀ hxΔ hx0 two_ne_zero
  have e2 : x * y ≤ Δ * δ := mul_le_mul hxΔ.le hyδ.le hy0 hΔ0.le
  have e3 : x * y ^ 2 ≤ Δ * δ ^ 2 :=
    mul_le_mul hxΔ.le (pow_le_pow_left₀ hy0 hyδ.le 2) (by positivity) hΔ0.le
  have e4 : x ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ hx0 hxΔ.le 3
  have e5 : x ^ 4 ≤ Δ ^ 4 := pow_le_pow_left₀ hx0 hxΔ.le 4
  linarith

/-- **DN05 Lemma 1, Eq. (14).** -/
theorem lemma1 : Lemma1 := by
  intro d V W V' W' Δ δ hV hW hV' hW' hVV hWW hV1 hW1
  obtain ⟨a, rfl⟩ : ∃ a, V' = V + a := ⟨V' - V, by abel⟩
  obtain ⟨b, rfl⟩ : ∃ b, W' = W + b := ⟨W' - W, by abel⟩
  unfold opDist at hVV hWW hV1 hW1 ⊢
  have ha : ‖a‖ < Δ := by simpa using hVV
  have hb : ‖b‖ < Δ := by simpa using hWW
  have hv : ‖V - 1‖ < δ := by rw [norm_sub_rev]; exact hV1
  have hw : ‖W - 1‖ < δ := by rw [norm_sub_rev]; exact hW1
  obtain ⟨x, hax, hbx, hxΔ⟩ : ∃ x, ‖a‖ ≤ x ∧ ‖b‖ ≤ x ∧ x < Δ :=
    ⟨max ‖a‖ ‖b‖, le_max_left _ _, le_max_right _ _, max_lt ha hb⟩
  obtain ⟨y, hvy, hwy, hyδ⟩ : ∃ y, ‖V - 1‖ ≤ y ∧ ‖W - 1‖ ≤ y ∧ y < δ :=
    ⟨max ‖V - 1‖ ‖W - 1‖, le_max_left _ _, le_max_right _ _, max_lt hv hw⟩
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hax
  have hy0 : 0 ≤ y := (norm_nonneg _).trans hvy
  have hah : ‖aᴴ‖ ≤ x := by rw [l2_opNorm_conjTranspose]; exact hax
  have hbh : ‖bᴴ‖ ≤ x := by rw [l2_opNorm_conjTranspose]; exact hbx
  have nV := norm_le_one_of_unitary hV
  have nW := norm_le_one_of_unitary hW
  have nVh := norm_conjTranspose_le_one hV
  have nWh := norm_conjTranspose_le_one hW
  have A := first_order_V (W := W) hV hV' hax hwy
  have B := first_order_W (V := V) hW hW' hbx hvy
  rw [comm_expansion, norm_neg]
  have q1 : ‖a * b * Vᴴ * Wᴴ‖ ≤ x * x * 1 * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have q2 : ‖a * W * aᴴ * Wᴴ‖ ≤ x * 1 * x * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have q3 : ‖a * W * Vᴴ * bᴴ‖ ≤ x * 1 * 1 * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have q4 : ‖V * b * aᴴ * Wᴴ‖ ≤ 1 * x * x * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have q5 : ‖V * b * Vᴴ * bᴴ‖ ≤ 1 * x * 1 * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have q6 : ‖V * W * aᴴ * bᴴ‖ ≤ 1 * 1 * x * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have c1 : ‖a * b * aᴴ * Wᴴ‖ ≤ x * x * x * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have c2 : ‖a * b * Vᴴ * bᴴ‖ ≤ x * x * 1 * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have c3 : ‖a * W * aᴴ * bᴴ‖ ≤ x * 1 * x * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have c4 : ‖V * b * aᴴ * bᴴ‖ ≤ 1 * x * x * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have r1 : ‖a * b * aᴴ * bᴴ‖ ≤ x * x * x * x := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have sQ := norm_add6_le' (a * b * Vᴴ * Wᴴ) (a * W * aᴴ * Wᴴ) (a * W * Vᴴ * bᴴ)
    (V * b * aᴴ * Wᴴ) (V * b * Vᴴ * bᴴ) (V * W * aᴴ * bᴴ)
  have sC := norm_add4_le' (a * b * aᴴ * Wᴴ) (a * b * Vᴴ * bᴴ) (a * W * aᴴ * bᴴ)
    (V * b * aᴴ * bᴴ)
  have sAll := norm_add5_le' (a * W * Vᴴ * Wᴴ + V * W * aᴴ * Wᴴ)
    (V * b * Vᴴ * Wᴴ + V * W * Vᴴ * bᴴ)
    (a * b * Vᴴ * Wᴴ + a * W * aᴴ * Wᴴ + a * W * Vᴴ * bᴴ + V * b * aᴴ * Wᴴ +
      V * b * Vᴴ * bᴴ + V * W * aᴴ * bᴴ)
    (a * b * aᴴ * Wᴴ + a * b * Vᴴ * bᴴ + a * W * aᴴ * bᴴ + V * b * aᴴ * bᴴ)
    (a * b * aᴴ * bᴴ)
  have fin := eq14_real hx0 hy0 hxΔ hyδ
  linarith

end

end QCertBench.SK
