import QCertBench.KITAEVMBQC.Algebra

/-!
# KITAEVMBQC: the byproduct algebra of one step

The operator that the concatenated parts of Fig. S3(a) realize, after the incoming byproduct, is
`U'_Σ U_g` up to a nonzero factor (`core_gen`, for any Euler angles of the legs, `LegAngles`).
The exponents are free bits here: the incoming byproduct `(z_q, x_q)`, the first legs'
byproducts `(p_q, q_q)`, the `R_zz` pattern's byproduct `(g_{wz}, g_{wx})` on its output wire `w`,
and the second legs' byproducts `(r_q, t_q)`. The legs use the Euler angles adapted to the byproduct
before them (`euler_pz`), the `R_zz` pattern the angle adapted to the `X` exponents before it
(`rzz_pp`); this is the computation behind (S37)–(S45).
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.ZZPATTERN

noncomputable section

/-- The first leg's rotation `U⁺ = R_x(2gφ + γ) R_z(β) R_x(α)`. -/
abbrev eulP (φ g : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat αE βE (2 * g * φ + γE)

/-- The second leg's rotation `U⁻ = R_x(−α) R_z(−β) R_x(−γ)`. -/
abbrev eulM : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (-γE) (-βE) (-αE)

/-- `U_g` in the form (S32): `(U⁻ ⊗ U⁻) R_zz(−2φ) (U⁺ ⊗ U⁺)`. -/
abbrev ug (φ g : ℝ) : Op 2 :=
  pp eulM eulM * rzz (-2 * φ) * pp (eulP φ g) (eulP φ g)

lemma trotterStep_two' (w μ t : ℝ) (M : ℕ) : trotterStep 2 w μ t M = ug (phiM w t M) (gMu w μ) :=
  trotterStep_two w μ t M

/-! ## Legs with any Euler angles

For reuse (item ANGLEERROR adds errors to the leg angles), the step is proved for any Euler angles of
the legs, per logical qubit; the Kitaev chain's are `kitaevLegs`. -/

/-- **The Euler angles of the legs**, per logical qubit `q`: the first leg realizes
`R_x(a3) R_z(a2) R_x(a1)` (`eulerMat (a1 q) (a2 q) (a3 q)`), the second `R_x(−b1) R_z(−b2) R_x(−b3)`
(`eulerMat (−b3 q) (−b2 q) (−b1 q)`). -/
structure LegAngles where
  /-- First leg, the angle of its first rotation. -/
  a1 : Fin 2 → ℝ
  /-- First leg, the angle of its middle rotation. -/
  a2 : Fin 2 → ℝ
  /-- First leg, the angle of its last rotation. -/
  a3 : Fin 2 → ℝ
  /-- Second leg, minus the angle of its last rotation. -/
  b1 : Fin 2 → ℝ
  /-- Second leg, minus the angle of its middle rotation. -/
  b2 : Fin 2 → ℝ
  /-- Second leg, minus the angle of its first rotation. -/
  b3 : Fin 2 → ℝ

/-- The Kitaev chain's legs (S32): `a = (α, β, 2gφ + γ)` and `(b3, b2, b1) = (γ, β, α)`. -/
def kitaevLegs (φ g : ℝ) : LegAngles :=
  ⟨fun _ => αE, fun _ => βE, fun _ => 2 * g * φ + γE, fun _ => αE, fun _ => βE, fun _ => γE⟩

/-- The first leg of qubit `q`. -/
abbrev legP (L : LegAngles) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (L.a1 q) (L.a2 q) (L.a3 q)

/-- The second leg of qubit `q`. -/
abbrev legM (L : LegAngles) (q : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (-L.b3 q) (-L.b2 q) (-L.b1 q)

/-- The first leg of qubit `q` adapted to the byproduct `Z^z X^x` before it. -/
abbrev legPa (L : LegAngles) (q z x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (psign z * L.a1 q) (psign x * L.a2 q) (psign z * L.a3 q)

/-- The second leg of qubit `q` adapted to the byproduct `Z^z X^x` before it. -/
abbrev legMa (L : LegAngles) (q z x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  eulerMat (psign z * -L.b3 q) (psign x * -L.b2 q) (psign z * -L.b1 q)

/-- The step's operator with legs `L`:
`(⊗_q R_x(−b1) R_z(−b2) R_x(−b3)) R_zz(−2φ) (⊗_q R_x(a3) R_z(a2) R_x(a1))`. -/
abbrev ugL (φ : ℝ) (L : LegAngles) : Op 2 :=
  pp (legM L 0) (legM L 1) * rzz (-2 * φ) * pp (legP L 0) (legP L 1)

lemma ug_eq_ugL (φ g : ℝ) : ug φ g = ugL φ (kitaevLegs φ g) :=
  rfl

lemma swap_pp_tail (A B : Matrix (Fin 2) (Fin 2) ℂ) (T : Op 2) :
    swapMat * (pp A B * T) = pp B A * (swapMat * T) := by
  rw [← Matrix.mul_assoc, swap_pp, Matrix.mul_assoc]

/-- **The first legs after the incoming byproduct.** -/
lemma legs1_step (L : LegAngles) (z₀ x₀ z₁ x₁ p₀ q₀ p₁ q₁ : Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧
      pp (pz p₀ q₀ * legPa L 0 z₀ x₀) (pz p₁ q₁ * legPa L 1 z₁ x₁) * pp (pz z₀ x₀) (pz z₁ x₁) =
        c • pp (pz (p₀ + z₀) (q₀ + x₀) * legP L 0) (pz (p₁ + z₁) (q₁ + x₁) * legP L 1) := by
  refine ⟨(-1 : ℂ) ^ ((q₀ : ℕ) * (z₀ : ℕ)) * (-1 : ℂ) ^ ((q₁ : ℕ) * (z₁ : ℕ)),
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [pp_mul, Matrix.mul_assoc (pz p₀ q₀), euler_pz, Matrix.mul_assoc (pz p₁ q₁), euler_pz,
    ← Matrix.mul_assoc (pz p₀ q₀), pz_mul, ← Matrix.mul_assoc (pz p₁ q₁), pz_mul, smul_mul_assoc,
    smul_mul_assoc, pp_smul_left, pp_smul_right, smul_smul]

/-- **`R_zz` after the first legs**: its adapted angle undoes the sign of the `X` exponents. -/
lemma rzz_step (φ : ℝ) (E₀ E₁ : Matrix (Fin 2) (Fin 2) ℂ) (a₀ b₀ a₁ b₁ : Fin 2) (T : Op 2) :
    rzz (psign (b₀ + b₁) * (-2 * φ)) * (pp (pz a₁ b₁ * E₁) (pz a₀ b₀ * E₀) * T) =
      pp (pz a₁ b₁) (pz a₀ b₀) * (rzz (-2 * φ) * (pp E₁ E₀ * T)) := by
  rw [← pp_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rzz_pp, ← mul_assoc, add_comm b₁ b₀,
    psign_mul_self, one_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The `R_zz` pattern's byproduct** joins the first legs' byproducts. -/
lemma gad_byp_step (g0z g0x g1z g1x a₀ b₀ a₁ b₁ : Fin 2) (T : Op 2) :
    ∃ c : ℂ, c ≠ 0 ∧
      pp (pz g0z g0x) (pz g1z g1x) * (pp (pz a₁ b₁) (pz a₀ b₀) * T) =
        c • (pp (pz (g0z + a₁) (g0x + b₁)) (pz (g1z + a₀) (g1x + b₀)) * T) := by
  refine ⟨(-1 : ℂ) ^ ((g0x : ℕ) * (a₁ : ℕ)) * (-1 : ℂ) ^ ((g1x : ℕ) * (a₀ : ℕ)),
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [← Matrix.mul_assoc, pp_mul, pz_mul, pz_mul, pp_smul_left, pp_smul_right, smul_smul,
    smul_mul_assoc]

/-- **The second legs after the byproduct of the `R_zz` pattern.** -/
lemma legs2_step (L : LegAngles) (r₀ t₀ r₁ t₁ A₀ B₀ A₁ B₁ : Fin 2) (T : Op 2) :
    ∃ c : ℂ, c ≠ 0 ∧
      pp (pz r₁ t₁ * legMa L 1 A₁ B₁) (pz r₀ t₀ * legMa L 0 A₀ B₀) * (pp (pz A₁ B₁) (pz A₀ B₀) * T) =
        c • (pp (pz (r₁ + A₁) (t₁ + B₁) * legM L 1) (pz (r₀ + A₀) (t₀ + B₀) * legM L 0) * T) := by
  refine ⟨(-1 : ℂ) ^ ((t₁ : ℕ) * (A₁ : ℕ)) * (-1 : ℂ) ^ ((t₀ : ℕ) * (A₀ : ℕ)),
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [← Matrix.mul_assoc, pp_mul, Matrix.mul_assoc (pz r₁ t₁), euler_pz, Matrix.mul_assoc (pz r₀ t₀),
    euler_pz, ← Matrix.mul_assoc (pz r₁ t₁), pz_mul, ← Matrix.mul_assoc (pz r₀ t₀), pz_mul,
    smul_mul_assoc, smul_mul_assoc, pp_smul_left, pp_smul_right, smul_smul, smul_mul_assoc]

/-- **The last SWAP** relabels the outputs and leaves the step's operator. -/
lemma final_step (φ : ℝ) (L : LegAngles) (o₀ o₀' o₁ o₁' : Fin 2) :
    swapMat * (pp (pz o₁ o₁' * legM L 1) (pz o₀ o₀' * legM L 0) *
      (rzz (-2 * φ) * (pp (legP L 1) (legP L 0) * swapMat))) =
        pp (pz o₀ o₀') (pz o₁ o₁') * ugL φ L := by
  rw [swap_pp_tail, ← Matrix.mul_assoc swapMat, swap_rzz, Matrix.mul_assoc, swap_pp_tail,
    swapMat_mul_self, Matrix.mul_one, ← pp_mul, ugL]
  simp only [Matrix.mul_assoc]

/-- **One step's operator** (the computation behind (S37)–(S45)), for any leg angles `L`: the
concatenated parts, after the incoming byproduct `Z^{z_q} X^{x_q}`, give `U'_Σ U` up to a nonzero factor,
`U = ugL φ L`, with the outgoing exponents the sums of the byproducts met by each qubit. Qubit `1` runs
on row `1`, then (after the swap) on row `3`; qubit `2` the other way. -/
lemma core_gen (φ : ℝ) (L : LegAngles)
    (z₀ x₀ z₁ x₁ p₀ q₀ p₁ q₁ g0z g0x g1z g1x r₀ t₀ r₁ t₁ : Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧
      swapMat * (pp (pz r₁ t₁ * legMa L 1 (g0z + (p₁ + z₁)) (g0x + (q₁ + x₁)))
          (pz r₀ t₀ * legMa L 0 (g1z + (p₀ + z₀)) (g1x + (q₀ + x₀))) *
        (pp (pz g0z g0x) (pz g1z g1x) * rzz (psign ((q₀ + x₀) + (q₁ + x₁)) * (-2 * φ)) * swapMat *
          pp (pz p₀ q₀ * legPa L 0 z₀ x₀) (pz p₁ q₁ * legPa L 1 z₁ x₁))) *
        pp (pz z₀ x₀) (pz z₁ x₁) =
      c • (pp (pz (r₀ + (g1z + (p₀ + z₀))) (t₀ + (g1x + (q₀ + x₀))))
          (pz (r₁ + (g0z + (p₁ + z₁))) (t₁ + (g0x + (q₁ + x₁)))) * ugL φ L) := by
  obtain ⟨c₁, hc₁, h1⟩ := legs1_step L z₀ x₀ z₁ x₁ p₀ q₀ p₁ q₁
  obtain ⟨c₂, hc₂, h2⟩ := gad_byp_step g0z g0x g1z g1x (p₀ + z₀) (q₀ + x₀) (p₁ + z₁) (q₁ + x₁)
    (rzz (-2 * φ) * (pp (legP L 1) (legP L 0) * swapMat))
  obtain ⟨c₃, hc₃, h3⟩ := legs2_step L r₀ t₀ r₁ t₁ (g1z + (p₀ + z₀)) (g1x + (q₀ + x₀))
    (g0z + (p₁ + z₁)) (g0x + (q₁ + x₁)) (rzz (-2 * φ) * (pp (legP L 1) (legP L 0) * swapMat))
  refine ⟨c₁ * c₂ * c₃, mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃, ?_⟩
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    swap_pp, rzz_step, h2, Matrix.mul_smul, Matrix.mul_smul, h3,
    Matrix.mul_smul, final_step, smul_smul, smul_smul]
  simp only [ugL, Matrix.mul_assoc]

end

end QCertBench.KITAEVMBQC
