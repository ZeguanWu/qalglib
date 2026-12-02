import QCertBench.ZZPATTERN.Ops

/-!
# ZZPATTERN: the source's steps, for any gate cluster

The steps of LQRSS22 SM §I.A–B, stated once for a gate cluster with `k` outputs, a central qubit `c`
and the `Z`-string `zstr` on the outputs (`zz` for Fig. S1(a), `zzz` for Fig. S1(b)):

* **(S12), (S21)** (`combined_step`): from `Z_c Z_out |G_proj⟩ = P|G_proj⟩` ((S9), (S16)) and
  `X_b X_c X_{o} |G_proj⟩ = Q|G_proj⟩` ((S10), (S17), (S18)). `R_z^{c}(φ) X_c R_z^{c}(−φ) = X_c e^{iφZ_c}` and
  `R(−Pφ) X_o R(Pφ) = X_o R(2Pφ)`, and `e^{iφZ_c} R(2Pφ)` fixes `|G_proj⟩` because `Z_out = P Z_c` on it.
* **(S13), (S22)** (`second_X`, `second_Z`): the central projector absorbs
  `R_z(φ) X R_z(−φ) = r⃗(φ)·σ⃗` with the sign `(−1)^{s_c}`; the `Z` rows pass through.
* **MBS-9** (`central_ne_zero`): `Z_c Z_out` fixes `|G_proj⟩` up to a sign and maps one central outcome's
  projector to the other's, so neither central branch of a nonzero `|G_proj⟩` vanishes.
* **RBB03 Eq. (82)** for `U = A U_swap` (`corrX_eq`, `corrZ_eq`): the correlation operators are the
  printed operators of (S13), (S22).
* **Switching `U_g` and `U_Σ`** (`rot_mul_zx`): a `Z`-string rotation passes a byproduct
  `⊗ Z^{e_i} X^{f_i}` with its angle multiplied by `∏ (−1)^{f_i}`.
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.LOCALCOMP

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-! ## Two small vector identities -/

lemma vact_sub_apply (U U' : VOp V) (v : VState V) : vact (U - U') v = vact U v - vact U' v := by
  rw [sub_eq_add_neg, vact_add, ← neg_one_smul ℂ U', vact_smul]
  simp [sub_eq_add_neg]

lemma flip_step (W Q Q' : VOp V) (v : VState V) (P : ℂ) (hW : W * Q * W = Q')
    (h9 : vact W v = P • v) : vact Q' v = P • vact W (vact Q v) := by
  rw [← hW, vact_mul_apply, vact_mul_apply, h9, map_smul, map_smul]

omit [Fintype V] [DecidableEq V] in
lemma cos_sin_identity (φ : ℝ) (v w : VState V) :
    (Real.cos φ : ℂ) • ((Real.cos φ : ℂ) • v - (Complex.I * Real.sin φ) • w) +
        (Complex.I * Real.sin φ) • ((Real.cos φ : ℂ) • w - (Complex.I * Real.sin φ) • v) = v := by
  have h' : ((Real.cos φ : ℂ)) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hcs : (Real.cos φ : ℂ) * Real.cos φ - (Complex.I * Real.sin φ) * (Complex.I * Real.sin φ) = 1 := by
    linear_combination h' - (Real.sin φ : ℂ) ^ 2 * Complex.I_mul_I
  rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm (Complex.I * (Real.sin φ : ℂ)) (Real.cos φ : ℂ), sub_add_sub_cancel, ← sub_smul, hcs,
    one_smul]

/-! ## (S12), (S21) -/

/-- **(S12), (S21)**: "combining" the `Z` equation (S9) / (S16) with an `X` equation (S10) / (S17) /
(S18), for every angle `φ`. -/
theorem combined_step (g : GateCluster V k) (zstr : PauliIndex k) (c b : V) (j : Fin k)
    (hac : anticommCount zstr (str1 j 1) = 1) (hco : ∀ i, g.out i ≠ c)
    (P : ℝ) (hP : P = 1 ∨ P = -1) (v : VState V) (q : Fin 2)
    (h9 : vact (zAt c * place g.out (pauliString zstr)) v = (P : ℂ) • v)
    (h10 : vact (xAt b * xAt c * xAt (g.out j)) v = sgn q • v) (φ : ℝ) :
    vact (xAt b * rzAt c φ * xAt c * rzAt c (-φ) * place g.out (pauliRot zstr (-(P * φ))) *
      xAt (g.out j) * place g.out (pauliRot zstr (P * φ))) v = sgn q • v := by
  have e1 : rzAt c φ * xAt c * rzAt c (-φ) = xAt c * onSite c (expPauli φ 3) := by
    rw [rzAt, rzAt, xAt, ← onSite_mul, ← onSite_mul, rz_conj_X', onSite_mul]
  have e2 := place_rot_conj_X g.out zstr j hac (P * φ)
  have e3 : onSite c (expPauli φ 3) * xAt (g.out j) = xAt (g.out j) * onSite c (expPauli φ 3) :=
    (onSite_commute (hco j).symm _ _).eq
  have hO : xAt b * rzAt c φ * xAt c * rzAt c (-φ) * place g.out (pauliRot zstr (-(P * φ))) *
      xAt (g.out j) * place g.out (pauliRot zstr (P * φ)) =
      (xAt b * xAt c * xAt (g.out j)) *
        (onSite c (expPauli φ 3) * place g.out (pauliRot zstr (2 * (P * φ)))) := by
    calc _ = xAt b * (rzAt c φ * xAt c * rzAt c (-φ)) *
          (place g.out (pauliRot zstr (-(P * φ))) * xAt (g.out j) *
            place g.out (pauliRot zstr (P * φ))) := by simp only [mul_assoc]
      _ = xAt b * (xAt c * onSite c (expPauli φ 3)) *
          (xAt (g.out j) * place g.out (pauliRot zstr (2 * (P * φ)))) := by rw [e1, e2]
      _ = xAt b * xAt c * (onSite c (expPauli φ 3) * xAt (g.out j)) *
          place g.out (pauliRot zstr (2 * (P * φ))) := by simp only [mul_assoc]
      _ = xAt b * xAt c * (xAt (g.out j) * onSite c (expPauli φ 3)) *
          place g.out (pauliRot zstr (2 * (P * φ))) := by rw [e3]
      _ = _ := by simp only [mul_assoc]
  have hw : vact (place g.out (pauliString zstr)) v = (P : ℂ) • vact (zAt c) v := by
    have h := congrArg (vact (zAt c)) h9
    rwa [← vact_mul_apply, ← mul_assoc, zAt_mul_self, one_mul, map_smul] at h
  have hM : vact (place g.out (pauliRot zstr (2 * (P * φ)))) v =
      (Real.cos φ : ℂ) • v - (Complex.I * Real.sin φ) • vact (zAt c) v := by
    rw [place_rot_closed, show 2 * (P * φ) / 2 = P * φ by ring, vact_sub_apply, vact_smul_apply,
      vact_smul_apply, vact_one_apply, hw, smul_smul]
    rcases hP with rfl | rfl
    · simp
    · simp [Real.cos_neg, Real.sin_neg]
  have hR : vact (onSite c (expPauli φ 3) * place g.out (pauliRot zstr (2 * (P * φ)))) v = v := by
    rw [vact_mul_apply, hM, onSite_expPauli_three, vact_add, _root_.add_apply,
      vact_smul_apply, vact_smul_apply, vact_one_apply, map_sub, map_smul, map_smul,
      ← vact_mul_apply (zAt c) (zAt c), zAt_mul_self, vact_one_apply]
    exact cos_sin_identity φ v (vact (zAt c) v)
  rw [hO, vact_mul_apply, hR, h10]

/-! ## (S13), (S22) -/

/-- **The `X` rows of (S13), (S22)**: from (S12) / (S21), after the central projector. -/
theorem second_X (g : GateCluster V k) (c b : V) (j : Fin k) (hbc : b ≠ c) (hco : ∀ i, g.out i ≠ c)
    (A1 A2 : Op k) (v : VState V) (q t : Fin 2) (φ : ℝ)
    (h12 : vact (xAt b * rzAt c φ * xAt c * rzAt c (-φ) * place g.out A1 * xAt (g.out j) *
      place g.out A2) v = sgn q • v) :
    vact (xAt b * place g.out A1 * xAt (g.out j) * place g.out A2)
        (vact (onSite c (blochProj (xyDir φ) t)) v) =
      sgn (t + q) • vact (onSite c (blochProj (xyDir φ) t)) v := by
  have eB : rzAt c φ * xAt c * rzAt c (-φ) = onSite c (blochOp (xyDir φ)) := by
    rw [rzAt, rzAt, xAt, ← onSite_mul, ← onSite_mul, rz_conj_X]
  have hcb : Commute (onSite c (blochOp (xyDir φ))) (xAt b) := onSite_commute hbc.symm _ _
  have hO : xAt b * rzAt c φ * xAt c * rzAt c (-φ) * place g.out A1 * xAt (g.out j) *
      place g.out A2 =
      onSite c (blochOp (xyDir φ)) * (xAt b * place g.out A1 * xAt (g.out j) * place g.out A2) := by
    calc _ = xAt b * (rzAt c φ * xAt c * rzAt c (-φ)) *
          (place g.out A1 * xAt (g.out j) * place g.out A2) := by simp only [mul_assoc]
      _ = (xAt b * onSite c (blochOp (xyDir φ))) *
          (place g.out A1 * xAt (g.out j) * place g.out A2) := by rw [eB]
      _ = (onSite c (blochOp (xyDir φ)) * xAt b) *
          (place g.out A1 * xAt (g.out j) * place g.out A2) := by rw [hcb.eq]
      _ = _ := by simp only [mul_assoc]
  have hOv : vact (xAt b * place g.out A1 * xAt (g.out j) * place g.out A2) v =
      sgn q • vact (onSite c (blochOp (xyDir φ))) v := by
    have h := congrArg (vact (onSite c (blochOp (xyDir φ)))) h12
    rwa [hO, ← vact_mul_apply, ← mul_assoc, onSite_blochOp_sq, one_mul, map_smul] at h
  have hPi : Commute (onSite c (blochProj (xyDir φ) t))
      (xAt b * place g.out A1 * xAt (g.out j) * place g.out A2) :=
    (((onSite_commute hbc.symm _ _).mul_right (commute_onSite_place c g.out hco _ _)).mul_right
      (onSite_commute (hco j).symm _ _)).mul_right (commute_onSite_place c g.out hco _ _)
  rw [vact_comm_apply hPi.symm, hOv, map_smul, ← vact_mul_apply, ← onSite_mul,
    blochProj_mul_blochOp _ _ (blochOp_xyDir_sq φ), onSite_smul, vact_smul_apply, smul_smul, sgn_add,
    mul_comm]
  rfl

/-- **The `Z` rows of (S13), (S22)**: the `Z` equations (S11), (S19), (S20) pass through the rotation
and the central projector. -/
theorem second_Z (g : GateCluster V k) (c b : V) (j : Fin k) (hbc : b ≠ c) (hco : ∀ i, g.out i ≠ c)
    (A1 A2 : Op k) (hA : A1 * onSite j pauliZMat * A2 = onSite j pauliZMat) (v : VState V)
    (q t : Fin 2) (φ : ℝ) (h11 : vact (zAt b * zAt (g.out j)) v = sgn q • v) :
    vact (zAt b * place g.out A1 * zAt (g.out j) * place g.out A2)
        (vact (onSite c (blochProj (xyDir φ) t)) v) =
      sgn q • vact (onSite c (blochProj (xyDir φ) t)) v := by
  have e : place g.out A1 * zAt (g.out j) * place g.out A2 = zAt (g.out j) := by
    rw [zAt, ← place_onSite, ← place_mul, ← place_mul, hA]
  have hO : zAt b * place g.out A1 * zAt (g.out j) * place g.out A2 = zAt b * zAt (g.out j) := by
    calc _ = zAt b * (place g.out A1 * zAt (g.out j) * place g.out A2) := by simp only [mul_assoc]
      _ = _ := by rw [e]
  have hPi : Commute (onSite c (blochProj (xyDir φ) t)) (zAt b * zAt (g.out j)) :=
    (onSite_commute hbc.symm _ _).mul_right (onSite_commute (hco j).symm _ _)
  rw [hO, vact_comm_apply hPi.symm, h11, map_smul]

/-! ## MBS-9: the central branch is never empty -/

/-- **MBS-9 for the central measurement**: if `|G_proj⟩ ≠ 0` satisfies the `Z` equation (S9) / (S16),
both outcomes of the central measurement in `𝓑(φ)` leave a nonzero vector. -/
theorem central_ne_zero (g : GateCluster V k) (zstr : PauliIndex k) (c : V) (hco : ∀ i, g.out i ≠ c)
    (P : ℂ) (v : VState V) (hv : v ≠ 0)
    (h9 : vact (zAt c * place g.out (pauliString zstr)) v = P • v) (φ : ℝ) (t : Fin 2) :
    vact (onSite c (blochProj (xyDir φ) t)) v ≠ 0 := by
  have hW : ∀ u : Fin 2, zAt c * place g.out (pauliString zstr) * onSite c (blochProj (xyDir φ) u) *
      (zAt c * place g.out (pauliString zstr)) = onSite c (blochProj (xyDir φ) (u + 1)) := by
    intro u
    have hc1 : Commute (place g.out (pauliString zstr)) (onSite c (blochProj (xyDir φ) u)) :=
      (commute_onSite_place c g.out hco _ _).symm
    have hc2 : Commute (place g.out (pauliString zstr)) (zAt c) :=
      (commute_onSite_place c g.out hco _ _).symm
    calc _ = zAt c * (place g.out (pauliString zstr) * onSite c (blochProj (xyDir φ) u)) * zAt c *
          place g.out (pauliString zstr) := by simp only [mul_assoc]
      _ = zAt c * (onSite c (blochProj (xyDir φ) u) * place g.out (pauliString zstr)) * zAt c *
          place g.out (pauliString zstr) := by rw [hc1.eq]
      _ = zAt c * onSite c (blochProj (xyDir φ) u) * (place g.out (pauliString zstr) * zAt c) *
          place g.out (pauliString zstr) := by simp only [mul_assoc]
      _ = zAt c * onSite c (blochProj (xyDir φ) u) * (zAt c * place g.out (pauliString zstr)) *
          place g.out (pauliString zstr) := by rw [hc2.eq]
      _ = (zAt c * onSite c (blochProj (xyDir φ) u) * zAt c) *
          (place g.out (pauliString zstr) * place g.out (pauliString zstr)) := by
          simp only [mul_assoc]
      _ = _ := by
          rw [place_pauliString_sq, mul_one, zAt, ← onSite_mul, ← onSite_mul, Z_blochProj_Z]
  intro h0
  have h1 : vact (onSite c (blochProj (xyDir φ) (t + 1))) v = 0 := by
    rw [flip_step _ _ _ v P (hW t) h9, h0, map_zero, smul_zero]
  apply hv
  calc v = vact (onSite c (blochProj (xyDir φ) t + blochProj (xyDir φ) (t + 1))) v := by
        rw [blochProj_add_flip, onSite_one, vact_one_apply]
    _ = 0 := by rw [onSite_add, vact_add, _root_.add_apply, h0, h1, add_zero]

/-! ## RBB03 Eq. (82) for `U = A U_swap` -/

lemma corrX_eq (g : GateCluster V k) (A S : Op k) (i j : Fin k)
    (hS : S * onSite i pauliXMat * Sᴴ = onSite j pauliXMat) :
    corrX g (A * S) i = xAt (g.inp i) * place g.out A * xAt (g.out j) * place g.out Aᴴ := by
  rw [corrX, conjTranspose_mul, show A * S * onSite i pauliXMat * (Sᴴ * Aᴴ) =
    A * (S * onSite i pauliXMat * Sᴴ) * Aᴴ by simp only [mul_assoc], hS, place_mul, place_mul,
    place_onSite]
  simp only [xAt, mul_assoc]

lemma corrZ_eq (g : GateCluster V k) (A S : Op k) (i j : Fin k)
    (hS : S * onSite i pauliZMat * Sᴴ = onSite j pauliZMat) :
    corrZ g (A * S) i = zAt (g.inp i) * place g.out A * zAt (g.out j) * place g.out Aᴴ := by
  rw [corrZ, conjTranspose_mul, show A * S * onSite i pauliZMat * (Sᴴ * Aᴴ) =
    A * (S * onSite i pauliZMat * Sᴴ) * Aᴴ by simp only [mul_assoc], hS, place_mul, place_mul,
    place_onSite]
  simp only [zAt, mul_assoc]

/-! ## Switching `U_g` and `U_Σ` -/

/-- The byproduct form `⊗_i Z^{e_i} X^{f_i}` of RBB03 Eq. (84). -/
def zxProd (e f : Fin k → Fin 2) : Op k :=
  siteProd fun i => pauliZMat ^ (e i : ℕ) * pauliXMat ^ (f i : ℕ)

lemma Z_mul_zx (e f : Fin 2) :
    pauliZMat * (pauliZMat ^ (e : ℕ) * pauliXMat ^ (f : ℕ)) =
      sgn f • (pauliZMat ^ (e : ℕ) * pauliXMat ^ (f : ℕ) * pauliZMat) := by
  fin_cases e <;> fin_cases f <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sgn, pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma zstring_mul_zx (zstr : PauliIndex k) (hz : ∀ i, zstr i = 3) (e f : Fin k → Fin 2) :
    pauliString zstr * zxProd e f = (∏ i, sgn (f i)) • (zxProd e f * pauliString zstr) := by
  rw [← vPauli_fin, vPauli, zxProd, siteProd_mul, siteProd_mul, ← siteProd_smul_factor]
  refine siteProd_congr fun i => ?_
  rw [hz i, pauliMat_three, Z_mul_zx]

lemma prod_neg_one_cases (f : Fin k → Fin 2) :
    (∏ i, (-1 : ℝ) ^ (f i : ℕ)) = 1 ∨ (∏ i, (-1 : ℝ) ^ (f i : ℕ)) = -1 := by
  rw [Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_eq_or ℝ _

/-- **`Z`-string rotations pass a byproduct**: `R(a) (⊗ Z^e X^f) = (⊗ Z^e X^f) R(ε a)`,
`ε = ∏ (−1)^{f_i}`. -/
theorem rot_mul_zx (zstr : PauliIndex k) (hz : ∀ i, zstr i = 3) (e f : Fin k → Fin 2) (a : ℝ) :
    pauliRot zstr a * zxProd e f = zxProd e f * pauliRot zstr ((∏ i, (-1 : ℝ) ^ (f i : ℕ)) * a) := by
  have hε : ((∏ i, (-1 : ℝ) ^ (f i : ℕ) : ℝ) : ℂ) = ∏ i, sgn (f i) := by
    push_cast
    rfl
  rw [pauliRot_closedForm, pauliRot_closedForm, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    zstring_mul_zx zstr hz, smul_smul, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← hε]
  rcases prod_neg_one_cases f with h | h
  · rw [h]
    simp
  · rw [h]
    simp [neg_div]

end

end QCertBench.ZZPATTERN
