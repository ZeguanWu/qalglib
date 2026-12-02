import QCertBench.CASQLSP.Concrete

/-!
# CASQLSP: the zero-energy vectors of `H(0)` and `H(1)` (CAS22 (G3)–(G4), (121))

* At `φ = 0` (`f = 0`): `H̃|0⟩_{a₄}|1⟩_{a₁}|b'⟩ = 0` (`Htil_zero_kStart`).
* At `φ = π/2` (`f = 1`): `kEnd = |0⟩_{a₄}|0⟩_{a₁}|x̂⟩` with `x̂ = A⁻¹b'/‖A⁻¹b'‖` has `H̃ kEnd = 0`, and
  every zero-energy vector with `a₄ = 0` (`σ_z` on `a₄` fixes it) is a multiple of `kEnd`
  (`Htil_pi2_unique`): the non-solution vector `|1⟩_{a₄}|1⟩_{a₁}|b'⟩` (G4) has `a₄ = 1`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_one anc_mul)
open QCertBench.AA (act_mul_apply)
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

lemma act_Qb_k1 {b' : State n} (hb : ‖b'‖ = 1) : act (Qb (Pb b')) (tensor (ket ![1]) b') = 0 := by
  rw [Qb, act_sub_apply, act_one, act_anc_ket, act_Pb, QUBITIZATION.inner_self_eq_one hb, one_smul]
  simp [P1]

lemma act_Qb_k1' {b' : State n} (hb : ‖b'‖ = 1) (c : ℂ) :
    act (Qb (Pb b')) (c • tensor (ket ![1]) b') = 0 := by
  rw [map_smul, act_Qb_k1 hb, smul_zero]

/-- **`H(0)` annihilates `|0⟩_{a₄}|1⟩_{a₁}|b'⟩`.** -/
theorem Htil_zero_kStart (A : Op n) {b' : State n} (hb : ‖b'‖ = 1) :
    act (Htil 0 A (Pb b')) (kStart b') = 0 := by
  have h := act_Htil 0 A (Pb b') (tensor (ket ![1]) b') 0
  rw [tensor_zero_r, add_zero, map_zero, tensor_zero_r, zero_add] at h
  rw [kStart, h, act_mul_apply]
  have hA : act (Atil 0 A) (tensor (ket ![1]) b') = (-cs) • tensor (ket ![1]) b' := by
    have := act_Atil 0 A 0 b'
    rw [tensor_zero_r, zero_add] at this
    rw [this]
    simp [tensor_zero_r, tensor_neg_r]
  rw [hA, act_Qb_k1' hb, tensor_zero_r]

/-- `x̂ = A⁻¹b'/‖A⁻¹b'‖`. -/
def xhat (A : Op n) (b' : State n) : State n := ((‖act A⁻¹ b'‖ : ℂ))⁻¹ • act A⁻¹ b'

/-- `|0⟩_{a₄}|0⟩_{a₁}|x̂⟩`. -/
def kEnd (A : Op n) (b' : State n) : State (Sy n) := tensor (ket ![0]) (tensor (ket ![0]) (xhat A b'))

lemma norm_xhat {A : Op n} (hA : IsUnit A) {b' : State n} (hb : b' ≠ 0) : ‖xhat A b'‖ = 1 := by
  have h0 : act A⁻¹ b' ≠ 0 := QLSP.act_inv_ne_zero hA hb
  rw [xhat, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

lemma norm_kEnd {A : Op n} (hA : IsUnit A) {b' : State n} (hb : b' ≠ 0) : ‖kEnd A b'‖ = 1 := by
  rw [kEnd, norm_tensor, norm_tensor, norm_ket, norm_xhat hA hb, one_mul, one_mul]

lemma act_A_xhat {A : Op n} (hA : IsUnit A) (b' : State n) :
    act A (xhat A b') = ((‖act A⁻¹ b'‖ : ℂ))⁻¹ • b' := by
  rw [xhat, map_smul, QLSP.act_act_inv hA]

/-- **`H(1)` annihilates `kEnd`.** -/
theorem Htil_pi2_kEnd {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) :
    act (Htil (Real.pi / 2) A (Pb b')) (kEnd A b') = 0 := by
  have h := act_Htil (Real.pi / 2) A (Pb b') (tensor (ket ![0]) (xhat A b')) 0
  rw [tensor_zero_r, add_zero, map_zero, tensor_zero_r, zero_add] at h
  rw [kEnd, h, act_mul_apply]
  have hA' : act (Atil (Real.pi / 2) A) (tensor (ket ![0]) (xhat A b')) =
      (cs * ((‖act A⁻¹ b'‖ : ℂ))⁻¹) • tensor (ket ![1]) b' := by
    have := act_Atil (Real.pi / 2) A (xhat A b') 0
    rw [tensor_zero_r, add_zero] at this
    rw [this, act_A_xhat hA]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, tensor_smul_right, smul_smul, tensor_zero_r]
  rw [hA', act_Qb_k1' hb, tensor_zero_r]

/-- **Uniqueness**: a zero-energy vector of `H(1)` with `a₄ = 0` is a multiple of `kEnd`. -/
theorem Htil_pi2_unique {A : Op n} (hA : IsUnit A) {b' : State n} (hb : ‖b'‖ = 1) {v : State (Sy n)}
    (hv : act (Htil (Real.pi / 2) A (Pb b')) v = 0) (hZ : act (anc Zm 1) v = v) :
    ∃ c : ℂ, v = c • kEnd A b' := by
  have hcs : cs ≠ 0 := by
    simp only [cs, ne_eq, inv_eq_zero, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  obtain ⟨v0, hv0e⟩ : ∃ x, x = cmp 0 v := ⟨_, rfl⟩
  obtain ⟨v1, hv1e⟩ : ∃ x, x = cmp 1 v := ⟨_, rfl⟩
  have hsplit : v = tensor (ket ![0]) v0 + tensor (ket ![1]) v1 := by rw [hv0e, hv1e]; exact split_eq v
  -- the `a₄ = 1` part vanishes
  have hv1 : v1 = 0 := by
    have hz : act (anc Zm 1) v = tensor (ket ![0]) v0 - tensor (ket ![1]) v1 := by
      rw [hsplit, map_add, act_anc_ket, act_anc_ket]
      simp [Zm, act_one, sub_eq_add_neg]
    have h1 := congrArg (cmp 1) (hz.symm.trans hZ)
    rw [hsplit] at h1
    simp only [cmp_add, cmp_tensor, cmp_sub', show (1 : Fin 2) ≠ 0 by decide, if_false, if_true,
      zero_sub, zero_add] at h1
    have : (2 : ℂ) • v1 = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; rw [neg_add_cancel]
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [hv1, tensor_zero_r, add_zero] at hsplit
  -- `QÃ v₀ = 0`
  have hQ : act (Qb (Pb b')) (act (Atil (Real.pi / 2) A) v0) = 0 := by
    have h := act_Htil (Real.pi / 2) A (Pb b') v0 0
    rw [tensor_zero_r, add_zero, map_zero, tensor_zero_r, zero_add, ← hsplit, hv] at h
    have := congrArg (cmp 1) h
    simp only [cmp_tensor, if_true, cmp_zero'] at this
    rw [← act_mul_apply]; exact this.symm
  obtain ⟨u0, hu0e⟩ : ∃ x, x = cmp 0 v0 := ⟨_, rfl⟩
  obtain ⟨u1, hu1e⟩ : ∃ x, x = cmp 1 v0 := ⟨_, rfl⟩
  have hsplit0 : v0 = tensor (ket ![0]) u0 + tensor (ket ![1]) u1 := by
    rw [hu0e, hu1e]; exact split_eq v0
  have hAt : act (Atil (Real.pi / 2) A) v0 =
      cs • (tensor (ket ![0]) (act Aᴴ u1) + tensor (ket ![1]) (act A u0)) := by
    rw [hsplit0, act_Atil]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hlin : ∀ a c : State n, act (Qb (Pb b')) (tensor (ket ![0]) a + tensor (ket ![1]) c) =
      tensor (ket ![0]) a + tensor (ket ![1]) (c - act (Pb b') c) := by
    intro a c
    rw [Qb, act_sub_apply, act_one, map_add, map_add, act_anc_ket, act_anc_ket]
    simp [P1, tensor_sub_r]
    abel
  rw [hAt, map_smul, hlin] at hQ
  have hQ' := (smul_eq_zero.1 hQ).resolve_left hcs
  have c0 := congrArg (cmp 0) hQ'
  have c1 := congrArg (cmp 1) hQ'
  simp only [cmp_add, cmp_tensor, cmp_zero', show (1 : Fin 2) ≠ 0 by decide,
    show (0 : Fin 2) ≠ 1 by decide, if_false, if_true, add_zero, zero_add] at c0 c1
  have hu1 : u1 = 0 := by
    have hu : IsUnit Aᴴ := by rw [← star_eq_conjTranspose]; exact hA.star
    rw [← QLSP.act_inv_act hu u1, c0, map_zero]
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = ⟪b', act A u0⟫_ℂ := ⟨_, rfl⟩
  have hAu0 : act A u0 = cc • b' := by
    rw [act_Pb] at c1; rw [hcc]; exact sub_eq_zero.1 c1
  have hb0 : b' ≠ 0 := by intro h0; rw [h0, norm_zero] at hb; exact zero_ne_one hb
  have hne : (‖act A⁻¹ b'‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.2 (QLSP.act_inv_ne_zero hA hb0))
  have hu0 : u0 = (cc * (‖act A⁻¹ b'‖ : ℂ)) • xhat A b' := by
    calc u0 = act A⁻¹ (act A u0) := (QLSP.act_inv_act hA u0).symm
      _ = cc • act A⁻¹ b' := by rw [hAu0, map_smul]
      _ = _ := by rw [xhat, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  refine ⟨cc * (‖act A⁻¹ b'‖ : ℂ), ?_⟩
  rw [hsplit, hsplit0, hu1, tensor_zero_r, add_zero, hu0, kEnd, tensor_smul_right, tensor_smul_right]

end

end QCertBench.CASQLSP
