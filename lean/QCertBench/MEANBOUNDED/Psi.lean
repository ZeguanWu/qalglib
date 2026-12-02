import QCertBench.MEANBOUNDED.Rotation

/-!
# MEANBOUNDED: Montanaro's `|ψ⟩` (`Correspondence`, `PsiState`)

* `act_st`: an operator known on the basis states `|ℓ⟩|z⟩|v⟩|u⟩|y⟩` on the product states `|ℓ⟩ γ |v⟩|u⟩ τ`.
* `stage_P`, `stage_Y`, `stage_rot`, `stage_Yinv`: the four steps of `prepProg`.
* `eval_prepProg`, `eval_unprepProg`: the operators of `𝒜′` and `𝒜′⁻¹`.
* `psiState : PsiState` and `correspondence : Correspondence`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix

noncomputable section

variable {a g b c : ℕ}

/-! ## Linear extension from basis states -/

lemma st_add_rot (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c) (τ τ' : State 1) :
    st ℓ γ v u (τ + τ') = st ℓ γ v u τ + st ℓ γ v u τ' := by
  simp only [st, tensor_add_right']

/-- An operator that maps each `|ℓ⟩|z⟩|v⟩|u⟩|y⟩` to `|ℓ⟩|z⟩|v′⟩|u′⟩ B|y⟩` maps `|ℓ⟩ γ |v⟩|u⟩ τ` to
`|ℓ⟩ γ |v′⟩|u′⟩ Bτ`. -/
lemma act_st (A : Op (width a g b c)) (B : Op 1) (ℓ : Qubits a) (v v' : Qubits b) (u u' : Qubits c)
    (h : ∀ (z : Qubits g) (y : Qubits 1),
      act A (st ℓ (ket z) v u (ket y)) = st ℓ (ket z) v' u' (act B (ket y)))
    (γ : State g) (τ : State 1) : act A (st ℓ γ v u τ) = st ℓ γ v' u' (act B τ) := by
  conv_lhs => rw [QFT.eq_sum_ket γ, QFT.eq_sum_ket τ]
  conv_rhs => rw [QFT.eq_sum_ket γ, QFT.eq_sum_ket τ]
  simp only [st_sum_garb, st_smul_garb, st_sum_rot, st_smul_rot, map_sum, map_smul, h]

/-! ## The four steps of `𝒜′` -/

lemma ket_zero_width (a g b c : ℕ) :
    (ket 0 : State (width a g b c)) =
      tensor (ket (0 : Qubits (a + g))) (ket (0 : Qubits ((b + c) + 1))) := by
  rw [tensor_ket, append_zero']

lemma ket_zero_rest (b c : ℕ) :
    ket (0 : Qubits ((b + c) + 1)) = tensor (ket (Fin.append (0 : Qubits b) (0 : Qubits c))) (ket ![0]) := by
  rw [tensor_ket, append_zero', vec_zero, append_zero']

/-- `P` on the code register: `|0⟩ ↦ ∑_ℓ √p(ℓ) |ℓ⟩|garb_ℓ⟩|0⟩|0⟩|0⟩`. -/
theorem stage_P {P : Op (a + g)} {p : Qubits a → ℝ} {garb : Qubits a → State g}
    (hP : SynthWith a g P p garb) :
    act (embed (codeW a g b c) P) (ket 0) =
      ∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • st ℓ (garb ℓ) 0 0 (ket ![0]) := by
  rw [ket_zero_width, codeW, act_embed_castAdd', hP.2.2.2.2, tensor_sum_left]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [tensor_smul_left, st, ket_zero_rest]

lemma ket_append_zero (ℓ : Qubits a) (v : Qubits b) :
    ket (Fin.append ℓ (Fin.append v (0 : Qubits c))) = tensor (ket ℓ) (tensor (ket v) (ket 0)) := by
  rw [tensor_ket, tensor_ket]

/-- `Y` writes the value: `|ℓ⟩ γ |0⟩|0⟩ τ ↦ |ℓ⟩ γ |code ℓ⟩|0⟩ τ`. -/
theorem stage_Y {Y : Op (a + (b + c))} {code : Qubits a → Qubits b}
    (hY : IsValueOracle a b c Y code) (ℓ : Qubits a) (γ : State g) (τ : State 1) :
    act (embed (yW a g b c) Y) (st ℓ γ 0 0 τ) = st ℓ γ (code ℓ) 0 τ := by
  have h := act_st (embed (yW a g b c) Y) 1 ℓ 0 (code ℓ) 0 0 (fun z y => by
    rw [qubits1_eq y, st_ket, act_one, one_apply_eq_self, st_ket,
      act_embed_of_col (yW a g b c) Y _ {()} (fun _ => 1)
        (fun _ => Fin.append ℓ (Fin.append (code ℓ) 0)) (by
          rw [lab_comp_yW, Finset.sum_singleton, one_smul, ket_append_zero, ket_append_zero,
            tensor_ket (0 : Qubits b) (0 : Qubits c), append_zero', hY.2 ℓ]),
      Finset.sum_singleton, one_smul, fill_yW]) γ τ
  rwa [act_one, one_apply_eq_self] at h

/-- The multiplexed rotation: `|ℓ⟩ γ |v⟩|u⟩ τ ↦ |ℓ⟩ γ |v⟩|u⟩ R_y(wAngle (f v)) τ`. -/
theorem stage_rot (f : Qubits b → ℝ) (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c)
    (τ : State 1) :
    act (embed (rotW a g b c) (Circuit.eval (fun _ s => s.mat) (muxRy f))) (st ℓ γ v u τ) =
      st ℓ γ v u (act (op1 (ryMat (wAngle (f v)))) τ) :=
  act_st _ _ ℓ v v u u (fun z y => by
    rw [qubits1_eq y, st_ket, act_rot_lab, act_op1_ket, st_add_rot, st_smul_rot, st_smul_rot,
      st_ket, st_ket, Fin.sum_univ_two]) γ τ

/-- `Y†` restores the value bits: `|ℓ⟩ γ |code ℓ⟩|0⟩ τ ↦ |ℓ⟩ γ |0⟩|0⟩ τ`. -/
theorem stage_Yinv {Y : Op (a + (b + c))} {code : Qubits a → Qubits b}
    (hY : IsValueOracle a b c Y code) (ℓ : Qubits a) (γ : State g) (τ : State 1) :
    act (embed (yW a g b c) Yᴴ) (st ℓ γ (code ℓ) 0 τ) = st ℓ γ 0 0 τ := by
  have hYY : Yᴴ * Y = 1 := by
    have := hY.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hcol : act Yᴴ (ket (Fin.append ℓ (Fin.append (code ℓ) (0 : Qubits c)))) =
      ket (Fin.append ℓ (Fin.append (0 : Qubits b) (0 : Qubits c))) := by
    rw [ket_append_zero, ← hY.2 ℓ,
      show ∀ x, act Yᴴ (act Y x) = act (Yᴴ * Y) x from fun x => by rw [act_mul]; rfl, hYY, act_one,
      one_apply_eq_self, ← append_zero' b c, tensor_ket]
  have h := act_st (embed (yW a g b c) Yᴴ) 1 ℓ (code ℓ) 0 0 0 (fun z y => by
    rw [qubits1_eq y, st_ket, act_one, one_apply_eq_self, st_ket,
      act_embed_of_col (yW a g b c) Yᴴ _ {()} (fun _ => 1)
        (fun _ => Fin.append ℓ (Fin.append 0 0)) (by
          rw [lab_comp_yW, Finset.sum_singleton, one_smul, hcol]),
      Finset.sum_singleton, one_smul, fill_yW]) γ τ
  rwa [act_one, one_apply_eq_self] at h

/-! ## The operators of `𝒜′` and `𝒜′⁻¹` -/

lemma eval_prepProg (f : Qubits b → ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    (prepProg a g b c f).eval (boxes a g b c P Y) =
      embed (yW a g b c) Yᴴ * (embed (rotW a g b c) (Circuit.eval (fun _ s => s.mat) (muxRy f)) *
        (embed (yW a g b c) Y * embed (codeW a g b c) P)) := by
  have hR := eval_ofCircuit (acc := access) (boxes a g b c P Y)
    (Circuit.mapWires (rotW a g b c) (muxRy f))
  rw [AE.eval_mapWires] at hR
  unfold prepProg
  unfold Program.eval at hR ⊢
  rw [Circuit.eval_append, Circuit.eval_append, hR]
  simp only [Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma eval_unprepProg (f : Qubits b → ℝ) (P : Op (a + g)) (Y : Op (a + (b + c))) :
    (unprepProg a g b c f).eval (boxes a g b c P Y) =
      embed (codeW a g b c) Pᴴ * (embed (yW a g b c) Yᴴ *
        (embed (rotW a g b c) (Circuit.eval (fun _ s => s.mat) (muxRy f))ᴴ * embed (yW a g b c) Y)) := by
  have hR := eval_ofCircuit (acc := access) (boxes a g b c P Y)
    (Circuit.mapWires (rotW a g b c) ((muxRy f).inverse fun _ s => s.adjoint))
  rw [AE.eval_mapWires, Circuit.eval_inverse (fun _ s => s.mat) (fun _ s => s.adjoint)
    (fun _ s => (gate_mat_mem_unitaryGroup_and_adjoint s).2)]
    at hR
  unfold unprepProg
  unfold Program.eval at hR ⊢
  rw [Circuit.eval_append, Circuit.eval_append, hR]
  simp only [Circuit.eval_cons, Circuit.eval_nil, one_mul, mul_assoc]
  rfl

/-! ## The claims -/

lemma wState_eq {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    act (op1 (ryMat (wAngle φ))) (ket ![0]) = wState φ := by
  rw [act_op1_ket, (ry_wAngle h0 h1).1, (ry_wAngle h0 h1).2, wState]

lemma st_apply (ℓ : Qubits a) (γ : State g) (v : Qubits b) (u : Qubits c) (τ : State 1)
    (ℓ' : Qubits a) (z : Qubits g) (v' : Qubits b) (u' : Qubits c) (r : Fin 2) :
    st ℓ γ v u τ (lab ℓ' z v' u' r) =
      (if ℓ' = ℓ then 1 else 0) * γ z * ((if Fin.append v' u' = Fin.append v u then 1 else 0) * τ ![r]) := by
  rw [st, lab, QPE.tensor_apply_append, QPE.tensor_apply_append, QPE.tensor_apply_append, ket_apply,
    ket_apply]

lemma wState_one (φ : ℝ) : wState φ ![1] = ((Real.sqrt φ : ℝ) : ℂ) := by
  have hne : (![1] : Qubits 1) ≠ ![0] := fun h => by
    have := congrFun h 0
    simp at this
  simp [wState, ket_apply, hne]

lemma append_inj' {m n : ℕ} {x x' : Qubits m} {y y' : Qubits n}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
  ⟨funext fun i => by simpa using congrFun h (Fin.castAdd n i),
    funext fun j => by simpa using congrFun h (Fin.natAdd m j)⟩

theorem psiState : PsiState := by
  intro a g b c f P p garb Y code hP hY hf
  have hrun : (prepProg a g b c f).run (boxes a g b c P Y) (ket 0) =
      ∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • st ℓ (garb ℓ) 0 0 (wState (f (code ℓ))) := by
    rw [Program.run, eval_prepProg, act_mul, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, stage_P hP]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [stage_Y hY, stage_rot, stage_Yinv hY, wState_eq (hf ℓ).1 (hf ℓ).2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [st, append_zero']
  · rw [AA.goodProb_eq_sum, hrun, Finset.sum_filter, sum_lab]
    simp only [lab_rot, rotBit]
    have hval : ∀ (ℓ' : Qubits a) (z : Qubits g) (v : Qubits b) (u : Qubits c) (r : Fin 2),
        (∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • st ℓ (garb ℓ) 0 0 (wState (f (code ℓ))))
          (lab ℓ' z v u r) =
        ((Real.sqrt (p ℓ') : ℝ) : ℂ) * garb ℓ' z *
          ((if Fin.append v u = Fin.append (0 : Qubits b) (0 : Qubits c) then 1 else 0) *
            wState (f (code ℓ')) ![r]) := by
      intro ℓ' z v u r
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ℓ']
      · rw [PiLp.smul_apply, st_apply, ite_eq_left rfl, smul_eq_mul]
        ring
      · intro ℓ _ hℓ
        rw [PiLp.smul_apply, st_apply, ite_eq_right (Ne.symm hℓ)]
        simp
      · simp
    simp only [hval]
    unfold mean value
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hsq : ∀ z : Qubits g, ∑ v : Qubits b, ∑ u : Qubits c, ∑ r : Fin 2,
        (if r = 1 then ‖((Real.sqrt (p ℓ) : ℝ) : ℂ) * garb ℓ z *
          ((if Fin.append v u = Fin.append (0 : Qubits b) (0 : Qubits c) then 1 else 0) *
            wState (f (code ℓ)) ![r])‖ ^ 2 else 0) =
        p ℓ * f (code ℓ) * ‖garb ℓ z‖ ^ 2 := by
      intro z
      rw [Finset.sum_eq_single (0 : Qubits b), Finset.sum_eq_single (0 : Qubits c)]
      · rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left rfl, zero_add, one_mul,
          wState_one, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (hP.2.1 ℓ),
          Real.sq_sqrt (hf ℓ).1]
        ring
      · intro u _ hu
        rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_left rfl, zero_add,
          ite_eq_right (fun h => hu (append_inj' h).2)]
        simp
      · simp
      · intro v _ hv
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Fin.sum_univ_two, ite_eq_right (by decide), ite_eq_left rfl, zero_add,
          ite_eq_right (fun h => hv (append_inj' h).1)]
        simp
      · simp
    simp only [hsq]
    rw [← Finset.mul_sum]
    have hg : ∑ z, ‖garb ℓ z‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hP.2.2.2.1 ℓ, one_pow]
    rw [hg, mul_one]
  · rw [eval_unprepProg, eval_prepProg, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      ← embed_conjTranspose, ← embed_conjTranspose, ← embed_conjTranspose, ← embed_conjTranspose,
      conjTranspose_conjTranspose]
    simp only [mul_assoc]

/-- The phase `z/|z|` has norm `1` and `|z| · z/|z| = z`. -/
lemma phaseOf_spec (z : ℂ) : ‖phaseOf z‖ = 1 ∧ ((‖z‖ : ℝ) : ℂ) * phaseOf z = z := by
  unfold phaseOf
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [ite_eq_right hz]
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    refine ⟨?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 hz)]
    · field_simp

theorem correspondence : Correspondence := by
  intro a g P α ψ hP hψ hPα
  have hnorm : ∑ ℓ, ‖α ℓ‖ ^ 2 = 1 := by
    have h1 : ‖act P (ket 0)‖ = 1 := by rw [AA.norm_act_unitary hP, norm_ket]
    have h3 : ‖∑ ℓ, α ℓ • tensor (ket ℓ) (ψ ℓ)‖ ^ 2 = 1 := by rw [← hPα, h1, one_pow]
    have h2 : ‖∑ ℓ, α ℓ • tensor (ket ℓ) (ψ ℓ)‖ ^ 2 = ∑ ℓ, ‖α ℓ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← (Fin.appendEquiv a g).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hv : ∀ z, (∑ ℓ', α ℓ' • tensor (ket ℓ') (ψ ℓ')) (Fin.appendEquiv a g (ℓ, z)) =
          α ℓ * ψ ℓ z := by
        intro z
        have hA : Fin.appendEquiv a g (ℓ, z) = Fin.append ℓ z := funext fun i => by
          rw [Fin.appendEquiv_apply]
        rw [hA, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ℓ]
        · rw [PiLp.smul_apply, QPE.tensor_apply_append, ket_apply, ite_eq_left rfl, one_mul, smul_eq_mul]
        · intro ℓ' _ hℓ'
          rw [PiLp.smul_apply, QPE.tensor_apply_append, ket_apply, ite_eq_right (Ne.symm hℓ')]
          simp
        · simp
      simp only [hv, norm_mul, mul_pow]
      rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hψ ℓ, one_pow, mul_one]
    rw [← h2, h3]
  refine ⟨hP, fun ℓ => sq_nonneg _, hnorm, fun ℓ => ?_, ?_⟩
  · rw [norm_smul, (phaseOf_spec (α ℓ)).1, hψ ℓ, one_mul]
  · rw [hPα]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Real.sqrt_sq (norm_nonneg _), tensor_smul_right, smul_smul, (phaseOf_spec (α ℓ)).2]

end

end QCertBench.MEANBOUNDED
