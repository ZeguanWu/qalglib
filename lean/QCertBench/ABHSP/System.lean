import QCertBench.ABHSP.Chars

/-!
# ABHSP: the system (70) and the Smith-normal-form sentence (Lomont §3.5.2, p. 23)

Proofs of `System70` (Lomont's `ω_{N_l} = ω_d^{α_l}` and `χ_h(g^j) = ω_d^{∑_l α_l h_l g^j_l}`) and
`SmithSampling` (`X = VY` is a bijection between solution sets, a diagonal `D` gives one congruence per
coordinate, and reducing modulo the `N_l` maps uniform solutions to uniform elements of the solution
set in `G`, ABHSP-5).
-/

namespace QCertBench.ABHSP

open Matrix Finset QCertBench.DFT
open scoped Classical

noncomputable section

variable {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]

/-! ## (70) -/

omit [∀ j, NeZero (N j)] in
lemma dvd_lcmN (l : Fin k) : N l ∣ lcmN N :=
  Finset.dvd_lcm (Finset.mem_univ l)

omit [∀ j, NeZero (N j)] in
lemma mul_alpha (l : Fin k) : N l * alpha N l = lcmN N :=
  Nat.mul_div_cancel' (dvd_lcmN N l)

/-- `ω_n = ω_{na}^a`. -/
lemma root_eq_pow (n a : ℕ) (hn : n ≠ 0) (ha : a ≠ 0) : root n = root (n * a) ^ a := by
  rw [root, root, ← Complex.exp_nat_mul]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha
  push_cast
  field_simp

/-- **Lomont p. 23**: `ω_{N_l} = ω_d^{α_l}`. -/
lemma root_N_eq (l : Fin k) : root (N l) = root (lcmN N) ^ alpha N l := by
  have hα : alpha N l ≠ 0 := by
    intro h
    have := mul_alpha N l
    rw [h, mul_zero] at this
    exact NeZero.ne (lcmN N) this.symm
  rw [root_eq_pow (N l) (alpha N l) (NeZero.ne (N l)) hα, mul_alpha]

/-- `χ_x(g) = ω_d^{∑_l α_l g_l x_l}`. -/
lemma chi_eq_root_pow (x g : Grp N) :
    chi N x g = root (lcmN N) ^ (∑ l, alpha N l * ((g l : ℕ) * (x l : ℕ))) := by
  rw [chi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [root_N_eq, ← pow_mul]
  congr 1
  ring

lemma mem_sol_iff {T : ℕ} (ω : Fin T → Grp N) (x : Grp N) :
    x ∈ sol N ω ↔ ∀ j, chi N x (ω j) = 1 := by
  simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun j => ?_
  rw [chi_eq_root_pow, (isPrimitiveRoot_root (NeZero.ne (lcmN N))).pow_eq_one_iff_dvd,
    Nat.dvd_iff_mod_eq_zero]

theorem system70 : System70 := by
  intro k N _ T ω x
  exact mem_sol_iff N ω x

/-! ## Reducing modulo the `N_l` -/

/-- `X ↦ (X_l mod N_l)_l` is an additive homomorphism `ℤ_d^k → G`. -/
lemma reduce_add (X X' : Fin k → ZMod (lcmN N)) :
    reduce N (X + X') = reduce N X + reduce N X' := by
  funext l
  apply Fin.ext
  simp only [reduce, Pi.add_apply, Fin.val_add, ZMod.val_add]
  rw [Nat.mod_mod_of_dvd _ (dvd_lcmN N l), Nat.add_mod]

lemma reduce_zero : reduce N (0 : Fin k → ZMod (lcmN N)) = 0 := by
  funext l
  apply Fin.ext
  simp [reduce]

lemma reduce_sub (X X' : Fin k → ZMod (lcmN N)) :
    reduce N (X - X') = reduce N X - reduce N X' := by
  rw [eq_sub_iff_add_eq, ← reduce_add, sub_add_cancel]

lemma reduce_surjective : Function.Surjective (reduce N) := by
  intro x
  refine ⟨fun l => ((x l : ℕ) : ZMod (lcmN N)), funext fun l => Fin.ext ?_⟩
  have hlt : (x l : ℕ) < lcmN N :=
    lt_of_lt_of_le (x l).isLt (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (dvd_lcmN N l))
  simp only [reduce, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (x l).isLt]

/-- All fibres of `reduce` have the same size. -/
lemma card_fiber_reduce (x : Grp N) :
    Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X = x} =
      Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X = 0} := by
  obtain ⟨X0, hX0⟩ := reduce_surjective N x
  refine Nat.card_congr
    { toFun := fun X => ⟨X.1 - X0, by rw [reduce_sub, X.2, hX0, sub_self]⟩
      invFun := fun X => ⟨X.1 + X0, by rw [reduce_add, X.2, hX0, zero_add]⟩
      left_inv := fun X => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun X => Subtype.ext (add_sub_cancel_right _ _) }

/-- `α (v mod N) ≡ α v (mod αN)`. -/
lemma cast_alpha_mod (l : Fin k) (v : ℕ) :
    ((alpha N l * (v % N l) : ℕ) : ZMod (lcmN N)) = ((alpha N l * v : ℕ) : ZMod (lcmN N)) := by
  have h : alpha N l * v = alpha N l * (v % N l) + lcmN N * (v / N l) := by
    rw [← mul_alpha N l]
    conv_lhs => rw [← Nat.mod_add_div v (N l)]
    ring
  rw [h, Nat.cast_add, Nat.cast_mul (lcmN N), ZMod.natCast_self, zero_mul, add_zero]

lemma cast_alpha_mul_mod (l : Fin k) (g v : ℕ) :
    ((alpha N l * (g * (v % N l)) : ℕ) : ZMod (lcmN N)) =
      ((alpha N l * (g * v) : ℕ) : ZMod (lcmN N)) := by
  rw [← cast_alpha_mod N l (g * (v % N l)), ← cast_alpha_mod N l (g * v),
    Nat.mul_mod g (v % N l), Nat.mod_mod, ← Nat.mul_mod]

/-- Lomont's `AX ≡ 0 (mod d)` holds iff the reduction of `X` solves (70) in `G`. -/
lemma sysMatrix_mulVec_eq_zero_iff {T : ℕ} (ω : Fin T → Grp N) (X : Fin k → ZMod (lcmN N)) :
    sysMatrix N ω *ᵥ X = 0 ↔ reduce N X ∈ sol N ω := by
  simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Pi.zero_apply]
  refine forall_congr' fun j => ?_
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  have hL : (sysMatrix N ω *ᵥ X) j =
      ((∑ l, alpha N l * ((ω j l : ℕ) * (X l).val) : ℕ) : ZMod (lcmN N)) := by
    simp only [mulVec, dotProduct, sysMatrix, of_apply]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have hR : ((∑ l, alpha N l * ((ω j l : ℕ) * (reduce N X l : ℕ)) : ℕ) : ZMod (lcmN N)) =
      ((∑ l, alpha N l * ((ω j l : ℕ) * (X l).val) : ℕ) : ZMod (lcmN N)) := by
    rw [Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact cast_alpha_mul_mod N l (ω j l) (X l).val
  rw [hL, hR]

/-! ## `X = VY` -/

section Smith

variable {N} {T : ℕ} {ω : Fin T → Grp N} {U : Matrix (Fin T) (Fin T) (ZMod (lcmN N))}
  {V : Matrix (Fin k) (Fin k) (ZMod (lcmN N))} {D : Matrix (Fin T) (Fin k) (ZMod (lcmN N))}

lemma smith_mapsTo (hU : IsUnit U.det) (hD : D = U * sysMatrix N ω * V)
    {Y : Fin k → ZMod (lcmN N)} (hY : D *ᵥ Y = 0) : sysMatrix N ω *ᵥ (V *ᵥ Y) = 0 := by
  have h : U *ᵥ (sysMatrix N ω *ᵥ (V *ᵥ Y)) = 0 := by
    rw [← hY, hD, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  calc sysMatrix N ω *ᵥ (V *ᵥ Y) = (U⁻¹ * U) *ᵥ (sysMatrix N ω *ᵥ (V *ᵥ Y)) := by
        rw [nonsing_inv_mul U hU, one_mulVec]
    _ = U⁻¹ *ᵥ (U *ᵥ (sysMatrix N ω *ᵥ (V *ᵥ Y))) := by rw [← mulVec_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

lemma smith_back (hV : IsUnit V.det) (hD : D = U * sysMatrix N ω * V)
    {X : Fin k → ZMod (lcmN N)} (hX : sysMatrix N ω *ᵥ X = 0) : D *ᵥ (V⁻¹ *ᵥ X) = 0 := by
  rw [hD, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv V hV, Matrix.mul_one,
    ← mulVec_mulVec, hX, mulVec_zero]

lemma V_inv_V (hV : IsUnit V.det) (Y : Fin k → ZMod (lcmN N)) : V⁻¹ *ᵥ (V *ᵥ Y) = Y := by
  rw [mulVec_mulVec, nonsing_inv_mul V hV, one_mulVec]

lemma V_V_inv (hV : IsUnit V.det) (X : Fin k → ZMod (lcmN N)) : V *ᵥ (V⁻¹ *ᵥ X) = X := by
  rw [mulVec_mulVec, mul_nonsing_inv V hV, one_mulVec]

lemma smith_bijOn (hU : IsUnit U.det) (hV : IsUnit V.det) (hD : D = U * sysMatrix N ω * V) :
    Set.BijOn (fun Y => V *ᵥ Y) {Y | D *ᵥ Y = 0} {X | sysMatrix N ω *ᵥ X = 0} := by
  refine ⟨fun Y hY => smith_mapsTo hU hD hY, fun Y₁ _ Y₂ _ h => ?_, fun X hX => ?_⟩
  · have := congrArg (fun v => V⁻¹ *ᵥ v) h
    simpa only [V_inv_V hV] using this
  · exact ⟨V⁻¹ *ᵥ X, smith_back hV hD hX, V_V_inv hV X⟩

/-- `X = VY` matches the solutions of `DY ≡ 0` with property `P` to those of `AX ≡ 0`. -/
lemma card_smith (hU : IsUnit U.det) (hV : IsUnit V.det) (hD : D = U * sysMatrix N ω * V)
    (P : (Fin k → ZMod (lcmN N)) → Prop) :
    Nat.card {Y // D *ᵥ Y = 0 ∧ P (V *ᵥ Y)} =
      Nat.card {X // sysMatrix N ω *ᵥ X = 0 ∧ P X} :=
  Nat.card_congr
    { toFun := fun Y => ⟨V *ᵥ Y.1, smith_mapsTo hU hD Y.2.1, Y.2.2⟩
      invFun := fun X => ⟨V⁻¹ *ᵥ X.1, smith_back hV hD X.2.1, by rw [V_V_inv hV]; exact X.2.2⟩
      left_inv := fun Y => Subtype.ext (V_inv_V hV Y.1)
      right_inv := fun X => Subtype.ext (V_V_inv hV X.1) }

lemma smith_diagonal (hdiag : ∀ (i : Fin T) (l : Fin k), (i : ℕ) ≠ l → D i l = 0)
    (Y : Fin k → ZMod (lcmN N)) :
    D *ᵥ Y = 0 ↔ ∀ (i : Fin T) (l : Fin k), (i : ℕ) = l → D i l * Y l = 0 := by
  constructor
  · intro h i l hil
    have hi := congrFun h i
    simp only [mulVec, dotProduct, Pi.zero_apply] at hi
    rwa [Finset.sum_eq_single l (fun l' _ hl' => by
      rw [hdiag i l' (fun e => hl' (Fin.ext (e.symm.trans hil))), zero_mul])
      (fun h => absurd (Finset.mem_univ l) h)] at hi
  · intro h
    funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hil : (i : ℕ) = l
    · exact h i l hil
    · rw [hdiag i l hil, zero_mul]

end Smith

lemma card_sol_preimage {T : ℕ} (ω : Fin T → Grp N) :
    Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X ∈ sol N ω} =
      #(sol N ω) * Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X = 0} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise
    (f := reduce N) (s := Finset.univ.filter fun X => reduce N X ∈ sol N ω) (t := sol N ω)
    (fun X hX => (Finset.mem_filter.1 hX).2)]
  refine Finset.sum_const_nat fun y hy => ?_
  rw [← card_fiber_reduce N y, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩

theorem smithSampling : SmithSampling := by
  intro k N _ T ω U V D hU hV hD
  refine ⟨smith_bijOn hU hV hD, fun hdiag Y => smith_diagonal hdiag Y, fun x => ?_⟩
  simp only [Fintype.card_eq_nat_card]
  rw [card_smith hU hV hD (fun X => reduce N X = x)]
  have hall : Nat.card {Y // D *ᵥ Y = 0} = Nat.card {X // sysMatrix N ω *ᵥ X = 0} := by
    have := card_smith hU hV hD (fun _ => True)
    simp only [and_true] at this
    exact this
  have e1 : Nat.card {X // sysMatrix N ω *ᵥ X = 0 ∧ reduce N X = x} =
      Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X ∈ sol N ω ∧ reduce N X = x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun X => by rw [sysMatrix_mulVec_eq_zero_iff])
  have e2 : Nat.card {X // sysMatrix N ω *ᵥ X = 0} =
      Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X ∈ sol N ω} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun X => sysMatrix_mulVec_eq_zero_iff N ω X)
  rw [hall, e1, e2, card_sol_preimage]
  have hsolpos : (0 : ℝ) < #(sol N ω) := by
    exact_mod_cast Finset.card_pos.2 ⟨0, zero_mem_sol N ω⟩
  split_ifs with hx
  · have : Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X ∈ sol N ω ∧ reduce N X = x} =
        Nat.card {X : Fin k → ZMod (lcmN N) // reduce N X = 0} := by
      rw [← card_fiber_reduce N x]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun X =>
        ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩)
    rw [this]
    push_cast
    field_simp
  · have : IsEmpty {X : Fin k → ZMod (lcmN N) // reduce N X ∈ sol N ω ∧ reduce N X = x} :=
      ⟨fun X => hx (X.2.2 ▸ X.2.1)⟩
    rw [Nat.card_of_isEmpty]
    simp

end

end QCertBench.ABHSP
