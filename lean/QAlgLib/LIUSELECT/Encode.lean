import QAlgLib.LIUSELECT.Hadamard

/-!
# LIUSELECT, part 2: the block of `U_K = F_S Π SELECT F_S` (proof)

For any unitaries `V u J` on `F, T` and any involution `q` of the addresses `(u, J)`:

* `permSB` maps `|z⟩` to `|qMove q z⟩` and is unitary (`permSB_mem`);
* `SELECT` multiplies and takes adjoints branch by branch, so it is unitary (`selectOp_mem`);
* `blk_block_uK`: the `(I, J)` block of the ancilla-zero block of `U_K` is
  `m⁻¹ ∑_{u : q(u, J) ∈ (·, I)} block(V_{u,J})` (Liu26 p. 16, the computation of (C2)).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

variable {σ β τ : ℕ}

/-! ## The address permutation `Π` -/

/-- `Π|z⟩ = |qMove q z⟩`: the slot and block label moved by `q`, the flag and position kept. -/
def qMove (q : Qubits σ × Qubits β → Qubits σ × Qubits β) (z : Qubits ((σ + 1) + (β + τ))) :
    Qubits ((σ + 1) + (β + τ)) :=
  mk (q (sReg z, bReg z)).1 (fReg z) (q (sReg z, bReg z)).2 (tReg z)

lemma qMove_mk (q : Qubits σ × Qubits β → Qubits σ × Qubits β) (u : Qubits σ) (f : Fin 2)
    (I : Qubits β) (i : Qubits τ) : qMove q (mk u f I i) = mk (q (u, I)).1 f (q (u, I)).2 i := by
  simp [qMove]

lemma qMove_qMove {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p)
    (z : Qubits ((σ + 1) + (β + τ))) : qMove q (qMove q z) = z := by
  have h : (sReg (qMove q z), bReg (qMove q z)) = q (sReg z, bReg z) := by
    simp [qMove]
  rw [qMove, h, hq]
  simp only [qMove, fReg_mk, tReg_mk]
  exact mk_regs z

lemma permSB_apply (q : Qubits σ × Qubits β → Qubits σ × Qubits β)
    (w z : Qubits ((σ + 1) + (β + τ))) : permSB τ q w z = if w = qMove q z then 1 else 0 := by
  have h : (q (sReg z, bReg z) = (sReg w, bReg w) ∧ fReg w = fReg z ∧ tReg w = tReg z) ↔
      w = qMove q z := by
    rw [qMove, eq_mk_iff, Prod.ext_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1.symm, h3, h2.symm, h4⟩
    · rintro ⟨h1, h3, h2, h4⟩
      exact ⟨⟨h1.symm, h2.symm⟩, h3, h4⟩
  simp only [permSB, of_apply, h]

lemma mul_permSB_apply (M : Op ((σ + 1) + (β + τ))) (q : Qubits σ × Qubits β → Qubits σ × Qubits β)
    (x z : Qubits ((σ + 1) + (β + τ))) : (M * permSB τ q) x z = M x (qMove q z) := by
  rw [mul_apply]
  simp only [permSB_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

lemma permSB_mul_apply {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p)
    (M : Op ((σ + 1) + (β + τ))) (w y : Qubits ((σ + 1) + (β + τ))) :
    (permSB τ q * M) w y = M (qMove q w) y := by
  rw [mul_apply]
  have h : ∀ x, (w = qMove q x) ↔ (qMove q w = x) := fun x =>
    ⟨fun e => by rw [e, qMove_qMove hq], fun e => by rw [← e, qMove_qMove hq]⟩
  simp only [permSB_apply, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

lemma permSB_conjTranspose {q : Qubits σ × Qubits β → Qubits σ × Qubits β}
    (hq : ∀ p, q (q p) = p) : (permSB τ q)ᴴ = permSB τ q := by
  ext w z
  rw [conjTranspose_apply, permSB_apply, permSB_apply]
  have h : (z = qMove q w) ↔ (w = qMove q z) :=
    ⟨fun e => by rw [e, qMove_qMove hq], fun e => by rw [e, qMove_qMove hq]⟩
  by_cases hw : w = qMove q z
  · rw [ite_eq_left (h.2 hw), ite_eq_left hw, star_one]
  · rw [ite_eq_right (fun e => hw (h.1 e)), ite_eq_right hw, star_zero]

lemma permSB_mul_self {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p) :
    permSB τ q * permSB τ q = 1 := by
  ext w z
  rw [mul_permSB_apply, permSB_apply, qMove_qMove hq, one_apply]

lemma permSB_mem {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p) :
    permSB τ q ∈ unitaryGroup (Qubits ((σ + 1) + (β + τ))) ℂ := by
  rw [mem_unitaryGroup_iff']
  show (permSB τ q)ᴴ * permSB τ q = 1
  rw [permSB_conjTranspose hq, permSB_mul_self hq]

/-! ## `SELECT` -/

lemma selectOp_apply (V : Qubits σ → Qubits β → Op (1 + τ)) (z z' : Qubits ((σ + 1) + (β + τ))) :
    selectOp V z z' =
      if sReg z = sReg z' ∧ bReg z = bReg z' then V (sReg z) (bReg z) (ftReg z) (ftReg z') else 0 :=
  rfl

/-- A sum over the basis labels with a fixed slot and block label is a sum over `F, T`. -/
lemma sum_fiber {M : Type*} [AddCommMonoid M] (a : Qubits σ) (b : Qubits β)
    (G : Qubits (1 + τ) → M) :
    ∑ x : Qubits ((σ + 1) + (β + τ)), (if sReg x = a ∧ bReg x = b then G (ftReg x) else 0) =
      ∑ y, G y := by
  rw [sum_regs, sum_ft, Finset.sum_eq_single a]
  · rw [Finset.sum_comm, Finset.sum_eq_single b]
    · simp [ftReg_mk]
    · intro I _ hI
      simp [hI]
    · simp
  · intro u _ hu
    simp [hu]
  · simp

lemma selectOp_mul (V W : Qubits σ → Qubits β → Op (1 + τ)) :
    selectOp V * selectOp W = selectOp (τ := τ) (fun u J => V u J * W u J) := by
  ext z z'
  rw [mul_apply, selectOp_apply]
  by_cases h : sReg z = sReg z' ∧ bReg z = bReg z'
  · rw [ite_eq_left h, mul_apply, ← sum_fiber (sReg z) (bReg z)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [selectOp_apply, selectOp_apply]
    by_cases hx : sReg x = sReg z ∧ bReg x = bReg z
    · have e1 : sReg z = sReg x ∧ bReg z = bReg x := ⟨hx.1.symm, hx.2.symm⟩
      have e2 : sReg x = sReg z' ∧ bReg x = bReg z' := ⟨hx.1.trans h.1, hx.2.trans h.2⟩
      rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left hx, hx.1, hx.2]
    · have e1 : ¬(sReg z = sReg x ∧ bReg z = bReg x) := fun e => hx ⟨e.1.symm, e.2.symm⟩
      rw [ite_eq_right e1, ite_eq_right hx, zero_mul]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [selectOp_apply, selectOp_apply]
    by_cases hx : sReg z = sReg x ∧ bReg z = bReg x
    · have e2 : ¬(sReg x = sReg z' ∧ bReg x = bReg z') := fun e =>
        h ⟨hx.1.trans e.1, hx.2.trans e.2⟩
      rw [ite_eq_right e2, mul_zero]
    · rw [ite_eq_right hx, zero_mul]

lemma selectOp_one : selectOp (σ := σ) (β := β) (τ := τ) (fun _ _ => 1) = 1 := by
  ext z z'
  rw [selectOp_apply, one_apply, one_apply]
  by_cases h : z = z'
  · subst h
    simp
  · by_cases hs : sReg z = sReg z' ∧ bReg z = bReg z'
    · have hft : ftReg z ≠ ftReg z' := fun e => by
        rw [ftReg_eq_iff] at e
        exact h (regs_ext hs.1 e.1 hs.2 e.2)
      simp [hs, hft, h]
    · simp [hs, h]

lemma selectOp_conjTranspose (V : Qubits σ → Qubits β → Op (1 + τ)) :
    (selectOp V)ᴴ = selectOp (fun u J => (V u J)ᴴ) := by
  ext z z'
  rw [conjTranspose_apply, selectOp_apply, selectOp_apply]
  by_cases h : sReg z = sReg z' ∧ bReg z = bReg z'
  · have h' : sReg z' = sReg z ∧ bReg z' = bReg z := ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h', conjTranspose_apply, h.1, h.2]
  · have h' : ¬(sReg z' = sReg z ∧ bReg z' = bReg z) := fun e => h ⟨e.1.symm, e.2.symm⟩
    rw [ite_eq_right h, ite_eq_right h', star_zero]

lemma selectOp_mem {V : Qubits σ → Qubits β → Op (1 + τ)}
    (hV : ∀ u J, V u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ) :
    selectOp V ∈ unitaryGroup (Qubits ((σ + 1) + (β + τ))) ℂ := by
  rw [mem_unitaryGroup_iff']
  show (selectOp V)ᴴ * selectOp V = 1
  rw [selectOp_conjTranspose, selectOp_mul]
  have h : (fun u J => (V u J)ᴴ * V u J) = fun _ _ => (1 : Op (1 + τ)) := by
    funext u J
    exact (mem_unitaryGroup_iff').1 (hV u J)
  rw [h, selectOp_one]

/-! ## `U_K` and its block -/

lemma uK_mem {V : Qubits σ → Qubits β → Op (1 + τ)}
    (hV : ∀ u J, V u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ)
    {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p) :
    uK V q ∈ unitaryGroup (Qubits ((σ + 1) + (β + τ))) ℂ :=
  mul_mem (mul_mem (mul_mem (layerS_mem σ β τ) (permSB_mem hq)) (selectOp_mem hV))
    (layerS_mem σ β τ)

/-- The amplitude `2^{−σ/2}` of `F_S` from or to the all-zero slot. -/
abbrev hc (σ : ℕ) : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ σ

lemma hc_mul_hc (σ : ℕ) : hc σ * hc σ = ((2 : ℂ) ^ σ)⁻¹ := by
  rw [hc, ← mul_pow, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rw [inv_pow]

lemma hadLayer_zero_left (u : Qubits σ) : hadLayer σ 0 u = hc σ := by
  simp [hadLayer, hc]

lemma hadLayer_zero_right (u : Qubits σ) : hadLayer σ u 0 = hc σ := by
  simp [hadLayer, hc]

/-- The row of `F_S` at the ancilla-zero label `|0_S 0_F I i⟩`. -/
lemma layerS_zero_row (I : Qubits β) (i : Qubits τ) (w : Qubits ((σ + 1) + (β + τ))) :
    layerS σ β τ (mk 0 0 I i) w = hc σ * ∑ u, if w = mk u 0 I i then 1 else 0 := by
  rw [layerS, of_apply]
  simp only [sReg_mk, fReg_mk, bReg_mk, tReg_mk, hadLayer_zero_left]
  by_cases h : 0 = fReg w ∧ I = bReg w ∧ i = tReg w
  · rw [ite_eq_left h]
    have e : ∀ u, (w = mk u 0 I i) ↔ sReg w = u := fun u => by
      rw [eq_mk_iff]
      exact ⟨fun e => e.1, fun e => ⟨e, h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  · rw [ite_eq_right h]
    have e : ∀ u, ¬(w = mk u 0 I i) := fun u e => by
      rw [eq_mk_iff] at e
      exact h ⟨e.2.1.symm, e.2.2.1.symm, e.2.2.2.symm⟩
    simp [e]

/-- The column of `F_S` at the ancilla-zero label `|0_S 0_F J j⟩`. -/
lemma layerS_zero_col (J : Qubits β) (j : Qubits τ) (w : Qubits ((σ + 1) + (β + τ))) :
    layerS σ β τ w (mk 0 0 J j) = hc σ * ∑ u, if w = mk u 0 J j then 1 else 0 := by
  rw [layerS, of_apply]
  simp only [sReg_mk, fReg_mk, bReg_mk, tReg_mk, hadLayer_zero_right]
  by_cases h : fReg w = 0 ∧ bReg w = J ∧ tReg w = j
  · rw [ite_eq_left h]
    have e : ∀ u, (w = mk u 0 J j) ↔ sReg w = u := fun u => by
      rw [eq_mk_iff]
      exact ⟨fun e => e.1, fun e => ⟨e, h.1, h.2.1, h.2.2⟩⟩
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  · rw [ite_eq_right h]
    have e : ∀ u, ¬(w = mk u 0 J j) := fun u e => by
      rw [eq_mk_iff] at e
      exact h ⟨e.2.1, e.2.2.1, e.2.2.2⟩
    simp [e]

lemma layerS_mul_zero_row (M : Op ((σ + 1) + (β + τ))) (I : Qubits β) (i : Qubits τ)
    (y : Qubits ((σ + 1) + (β + τ))) :
    (layerS σ β τ * M) (mk 0 0 I i) y = hc σ * ∑ u, M (mk u 0 I i) y := by
  rw [mul_apply]
  simp only [layerS_zero_row, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

lemma mul_layerS_zero_col (M : Op ((σ + 1) + (β + τ))) (x : Qubits ((σ + 1) + (β + τ)))
    (J : Qubits β) (j : Qubits τ) :
    (M * layerS σ β τ) x (mk 0 0 J j) = hc σ * ∑ u, M x (mk u 0 J j) := by
  rw [mul_apply]
  simp only [layerS_zero_col, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- `Σ_{u'} [q(u', I) = (·, J)] F(q(u', I).1) = Σ_u [q(u, J) = (·, I)] F(u)` for an involution `q`. -/
lemma sum_involution {M : Type*} [AddCommMonoid M] {q : Qubits σ × Qubits β → Qubits σ × Qubits β}
    (hq : ∀ p, q (q p) = p) (I J : Qubits β) (F : Qubits σ → M) :
    ∑ u', (if (q (u', I)).2 = J then F (q (u', I)).1 else 0) =
      ∑ u, (if (q (u, J)).2 = I then F u else 0) := by
  have h1 : ∀ u', (if (q (u', I)).2 = J then F (q (u', I)).1 else 0) =
      ∑ u, (if q (u', I) = (u, J) then F u else 0) := fun u' => by
    simp only [Prod.ext_iff, ite_and]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have h2 : ∀ u u', (q (u', I) = (u, J)) ↔ (u', I) = q (u, J) := fun u u' =>
    ⟨fun e => by rw [← e, hq], fun e => by rw [e, hq]⟩
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Prod.ext_iff, ite_and]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases h : I = (q (u, J)).2
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The ancilla-zero entries of `U_K`** (Liu26 p. 16): for an involution `q`,
`⟨0_S 0_F I i|U_K|0_S 0_F J j⟩ = m⁻¹ Σ_{u : q(u, J) ∈ (·, I)} ⟨0 i|V_{u,J}|0 j⟩`. -/
lemma uK_apply_zero (V : Qubits σ → Qubits β → Op (1 + τ))
    {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p)
    (I J : Qubits β) (i j : Qubits τ) :
    uK V q (mk 0 0 I i) (mk 0 0 J j) =
      ((2 : ℂ) ^ σ)⁻¹ * ∑ u, if (q (u, J)).2 = I then BLOCKENC.block (V u J) i j else 0 := by
  rw [uK, mul_assoc, mul_assoc, layerS_mul_zero_row]
  simp only [permSB_mul_apply hq, qMove_mk, mul_layerS_zero_col, selectOp_apply, sReg_mk, bReg_mk,
    ftReg_mk]
  have h : ∀ u', (∑ u, if (q (u', I)).1 = u ∧ (q (u', I)).2 = J then
      V (q (u', I)).1 (q (u', I)).2 (Fin.append (fun _ : Fin 1 => 0) i)
        (Fin.append (fun _ : Fin 1 => 0) j) else 0) =
      if (q (u', I)).2 = J then BLOCKENC.block (V (q (u', I)).1 J) i j else 0 := fun u' => by
    simp only [ite_and]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hJ : (q (u', I)).2 = J
    · rw [ite_eq_left hJ, ite_eq_left hJ, hJ, block_one_apply]
    · rw [ite_eq_right hJ, ite_eq_right hJ]
  simp only [h]
  rw [← hc_mul_hc, ← sum_involution hq I J (fun u => BLOCKENC.block (V u J) i j), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [mul_assoc]

/-- **The blocks of the block of `U_K`** (Liu26 p. 16): for an involution `q`, the `(I, J)` block of
the ancilla-zero block of `U_K` is `m⁻¹ Σ_{u : q(u, J) ∈ (·, I)} block(V_{u,J})`. -/
theorem blk_block_uK (V : Qubits σ → Qubits β → Op (1 + τ))
    {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p) (I J : Qubits β) :
    blk (BLOCKENC.block (uK V q)) I J =
      ((2 : ℂ) ^ σ)⁻¹ • ∑ u, if (q (u, J)).2 = I then BLOCKENC.block (V u J) else 0 := by
  ext i j
  rw [blk_block_apply, uK_apply_zero V hq, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

end

end QAlgLib.LIUSELECT
