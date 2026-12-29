import QAlgLib.LIUSELECT.Work9
import QAlgLib.LIUSELECT.Kt9
import QAlgLib.QUBSIM.Program

/-!
# LIUSELECT, part 2: the two orders of a controlled query's registers (proof)

A singly controlled query of Lemma 9 acts on the control and then `S, F, B, T` (the frozen
order). Part 1's select circuit and the circuits of `Work9` use the order `(c, S, B) (F, T)`:
the address (control, slot, block label), then the target (flag, position). `eqC` is the
bijection of the wires, and `relOp eqC` turns the operators of those circuits into the operators
of Liu26 p. 17 ("For a controlled query ... select the identity `I_FT` when `c = 0` and `V_{J,u}`
when `c = 1` ... let `Π_c` leave `(J, u)` unchanged when `c = 0` and apply `q` when `c = 1`"):

* `relOp_selOp`: the select operator with branches `R_{u,J}` at control `1` and `I` at control
  `0` is `controlled (selectOp R)`;
* `relOp_flip`: the flag flip at control `1` and an unused slot is `controlled (selectOp flipV)`;
* `relOp_perm`: the permutation of the address by `q` at control `1` is
  `controlled (permSB τ q)`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

lemma ite_and9 {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℂ) :
    (if P ∧ Q then a else b) = if P then (if Q then a else b) else b := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

section Labels

variable {σ β τ : ℕ}

/-- The address label: control `c`, slot `u`, block label `J`. -/
def xC (c : Fin 2) (u : Qubits σ) (J : Qubits β) : Qubits (1 + (σ + β)) :=
  Fin.append (fun _ : Fin 1 => c) (Fin.append u J)

/-- The target label: flag `f`, position `t`. -/
def yC (f : Fin 2) (t : Qubits τ) : Qubits (1 + τ) :=
  Fin.append (fun _ : Fin 1 => f) t

/-- The control of an address. -/
def ctlOf (x : Qubits (1 + (σ + β))) : Fin 2 :=
  x (Fin.castAdd (σ + β) 0)

/-- The slot of an address. -/
def uOf (x : Qubits (1 + (σ + β))) : Qubits σ :=
  fun i => x (Fin.natAdd 1 (Fin.castAdd β i))

/-- The block label of an address. -/
def jOf (x : Qubits (1 + (σ + β))) : Qubits β :=
  fun i => x (Fin.natAdd 1 (Fin.natAdd σ i))

@[simp] lemma ctlOf_xC (c : Fin 2) (u : Qubits σ) (J : Qubits β) : ctlOf (xC c u J) = c := by
  simp [ctlOf, xC]

@[simp] lemma uOf_xC (c : Fin 2) (u : Qubits σ) (J : Qubits β) : uOf (xC c u J) = u := by
  funext i
  simp [uOf, xC]

@[simp] lemma jOf_xC (c : Fin 2) (u : Qubits σ) (J : Qubits β) : jOf (xC c u J) = J := by
  funext i
  simp [jOf, xC]

lemma xC_split (x : Qubits (1 + (σ + β))) : xC (ctlOf x) (uOf x) (jOf x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.fin_one_eq_zero i]
    simp [xC, ctlOf]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [xC, uOf, jOf]

lemma xC_eq_iff {c c' : Fin 2} {u u' : Qubits σ} {J J' : Qubits β} :
    xC c' u' J' = xC c u J ↔ c' = c ∧ u' = u ∧ J' = J := by
  rw [xC, xC, append_eq_append9, append_eq_append9, const1_eq9]

lemma yC_eq_iff {f f' : Fin 2} {t t' : Qubits τ} : yC f' t' = yC f t ↔ f' = f ∧ t' = t := by
  rw [yC, yC, append_eq_append9, const1_eq9]

lemma yC_add_single (f b : Fin 2) (t : Qubits τ) :
    yC f t + Pi.single (Fin.castAdd τ 0) b = yC (f + b) t := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.fin_one_eq_zero i]
    simp [yC]
  · have : Fin.natAdd 1 j ≠ Fin.castAdd τ 0 := fun h => castAdd_ne_natAdd _ _ h.symm
    simp [yC, this]

end Labels

/-! ## The bijection of the wires -/

/-- The wires of the order `(c, S, B) (F, T)` in the order `c, S, F, B, T`. -/
def eqF (σ β τ : ℕ) : Fin ((1 + (σ + β)) + (1 + τ)) → Fin (1 + ((σ + 1) + (β + τ))) :=
  Fin.append
    (Fin.append (fun _ : Fin 1 => Fin.castAdd ((σ + 1) + (β + τ)) 0)
      (Fin.append (fun i : Fin σ => Fin.natAdd 1 (Fin.castAdd (β + τ) (Fin.castAdd 1 i)))
        (fun j : Fin β => Fin.natAdd 1 (Fin.natAdd (σ + 1) (Fin.castAdd τ j)))))
    (Fin.append (fun _ : Fin 1 => Fin.natAdd 1 (Fin.castAdd (β + τ) (Fin.natAdd σ 0)))
      (fun t : Fin τ => Fin.natAdd 1 (Fin.natAdd (σ + 1) (Fin.natAdd β t))))

lemma eqF_inj (σ β τ : ℕ) : Function.Injective (eqF σ β τ) := by
  refine append_inj9 (append_inj9 ?_ (append_inj9 ?_ ?_ ?_) ?_) (append_inj9 ?_ ?_ ?_) ?_
  · intro i j _
    exact Subsingleton.elim i j
  · intro i j h
    simpa using h
  · intro i j h
    simpa using h
  · intro i j h
    have h1 := congrArg Fin.val h
    simp at h1
    omega
  · intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
      have h1 := congrArg Fin.val h <;> simp at h1 <;> omega
  · intro i j _
    exact Subsingleton.elim i j
  · intro i j h
    simpa using h
  · intro i j h
    have h1 := congrArg Fin.val h
    simp at h1
    omega
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
        have h1 := congrArg Fin.val h <;> simp at h1 <;> omega
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h <;>
        have h1 := congrArg Fin.val h <;> simp at h1 <;> omega

lemma eqF_bij (σ β τ : ℕ) : Function.Bijective (eqF σ β τ) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨eqF_inj σ β τ, ?_⟩
  simp only [Fintype.card_fin]
  omega

/-- The bijection of the wires. -/
def eqC (σ β τ : ℕ) : Fin ((1 + (σ + β)) + (1 + τ)) ≃ Fin (1 + ((σ + 1) + (β + τ))) :=
  Equiv.ofBijective (eqF σ β τ) (eqF_bij σ β τ)

section Entries

variable {σ β τ : ℕ}

lemma eqC_apply (i : Fin ((1 + (σ + β)) + (1 + τ))) : eqC σ β τ i = eqF σ β τ i :=
  rfl

/-- **The labels of the two orders.** -/
lemma LZ_mk (c : Fin 2) (u : Qubits σ) (f : Fin 2) (J : Qubits β) (t : Qubits τ) :
    (Fin.append (fun _ : Fin 1 => c) (mk u f J t)) ∘ eqC σ β τ = Fin.append (xC c u J) (yC f t) := by
  funext i
  rw [Function.comp_apply, eqC_apply]
  refine Fin.addCases (fun a => ?_) (fun d => ?_) i
  · refine Fin.addCases (fun a0 => ?_) (fun b => ?_) a
    · simp [eqF, xC]
    · refine Fin.addCases (fun s => ?_) (fun j => ?_) b <;> simp [eqF, xC, mk]
  · refine Fin.addCases (fun d0 => ?_) (fun t' => ?_) d <;> simp [eqF, yC, mk]

lemma exists_cmk (Z : Qubits (1 + ((σ + 1) + (β + τ)))) :
    ∃ (c : Fin 2) (u : Qubits σ) (f : Fin 2) (J : Qubits β) (t : Qubits τ),
      Z = Fin.append (fun _ : Fin 1 => c) (mk u f J t) := by
  refine ⟨Z (Fin.castAdd _ 0), sReg (fun j => Z (Fin.natAdd 1 j)),
    fReg (fun j => Z (Fin.natAdd 1 j)), bReg (fun j => Z (Fin.natAdd 1 j)),
    tReg (fun j => Z (Fin.natAdd 1 j)), ?_⟩
  rw [mk_regs]
  exact split1_9 Z

lemma controlled_entry9 {n : ℕ} (W : Op n) (c c' : Fin 2) (z z' : Qubits n) :
    controlled W (Fin.append (fun _ : Fin 1 => c') z') (Fin.append (fun _ : Fin 1 => c) z) =
      if c' = c then (if c = 1 then W z' z else (1 : Op n) z' z) else 0 := by
  have e1 : (fun j => Fin.append (fun _ : Fin 1 => c') z' (Fin.natAdd 1 j)) = z' :=
    funext fun j => by simp
  have e2 : (fun j => Fin.append (fun _ : Fin 1 => c) z (Fin.natAdd 1 j)) = z :=
    funext fun j => by simp
  have e3 : Fin.append (fun _ : Fin 1 => c') z' (Fin.castAdd n 0) = c' := by simp
  have e4 : Fin.append (fun _ : Fin 1 => c) z (Fin.castAdd n 0) = c := by simp
  rw [QUBSIM.controlled_apply, e1, e2, e3, e4]
  fin_cases c <;> fin_cases c' <;> simp

lemma permSB_mk (q : Qubits σ × Qubits β → Qubits σ × Qubits β) (u u' : Qubits σ) (f f' : Fin 2)
    (J J' : Qubits β) (t t' : Qubits τ) :
    permSB τ q (mk u' f' J' t') (mk u f J t) =
      if u' = (q (u, J)).1 ∧ J' = (q (u, J)).2 ∧ f' = f ∧ t' = t then 1 else 0 := by
  have e : q (u, J) = (u', J') ↔ u' = (q (u, J)).1 ∧ J' = (q (u, J)).2 := by
    rw [Prod.ext_iff]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  simp only [permSB, of_apply, sReg_mk, bReg_mk, fReg_mk, tReg_mk, e, and_assoc]

lemma selectOp_mk (V : Qubits σ → Qubits β → Op (1 + τ)) (u u' : Qubits σ) (f f' : Fin 2)
    (J J' : Qubits β) (t t' : Qubits τ) :
    selectOp V (mk u' f' J' t') (mk u f J t) =
      if u' = u ∧ J' = J then V u J (yC f' t') (yC f t) else 0 := by
  simp only [selectOp, of_apply, sReg_mk, bReg_mk, ftReg_mk]
  by_cases h : u' = u ∧ J' = J
  · rw [ite_eq_left h, ite_eq_left h, h.1, h.2]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

lemma one_mk (u u' : Qubits σ) (f f' : Fin 2) (J J' : Qubits β) (t t' : Qubits τ) :
    (1 : Op ((σ + 1) + (β + τ))) (mk u' f' J' t') (mk u f J t) =
      if u' = u ∧ J' = J ∧ f' = f ∧ t' = t then 1 else 0 := by
  rw [Matrix.one_apply]
  have e : mk u' f' J' t' = mk u f J t ↔ u' = u ∧ J' = J ∧ f' = f ∧ t' = t := by
    rw [mk_inj]
    tauto
  simp only [e]

lemma one_yC (f f' : Fin 2) (t t' : Qubits τ) :
    (1 : Op (1 + τ)) (yC f' t') (yC f t) = if f' = f ∧ t' = t then 1 else 0 := by
  rw [Matrix.one_apply]
  simp only [yC_eq_iff]

lemma halOp0_yC (f f' : Fin 2) (t t' : Qubits τ) :
    HALMOSDIL.halOp (0 : Op τ) (yC f' t') (yC f t) = if f' = f + 1 ∧ t' = t then 1 else 0 := by
  rw [HALMOSDIL.padding_claim, reindex_apply, submatrix_apply]
  simp only [Fin.appendEquiv_symm_apply, kroneckerMap_apply, yC, Fin.append_left,
    Fin.append_right, Matrix.one_apply]
  simp only [op1, of_apply, pauliXMat]
  fin_cases f <;> fin_cases f' <;> simp

end Entries

/-! ## The operators of the circuits -/

section Ops

variable {σ β τ : ℕ}

/-- The flip bit: control `1` and an unused slot. -/
def flipBit (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) (x : Qubits (1 + (σ + β))) :
    Fin 2 :=
  if ctlOf x = 1 ∧ row (uOf x) (jOf x) = none then 1 else 0

/-- The permutation of addresses: `q` at control `1`, the identity at control `0`. -/
def piX (q : Qubits σ × Qubits β → Qubits σ × Qubits β) (x : Qubits (1 + (σ + β))) :
    Qubits (1 + (σ + β)) :=
  if ctlOf x = 1 then xC 1 (q (uOf x, jOf x)).1 (q (uOf x, jOf x)).2 else x

lemma piX_xC (q : Qubits σ × Qubits β → Qubits σ × Qubits β) (c : Fin 2) (u : Qubits σ)
    (J : Qubits β) : piX q (xC c u J) = if c = 1 then xC 1 (q (u, J)).1 (q (u, J)).2 else xC c u J := by
  rw [piX, ctlOf_xC, uOf_xC, jOf_xC]

lemma piX_invol {q : Qubits σ × Qubits β → Qubits σ × Qubits β} (hq : ∀ p, q (q p) = p)
    (x : Qubits (1 + (σ + β))) : piX q (piX q x) = x := by
  rw [← xC_split x, piX_xC]
  by_cases h : ctlOf x = 1
  · rw [ite_eq_left h, piX_xC, ite_eq_left rfl, Prod.mk.eta, hq, h]
  · rw [ite_eq_right h, piX_xC, ite_eq_right h]

/-- **The select operator of part 1's circuit is the controlled `SELECT`.** -/
theorem relOp_selOp (R : Qubits σ → Qubits β → Op (1 + τ)) (G : Qubits (1 + (σ + β)) → Op (1 + τ))
    (hG : ∀ c u J, G (xC c u J) = if c = 1 then R u J else 1) :
    relOp (eqC σ β τ) (selOp G) = controlled (selectOp R) := by
  ext Z' Z
  obtain ⟨c, u, f, J, t, rfl⟩ := exists_cmk Z
  obtain ⟨c', u', f', J', t', rfl⟩ := exists_cmk Z'
  rw [relOp_apply, LZ_mk, LZ_mk, selOp_append, controlled_entry9, hG, selectOp_mk, one_mk]
  simp only [xC_eq_iff]
  by_cases hc : c' = c
  · subst hc
    by_cases h1 : c' = 1
    · subst h1
      simp
    · simp only [h1, ite_false, true_and, ite_true]
      rw [one_yC]
      simp only [ite_and9]
  · simp [hc]

/-- **The flag flip is the controlled flip at unused slots.** -/
theorem relOp_flip (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) :
    relOp (eqC σ β τ) (permOp9 (flipPi (τ := τ) (flipBit row))) =
      controlled (selectOp (flipV (τ := τ) row)) := by
  ext Z' Z
  obtain ⟨c, u, f, J, t, rfl⟩ := exists_cmk Z
  obtain ⟨c', u', f', J', t', rfl⟩ := exists_cmk Z'
  rw [relOp_apply, LZ_mk, LZ_mk, permOp9, of_apply, flipPi_append, yC_add_single,
    controlled_entry9, selectOp_mk, one_mk]
  simp only [append_eq_append9, xC_eq_iff, yC_eq_iff, flipBit, ctlOf_xC, uOf_xC, jOf_xC]
  by_cases hc : c' = c
  · subst hc
    by_cases h1 : c' = 1
    · subst h1
      by_cases hr : row u J = none
      · simp only [flipV, hr, ite_true, true_and, halOp0_yC]
        by_cases e1 : u' = u <;> by_cases e2 : J' = J <;> simp [e1, e2]
      · simp only [flipV, hr, ite_false, true_and, and_false, add_zero, one_yC]
        by_cases e1 : u' = u <;> by_cases e2 : J' = J <;> simp [e1, e2]
    · simp only [h1, ite_false, false_and, add_zero, true_and]
      by_cases e1 : u' = u <;> by_cases e2 : J' = J <;> simp [e1, e2]
  · simp [hc]

/-- **The address permutation is the controlled `Π`.** -/
theorem relOp_perm (q : Qubits σ × Qubits β → Qubits σ × Qubits β) :
    relOp (eqC σ β τ) (permOp9 (permPi (τ := τ) (piX q))) = controlled (permSB τ q) := by
  ext Z' Z
  obtain ⟨c, u, f, J, t, rfl⟩ := exists_cmk Z
  obtain ⟨c', u', f', J', t', rfl⟩ := exists_cmk Z'
  rw [relOp_apply, LZ_mk, LZ_mk, permOp9, of_apply, permPi_append, controlled_entry9, permSB_mk,
    one_mk, piX_xC]
  simp only [append_eq_append9, yC_eq_iff]
  by_cases hc : c' = c
  · subst hc
    by_cases h1 : c' = 1
    · subst h1
      simp only [ite_true, xC_eq_iff, true_and, and_assoc]
    · simp only [h1, ite_false, xC_eq_iff, true_and, ite_true, and_assoc]
  · rw [ite_eq_right hc, ite_eq_right]
    rintro ⟨h, -⟩
    by_cases h1 : c = 1
    · rw [ite_eq_left h1, xC_eq_iff] at h
      exact hc (h.1.trans h1.symm)
    · rw [ite_eq_right h1, xC_eq_iff] at h
      exact hc h.1

end Ops

/-! ## The Hadamard layer is its own inverse -/

lemma hadLayer_symm (σ : ℕ) (u u' : Qubits σ) : star (hadLayer σ u' u) = hadLayer σ u u' := by
  simp only [hadLayer, of_apply, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
    map_neg, map_one]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma layerS_conjTranspose (σ β τ : ℕ) : (layerS σ β τ)ᴴ = layerS σ β τ := by
  ext z z'
  rw [conjTranspose_apply, layerS, of_apply, of_apply]
  by_cases h : fReg z' = fReg z ∧ bReg z' = bReg z ∧ tReg z' = tReg z
  · have h' : fReg z = fReg z' ∧ bReg z = bReg z' ∧ tReg z = tReg z' :=
      ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    rw [ite_eq_left h, ite_eq_left h', hadLayer_symm]
  · have h' : ¬(fReg z = fReg z' ∧ bReg z = bReg z' ∧ tReg z = tReg z') :=
      fun e => h ⟨e.1.symm, e.2.1.symm, e.2.2.symm⟩
    rw [ite_eq_right h, ite_eq_right h', star_zero]

lemma layerS_mul_self (σ β τ : ℕ) : layerS σ β τ * layerS σ β τ = 1 := by
  have h := layerS_mem σ β τ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, layerS_conjTranspose] at h
  exact h

end

end QAlgLib.LIUSELECT
