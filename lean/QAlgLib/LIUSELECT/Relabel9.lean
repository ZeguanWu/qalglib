import QAlgLib.LIUSELECT.Exact9

/-!
# LIUSELECT, part 2: placing exact programs on other wires (proof tools)

* Labels: `Fin.append` equalities, sums of `Pi.single`.
* `exactOp_relabel`: a program that is exact for `M` on `(a + w) + (B + 1)` wires (query, work,
  catalyst), placed with its query wires permuted by a bijection `eq` and its work wires inside a
  larger work register whose other qubits are clean, is exact for `M` with the query labels
  permuted (`relOp eq M`).
* `exactOp_selOp`: part 1's `ExactGiven` (address first, then target) as `ExactOp` for the select
  operator `selOp G = ∑_x |x⟩⟨x| ⊗ G_x`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

/-! ## Labels -/

lemma append_eq_append9 {m k : ℕ} {x x' : Qubits m} {y y' : Qubits k} :
    Fin.append x' y' = Fin.append x y ↔ x' = x ∧ y' = y := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · simpa using congrFun h (Fin.castAdd k i)
    · simpa using congrFun h (Fin.natAdd m j)
  · rintro ⟨rfl, rfl⟩
    rfl

lemma const1_eq9 {a b : Fin 2} : (fun _ : Fin 1 => a) = (fun _ => b) ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

lemma vec1_eq9 (a : Fin 2) : (![a] : Qubits 1) = fun _ => a := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

lemma split_append9 {m k : ℕ} (z : Qubits (m + k)) :
    ∃ (x : Qubits m) (y : Qubits k), z = Fin.append x y :=
  ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

lemma split1_9 {n : ℕ} (Z : Qubits (1 + n)) :
    Z = Fin.append (fun _ : Fin 1 => Z (Fin.castAdd n 0)) (fun j => Z (Fin.natAdd 1 j)) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := Z)]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]

lemma append_zero9 {m k : ℕ} : Fin.append (0 : Qubits m) (0 : Qubits k) = 0 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma sum_single_self9 {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {t : ι → Fin N}
    (ht : Function.Injective t) (v : ι → Fin 2) (i : ι) :
    (∑ j, (Pi.single (t j) (v j) : Qubits N)) (t i) = v i := by
  rw [Finset.sum_apply]
  simp [Pi.single_apply, ht.eq_iff]

lemma sum_single_off9 {ι : Type*} [Fintype ι] {N : ℕ} {t : ι → Fin N} (v : ι → Fin 2)
    {X : Fin N} (hX : ∀ j, t j ≠ X) : (∑ j, (Pi.single (t j) (v j) : Qubits N)) X = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Pi.single_apply, ite_eq_right (hX j).symm]

/-! ## Basis states -/

lemma lift_ket9 {k N : ℕ} (e : Fin k ↪ Fin N) (b : Qubits N) (v : Qubits k) :
    lift e b (ket v) = ket (fill e v b) := by
  ext x
  show lift e b (ket v) x = ket (fill e v b) x
  rw [lift_apply, ket_apply, ket_apply]
  by_cases hx : Agree e b x
  · rw [ite_eq_left hx]
    by_cases h : x ∘ e = v
    · subst h
      rw [fill_of_agree hx, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h]
      have : x ≠ fill e v b := fun h' => h (h' ▸ fill_comp e v b)
      rw [ite_eq_right this]
  · rw [ite_eq_right hx]
    have : x ≠ fill e v b := fun h' => hx (h' ▸ agree_fill e v b)
    rw [ite_eq_right this]

lemma lift_sum_smul9 {k N : ℕ} (e : Fin k ↪ Fin N) (b : Qubits N) {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s : ι → State k) : lift e b (∑ i, c i • s i) = ∑ i, c i • lift e b (s i) := by
  ext x
  by_cases hx : Agree e b x
  · simp [lift_apply, hx, Finset.sum_apply]
  · simp [lift_apply, hx, Finset.sum_apply]

lemma op_eq_permOp9 {n : ℕ} {M : Op n} {π : Qubits n → Qubits n}
    (h : ∀ z, act M (ket z) = ket (π z)) : M = permOp9 π := by
  ext z' z
  have h1 := congrArg (fun s : State n => s z') (h z)
  simp only [act_ket, ket_apply] at h1
  rw [permOp9, of_apply]
  exact h1

/-! ## Placing a program -/

section Relabel

variable {a a' w w' B : ℕ}

/-- The wires of a program on `(a + w) + (B + 1)` wires in `(a' + w') + (B + 1)`: the query
wires by the bijection `eq`, the work wires by `ew`, the catalyst in place. -/
def plW (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Fin ((a + w) + (B + 1)) → Fin ((a' + w') + (B + 1)) :=
  Fin.append (Fin.append (fun i => Fin.castAdd (B + 1) (Fin.castAdd w' (eq i)))
    (fun j => Fin.castAdd (B + 1) (Fin.natAdd a' (ew j)))) (fun l => Fin.natAdd (a' + w') l)

lemma plW_inj (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Function.Injective (plW eq ew B) := by
  refine append_inj9 (append_inj9 ?_ ?_ ?_) ?_ ?_
  · intro i j h
    simpa using h
  · intro i j h
    simpa using h
  · intro i j h
    simp [Fin.ext_iff] at h
    omega
  · intro i j h
    simpa using h
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> intro h <;>
      simp [Fin.ext_iff] at h <;> omega

/-- The placement as an embedding. -/
def plE (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Fin ((a + w) + (B + 1)) ↪ Fin ((a' + w') + (B + 1)) :=
  ⟨plW eq ew B, plW_inj eq ew B⟩

@[simp] lemma plE_q (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (i : Fin a) :
    plE eq ew B (Fin.castAdd (B + 1) (Fin.castAdd w i)) =
      Fin.castAdd (B + 1) (Fin.castAdd w' (eq i)) := by
  simp [plE, plW]

@[simp] lemma plE_w (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (j : Fin w) :
    plE eq ew B (Fin.castAdd (B + 1) (Fin.natAdd a j)) =
      Fin.castAdd (B + 1) (Fin.natAdd a' (ew j)) := by
  simp [plE, plW]

@[simp] lemma plE_c (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (l : Fin (B + 1)) :
    plE eq ew B (Fin.natAdd (a + w) l) = Fin.natAdd (a' + w') l := by
  simp [plE, plW]

lemma fill_plE (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (Z : Qubits a') (k : Qubits (B + 1)) :
    fill (plE eq ew B) (Fin.append (Fin.append (Z ∘ eq) (0 : Qubits w)) k) 0 =
      Fin.append (Fin.append Z (0 : Qubits w')) k := by
  have hA : Agree (plE eq ew B) 0 (Fin.append (Fin.append Z (0 : Qubits w')) k) := by
    intro X hX
    revert hX
    refine Fin.addCases (fun X => ?_) (fun l => ?_) X
    · refine Fin.addCases (fun q => ?_) (fun j => ?_) X
      · intro h
        have h1 := plE_q (B := B) eq ew (eq.symm q)
        rw [Equiv.apply_symm_apply] at h1
        exact absurd h1 (h _)
      · intro _
        simp
    · intro h
      exact absurd (plE_c (B := B) eq ew l) (h _)
  have hC : Fin.append (Fin.append Z (0 : Qubits w')) k ∘ plE eq ew B =
      Fin.append (Fin.append (Z ∘ eq) (0 : Qubits w)) k := by
    funext X
    refine Fin.addCases (fun X => ?_) (fun l => ?_) X
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) X <;> simp
    · simp
  rw [← hC, fill_of_agree hA]

lemma lift_inSt9 (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w') (Z : Qubits a') :
    lift (plE eq ew B) 0 (inSt w B (ket (Z ∘ eq))) = inSt w' B (ket Z) := by
  rw [inSt_ket, inSt_ket, lift_sum_smul9]
  simp only [lift_ket9, fill_plE]

/-- The operator `M` with the query labels permuted by `eq`. -/
def relOp (eq : Fin a ≃ Fin a') (M : Op a) : Op a' :=
  Matrix.of fun Z' Z => M (Z' ∘ eq) (Z ∘ eq)

lemma relOp_apply (eq : Fin a ≃ Fin a') (M : Op a) (Z' Z : Qubits a') :
    relOp eq M Z' Z = M (Z' ∘ eq) (Z ∘ eq) :=
  rfl

/-- The labels of the two orders, matched by `eq`. -/
def labEquiv (eq : Fin a ≃ Fin a') : Qubits a' ≃ Qubits a where
  toFun Z := Z ∘ eq
  invFun z := z ∘ eq.symm
  left_inv Z := by
    funext i
    simp
  right_inv z := by
    funext i
    simp

lemma relOp_mul (eq : Fin a ≃ Fin a') (M M' : Op a) :
    relOp eq (M * M') = relOp eq M * relOp eq M' := by
  ext Z' Z
  rw [relOp_apply, mul_apply, mul_apply]
  exact (Fintype.sum_equiv (labEquiv eq) _ _ fun _ => rfl).symm

lemma relOp_refl (M : Op a) : relOp (Equiv.refl (Fin a)) M = M := by
  ext Z' Z
  rfl

/-- **A placed program is exact for the relabelled operator.** -/
theorem exactOp_relabel (eq : Fin a ≃ Fin a') (ew : Fin w ↪ Fin w')
    {C : Program ((a + w) + (B + 1))} {M : Op a} (h : ExactOp C M) :
    ExactOp (Circuit.mapWires (plE eq ew B) C) (relOp eq M) := by
  refine exactOp_of_ket fun Z => ?_
  rw [progOp_mapWires, ← lift_inSt9 eq ew Z, act_embed_lift]
  have h1 : act (progOp C) (inSt w B (ket (Z ∘ eq))) = inSt w B (act M (ket (Z ∘ eq))) :=
    h (ket (Z ∘ eq))
  rw [h1, eq_sum_ket (act M (ket (Z ∘ eq))), eq_sum_ket (act (relOp eq M) (ket Z))]
  simp only [inSt_sum, lift_sum_smul9]
  refine Fintype.sum_equiv (labEquiv eq).symm _ _ fun z => ?_
  have e1 : (z ∘ eq.symm) ∘ eq = z := by
    funext i
    simp
  show (act M (ket (Z ∘ eq))) z • lift (plE eq ew B) 0 (inSt w B (ket z)) =
    (act (relOp eq M) (ket Z)) (z ∘ eq.symm) • inSt w' B (ket (z ∘ eq.symm))
  rw [← lift_inSt9 eq ew (z ∘ eq.symm), e1, act_ket, act_ket]
  simp only [relOp_apply, e1]

end Relabel

/-! ## The select operator of part 1's circuits -/

/-- `∑_x |x⟩⟨x| ⊗ G_x`, the address first. -/
def selOp {μ κ : ℕ} (G : Qubits μ → Op κ) : Op (μ + κ) :=
  Matrix.of fun z' z =>
    if (fun i => z' (Fin.castAdd κ i)) = (fun i => z (Fin.castAdd κ i)) then
      G (fun i => z (Fin.castAdd κ i)) (fun j => z' (Fin.natAdd μ j)) (fun j => z (Fin.natAdd μ j))
    else 0

lemma selOp_append {μ κ : ℕ} (G : Qubits μ → Op κ) (x x' : Qubits μ) (y y' : Qubits κ) :
    selOp G (Fin.append x' y') (Fin.append x y) = if x' = x then G x y' y else 0 := by
  have e1 : (fun i => Fin.append x' y' (Fin.castAdd κ i)) = x' := funext fun i => by simp
  have e2 : (fun i => Fin.append x y (Fin.castAdd κ i)) = x := funext fun i => by simp
  have e3 : (fun j => Fin.append x' y' (Fin.natAdd μ j)) = y' := funext fun j => by simp
  have e4 : (fun j => Fin.append x y (Fin.natAdd μ j)) = y := funext fun j => by simp
  rw [selOp, of_apply, e1, e2, e3, e4]

lemma act_selOp_ket {μ κ : ℕ} (G : Qubits μ → Op κ) (x : Qubits μ) (y : Qubits κ) :
    act (selOp G) (ket (Fin.append x y)) = tensor (ket x) (act (G x) (ket y)) := by
  ext z
  obtain ⟨x', y', rfl⟩ := split_append9 z
  rw [tensor_apply, act_ket, act_ket]
  have e1 : (fun i => Fin.append x' y' (Fin.castAdd κ i)) = x' := funext fun i => by simp
  have e3 : (fun j => Fin.append x' y' (Fin.natAdd μ j)) = y' := funext fun j => by simp
  rw [e1, e3, ket_apply]
  show selOp G (Fin.append x' y') (Fin.append x y) = (if x' = x then 1 else 0) * G x y' y
  rw [selOp_append]
  by_cases h : x' = x
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- **Part 1's `ExactGiven` as `ExactOp`.** -/
theorem exactOp_selOp {μ κ w B : ℕ} {C : Program (((μ + κ) + w) + (B + 1))}
    {G : Qubits μ → Op κ} (h : ExactGiven C G) : ExactOp C (selOp G) := by
  refine exactOp_of_ket fun z => ?_
  obtain ⟨x, y, rfl⟩ := split_append9 z
  rw [act_selOp_ket]
  have h1 := h x (ket y)
  rw [tensor_ket] at h1
  exact h1

end

end QAlgLib.LIUSELECT
