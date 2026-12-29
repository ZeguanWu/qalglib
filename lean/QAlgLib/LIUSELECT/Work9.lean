import QAlgLib.LIUSELECT.Relabel9

/-!
# LIUSELECT, part 2: the flag flip and the address permutation as lookup circuits (proof)

The layout of this file: the address `x` (`1 + (σ + β)` qubits: the control, then the slot `S` and
the block label `B`), the target `y` (`1 + τ` qubits: the flag `F`, then the position `T`), the
work register of part 1's select circuit (`wc` qubits, clean), the work qubits of two lookups
(`Wk9`: an `r`-qubit register `R` with `r = 1 + (σ + β)` and its lookup's ancillas `AP`; one bit
and its lookup's ancillas `AF`), and the catalyst.

* `exactOp_flip9` (Liu26 p. 18): "Compute a bit indicating whether the address is unused, apply
  `X_F` conditioned on this bit, and uncompute the bit": a lookup writes the bit `f(x)` into a work
  qubit, a CNOT adds it to the flag, the same lookup erases it.
* `exactOp_perm9` (Liu26 p. 17): "Introduce a second `r`-qubit register initialized to `|0^r⟩`.
  Compute `q(x)` into this register, swap the two registers, and use a second Boolean lookup to
  erase the old address: `|x⟩|0^r⟩ ↦ |x⟩|q(x)⟩ ↦ |q(x)⟩|x⟩ ↦ |q(x)⟩|x ⊕ q(q(x))⟩ = |q(x)⟩|0^r⟩`",
  for an involution `p` of the address. The swapped register is the whole address, the control
  included (the table copies the control bit), so that `r ≥ 1` also when `Dm = 1`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL

noncomputable section

lemma fin2_add_self9 (b : Fin 2) : b + b = 0 := by
  have : ∀ b : Fin 2, b + b = 0 := by decide
  exact this b

/-! ## A swap of two registers by CNOT arrays -/

/-- The swap of the wires `s i` and `t i` for every `i`, by three CNOT arrays. -/
def swapArr {ι : Type} [Fintype ι] {N : ℕ} (s t : ι → Fin N) : Program N :=
  cnotArray s t 1 ++ cnotArray t s 1 ++ cnotArray s t 1

lemma tCount_swapArr {ι : Type} [Fintype ι] {N : ℕ} (s t : ι → Fin N) :
    tCount (swapArr s t) = 0 := by
  rw [swapArr, tCount_append, tCount_append, tCount_cnotArray, tCount_cnotArray]

lemma maps_swapArr {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s t : ι → Fin N}
    (hs : Function.Injective s) (ht : Function.Injective t) (hst : ∀ i j, s i ≠ t j)
    (y : Qubits N) :
    ∃ y' : Qubits N, Maps (swapArr s t) y y' ∧ (∀ i, y' (s i) = y (t i)) ∧
      (∀ i, y' (t i) = y (s i)) ∧ ∀ X, (∀ i, s i ≠ X) → (∀ i, t i ≠ X) → y' X = y X := by
  have hts : ∀ i j, t i ≠ s j := fun i j h => hst j i h.symm
  set y₁ : Qubits N := y + ∑ i, (Pi.single (t i) (y (s i) * (1 : ι → Fin 2) i) : Qubits N)
    with hy₁
  set y₂ : Qubits N := y₁ + ∑ i, (Pi.single (s i) (y₁ (t i) * (1 : ι → Fin 2) i) : Qubits N)
    with hy₂
  set y₃ : Qubits N := y₂ + ∑ i, (Pi.single (t i) (y₂ (s i) * (1 : ι → Fin 2) i) : Qubits N)
    with hy₃
  have h12 : ∀ i, y₁ (s i) = y (s i) := fun i => by
    rw [hy₁, Pi.add_apply, sum_single_off9 _ fun j => hts j i, add_zero]
  have h11 : ∀ i, y₁ (t i) = y (t i) + y (s i) := fun i => by
    rw [hy₁, Pi.add_apply, sum_single_self9 ht, Pi.one_apply, mul_one]
  have h21 : ∀ i, y₂ (s i) = y (t i) := fun i => by
    rw [hy₂, Pi.add_apply, sum_single_self9 hs, Pi.one_apply, mul_one, h12, h11]
    have : ∀ a b : Fin 2, a + (b + a) = b := by decide
    exact this _ _
  have h22 : ∀ i, y₂ (t i) = y (t i) + y (s i) := fun i => by
    rw [hy₂, Pi.add_apply, sum_single_off9 _ fun j => hst j i, add_zero, h11]
  refine ⟨y₃, ?_, fun i => ?_, fun i => ?_, fun X hX1 hX2 => ?_⟩
  · exact ((maps_cnotArray s t 1 hst y).append (maps_cnotArray t s 1 hts y₁)).append
      (maps_cnotArray s t 1 hst y₂)
  · rw [hy₃, Pi.add_apply, sum_single_off9 _ fun j => hts j i, add_zero, h21]
  · rw [hy₃, Pi.add_apply, sum_single_self9 ht, Pi.one_apply, mul_one, h22, h21]
    have : ∀ a b : Fin 2, a + b + a = b := by decide
    exact this _ _
  · rw [hy₃, Pi.add_apply, sum_single_off9 _ hX2, add_zero, hy₂, Pi.add_apply,
      sum_single_off9 _ hX1, add_zero, hy₁, Pi.add_apply, sum_single_off9 _ hX2, add_zero]

/-! ## The layout -/

/-- The work qubits of the two lookups: the register `R` and its lookup's ancillas; the flag bit
and its lookup's ancillas. -/
abbrev Wk9 (σ β : ℕ) (AP AF : Type) : Type := (Fin (1 + (σ + β)) ⊕ AP) ⊕ (Unit ⊕ AF)

section Layout

variable {σ β τ B wc : ℕ} {AP AF : Type} [Fintype AP] [Fintype AF]

/-- The work qubits of the lookups as wires. -/
def eX9 : Wk9 σ β AP AF ≃ Fin (Fintype.card (Wk9 σ β AP AF)) :=
  Fintype.equivFin _

/-- The basis label: address `x`, target `y`, select work clean, lookup work `D`, catalyst `k`. -/
def lab9 (wc : ℕ) (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (D : Wk9 σ β AP AF → Fin 2)
    (k : Qubits (B + 1)) :
    Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Fin.append (Fin.append (Fin.append x y) (Fin.append (0 : Qubits wc) (D ∘ eX9.symm))) k

/-- Address wire `i`. -/
def aW9 (i : Fin (1 + (σ + β))) :
    Fin ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.castAdd _ (Fin.castAdd (1 + τ) i))

/-- Target wire `j`. -/
def tW9 (j : Fin (1 + τ)) :
    Fin ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.castAdd _ (Fin.natAdd (1 + (σ + β)) j))

/-- The wire of the lookup work qubit `a`. -/
def xW9 (a : Wk9 σ β AP AF) :
    Fin ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)) :=
  Fin.castAdd (B + 1) (Fin.natAdd ((1 + (σ + β)) + (1 + τ)) (Fin.natAdd wc (eX9 a)))

@[simp] lemma lab9_aW (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (D : Wk9 σ β AP AF → Fin 2)
    (k : Qubits (B + 1)) (i : Fin (1 + (σ + β))) : lab9 wc x y D k (aW9 i) = x i := by
  simp [lab9, aW9]

@[simp] lemma lab9_tW (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (D : Wk9 σ β AP AF → Fin 2)
    (k : Qubits (B + 1)) (j : Fin (1 + τ)) : lab9 wc x y D k (tW9 j) = y j := by
  simp [lab9, tW9]

@[simp] lemma lab9_xW (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (D : Wk9 σ β AP AF → Fin 2)
    (k : Qubits (B + 1)) (a : Wk9 σ β AP AF) : lab9 wc x y D k (xW9 a) = D a := by
  simp [lab9, xW9]

lemma lab9_zero (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (k : Qubits (B + 1)) :
    lab9 wc x y (0 : Wk9 σ β AP AF → Fin 2) k = Fin.append (Fin.append (Fin.append x y) 0) k := by
  rw [lab9]
  congr 2
  exact append_zero9

@[simp] lemma xW9_inj {a a' : Wk9 σ β AP AF} :
    xW9 (τ := τ) (B := B) (wc := wc) a = xW9 a' ↔ a = a' := by
  simp [xW9]

@[simp] lemma aW9_inj {i i' : Fin (1 + (σ + β))} :
    aW9 (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF) i = aW9 i' ↔ i = i' := by
  simp [aW9]

@[simp] lemma aW9_ne_xW9 (i : Fin (1 + (σ + β))) (a : Wk9 σ β AP AF) :
    aW9 (τ := τ) (B := B) (wc := wc) i ≠ xW9 a := by
  simp [aW9, xW9, Fin.ext_iff]
  omega

@[simp] lemma xW9_ne_aW9 (i : Fin (1 + (σ + β))) (a : Wk9 σ β AP AF) :
    xW9 (τ := τ) (B := B) (wc := wc) a ≠ aW9 i :=
  fun h => aW9_ne_xW9 i a h.symm

@[simp] lemma tW9_ne_xW9 (j : Fin (1 + τ)) (a : Wk9 σ β AP AF) :
    tW9 (τ := τ) (B := B) (wc := wc) j ≠ xW9 a := by
  simp [tW9, xW9, Fin.ext_iff]
  omega

@[simp] lemma xW9_ne_tW9 (j : Fin (1 + τ)) (a : Wk9 σ β AP AF) :
    xW9 (τ := τ) (B := B) (wc := wc) a ≠ tW9 j :=
  fun h => tW9_ne_xW9 j a h.symm

@[simp] lemma aW9_ne_tW9 (i : Fin (1 + (σ + β))) (j : Fin (1 + τ)) :
    aW9 (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF) i ≠ tW9 j := by
  simp [aW9, tW9, Fin.ext_iff]
  omega

@[simp] lemma tW9_inj {j j' : Fin (1 + τ)} :
    tW9 (σ := σ) (β := β) (B := B) (wc := wc) (AP := AP) (AF := AF) j = tW9 j' ↔ j = j' := by
  simp [tW9]

lemma xW9_ne_core (a : Wk9 σ β AP AF) (j : Fin wc) :
    xW9 (τ := τ) (B := B) a ≠ Fin.castAdd (B + 1) (Fin.natAdd _ (Fin.castAdd _ j)) := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [xW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := j.isLt
  omega

lemma xW9_ne_cat (a : Wk9 σ β AP AF) (l : Fin (B + 1)) :
    xW9 (τ := τ) (wc := wc) a ≠ Fin.natAdd _ l := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [xW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := (eX9 a).isLt
  omega

lemma tW9_ne_core (j₀ : Fin (1 + τ)) (j : Fin wc) :
    tW9 (σ := σ) (β := β) (B := B) (AP := AP) (AF := AF) j₀ ≠
      Fin.castAdd (B + 1) (Fin.natAdd _ (Fin.castAdd _ j)) := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [tW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := j₀.isLt
  omega

lemma tW9_ne_cat (j₀ : Fin (1 + τ)) (l : Fin (B + 1)) :
    tW9 (σ := σ) (β := β) (wc := wc) (AP := AP) (AF := AF) j₀ ≠ Fin.natAdd _ l := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [tW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := j₀.isLt
  omega

lemma aW9_ne_core (i : Fin (1 + (σ + β))) (j : Fin wc) :
    aW9 (τ := τ) (B := B) (AP := AP) (AF := AF) i ≠
      Fin.castAdd (B + 1) (Fin.natAdd _ (Fin.castAdd _ j)) := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [aW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := i.isLt
  omega

lemma aW9_ne_cat (i : Fin (1 + (σ + β))) (l : Fin (B + 1)) :
    aW9 (τ := τ) (wc := wc) (AP := AP) (AF := AF) i ≠ Fin.natAdd _ l := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [aW9, Fin.val_castAdd, Fin.val_natAdd] at h1
  have h2 := i.isLt
  omega

/-- Two labels are equal when they agree on the address, the target, the select work qubits, the
lookup work qubits and the catalyst. -/
lemma lab9_ext {Y Y' : Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) +
      (B + 1))}
    (h1 : ∀ i, Y (aW9 i) = Y' (aW9 i)) (h2 : ∀ j, Y (tW9 j) = Y' (tW9 j))
    (h3 : ∀ j : Fin wc, Y (Fin.castAdd (B + 1) (Fin.natAdd _ (Fin.castAdd _ j))) =
      Y' (Fin.castAdd (B + 1) (Fin.natAdd _ (Fin.castAdd _ j))))
    (h4 : ∀ a, Y (xW9 a) = Y' (xW9 a)) (h5 : ∀ l : Fin (B + 1), Y (Fin.natAdd _ l) = Y' (Fin.natAdd _ l)) :
    Y = Y' := by
  funext X
  refine Fin.addCases (fun X => ?_) (fun l => h5 l) X
  refine Fin.addCases (fun X => ?_) (fun X => ?_) X
  · refine Fin.addCases (fun i => h1 i) (fun j => h2 j) X
  · refine Fin.addCases (fun j => h3 j) (fun e => ?_) X
    have := h4 (eX9.symm e)
    simpa [xW9] using this

/-- The lookup work content: `v` in `R`, `b` in the flag bit, the ancillas clean. -/
def content9 (v : Qubits (1 + (σ + β))) (b : Fin 2) : Wk9 σ β AP AF → Fin 2
  | Sum.inl (Sum.inl j) => v j
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inl _) => b
  | Sum.inr (Sum.inr _) => 0

lemma content9_zero : content9 (AP := AP) (AF := AF) (0 : Qubits (1 + (σ + β))) 0 = 0 := by
  funext a
  rcases a with (j | a) | (u | a) <;> rfl

variable (x : Qubits (1 + (σ + β))) (y : Qubits (1 + τ)) (k : Qubits (B + 1))

/-- Adding into the register `R`. -/
lemma lab9_add_R (v w : Qubits (1 + (σ + β))) (b : Fin 2) :
    lab9 wc x y (content9 (AP := AP) (AF := AF) v b) k +
        ∑ j, (Pi.single (xW9 (Sum.inl (Sum.inl j))) (w j) :
          Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1))) =
      lab9 wc x y (content9 (v + w) b) k := by
  refine lab9_ext (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun a => ?_) (fun l => ?_)
  · rw [Pi.add_apply, sum_single_off9 _ fun j => xW9_ne_aW9 i _, add_zero, lab9_aW, lab9_aW]
  · rw [Pi.add_apply, sum_single_off9 _ fun j' => xW9_ne_tW9 j _, add_zero, lab9_tW, lab9_tW]
  · rw [Pi.add_apply, sum_single_off9 _ fun j' => xW9_ne_core _ j, add_zero]
    simp [lab9]
  · rw [Pi.add_apply, lab9_xW, lab9_xW]
    rcases a with (j | a) | (u | a)
    · rw [sum_single_self9 (t := fun j => xW9 (Sum.inl (Sum.inl j))) (fun a b h => by simpa using h)]
      rfl
    · rw [sum_single_off9 _ fun j => by simp, add_zero]
      rfl
    · rw [sum_single_off9 _ fun j => by simp, add_zero]
      rfl
    · rw [sum_single_off9 _ fun j => by simp, add_zero]
      rfl
  · rw [Pi.add_apply, sum_single_off9 _ fun j' => xW9_ne_cat _ l, add_zero]
    simp [lab9]

/-- Adding into the flag bit. -/
lemma lab9_add_bit (v : Qubits (1 + (σ + β))) (b e : Fin 2) :
    lab9 wc x y (content9 (AP := AP) (AF := AF) v b) k +
        ∑ _j : Fin 1, (Pi.single (xW9 (Sum.inr (Sum.inl ()))) e :
          Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1))) =
      lab9 wc x y (content9 v (b + e)) k := by
  rw [Fin.sum_univ_one]
  refine lab9_ext (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun a => ?_) (fun l => ?_)
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (aW9_ne_xW9 i _), add_zero, lab9_aW, lab9_aW]
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (tW9_ne_xW9 j _), add_zero, lab9_tW, lab9_tW]
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (xW9_ne_core _ j).symm, add_zero]
    simp [lab9]
  · rw [Pi.add_apply, lab9_xW, lab9_xW, Pi.single_apply]
    rcases a with (j | a) | (u | a)
    · rw [ite_eq_right (by simp), add_zero]
      rfl
    · rw [ite_eq_right (by simp), add_zero]
      rfl
    · rw [ite_eq_left (by simp)]
      rfl
    · rw [ite_eq_right (by simp), add_zero]
      rfl
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (xW9_ne_cat _ l).symm, add_zero]
    simp [lab9]

/-- Adding into the target. -/
lemma lab9_add_tgt (D : Wk9 σ β AP AF → Fin 2) (j₀ : Fin (1 + τ)) (e : Fin 2) :
    lab9 wc x y D k + Pi.single (tW9 j₀) e = lab9 wc x (y + Pi.single j₀ e) D k := by
  refine lab9_ext (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun a => ?_) (fun l => ?_)
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (aW9_ne_tW9 i _), add_zero, lab9_aW, lab9_aW]
  · rw [Pi.add_apply, lab9_tW, lab9_tW, Pi.add_apply, Pi.single_apply, Pi.single_apply]
    simp only [tW9_inj]
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (tW9_ne_core j₀ j).symm, add_zero]
    simp [lab9]
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (xW9_ne_tW9 j₀ a), add_zero, lab9_xW,
      lab9_xW]
  · rw [Pi.add_apply, Pi.single_apply, ite_eq_right (tW9_ne_cat j₀ l).symm, add_zero]
    simp [lab9]

end Layout

/-! ## The two circuits -/

section Circuits

variable {σ β τ B wc : ℕ} {AP AF : Type} [Fintype AP] [Fintype AF]

/-- The label map of the flag flip: `F ↦ F ⊕ f(x)`. -/
def flipPi (fF : Qubits (1 + (σ + β)) → Fin 2) (z : Qubits ((1 + (σ + β)) + (1 + τ))) :
    Qubits ((1 + (σ + β)) + (1 + τ)) :=
  Fin.append (fun i => z (Fin.castAdd (1 + τ) i))
    ((fun j => z (Fin.natAdd (1 + (σ + β)) j)) +
      Pi.single (Fin.castAdd τ 0) (fF fun i => z (Fin.castAdd (1 + τ) i)))

lemma flipPi_append (fF : Qubits (1 + (σ + β)) → Fin 2) (x : Qubits (1 + (σ + β)))
    (y : Qubits (1 + τ)) :
    flipPi fF (Fin.append x y) = Fin.append x (y + Pi.single (Fin.castAdd τ 0) (fF x)) := by
  have e1 : (fun i => Fin.append x y (Fin.castAdd (1 + τ) i)) = x := funext fun i => by simp
  have e2 : (fun j => Fin.append x y (Fin.natAdd (1 + (σ + β)) j)) = y := funext fun j => by simp
  rw [flipPi, e1, e2]

/-- The label map of the address permutation: `x ↦ p(x)`. -/
def permPi (p : Qubits (1 + (σ + β)) → Qubits (1 + (σ + β)))
    (z : Qubits ((1 + (σ + β)) + (1 + τ))) : Qubits ((1 + (σ + β)) + (1 + τ)) :=
  Fin.append (p fun i => z (Fin.castAdd (1 + τ) i)) (fun j => z (Fin.natAdd (1 + (σ + β)) j))

lemma permPi_append (p : Qubits (1 + (σ + β)) → Qubits (1 + (σ + β))) (x : Qubits (1 + (σ + β)))
    (y : Qubits (1 + τ)) : permPi p (Fin.append x y) = Fin.append (p x) y := by
  have e1 : (fun i => Fin.append x y (Fin.castAdd (1 + τ) i)) = x := funext fun i => by simp
  have e2 : (fun j => Fin.append x y (Fin.natAdd (1 + (σ + β)) j)) = y := funext fun j => by simp
  rw [permPi, e1, e2]

/-- **The flag flip** (Liu26 p. 18): the lookup of the bit, a CNOT onto the flag, the lookup again.
-/
theorem exactOp_flip9 (fF : Qubits (1 + (σ + β)) → Fin 2)
    (LF : Program ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)))
    (hLF : ∀ Y : Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) +
        (B + 1)), (∀ a, Y (xW9 (Sum.inr (Sum.inr a))) = 0) →
      Maps LF Y (Y + ∑ _j : Fin 1, Pi.single (xW9 (Sum.inr (Sum.inl ()))) (fF fun i => Y (aW9 i)))) :
    ExactOp (LF ++ ctCNOT (xW9 (Sum.inr (Sum.inl ()))) (tW9 (Fin.castAdd τ 0)) ++ LF)
      (permOp9 (flipPi fF)) := by
  refine exactOp_perm fun z k => ?_
  obtain ⟨x, y, rfl⟩ := split_append9 z
  rw [flipPi_append, ← lab9_zero (AP := AP) (AF := AF) (wc := wc), ← lab9_zero (AP := AP) (AF := AF),
    ← content9_zero]
  have hx : ∀ (y' : Qubits (1 + τ)) (v : Qubits (1 + (σ + β))) (b : Fin 2),
      (fun i => lab9 wc x y' (content9 (AP := AP) (AF := AF) v b) k (aW9 i)) = x :=
    fun y' v b => funext fun i => lab9_aW _ _ _ _ i
  have h1 := hLF (lab9 wc x y (content9 0 0) k) (fun a => by rw [lab9_xW]; rfl)
  rw [hx, lab9_add_bit, zero_add] at h1
  have h2 := maps_CNOT (xW9_ne_tW9 (B := B) (wc := wc) (Fin.castAdd τ 0) (Sum.inr (Sum.inl ())))
    (lab9 wc x y (content9 (AP := AP) (AF := AF) 0 (fF x)) k)
  rw [lab9_xW, lab9_add_tgt] at h2
  have h3 := hLF (lab9 wc x (y + Pi.single (Fin.castAdd τ 0) (fF x)) (content9 0 (fF x)) k)
    (fun a => by rw [lab9_xW]; rfl)
  rw [hx, lab9_add_bit, fin2_add_self9 (fF x)] at h3
  exact (h1.append h2).append h3

/-- **The address permutation on basis states** (Liu26 p. 17): the lookup of `p(x)` into `R`, the
swap of the address and `R`, the same lookup again, which erases `R` as `p(p(x)) = x`; the work
qubits are clean before and after, and the last `B + 1` wires are untouched. -/
theorem maps_perm9 (p : Qubits (1 + (σ + β)) → Qubits (1 + (σ + β))) (hp : ∀ x, p (p x) = x)
    (LP : Program ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)))
    (hLP : ∀ Y : Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) +
        (B + 1)), (∀ a, Y (xW9 (Sum.inl (Sum.inr a))) = 0) →
      Maps LP Y (Y + ∑ j, Pi.single (xW9 (Sum.inl (Sum.inl j))) (p (fun i => Y (aW9 i)) j)))
    (z : Qubits ((1 + (σ + β)) + (1 + τ))) (k : Qubits (B + 1)) :
    Maps (LP ++ swapArr (fun i => xW9 (Sum.inl (Sum.inl i))) aW9 ++ LP)
      (Fin.append (Fin.append z 0) k) (Fin.append (Fin.append (permPi (τ := τ) p z) 0) k) := by
  obtain ⟨x, y, rfl⟩ := split_append9 z
  rw [permPi_append, ← lab9_zero (AP := AP) (AF := AF) (wc := wc), ← lab9_zero (AP := AP) (AF := AF),
    ← content9_zero]
  have hx : ∀ (x' : Qubits (1 + (σ + β))) (y' : Qubits (1 + τ)) (v : Qubits (1 + (σ + β)))
      (b : Fin 2), (fun i => lab9 wc x' y' (content9 (AP := AP) (AF := AF) v b) k (aW9 i)) = x' :=
    fun x' y' v b => funext fun i => lab9_aW _ _ _ _ i
  have h1 := hLP (lab9 wc x y (content9 0 0) k) (fun a => by rw [lab9_xW]; rfl)
  rw [hx, lab9_add_R, zero_add] at h1
  have hs : Function.Injective fun i : Fin (1 + (σ + β)) =>
      xW9 (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF) (Sum.inl (Sum.inl i)) :=
    fun i i' h => by simpa using h
  have ht : Function.Injective
      (aW9 (σ := σ) (β := β) (τ := τ) (B := B) (wc := wc) (AP := AP) (AF := AF)) :=
    fun i i' h => by simpa using h
  obtain ⟨Y, h2, hYs, hYt, hYo⟩ := maps_swapArr hs ht (fun i j => xW9_ne_aW9 j _)
    (lab9 wc x y (content9 (AP := AP) (AF := AF) (p x) 0) k)
  have hY : Y = lab9 wc (p x) y (content9 (AP := AP) (AF := AF) x 0) k := by
    refine lab9_ext (fun i => ?_) (fun j => ?_) (fun j => ?_) (fun a => ?_) (fun l => ?_)
    · rw [hYt i, lab9_xW, lab9_aW]
      rfl
    · rw [hYo _ (fun i => xW9_ne_tW9 j _) (fun i => aW9_ne_tW9 i j), lab9_tW, lab9_tW]
    · rw [hYo _ (fun i => xW9_ne_core _ j) (fun i => aW9_ne_core i j)]
      simp [lab9]
    · rcases a with (j | a) | (u | a)
      · rw [hYs j, lab9_aW, lab9_xW]
        rfl
      · rw [hYo _ (fun i => by simp) (fun i => aW9_ne_xW9 i _), lab9_xW, lab9_xW]
        rfl
      · rw [hYo _ (fun i => by simp) (fun i => aW9_ne_xW9 i _), lab9_xW, lab9_xW]
        rfl
      · rw [hYo _ (fun i => by simp) (fun i => aW9_ne_xW9 i _), lab9_xW, lab9_xW]
        rfl
    · rw [hYo _ (fun i => xW9_ne_cat _ l) (fun i => aW9_ne_cat i l)]
      simp [lab9]
  rw [hY] at h2
  have h3 := hLP (lab9 wc (p x) y (content9 x 0) k) (fun a => by rw [lab9_xW]; rfl)
  rw [hx, lab9_add_R, hp, qubits_add_self] at h3
  exact (h1.append h2).append h3

/-- **The address permutation** (Liu26 p. 17), exact given the catalyst. -/
theorem exactOp_perm9 (p : Qubits (1 + (σ + β)) → Qubits (1 + (σ + β))) (hp : ∀ x, p (p x) = x)
    (LP : Program ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) + (B + 1)))
    (hLP : ∀ Y : Qubits ((((1 + (σ + β)) + (1 + τ)) + (wc + Fintype.card (Wk9 σ β AP AF))) +
        (B + 1)), (∀ a, Y (xW9 (Sum.inl (Sum.inr a))) = 0) →
      Maps LP Y (Y + ∑ j, Pi.single (xW9 (Sum.inl (Sum.inl j))) (p (fun i => Y (aW9 i)) j))) :
    ExactOp (LP ++ swapArr (fun i => xW9 (Sum.inl (Sum.inl i))) aW9 ++ LP)
      (permOp9 (permPi (τ := τ) p)) :=
  exactOp_perm fun z k => maps_perm9 p hp LP hLP z k

lemma tCount_flip9 {N : ℕ} (LF : Program N) (d f : Fin N) :
    tCount (LF ++ ctCNOT d f ++ LF) = 2 * tCount LF := by
  rw [tCount_append, tCount_append, tCount_ctCNOT]
  ring

lemma tCount_perm9 {ι : Type} [Fintype ι] {N : ℕ} (LP : Program N) (s t : ι → Fin N) :
    tCount (LP ++ swapArr s t ++ LP) = 2 * tCount LP := by
  rw [tCount_append, tCount_append, tCount_swapArr]
  ring

end Circuits

end

end QAlgLib.LIUSELECT
