import QCertBench.BESPARSE.Basic

/-!
# BESPARSE: the wires of the algorithm

The `(w + 3) + w` wires of the block-encoding carry, in this order, the rotation qubit (wire `0`), the
first `(w + 1)`-qubit index register (wires `1, …, w + 1`) and the second (wires `w + 2, …, 2w + 2`);
the last `w` of them are the system (reading R2). The algorithm adds `b` work wires at the end.

* `lab r x y`: the label with rotation bit `r` and index registers `x`, `y`;
* `e1`, `e2`, `e12`: the first, the second, and both index registers;
* `eW`: the last `w` wires of each index register (the entry's `i`, `j`), then the rotation qubit;
* `eA`: the same `2w` wires, then the work register (where `O_A` acts);
* `eR`: the work register, then the rotation qubit (where the controlled rotation acts).

For each, the label read on the wires (`z ∘ e`) and the label after writing on them (`fill`).
-/

namespace QCertBench.BESPARSE

open QCertBench.CIRCUIT

noncomputable section

variable {w b m n : ℕ}

/-! ## Reading two registers side by side -/

lemma append_apply_lt (u : Qubits m) (v : Qubits n) {t : ℕ} (h : t < m) (ht : t < m + n) :
    Fin.append u v ⟨t, ht⟩ = u ⟨t, h⟩ :=
  Fin.append_left u v ⟨t, h⟩

lemma append_apply_ge (u : Qubits m) (v : Qubits n) {t : ℕ} (h : m ≤ t) (ht : t < m + n) :
    Fin.append u v ⟨t, ht⟩ = v ⟨t - m, by omega⟩ := by
  have e : (⟨t, ht⟩ : Fin (m + n)) = Fin.natAdd m ⟨t - m, by omega⟩ := Fin.ext (by simp; omega)
  rw [e, Fin.append_right]

lemma tl_apply (κ : Qubits (1 + w)) (t : ℕ) (ht : t < w) : tl κ ⟨t, ht⟩ = κ ⟨t + 1, by omega⟩ :=
  congrArg κ (Fin.ext (by simp; omega))

@[simp] lemma tl_idx (i : Qubits w) : tl (idx i) = i := by
  funext j
  exact Fin.append_right _ i j

lemma idx_apply_zero (i : Qubits w) : idx i ⟨0, by omega⟩ = 0 :=
  append_apply_lt (0 : Qubits 1) i (by omega) _

/-! ## Labels of the block-encoding's wires -/

/-- The label of the `(w + 3) + w` wires with rotation bit `r` (wire `0`), first index register `x`
(wires `1, …, w + 1`) and second index register `y` (wires `w + 2, …, 2w + 2`). -/
def lab (r : Fin 2) (x y : Qubits (1 + w)) : Qubits (w + 3 + w) :=
  fun t => if (t : ℕ) = 0 then r else
    if h : (t : ℕ) < w + 2 then x ⟨(t : ℕ) - 1, by omega⟩
    else y ⟨(t : ℕ) - (w + 2), by have := t.isLt; omega⟩

lemma lab_apply_zero (r : Fin 2) (x y : Qubits (1 + w)) (ht : 0 < w + 3 + w) :
    lab r x y ⟨0, ht⟩ = r := by
  simp [lab]

lemma lab_apply_x (r : Fin 2) (x y : Qubits (1 + w)) {t : ℕ} (h1 : 1 ≤ t) (h2 : t < w + 2)
    (ht : t < w + 3 + w) : lab r x y ⟨t, ht⟩ = x ⟨t - 1, by omega⟩ := by
  simp only [lab]
  rw [if_neg (by omega), dif_pos h2]

lemma lab_apply_y (r : Fin 2) (x y : Qubits (1 + w)) {t : ℕ} (h1 : w + 2 ≤ t)
    (ht : t < w + 3 + w) : lab r x y ⟨t, ht⟩ = y ⟨t - (w + 2), by omega⟩ := by
  simp only [lab]
  rw [if_neg (by omega), dif_neg (by omega)]

/-- Every label of the `(w + 3) + w` wires is a `lab`. -/
lemma eq_lab (z : Qubits (w + 3 + w)) :
    z = lab (z ⟨0, by omega⟩) (fun j => z ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)
      (fun j => z ⟨(j : ℕ) + (w + 2), by have := j.isLt; omega⟩) := by
  funext t
  obtain ⟨t, ht⟩ := t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [lab_apply_zero]
  · by_cases h2 : t < w + 2
    · rw [lab_apply_x _ _ _ h0 h2]
      exact congrArg z (Fin.ext (by simp; omega))
    · rw [lab_apply_y _ _ _ (by omega)]
      exact congrArg z (Fin.ext (by simp; omega))

/-- `|0^{w+3}⟩|j⟩` is `lab 0 0 (idx j)`: the system label `j` is the last `w` wires of the second index
register, whose first wire is an ancilla. -/
lemma append_zero_eq_lab (j : Qubits w) : Fin.append (0 : Qubits (w + 3)) j = lab 0 0 (idx j) := by
  funext t
  obtain ⟨t, ht⟩ := t
  by_cases h3 : t < w + 3
  · rw [append_apply_lt _ _ h3]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      rw [lab_apply_zero]
      rfl
    · by_cases h2 : t < w + 2
      · rw [lab_apply_x _ _ _ h0 h2]
        rfl
      · rw [lab_apply_y _ _ _ (by omega), idx, append_apply_lt _ _ (by omega)]
        rfl
  · rw [append_apply_ge _ _ (by omega), lab_apply_y _ _ _ (by omega), idx,
      append_apply_ge _ _ (by omega)]
    exact congrArg j (Fin.ext (by simp; omega))

/-! ## The index registers -/

/-- The first index register: wires `1, …, w + 1`. -/
def e1 (w : ℕ) : Fin (1 + w) ↪ Fin (w + 3 + w) :=
  ⟨fun j => ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩, fun a c h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

/-- The second index register: wires `w + 2, …, 2w + 2`. -/
def e2 (w : ℕ) : Fin (1 + w) ↪ Fin (w + 3 + w) :=
  ⟨fun j => ⟨(j : ℕ) + (w + 2), by have := j.isLt; omega⟩, fun a c h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

/-- Both index registers: wires `1, …, 2w + 2`. -/
def e12 (w : ℕ) : Fin ((1 + w) + (1 + w)) ↪ Fin (w + 3 + w) :=
  ⟨fun j => ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩, fun a c h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

lemma lab_comp_e1 (r : Fin 2) (x y : Qubits (1 + w)) : lab r x y ∘ e1 w = x := by
  funext j
  obtain ⟨j, hj⟩ := j
  show lab r x y ⟨j + 1, _⟩ = x ⟨j, hj⟩
  rw [lab_apply_x _ _ _ (by omega) (by omega)]
  exact congrArg x (Fin.ext (by simp))

lemma lab_comp_e2 (r : Fin 2) (x y : Qubits (1 + w)) : lab r x y ∘ e2 w = y := by
  funext j
  obtain ⟨j, hj⟩ := j
  show lab r x y ⟨j + (w + 2), _⟩ = y ⟨j, hj⟩
  rw [lab_apply_y _ _ _ (by omega)]
  exact congrArg y (Fin.ext (by simp))

lemma lab_comp_e12 (r : Fin 2) (x y : Qubits (1 + w)) : lab r x y ∘ e12 w = Fin.append x y := by
  funext j
  obtain ⟨j, hj⟩ := j
  show lab r x y ⟨j + 1, _⟩ = Fin.append x y ⟨j, hj⟩
  by_cases h : j < 1 + w
  · rw [lab_apply_x _ _ _ (by omega) (by omega), append_apply_lt _ _ h]
    exact congrArg x (Fin.ext (by simp))
  · rw [lab_apply_y _ _ _ (by omega), append_apply_ge _ _ (by omega)]
    exact congrArg y (Fin.ext (by simp; omega))

lemma fill_e1 (r : Fin 2) (x x' y : Qubits (1 + w)) : fill (e1 w) x' (lab r x y) = lab r x' y := by
  conv_lhs => rw [← lab_comp_e1 r x' y]
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [lab_apply_zero, lab_apply_zero]
  · by_cases h2 : t < w + 2
    · exact absurd (Fin.ext (show (t - 1) + 1 = t by omega) : e1 w ⟨t - 1, by omega⟩ = ⟨t, htl⟩)
        (ht _)
    · rw [lab_apply_y _ _ _ (by omega), lab_apply_y _ _ _ (by omega)]

lemma fill_e2 (r : Fin 2) (x y y' : Qubits (1 + w)) : fill (e2 w) y' (lab r x y) = lab r x y' := by
  conv_lhs => rw [← lab_comp_e2 r x y']
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [lab_apply_zero, lab_apply_zero]
  · by_cases h2 : t < w + 2
    · rw [lab_apply_x _ _ _ h0 h2, lab_apply_x _ _ _ h0 h2]
    · exact absurd (Fin.ext (show (t - (w + 2)) + (w + 2) = t by omega) :
        e2 w ⟨t - (w + 2), by omega⟩ = ⟨t, htl⟩)
        (ht _)

lemma fill_e12 (r : Fin 2) (x y x' y' : Qubits (1 + w)) :
    fill (e12 w) (Fin.append x' y') (lab r x y) = lab r x' y' := by
  conv_lhs => rw [← lab_comp_e12 r x' y']
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    rw [lab_apply_zero, lab_apply_zero]
  · exact absurd (Fin.ext (show (t - 1) + 1 = t by omega) : e12 w ⟨t - 1, by omega⟩ = ⟨t, htl⟩)
      (ht _)

/-! ## The entry's wires and the rotation qubit -/

/-- The position of wire `j` of `eW`: the last `w` wires of the first index register (`2, …, w + 1`),
then those of the second (`w + 3, …, 2w + 2`), then the rotation qubit (`0`). -/
def eWval (w j : ℕ) : ℕ :=
  if j < w then j + 2 else if j < w + w then j + 3 else 0

/-- The entry's index wires `i`, `j`, then the rotation qubit. -/
def eW (w : ℕ) : Fin (w + w + 1) ↪ Fin (w + 3 + w) :=
  ⟨fun j => ⟨eWval w j, by have := j.isLt; unfold eWval; split_ifs <;> omega⟩, fun a c h => by
    have := congrArg Fin.val h
    simp only [eWval] at this
    have ha := a.isLt
    have hc := c.isLt
    exact Fin.ext (by split_ifs at this <;> omega)⟩

lemma eW_apply (j : Fin (w + w + 1)) : (eW w j : ℕ) = eWval w j :=
  rfl

lemma lab_comp_eW (r : Fin 2) (x y : Qubits (1 + w)) :
    lab r x y ∘ eW w = Fin.append (Fin.append (tl x) (tl y)) ![r] := by
  funext j
  obtain ⟨j, hj⟩ := j
  show lab r x y (eW w ⟨j, hj⟩) = _
  by_cases h1 : j < w
  · have e : eW w ⟨j, hj⟩ = ⟨j + 2, by omega⟩ := Fin.ext (by rw [eW_apply]; simp [eWval, h1])
    rw [e, lab_apply_x _ _ _ (by omega) (by omega), append_apply_lt _ _ (by omega),
      append_apply_lt _ _ h1, tl_apply]
    exact congrArg x (Fin.ext (show j + 2 - 1 = j + 1 by omega))
  · by_cases h2 : j < w + w
    · have e : eW w ⟨j, hj⟩ = ⟨j + 3, by omega⟩ :=
        Fin.ext (by rw [eW_apply]; simp [eWval, h1, h2])
      rw [e, lab_apply_y _ _ _ (by omega), append_apply_lt _ _ h2, append_apply_ge _ _ (by omega),
        tl_apply]
      exact congrArg y (Fin.ext (by simp; omega))
    · have e : eW w ⟨j, hj⟩ = ⟨0, by omega⟩ := Fin.ext (by rw [eW_apply]; simp [eWval, h1, h2])
      rw [e, lab_apply_zero, append_apply_ge _ _ (by omega)]
      simp

lemma fill_eW (r r' : Fin 2) (x y : Qubits (1 + w)) :
    fill (eW w) (Fin.append (Fin.append (tl x) (tl y)) ![r']) (lab r x y) = lab r' x y := by
  conv_lhs => rw [← lab_comp_eW r' x y]
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    refine absurd (Fin.ext ?_ : eW w ⟨w + w, by omega⟩ = ⟨0, htl⟩) (ht _)
    rw [eW_apply]
    simp [eWval]
  · by_cases h2 : t < w + 2
    · rw [lab_apply_x _ _ _ h0 h2, lab_apply_x _ _ _ h0 h2]
    · rw [lab_apply_y _ _ _ (by omega), lab_apply_y _ _ _ (by omega)]

/-! ## The work register -/

/-- The entry's index wires `i`, `j`, then the `b` work wires: where `O_A` acts. -/
def eA (w b : ℕ) : Fin (w + w + b) ↪ Fin (w + 3 + w + b) :=
  ⟨fun j => ⟨if (j : ℕ) < w then (j : ℕ) + 2 else (j : ℕ) + 3, by
      have := j.isLt; split_ifs <;> omega⟩, fun a c h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by split_ifs at this <;> omega)⟩

/-- The work wires, then the rotation qubit: where the controlled rotation acts. -/
def eR (w b : ℕ) : Fin (b + 1) ↪ Fin (w + 3 + w + b) :=
  ⟨fun j => ⟨if (j : ℕ) < b then (j : ℕ) + (w + 3 + w) else 0, by
      have := j.isLt; split_ifs <;> omega⟩, fun a c h => by
    have := congrArg Fin.val h
    have ha := a.isLt
    have hc := c.isLt
    simp only at this
    exact Fin.ext (by split_ifs at this <;> omega)⟩

lemma lab_append_comp_eA (r : Fin 2) (x y : Qubits (1 + w)) (c : Qubits b) :
    Fin.append (lab r x y) c ∘ eA w b = Fin.append (Fin.append (tl x) (tl y)) c := by
  funext j
  obtain ⟨j, hj⟩ := j
  show Fin.append (lab r x y) c ⟨if j < w then j + 2 else j + 3, _⟩ = _
  by_cases h1 : j < w
  · simp only [h1, if_true]
    rw [append_apply_lt _ _ (by omega), lab_apply_x _ _ _ (by omega) (by omega),
      append_apply_lt _ _ (by omega), append_apply_lt _ _ h1, tl_apply]
    exact congrArg x (Fin.ext (show j + 2 - 1 = j + 1 by omega))
  · simp only [h1, if_false]
    by_cases h2 : j < w + w
    · rw [append_apply_lt _ _ (by omega), lab_apply_y _ _ _ (by omega),
        append_apply_lt _ _ h2, append_apply_ge _ _ (by omega), tl_apply]
      exact congrArg y (Fin.ext (by simp; omega))
    · rw [append_apply_ge _ _ (by omega), append_apply_ge _ _ (by omega)]
      exact congrArg c (Fin.ext (by simp; omega))

lemma fill_eA (r : Fin 2) (x y : Qubits (1 + w)) (c c' : Qubits b) :
    fill (eA w b) (Fin.append (Fin.append (tl x) (tl y)) c') (Fin.append (lab r x y) c) =
      Fin.append (lab r x y) c' := by
  conv_lhs => rw [← lab_append_comp_eA r x y c']
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  by_cases h : t < w + 3 + w
  · rw [append_apply_lt _ _ h, append_apply_lt _ _ h]
  · refine absurd (Fin.ext ?_ : eA w b ⟨t - 3, by omega⟩ = ⟨t, htl⟩) (ht _)
    show (if t - 3 < w then t - 3 + 2 else t - 3 + 3) = t
    split_ifs <;> omega

lemma lab_append_comp_eR (r : Fin 2) (x y : Qubits (1 + w)) (c : Qubits b) :
    Fin.append (lab r x y) c ∘ eR w b = Fin.append c ![r] := by
  funext j
  obtain ⟨j, hj⟩ := j
  show Fin.append (lab r x y) c ⟨if j < b then j + (w + 3 + w) else 0, _⟩ = _
  by_cases h1 : j < b
  · simp only [h1, if_true]
    rw [append_apply_ge _ _ (by omega), append_apply_lt _ _ h1]
    exact congrArg c (Fin.ext (by simp))
  · simp only [h1, if_false]
    rw [append_apply_lt _ _ (by omega), lab_apply_zero, append_apply_ge _ _ (by omega)]
    simp

lemma fill_eR (r r' : Fin 2) (x y : Qubits (1 + w)) (c : Qubits b) :
    fill (eR w b) (Fin.append c ![r']) (Fin.append (lab r x y) c) = Fin.append (lab r' x y) c := by
  conv_lhs => rw [← lab_append_comp_eR r' x y c]
  refine fill_of_agree fun t ht => ?_
  obtain ⟨t, htl⟩ := t
  by_cases h : t < w + 3 + w
  · rw [append_apply_lt _ _ h, append_apply_lt _ _ h]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      refine absurd (Fin.ext ?_ : eR w b ⟨b, by omega⟩ = ⟨0, htl⟩) (ht _)
      show (if b < b then b + (w + 3 + w) else 0) = 0
      simp
    · by_cases h2 : t < w + 2
      · rw [lab_apply_x _ _ _ h0 h2, lab_apply_x _ _ _ h0 h2]
      · rw [lab_apply_y _ _ _ (by omega), lab_apply_y _ _ _ (by omega)]
  · refine absurd (Fin.ext ?_ : eR w b ⟨t - (w + 3 + w), by omega⟩ = ⟨t, htl⟩) (ht _)
    show (if t - (w + 3 + w) < b then t - (w + 3 + w) + (w + 3 + w) else 0) = t
    split_ifs <;> omega

end

end QCertBench.BESPARSE
