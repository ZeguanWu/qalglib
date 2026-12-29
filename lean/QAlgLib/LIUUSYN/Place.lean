import QAlgLib.LIUUSYN.StatementPart1
import QAlgLib.LIUSELECT.Relabel9
import QAlgLib.LIUSELECT.Sanity

/-!
# LIUUSYN, part 1: placing an exact query program on some wires

A program that implements `M` exactly given the catalyst (item LIUSELECT's `ExactOp`), on the
`a` query wires, `w` work wires and the `B + 1` catalyst wires, placed in a larger register with
its query wires on the wires `e` of `a'` data wires and its work wires on the wires `ew` of `w'`
work wires, implements `embed e M` exactly given the catalyst (`exactOp_place`).

This generalizes item LIUSELECT's `exactOp_relabel` (its query wires by a bijection) to an
embedding of the query wires; the proof follows that one.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.LIUSELECT (ExactOp inSt inSt_ket inSt_sum exactOp_of_ket lift lift_apply
  act_embed_lift lift_ket9 lift_sum_smul9 append_inj9 eq_sum_ket)

noncomputable section

section Place

variable {a a' w w' B : ℕ}

/-- The wires of a program on `(a + w) + (B + 1)` wires in `(a' + w') + (B + 1)`: the query
wires by the embedding `e`, the work wires by `ew`, the catalyst in place. -/
def plW' (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Fin ((a + w) + (B + 1)) → Fin ((a' + w') + (B + 1)) :=
  Fin.append (Fin.append (fun i => Fin.castAdd (B + 1) (Fin.castAdd w' (e i)))
    (fun j => Fin.castAdd (B + 1) (Fin.natAdd a' (ew j)))) (fun l => Fin.natAdd (a' + w') l)

lemma plW'_inj (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Function.Injective (plW' e ew B) := by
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
def plE' (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (B : ℕ) :
    Fin ((a + w) + (B + 1)) ↪ Fin ((a' + w') + (B + 1)) :=
  ⟨plW' e ew B, plW'_inj e ew B⟩

@[simp] lemma plE'_q (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (i : Fin a) :
    plE' e ew B (Fin.castAdd (B + 1) (Fin.castAdd w i)) =
      Fin.castAdd (B + 1) (Fin.castAdd w' (e i)) := by
  simp [plE', plW']

@[simp] lemma plE'_w (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (j : Fin w) :
    plE' e ew B (Fin.castAdd (B + 1) (Fin.natAdd a j)) =
      Fin.castAdd (B + 1) (Fin.natAdd a' (ew j)) := by
  simp [plE', plW']

@[simp] lemma plE'_c (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (l : Fin (B + 1)) :
    plE' e ew B (Fin.natAdd (a + w) l) = Fin.natAdd (a' + w') l := by
  simp [plE', plW']

lemma fill_plE' (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (Z : Qubits a')
    (k k₀ : Qubits (B + 1)) :
    fill (plE' e ew B) (Fin.append (Fin.append (Z ∘ e) (0 : Qubits w)) k)
        (Fin.append (Fin.append Z (0 : Qubits w')) k₀) =
      Fin.append (Fin.append Z (0 : Qubits w')) k := by
  have hA : Agree (plE' e ew B) (Fin.append (Fin.append Z (0 : Qubits w')) k₀)
      (Fin.append (Fin.append Z (0 : Qubits w')) k) := by
    intro X hX
    revert hX
    refine Fin.addCases (fun X => ?_) (fun l => ?_) X
    · intro _
      simp
    · intro h
      exact absurd (plE'_c (B := B) e ew l) (h _)
  have hC : Fin.append (Fin.append Z (0 : Qubits w')) k ∘ plE' e ew B =
      Fin.append (Fin.append (Z ∘ e) (0 : Qubits w)) k := by
    funext X
    refine Fin.addCases (fun X => ?_) (fun l => ?_) X
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) X <;> simp
    · simp
  rw [← hC, fill_of_agree hA]

lemma lift_inSt' (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w') (Z : Qubits a')
    (k₀ : Qubits (B + 1)) :
    lift (plE' e ew B) (Fin.append (Fin.append Z (0 : Qubits w')) k₀) (inSt w B (ket (Z ∘ e))) =
      inSt w' B (ket Z) := by
  rw [inSt_ket, inSt_ket, lift_sum_smul9]
  simp only [lift_ket9, fill_plE']

/-- The placed state depends only on the labels off the wires. -/
lemma lift_congr {k N : ℕ} {e : Fin k ↪ Fin N} {b b' : Qubits N} (h : Agree e b b')
    (s : State k) : lift e b s = lift e b' s := by
  ext x
  show lift e b s x = lift e b' s x
  rw [lift_apply, lift_apply]
  by_cases hx : Agree e b x
  · rw [ite_eq_left hx, ite_eq_left (h.symm.trans hx)]
  · rw [ite_eq_right hx, ite_eq_right fun h' => hx (h.trans h')]

/-- **A placed program is exact for the operator on the placed wires.** -/
theorem exactOp_place (e : Fin a ↪ Fin a') (ew : Fin w ↪ Fin w')
    {C : Program ((a + w) + (B + 1))} {M : Op a} (h : ExactOp C M) :
    ExactOp (Circuit.mapWires (plE' e ew B) C) (embed e M) := by
  refine exactOp_of_ket fun Z => ?_
  rw [progOp_mapWires, ← lift_inSt' e ew Z 0, act_embed_lift]
  rw [show act (progOp C) (inSt w B (ket (Z ∘ e))) = inSt w B (act M (ket (Z ∘ e))) from
    h (ket (Z ∘ e))]
  have h2 : ket Z = lift e Z (ket (Z ∘ e)) := by
    rw [lift_ket9, fill_of_agree (Agree.refl e Z)]
  rw [h2, act_embed_lift, eq_sum_ket (act M (ket (Z ∘ e)))]
  simp only [inSt_sum, lift_sum_smul9]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [lift_ket9]
  have hAg : Agree (plE' e ew B) (Fin.append (Fin.append Z (0 : Qubits w')) 0)
      (Fin.append (Fin.append (fill e v Z) (0 : Qubits w')) 0) := by
    intro X hX
    revert hX
    refine Fin.addCases (fun X => ?_) (fun l => ?_) X
    · refine Fin.addCases (fun q => ?_) (fun j => ?_) X
      · intro h
        have hq : ∀ i, e i ≠ q := fun i hi =>
          h (Fin.castAdd (B + 1) (Fin.castAdd w i)) (by rw [plE'_q, hi])
        simp only [Fin.append_left]
        exact agree_fill e v Z q hq
      · intro _
        simp
    · intro _
      simp
  have e1 : fill e v Z ∘ e = v := fill_comp e v Z
  calc lift (plE' e ew B) (Fin.append (Fin.append Z (0 : Qubits w')) 0) (inSt w B (ket v))
      = lift (plE' e ew B) (Fin.append (Fin.append (fill e v Z) (0 : Qubits w')) 0)
          (inSt w B (ket (fill e v Z ∘ e))) := by rw [lift_congr hAg, e1]
    _ = inSt w' B (ket (fill e v Z)) := lift_inSt' e ew (fill e v Z) 0

end Place

end

end QAlgLib.LIUUSYN
