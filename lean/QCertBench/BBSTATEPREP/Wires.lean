import QCertBench.BBSTATEPREP.Statement
import QCertBench.AMPTRANS.Main
import QCertBench.AA.Main

/-!
# BBSTATEPREP: wires, labels, and states with `anc` in `|0⟩`

* The coordinates of AMPTRANS's labels on the wires `edW`, `outW`, `rfW`, and `goodχ` on labels.
* `AncZero ψ`: `ψ` has no part with `anc` outside `|0⟩`. Operators placed on wires other than
  `anc`, and operators diagonal in the computational basis, keep it; two operators that agree on the
  basis states with `anc` in `|0⟩` agree on every such `ψ`.
-/

namespace QCertBench.BBSTATEPREP

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AMPTRANS Matrix

noncomputable section

variable {k n : ℕ}

/-! ## Coordinates -/

lemma edW_apply (i : Fin (k + n)) :
    edW k n i = Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n i)) :=
  rfl

lemma label_comp_edW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    label e b x f c ∘ edW k n = Fin.append e b := by
  funext i
  simp only [Function.comp_apply, edW_apply, label, Fin.append_left]

lemma label_outW (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) (i : Fin k) :
    label e b x f c (outW k n i) = e i := by
  have h : outW k n i = edW k n (Fin.castAdd n i) := rfl
  rw [h, ← Function.comp_apply (f := label e b x f c), label_comp_edW, Fin.append_left]

lemma rfW_lt (j : Fin (n + 1)) (hj : (j : ℕ) < n) :
    rfW k n j = Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd (k + n) ⟨j, hj⟩)) :=
  Fin.ext rfl

lemma rfW_last : rfW k n (Fin.last n) = Fin.castAdd n (Fin.natAdd (k + n + n) 0) :=
  Fin.ext rfl

lemma label_rfW_lt (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) (j : Fin (n + 1))
    (hj : (j : ℕ) < n) : label e b x f c (rfW k n j) = x ⟨j, hj⟩ := by
  rw [rfW_lt j hj, label, Fin.append_left, Fin.append_left, Fin.append_right]

lemma label_rfW_last (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    label e b x f c (rfW k n (Fin.last n)) = f := by
  rw [rfW_last, label, Fin.append_left, Fin.append_right]
  rfl

/-- `ref` and `flag` are `0` exactly when `x = 0` and `f = 0`. -/
lemma label_comp_rfW_eq_zero (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    label e b x f c ∘ rfW k n = 0 ↔ x = 0 ∧ f = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, ?_⟩
    · have := congrFun h (Fin.castSucc i)
      simp only [Function.comp_apply, Pi.zero_apply] at this
      rw [label_rfW_lt e b x f c (Fin.castSucc i) (by simp)] at this
      simpa using this
    · have := congrFun h (Fin.last n)
      simp only [Function.comp_apply, Pi.zero_apply] at this
      rwa [label_rfW_last] at this
  · rintro ⟨rfl, rfl⟩
    funext j
    simp only [Function.comp_apply, Pi.zero_apply]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [label_rfW_lt _ _ _ _ _ _ (by simp)]
      rfl
    · rw [label_rfW_last]

lemma goodχ_eq_one_iff (z : Qubits (Size k n)) : goodχ k n z = 1 ↔ z ∘ rfW k n = 0 := by
  unfold goodχ
  constructor
  · intro h
    split_ifs at h with h'
    · exact funext h'
    · exact absurd h (by decide)
  · intro h
    split_ifs with h'
    · rfl
    · exact absurd (fun j => by simpa using congrFun h j) h'

lemma goodχ_label (e : Qubits k) (b x : Qubits n) (f : Fin 2) (c : Qubits n) :
    goodχ k n (label e b x f c) = 1 ↔ x = 0 ∧ f = 0 := by
  rw [goodχ_eq_one_iff, label_comp_rfW_eq_zero]

/-! ## Wires off `anc` -/

lemma ancW_val (i : Fin n) : (ancW k n i : ℕ) = k + n + n + 1 + i :=
  rfl

lemma edW_ne_ancW (i : Fin (k + n)) (i' : Fin n) : edW k n i ≠ ancW k n i' := by
  intro h
  have h1 : (edW k n i : ℕ) = i := rfl
  have := congrArg Fin.val h
  rw [ancW_val, h1] at this
  have := i.isLt
  omega

lemma rfW_ne_ancW (j : Fin (n + 1)) (i' : Fin n) : rfW k n j ≠ ancW k n i' := by
  intro h
  have h1 : (rfW k n j : ℕ) = k + n + j := rfl
  have := congrArg Fin.val h
  rw [ancW_val, h1] at this
  have := j.isLt
  omega

lemma refW_ne_ancW (i : Fin n) (i' : Fin n) : refW k n i ≠ ancW k n i' := by
  intro h
  have h1 : (refW k n i : ℕ) = k + n + (n - (i + 1)) := by
    simp [refW, Fin.val_rev]
  have := congrArg Fin.val h
  rw [ancW_val, h1] at this
  have := i.isLt
  omega

lemma outW_ne_ancW (i : Fin k) (i' : Fin n) : outW k n i ≠ ancW k n i' :=
  edW_ne_ancW _ _

/-! ## States with `anc` in `|0⟩` -/

/-- `ψ` has no part with `anc` outside `|0⟩`. -/
def AncZero (ψ : State (Size k n)) : Prop :=
  ∀ z : Qubits (Size k n), (∃ i, z (ancW k n i) ≠ 0) → ψ z = 0

lemma ancZero_zero : AncZero (0 : State (Size k n)) := fun _ _ => rfl

lemma ancZero_add {ψ φ : State (Size k n)} (hψ : AncZero ψ) (hφ : AncZero φ) :
    AncZero (ψ + φ) := fun z hz => by
  rw [PiLp.add_apply, hψ z hz, hφ z hz, add_zero]

lemma ancZero_smul (c : ℂ) {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (c • ψ) :=
  fun z hz => by rw [PiLp.smul_apply, hψ z hz, smul_zero]

lemma ancZero_neg {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (-ψ) := by
  rw [← neg_one_smul ℂ ψ]
  exact ancZero_smul _ hψ

lemma ancZero_sum {ι : Type} (s : Finset ι) (f : ι → State (Size k n))
    (h : ∀ i ∈ s, AncZero (f i)) : AncZero (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ancZero_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ancZero_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A basis state has `anc` in `|0⟩` when its label does. -/
lemma ancZero_ket {z : Qubits (Size k n)} (hz : ∀ i, z (ancW k n i) = 0) :
    AncZero (ket z) := by
  intro y ⟨i, hi⟩
  rw [ket_apply, if_neg]
  rintro rfl
  exact hi (hz i)

lemma ancZero_ket_label (e : Qubits k) (b x : Qubits n) (f : Fin 2) :
    AncZero (ket (label e b x f 0)) :=
  ancZero_ket fun i => by rw [label_ancW]; rfl

/-- A label with `anc` in `|0⟩` is `label e b x f 0`. -/
lemma eq_label_of_anc {z : Qubits (Size k n)} (hz : ∀ i, z (ancW k n i) = 0) :
    ∃ (e : Qubits k) (b x : Qubits n) (f : Fin 2), z = label e b x f 0 := by
  obtain ⟨e, b, x, f, c, rfl⟩ := exists_label z
  refine ⟨e, b, x, f, ?_⟩
  have hc : c = 0 := funext fun i => by
    have := hz i
    rwa [label_ancW] at this
  rw [hc]

/-- A state with `anc` in `|0⟩` is the sum of its basis states with `anc` in `|0⟩`. -/
lemma act_eq_of_ancZero {A B : Op (Size k n)}
    (h : ∀ (e : Qubits k) (b x : Qubits n) (f : Fin 2),
      act A (ket (label e b x f 0)) = act B (ket (label e b x f 0)))
    {ψ : State (Size k n)} (hψ : AncZero ψ) : act A ψ = act B ψ := by
  rw [QFT.eq_sum_ket ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul]
  by_cases hz : ∀ i, z (ancW k n i) = 0
  · obtain ⟨e, b, x, f, rfl⟩ := eq_label_of_anc hz
    rw [h]
  · push_neg at hz
    rw [hψ z hz, zero_smul, zero_smul]

/-- An operator that keeps `anc` in `|0⟩` on the basis keeps it on every such state. -/
lemma ancZero_act_of_basis {A : Op (Size k n)}
    (h : ∀ (e : Qubits k) (b x : Qubits n) (f : Fin 2), AncZero (act A (ket (label e b x f 0))))
    {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act A ψ) := by
  rw [QFT.eq_sum_ket ψ, map_sum]
  refine ancZero_sum _ _ fun z _ => ?_
  rw [map_smul]
  by_cases hz : ∀ i, z (ancW k n i) = 0
  · obtain ⟨e, b, x, f, rfl⟩ := eq_label_of_anc hz
    exact ancZero_smul _ (h e b x f)
  · push_neg at hz
    rw [hψ z hz, zero_smul]
    exact ancZero_zero

/-- An operator diagonal in the computational basis keeps `anc` in `|0⟩`. -/
lemma ancZero_act_of_diag {A : Op (Size k n)} (s : Qubits (Size k n) → ℂ)
    (h : ∀ z, act A (ket z) = s z • ket z) {ψ : State (Size k n)} (hψ : AncZero ψ) :
    AncZero (act A ψ) :=
  ancZero_act_of_basis (fun e b x f => by
    rw [h]
    exact ancZero_smul _ (ancZero_ket_label e b x f)) hψ

/-- An operator placed on wires other than `anc` keeps `anc` in `|0⟩`. -/
lemma ancZero_embed {j : ℕ} (w : Fin j ↪ Fin (Size k n)) (hw : ∀ i i', w i ≠ ancW k n i')
    (A : Op j) {ψ : State (Size k n)} (hψ : AncZero ψ) : AncZero (act (embed w A) ψ) := by
  intro z ⟨i, hi⟩
  rw [act_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [embed_apply]
  split_ifs with hA
  · have hy : y (ancW k n i) ≠ 0 := by
      rw [← hA (ancW k n i) fun i' h => hw i' i h]
      exact hi
    rw [hψ y ⟨i, hy⟩, mul_zero]
  · rw [zero_mul]

/-- A circuit of gates on wires other than `anc` keeps `anc` in `|0⟩`. -/
lemma ancZero_evalG (C : Circuit Gate (Size k n))
    (hC : ∀ ins ∈ C, ∀ i i', ins.wires i ≠ ancW k n i') {ψ : State (Size k n)}
    (hψ : AncZero ψ) : AncZero (act (evalG C) ψ) := by
  induction C generalizing ψ with
  | nil =>
    show AncZero (act (Circuit.eval _ []) ψ)
    rw [Circuit.eval_nil, act_one]
    exact hψ
  | cons ins C ih =>
    show AncZero (act (Circuit.eval _ (ins :: C)) ψ)
    rw [Circuit.eval_cons, QFT.act_mul_apply]
    refine ih (fun ins' h' => hC ins' (List.mem_cons_of_mem _ h')) ?_
    exact ancZero_embed ins.wires (hC ins List.mem_cons_self) _ hψ

lemma ancZero_ket_zero : AncZero (ket (0 : Qubits (Size k n))) :=
  ancZero_ket fun _ => rfl

end

end QCertBench.BBSTATEPREP
