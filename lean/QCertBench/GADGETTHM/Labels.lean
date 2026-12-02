import QCertBench.GADGETTHM.Statement
import QCertBench.CLUSTER.Main
import QCertBench.GRAPHSTATE.Main

/-!
# GADGETTHM: labels split at the output qubits

Proof module. A label `x` of the qubits `V` is the pair of its output part `x ∘ out` (a label of the
`n` logical qubits) and its restriction to the qubits outside `C_O` (`labelSplit`). An `n`-qubit
operator placed on the outputs acts on each *slice* `w ↦ v(combine w r)` of a vector `v` separately
(`slice_place`).
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

namespace GateCluster

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (g : GateCluster V n)

omit [Fintype V] [DecidableEq V] in
lemma mem_CO {a : V} : a ∈ g.CO ↔ ∃ i, g.out i = a := by
  simp [CO]

omit [Fintype V] [DecidableEq V] in
lemma mem_CI {a : V} : a ∈ g.CI ↔ ∃ i, g.inp i = a := by
  simp [CI]

omit [Fintype V] [DecidableEq V] in
lemma out_mem_CO (i : Fin n) : g.out i ∈ g.CO :=
  g.mem_CO.2 ⟨i, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma inp_mem_CI (i : Fin n) : g.inp i ∈ g.CI :=
  g.mem_CI.2 ⟨i, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma inp_not_mem_CO (i : Fin n) : g.inp i ∉ g.CO := by
  rw [g.mem_CO]
  rintro ⟨j, hj⟩
  exact g.disj i j hj.symm

lemma not_mem_CM_of_mem_CI {a : V} (h : a ∈ g.CI) : a ∉ g.CM := by
  simp [CM, h]

omit [Fintype V] [DecidableEq V] in
lemma not_mem_CI_of_mem_CO {a : V} (h : a ∈ g.CO) : a ∉ g.CI := by
  rw [g.mem_CI]
  rintro ⟨i, rfl⟩
  exact g.inp_not_mem_CO i h

omit [Fintype V] [DecidableEq V] in
lemma card_CI : g.CI.card = n := by
  simp [CI]

/-- The logical index of an output qubit. -/
def outIdx (a : V) (h : a ∈ g.CO) : Fin n :=
  Classical.choose (g.mem_CO.1 h)

omit [Fintype V] [DecidableEq V] in
lemma out_outIdx (a : V) (h : a ∈ g.CO) : g.out (g.outIdx a h) = a :=
  Classical.choose_spec (g.mem_CO.1 h)

omit [Fintype V] [DecidableEq V] in
lemma outIdx_out (i : Fin n) : g.outIdx (g.out i) (g.out_mem_CO i) = i :=
  g.out.injective (g.out_outIdx _ _)

/-- Labels of the qubits outside `C_O`. -/
abbrev RestLab : Type _ :=
  {a // a ∉ g.CO} → Fin 2

/-- The output part `x ∘ out` of a label. -/
def outLab (x : VQubits V) : Qubits n :=
  fun i => x (g.out i)

/-- The input part `x ∘ inp` of a label. -/
def inpLab (x : VQubits V) : Qubits n :=
  fun i => x (g.inp i)

/-- The restriction of a label to the qubits outside `C_O`. -/
def restLab (x : VQubits V) : g.RestLab :=
  fun a => x a.1

/-- The label with output part `w` and the other qubits labelled by `r`. -/
def combine (w : Qubits n) (r : g.RestLab) : VQubits V :=
  fun a => if h : a ∈ g.CO then w (g.outIdx a h) else r ⟨a, h⟩

omit [Fintype V] in
lemma outLab_combine (w : Qubits n) (r : g.RestLab) : g.outLab (g.combine w r) = w := by
  funext i
  simp only [outLab, combine, g.out_mem_CO i, dite_true, g.outIdx_out]

omit [Fintype V] in
lemma restLab_combine (w : Qubits n) (r : g.RestLab) : g.restLab (g.combine w r) = r := by
  funext a
  simp only [restLab, combine, a.2, dite_false]

omit [Fintype V] in
lemma combine_outLab_restLab (x : VQubits V) : g.combine (g.outLab x) (g.restLab x) = x := by
  funext a
  by_cases h : a ∈ g.CO
  · simp only [combine, h, dite_true, outLab, g.out_outIdx]
  · simp only [combine, h, dite_false, restLab]

omit [Fintype V] in
lemma inpLab_combine (w : Qubits n) (r : g.RestLab) (i : Fin n) :
    g.combine w r (g.inp i) = r ⟨g.inp i, g.inp_not_mem_CO i⟩ := by
  simp only [combine, g.inp_not_mem_CO i, dite_false]

/-- **Labels split at the outputs**: `x ↦ (x ∘ out, x|_{V∖C_O})`. -/
def labelSplit : VQubits V ≃ Qubits n × g.RestLab where
  toFun x := (g.outLab x, g.restLab x)
  invFun p := g.combine p.1 p.2
  left_inv x := g.combine_outLab_restLab x
  right_inv p := by
    show (g.outLab (g.combine p.1 p.2), g.restLab (g.combine p.1 p.2)) = p
    rw [g.outLab_combine, g.restLab_combine]

lemma sum_labels_split {M : Type*} [AddCommMonoid M] (f : VQubits V → M) :
    ∑ x, f x = ∑ w, ∑ r, f (g.combine w r) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv g.labelSplit _ _ fun x => by
    simp only [labelSplit, Equiv.coe_fn_mk, g.combine_outLab_restLab]

/-- `place out A` in coordinates: `A` on the output parts, when the other qubits agree. -/
lemma place_out_apply (A : Op n) (x y : VQubits V) :
    place g.out A x y = if g.restLab x = g.restLab y then A (g.outLab x) (g.outLab y) else 0 := by
  simp only [place, Matrix.of_apply]
  have hc : (∀ b, (∀ i, g.out i ≠ b) → x b = y b) ↔ g.restLab x = g.restLab y := by
    constructor
    · intro h
      funext a
      exact h a.1 fun i hi => a.2 (hi ▸ g.out_mem_CO i)
    · intro h b hb
      have hbO : b ∉ g.CO := fun hm => by
        obtain ⟨i, hi⟩ := g.mem_CO.1 hm
        exact hb i hi
      exact congrFun h ⟨b, hbO⟩
  by_cases h : g.restLab x = g.restLab y
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

lemma vact_place_out (A : Op n) (v : VState V) (w : Qubits n) (r : g.RestLab) :
    vact (place g.out A) v (g.combine w r) = ∑ w', A w w' * v (g.combine w' r) := by
  rw [vact_apply, g.sum_labels_split]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [g.place_out_apply, g.restLab_combine, g.outLab_combine, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- **The slice** of `v` at the labels `r` of the qubits outside `C_O`: the vector
`w ↦ v(combine w r)` of the `n`-qubit register. -/
def slice (v : VState V) (r : g.RestLab) : State n :=
  WithLp.toLp 2 fun w => v (g.combine w r)

omit [Fintype V] in
lemma slice_apply (v : VState V) (r : g.RestLab) (w : Qubits n) :
    g.slice v r w = v (g.combine w r) :=
  rfl

lemma slice_place (A : Op n) (v : VState V) (r : g.RestLab) :
    g.slice (vact (place g.out A) v) r = act A (g.slice v r) := by
  ext w
  rw [g.slice_apply, g.vact_place_out, act_apply]
  rfl

omit [Fintype V] in
lemma slice_add (v v' : VState V) (r : g.RestLab) :
    g.slice (v + v') r = g.slice v r + g.slice v' r := by
  ext w
  simp [slice_apply]

omit [Fintype V] in
lemma slice_smul (c : ℂ) (v : VState V) (r : g.RestLab) :
    g.slice (c • v) r = c • g.slice v r := by
  ext w
  simp [slice_apply]

omit [Fintype V] in
lemma slice_sum {ι : Type*} (t : Finset ι) (f : ι → VState V) (r : g.RestLab) :
    g.slice (∑ k ∈ t, f k) r = ∑ k ∈ t, g.slice (f k) r := by
  ext w
  simp [slice_apply]

omit [Fintype V] in
lemma eq_zero_of_slices {v : VState V} (h : ∀ r, g.slice v r = 0) : v = 0 := by
  ext x
  rw [← g.combine_outLab_restLab x, ← g.slice_apply, h]
  rfl

end GateCluster

end

end QCertBench.GADGETTHM
