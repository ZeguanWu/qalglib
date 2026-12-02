import QCertBench.LKSPREP.Swap
import QCertBench.GR.Run

/-!
# LKSPREP: the steps of the lookup on labels

For wires `W : LookupWires n N k b`: the output register (`xorOut`), the data registers, the swap
network as a label map (`swapLab`), the copy `CNOT`s, and Fig. 1d's middle block `swapCopy`, which
adds register `r` to the output register (`act_swapCopy`). `select_output` is QROM's `Select` on these
wires.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix

noncomputable section

variable {n : ℕ}

/-! ## Labels permuted by an operator -/

/-- The amplitudes of an operator that permutes the basis states by `σ` with inverse `τ`. -/
lemma act_perm' {U : Op n} {σ τ : Qubits n → Qubits n} (hστ : ∀ y, σ (τ y) = y)
    (hτσ : ∀ y, τ (σ y) = y) (h : ∀ y, act U (ket y) = ket (σ y)) (φ : State n) (z : Qubits n) :
    act U φ z = φ (τ z) := by
  rw [act_eq_sum_ket, Finset.sum_eq_single (τ z)]
  · rw [h, hστ, ket_apply, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [h, ket_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hy (hτσ y).symm
  · simp

/-- A state whose amplitudes are those of `φ` permuted by an involution has the same norm. -/
lemma norm_of_perm {σ : Qubits n → Qubits n} (hσ : ∀ y, σ (σ y) = y) {φ ψ : State n}
    (h : ∀ z, ψ z = φ (σ z)) : ‖ψ‖ = ‖φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [h]
  exact Equiv.sum_comp (Function.Involutive.toPerm σ hσ) (fun z => ‖φ z‖ ^ 2)

namespace LookupWires

variable {N k b : ℕ} (W : LookupWires n N k b)

/-! ## The output register -/

lemma xorOut_out (u : Qubits b) (z : Qubits n) (j : Fin b) : W.xorOut u z (W.out j) = z (W.out j) + u j := by
  simp only [xorOut]
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro i _ hi
    rw [ite_eq_right fun h => hi (W.out_inj h)]
  · simp

lemma xorOut_off (u : Qubits b) (z : Qubits n) {t : Fin n} (ht : ∀ j, W.out j ≠ t) :
    W.xorOut u z t = z t := by
  simp [xorOut, ht]

lemma xorOut_xorOut (u v : Qubits b) (z : Qubits n) : W.xorOut u (W.xorOut v z) = W.xorOut (v + u) z := by
  funext t
  by_cases ht : ∃ j, W.out j = t
  · obtain ⟨j, rfl⟩ := ht
    rw [xorOut_out, xorOut_out, xorOut_out, Pi.add_apply, add_assoc]
  · have ht' : ∀ j, W.out j ≠ t := fun j h => ht ⟨j, h⟩
    rw [xorOut_off W _ _ ht', xorOut_off W _ _ ht', xorOut_off W _ _ ht']

lemma xorOut_self (u : Qubits b) (z : Qubits n) : W.xorOut u (W.xorOut u z) = z := by
  rw [xorOut_xorOut]
  funext t
  by_cases ht : ∃ j, W.out j = t
  · obtain ⟨j, rfl⟩ := ht
    rw [xorOut_out, Pi.add_apply, QROM.bit_add_self, add_zero]
  · exact xorOut_off W _ _ fun j h => ht ⟨j, h⟩

/-! ## The data registers -/

lemma reg_eq (i : Fin (2 ^ k)) (j : Fin b) : W.reg i j = W.sel.sys (finProdFinEquiv (i, j)) :=
  rfl

lemma regInj : RegInj W.reg := by
  intro i j i' j' h
  have := finProdFinEquiv.injective (W.sel.sys_inj h)
  simp only [Prod.mk.injEq] at this
  exact this

lemma rb_reg (l : Fin k) (i : Fin (2 ^ k)) (j : Fin b) : W.rb l ≠ W.reg i j :=
  W.rb_sys l _

lemma out_reg (l : Fin b) (i : Fin (2 ^ k)) (j : Fin b) : W.out l ≠ W.reg i j :=
  W.out_sys l _

lemma sys_reg (t : Fin (2 ^ k * b)) : W.sel.sys t = W.reg (finProdFinEquiv.symm t).1
    (finProdFinEquiv.symm t).2 := by
  rw [reg_eq, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Two labels that agree on the data registers and off them are equal. -/
lemma label_ext {z z' : Qubits n} (hreg : ∀ i j, z (W.reg i j) = z' (W.reg i j))
    (hoff : ∀ t, (∀ i j, W.reg i j ≠ t) → z t = z' t) : z = z' := by
  funext t
  by_cases h : ∃ i j, W.reg i j = t
  · obtain ⟨i, j, rfl⟩ := h
    exact hreg i j
  · exact hoff t fun i j h' => h ⟨i, j, h'⟩

/-- The remainder `r` of a label. -/
def rv (z : Qubits n) : Fin (2 ^ k) :=
  rval W.rb z

lemma rv_val (z : Qubits n) : (W.rv z : ℕ) = toNat fun j => z (W.rb j) :=
  QFT.labelEquiv_apply _

lemma rv_congr {z z' : Qubits n} (h : ∀ j, z (W.rb j) = z' (W.rb j)) : W.rv z = W.rv z' := by
  simp only [rv, rval, h]

/-- The content of register `r` of the label, `r` its remainder. -/
def regR (z : Qubits n) : Qubits b :=
  fun j => z (W.reg (W.rv z) j)

/-! ## The swap network as a label map -/

lemma swap_spec (z : Qubits n) : ∃ z' : Qubits n,
    act (gateOp (swapNet k W.rb W.reg)) (ket z) = ket z' ∧
    (∀ (p : Fin (2 ^ k)) j, z' (W.reg p j) =
      z (W.reg ⟨netPos k (toNat fun j => z (W.rb j)) p, netPos_lt _ _ _ p.isLt⟩ j)) ∧
    (∀ t, (∀ i j, W.reg i j ≠ t) → z' t = z t) :=
  act_swapNet k W.rb W.reg W.rb_inj W.regInj W.rb_reg z _ rfl

/-- The label after the swap network. -/
def swapLab (z : Qubits n) : Qubits n :=
  (W.swap_spec z).choose

lemma act_swap (z : Qubits n) : act (gateOp (swapNet k W.rb W.reg)) (ket z) = ket (W.swapLab z) :=
  (W.swap_spec z).choose_spec.1

lemma swapLab_reg (z : Qubits n) (p : Fin (2 ^ k)) (j : Fin b) :
    W.swapLab z (W.reg p j) = z (W.reg ⟨netPos k (W.rv z) p, netPos_lt _ _ _ p.isLt⟩ j) := by
  rw [swapLab, (W.swap_spec z).choose_spec.2.1 p j]
  exact congrArg z (reg_val_congr W.reg (by rw [rv_val]) j)

lemma swapLab_off (z : Qubits n) {t : Fin n} (ht : ∀ i j, W.reg i j ≠ t) : W.swapLab z t = z t :=
  (W.swap_spec z).choose_spec.2.2 t ht

lemma swapLab_reg0 (z : Qubits n) (j : Fin b) : W.swapLab z (W.reg (reg0 k) j) = W.regR z j := by
  rw [swapLab_reg]
  exact congrArg z (reg_val_congr W.reg (netPos_zero k _ (W.rv z).isLt) j)

lemma rv_swapLab (z : Qubits n) : W.rv (W.swapLab z) = W.rv z :=
  W.rv_congr fun j => W.swapLab_off z fun i j' => (W.rb_reg j i j').symm

/-! ## The copy `CNOT`s -/

/-- The word with the bits of `u` in the list `l`, `0` elsewhere. -/
def maskWord (l : List (Fin b)) (u : Qubits b) : Qubits b :=
  fun j => if j ∈ l then u j else 0

lemma act_copyList : ∀ (l : List (Fin b)), l.Nodup → ∀ z : Qubits n,
    act (gateOp (l.flatMap fun j => cnotC (W.reg (reg0 k) j) (W.out j))) (ket z) =
      ket (W.xorOut (maskWord l fun j => z (W.reg (reg0 k) j)) z)
  | [], _, z => by
    rw [List.flatMap_nil, act_gateOp_nil]
    congr 1
    funext t
    simp [xorOut, maskWord]
  | j :: l, hl, z => by
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, act_app, act_cnotC (fun h => W.out_reg j _ _ h.symm), act_copyList l hl.2]
    congr 1
    -- the source register is untouched by the first `CNOT`
    have hsrc : ∀ j', Function.update z (W.out j) (z (W.out j) + z (W.reg (reg0 k) j))
        (W.reg (reg0 k) j') = z (W.reg (reg0 k) j') := fun j' =>
      Function.update_of_ne (fun h => W.out_reg j _ _ h.symm) _ _
    simp only [hsrc]
    funext t
    by_cases ht : ∃ i, W.out i = t
    · obtain ⟨i, rfl⟩ := ht
      rw [xorOut_out, xorOut_out]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        simp [maskWord, hl.1]
      · rw [Function.update_of_ne fun h => hij (W.out_inj h)]
        simp [maskWord, hij]
    · have ht' : ∀ i, W.out i ≠ t := fun i h => ht ⟨i, h⟩
      rw [xorOut_off W _ _ ht', xorOut_off W _ _ ht', Function.update_of_ne (Ne.symm (ht' j))]

lemma act_copy (z : Qubits n) :
    act (gateOp ((List.finRange b).flatMap fun j => cnotC (W.reg (reg0 k) j) (W.out j)))
      (ket z) = ket (W.xorOut (fun j => z (W.reg (reg0 k) j)) z) := by
  rw [act_copyList W _ (List.nodup_finRange b)]
  congr 2
  funext j
  simp [maskWord]

/-! ## Fig. 1d's middle block -/

lemma swapNet_unitary : gateOp (swapNet k W.rb W.reg) ∈ unitaryGroup (Qubits n) ℂ :=
  gateOp_mem _

lemma act_swapInv (z : Qubits n) :
    act (gateOp (Circuit.inverse (fun _ g => g.adjoint) (swapNet k W.rb W.reg))) (ket (W.swapLab z)) =
      ket z := by
  rw [gateOp, Circuit.eval_inverse (fun _ g => g.mat) (fun _ g => g.adjoint)
    (fun k g => (gates_unitary k g).2)]
  exact GR.act_adjoint_of_act W.swapNet_unitary (W.act_swap z)

/-- **Fig. 1d's middle block** (`Swap`, `CNOT`s from register `0`, `Swap†`) adds register `r` to the
output register and changes nothing else. -/
lemma act_swapCopy_ket (z : Qubits n) :
    act (gateOp (swapCopy W.sel.sys W.rb W.out)) (ket z) = ket (W.xorOut (W.regR z) z) := by
  have e : W.xorOut (fun j => W.swapLab z (W.reg (reg0 k) j)) (W.swapLab z) =
      W.swapLab (W.xorOut (W.regR z) z) := by
    refine W.label_ext (fun i j => ?_) (fun t ht => ?_)
    · rw [xorOut_off W _ _ fun l => W.out_reg l i j, swapLab_reg, swapLab_reg,
        xorOut_off W _ _ fun l => W.out_reg l _ j]
      have : W.rv (W.xorOut (W.regR z) z) = W.rv z :=
        W.rv_congr fun l => xorOut_off W _ _ fun j' h => W.rb_out l j' h.symm
      rw [this]
    · rw [W.swapLab_off _ ht]
      by_cases ho : ∃ l, W.out l = t
      · obtain ⟨l, rfl⟩ := ho
        rw [xorOut_out, xorOut_out, W.swapLab_off _ ht, swapLab_reg0]
      · have ho' : ∀ l, W.out l ≠ t := fun l h => ho ⟨l, h⟩
        rw [xorOut_off W _ _ ho', xorOut_off W _ _ ho', W.swapLab_off _ ht]
  rw [swapCopy, act_app, act_app, show regOf W.sel.sys = W.reg from rfl, act_swap, act_copy, e,
    act_swapInv]

lemma regR_xorOut (u : Qubits b) (z : Qubits n) : W.regR (W.xorOut u z) = W.regR z := by
  have hr : W.rv (W.xorOut u z) = W.rv z :=
    W.rv_congr fun l => xorOut_off W _ _ fun j' h => W.rb_out l j' h.symm
  funext j
  simp only [regR, hr]
  exact xorOut_off W _ _ fun l => W.out_reg l _ j

/-- `swapCopy` on amplitudes. -/
lemma act_swapCopy (φ : State n) (z : Qubits n) :
    act (gateOp (swapCopy W.sel.sys W.rb W.out)) φ z = φ (W.xorOut (W.regR z) z) := by
  refine act_perm (σ := fun y => W.xorOut (W.regR y) y) (fun y => ?_) W.act_swapCopy_ket φ z
  simp only [regR_xorOut, xorOut_self]

end LookupWires

end

end QCertBench.LKSPREP
