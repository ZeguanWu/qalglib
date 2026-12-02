import QCertBench.QROM.Statement
import QCertBench.MBU.Main
import QCertBench.AA.PhaseFromBit

/-!
# QROM: programs, relabelling gates, and operators on the system register

Runs of programs on appended lists (`Prog.prob_append`, `Prog.output_append`, `Prog.tCount_append`).
Amplitude formulas for the permutation gates (`act_perm`, `act_X`, `act_cnot`) and for an operator on
the system register in terms of `fill` (`act_embed_sum`, `act_embed_congr`, `act_embed_zero`). The
measured uncomputation with its reset (`reset_spec`).
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU Matrix

noncomputable section

variable {n : ℕ}

/-! ## Runs of appended programs -/

namespace Prog

@[simp] lemma measCount_append (P Q : Prog n) :
    (P ++ Q).measCount = P.measCount + Q.measCount := by
  induction P with
  | nil => simp [measCount]
  | cons s P ih =>
    cases s <;> simp only [List.cons_append, measCount, ih]
    omega

lemma prob_append (P Q : Prog n) (bs₁ bs₂ : List (Fin 2)) (h : bs₁.length = P.measCount)
    (φ : State n) :
    (P ++ Q).prob (bs₁ ++ bs₂) φ = P.prob bs₁ φ * Q.prob bs₂ (P.output bs₁ φ) := by
  induction P generalizing bs₁ φ with
  | nil =>
    have : bs₁ = [] := List.length_eq_zero_iff.1 h
    subst this
    simp [prob, output]
  | cons s P ih =>
    cases s with
    | gates C => simpa only [List.cons_append, prob, output] using ih bs₁ h _
    | meas M =>
      cases bs₁ with
      | nil => simp [measCount] at h
      | cons b bs =>
        simp only [measCount, List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.cons_append, prob, output]
        rw [ih bs h, mul_assoc]

lemma output_append (P Q : Prog n) (bs₁ bs₂ : List (Fin 2)) (h : bs₁.length = P.measCount)
    (φ : State n) :
    (P ++ Q).output (bs₁ ++ bs₂) φ = Q.output bs₂ (P.output bs₁ φ) := by
  induction P generalizing bs₁ φ with
  | nil =>
    have : bs₁ = [] := List.length_eq_zero_iff.1 h
    subst this
    simp [output]
  | cons s P ih =>
    cases s with
    | gates C => simpa only [List.cons_append, output] using ih bs₁ h _
    | meas M =>
      cases bs₁ with
      | nil => simp [measCount] at h
      | cons b bs =>
        simp only [measCount, List.length_cons, Nat.add_right_cancel_iff] at h
        simpa only [List.cons_append, output] using ih bs h _

lemma tCount_append (P Q : Prog n) (bs₁ bs₂ : List (Fin 2)) (h : bs₁.length = P.measCount) :
    (P ++ Q).tCount (bs₁ ++ bs₂) = P.tCount bs₁ + Q.tCount bs₂ := by
  induction P generalizing bs₁ with
  | nil =>
    have : bs₁ = [] := List.length_eq_zero_iff.1 h
    subst this
    simp [tCount]
  | cons s P ih =>
    cases s with
    | gates C =>
      simp only [List.cons_append, tCount]
      rw [ih bs₁ h, add_assoc]
    | meas M =>
      cases bs₁ with
      | nil => simp [measCount] at h
      | cons b bs =>
        simp only [measCount, List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.cons_append, tCount]
        rw [ih bs h, add_assoc]

lemma mem_instrs_append (P Q : Prog n) (i : Instr Gate n) :
    i ∈ (P ++ Q).instrs ↔ i ∈ P.instrs ∨ i ∈ Q.instrs := by
  induction P with
  | nil => simp [instrs]
  | cons s P ih =>
    cases s <;> simp only [List.cons_append, instrs, List.mem_append, ih] <;> tauto

end Prog

/-- A pattern of length `a + b` splits. -/
lemma split_pattern (bs : List (Fin 2)) {a b : ℕ} (h : bs.length = a + b) :
    ∃ b₁ b₂ : List (Fin 2), bs = b₁ ++ b₂ ∧ b₁.length = a ∧ b₂.length = b := by
  refine ⟨bs.take a, bs.drop a, (List.take_append_drop a bs).symm, ?_, ?_⟩
  · rw [List.length_take]
    omega
  · rw [List.length_drop]
    omega

/-! ## Bits -/

lemma bit_cases (b : Fin 2) : b = 0 ∨ b = 1 := bit_eq_zero_or_one b

lemma one_sub_bit : ∀ y : Fin 2, 1 - y = y + 1 := by decide

lemma bit_add_self : ∀ y : Fin 2, y + y = 0 := by decide

lemma add_add_cancel : ∀ y c : Fin 2, y + c + c = y := by decide

/-! ## Permutation gates -/

/-- The amplitudes of an operator that permutes the basis states by an involution. -/
lemma act_perm {U : Op n} {σ : Qubits n → Qubits n} (hσ : ∀ y, σ (σ y) = y)
    (h : ∀ y, act U (ket y) = ket (σ y)) (φ : State n) (z : Qubits n) :
    act U φ z = φ (σ z) := by
  rw [act_eq_sum_ket, Finset.sum_eq_single (σ z)]
  · rw [h, hσ, ket_apply, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [h, ket_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hy (hσ y).symm
  · simp

lemma gateOp_oneC (g : Gate 1) (a : Fin n) : gateOp (oneC g a) = embed (wire a) g.mat := by
  rw [oneC, gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma act_X (b : Fin n) (φ : State n) (z : Qubits n) :
    act (gateOp (oneC Gate.X b)) φ z = φ (Function.update z b (z b + 1)) := by
  refine act_perm (σ := fun y => Function.update y b (y b + 1)) (fun y => ?_) (fun y => ?_) φ z
  · simp only [Function.update_self, Function.update_idem]
    rw [add_add_cancel, Function.update_eq_self]
  · rw [gateOp_oneC, act_X_wire, one_sub_bit]

lemma act_cnot {s t : Fin n} (h : s ≠ t) (φ : State n) (z : Qubits n) :
    act (gateOp (cnotC s t)) φ z = φ (Function.update z t (z t + z s)) := by
  refine act_perm (σ := fun y => Function.update y t (y t + y s)) (fun y => ?_) (fun y => ?_) φ z
  · simp only [Function.update_self, Function.update_idem, Function.update_of_ne h]
    rw [add_add_cancel, Function.update_eq_self]
  · exact act_cnotC h y

/-- `|1⟩⟨1|_q ⊗ U + |0⟩⟨0|_q ⊗ I` on amplitudes. -/
lemma act_ctrlOn (q : Fin n) (U : Op n) (φ : State n) (z : Qubits n) :
    act (ctrlOn q U) φ z = if z q = 1 then act U φ z else φ z := by
  rw [act_apply]
  by_cases h : z q = 1
  · simp only [ctrlOn, of_apply, h, ite_true]
    rw [act_apply]
  · simp only [ctrlOn, of_apply, h, ite_false]
    simp [Matrix.one_apply]

/-! ## Operators on the system register -/

section Fill

variable {w : ℕ} (s : Fin w ↪ Fin n)

/-- The wire `t` is not in the system register. -/
def OffS (t : Fin n) : Prop := ∀ i, s i ≠ t

variable {s}

lemma act_embed_sum (M : Op w) (φ : State n) (z : Qubits n) :
    act (embed s M) φ z = ∑ v, M (z ∘ s) v * φ (fill s v z) := by
  rw [act_apply, sum_agree s z (fun y => embed s M z y * φ y)]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [embed_apply, ite_eq_left (agree_fill s v z), fill_comp]
  · intro y hy
    rw [embed_apply, ite_eq_right hy, zero_mul]

lemma fill_off {t : Fin n} (ht : OffS s t) (v : Qubits w) (z : Qubits n) : fill s v z t = z t :=
  (agree_fill s v z t ht).symm

lemma fill_on (v : Qubits w) (z : Qubits n) (i : Fin w) : fill s v z (s i) = v i :=
  congrFun (fill_comp s v z) i

lemma fill_update {a : Fin n} (ha : OffS s a) (v : Qubits w) (z : Qubits n) (c : Fin 2) :
    fill s v (Function.update z a c) = Function.update (fill s v z) a c := by
  funext t
  by_cases hi : ∃ i, s i = t
  · obtain ⟨i, rfl⟩ := hi
    rw [fill_on, Function.update_of_ne (ha i), fill_on]
  · have ht : OffS s t := fun i hit => hi ⟨i, hit⟩
    rw [fill_off ht]
    by_cases hta : t = a
    · subst hta
      simp
    · simp [Function.update_of_ne hta, fill_off ht]

lemma comp_update {a : Fin n} (ha : OffS s a) (z : Qubits n) (c : Fin 2) :
    Function.update z a c ∘ s = z ∘ s :=
  funext fun i => Function.update_of_ne (ha i) _ _

/-- The amplitude of an operator on the system register depends only on the amplitudes on the labels
with the same wires off the system register. -/
lemma act_embed_congr (M : Op w) {φ ψ : State n} {z z' : Qubits n} (h : z ∘ s = z' ∘ s)
    (hv : ∀ v, φ (fill s v z) = ψ (fill s v z')) :
    act (embed s M) φ z = act (embed s M) ψ z' := by
  rw [act_embed_sum, act_embed_sum, h]
  exact Finset.sum_congr rfl fun v _ => by rw [hv]

lemma act_embed_zero (M : Op w) {φ : State n} {z : Qubits n} (hv : ∀ v, φ (fill s v z) = 0) :
    act (embed s M) φ z = 0 := by
  rw [act_embed_sum]
  exact Finset.sum_eq_zero fun v _ => by rw [hv, mul_zero]

end Fill

/-! ## The measured uncomputation with its reset -/

lemma reset_output (A : AndWires n) (χ : State n) (β : Fin 2) :
    (andUncomputeReset A).output χ β =
      act (gateOp (if β = 1 then oneC Gate.X A.a else [])) ((andUncompute A).output χ β) := by
  show act (gateOp ((andUncompute A).fix β ++ _)) _ = _
  rw [act_app]
  rfl

lemma act_xOp_xOp (a : Fin n) (χ : State n) : act (xOp a) (act (xOp a) χ) = χ := by
  have h : ∀ φ : State n, act (xOp a) φ = act (gateOp (oneC Gate.X a)) φ := fun φ => by
    rw [gateOp_oneC]
    rfl
  ext z
  rw [h, h, act_X, act_X, Function.update_self, Function.update_idem, add_add_cancel,
    Function.update_eq_self]

/-- On a unit vector whose ancilla holds the AND, each outcome has probability `1/2`, and after the
reset each outcome leaves the ideal AND's image. -/
lemma reset_spec (A : AndWires n) {χ : State n} (hn : ‖χ‖ = 1) (hχ : AndHolds A χ) (β : Fin 2) :
    (andUncomputeReset A).outcomeProb χ β = 1 / 2 ∧
      (andUncomputeReset A).output χ β = act (andOp A) χ := by
  obtain ⟨h0, h1, h2, h3⟩ := and_uncompute_correct n A χ hn hχ
  rcases bit_cases β with rfl | rfl
  · refine ⟨h0, ?_⟩
    rw [reset_output, h2, ite_eq_right (by decide)]
    show act (1 : Op n) _ = _
    rw [act_one]
    rfl
  · refine ⟨h1, ?_⟩
    rw [reset_output, h3, ite_eq_left rfl, gateOp_oneC]
    exact act_xOp_xOp A.a _

end

end QCertBench.QROM
