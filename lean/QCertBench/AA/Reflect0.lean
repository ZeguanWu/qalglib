import QCertBench.AA.Basic

/-!
# AA: the reflection about `|0⟩` from elementary gates

`eval_zeroRefl`: the circuit `zeroRefl n` has the operator `2|0⟩⟨0| − I = −S₀`. The proof follows
each basis state through the circuit: the `X` layer flips every bit, `R_π` with `n − 1` controls
multiplies `|1⋯1⟩` by `−1` and fixes the other basis states, the second `X` layer flips the bits
back, and `X R_π X R_π` on wire `0` is `−I`.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix

noncomputable section

variable {k n : ℕ}

/-! ## Operators on basis states -/

lemma act_mul_apply (U V : Op n) (φ : State n) : act (U * V) φ = act U (act V φ) := by
  rw [act_mul]
  rfl

/-- An operator is determined by its action on the basis states. -/
lemma op_ext {M N : Op n} (h : ∀ y, act M (ket y) = act N (ket y)) : M = N := by
  ext x y
  have h' := congrArg (fun φ : State n => φ x) (h y)
  simpa only [act_ket] using h'

/-- The entries of an operator that multiplies each basis state by a scalar. -/
lemma entry_of_diag {U : Op k} (s : Qubits k → ℂ) (hU : ∀ z, act U (ket z) = s z • ket z)
    (a b : Qubits k) : U a b = if a = b then s b else 0 := by
  have h := congrArg (fun φ : State k => φ a) (hU b)
  simp only [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul] at h
  rw [h]
  split_ifs <;> simp

/-- Such an operator on the wires `w` multiplies `|y⟩` by the scalar of the bits on `w`. -/
lemma act_embed_ket_of_diag (w : Fin k ↪ Fin n) {U : Op k} (s : Qubits k → ℂ)
    (hU : ∀ z, act U (ket z) = s z • ket z) (y : Qubits n) :
    act (embed w U) (ket y) = s (y ∘ w) • ket y := by
  ext x
  rw [act_ket, PiLp.smul_apply, ket_apply, smul_eq_mul]
  show embed w U x y = _
  rw [embed_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left (Agree.refl w x), entry_of_diag s hU, ite_eq_left rfl, ite_eq_left rfl,
      mul_one]
  · rw [ite_eq_right hxy, mul_zero]
    split_ifs with hA
    · rw [entry_of_diag s hU, ite_eq_right fun h => hxy (eq_of_agree_of_comp_eq hA h)]
    · rfl

/-- An operator that permutes the basis states by `σ`, on the wires `w`, permutes them by `σ` on
the bits of those wires. -/
lemma act_embed_ket_of_perm (w : Fin k ↪ Fin n) {U : Op k} (σ : Qubits k → Qubits k)
    (hU : ∀ z, act U (ket z) = ket (σ z)) (y : Qubits n) :
    act (embed w U) (ket y) = ket (fill w (σ (y ∘ w)) y) := by
  have hent : ∀ a b, U a b = if a = σ b then 1 else 0 := by
    intro a b
    have h := congrArg (fun φ : State k => φ a) (hU b)
    simpa only [act_ket, ket_apply] using h
  ext x
  rw [act_ket, ket_apply]
  show embed w U x y = _
  rw [embed_apply]
  by_cases hA : Agree w x y
  · rw [ite_eq_left hA, hent]
    have h : x = fill w (σ (y ∘ w)) y ↔ x ∘ w = σ (y ∘ w) := by
      constructor
      · rintro rfl
        exact fill_comp w _ y
      · intro h
        rw [← h, fill_of_agree hA.symm]
    by_cases hx : x ∘ w = σ (y ∘ w)
    · rw [ite_eq_left hx, ite_eq_left (h.2 hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h' => hx (h.1 h')]
  · rw [ite_eq_right hA, ite_eq_right]
    rintro rfl
    exact hA (agree_fill w _ y).symm

/-! ## The `X` layer -/

lemma fill_wire (i : Fin n) (v : Qubits 1) (y : Qubits n) :
    fill (wire i) v y = Function.update y i (v 0) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact congrFun (fill_comp (wire j) v y) 0
  · rw [Function.update_of_ne hj]
    exact ((agree_fill (wire i) v y) j fun _ h => hj h.symm).symm

lemma act_X_ket (z : Qubits 1) : act Gate.X.mat (ket z) = ket ![1 - z 0] := by
  rw [qubits1_eq z]
  exact (gate_actions.2.1 (z 0))

/-- `X` on wire `i` flips bit `i`. -/
lemma act_X_wire (i : Fin n) (y : Qubits n) :
    act (embed (wire i) Gate.X.mat) (ket y) = ket (Function.update y i (1 - y i)) := by
  rw [act_embed_ket_of_perm (wire i) _ act_X_ket, fill_wire]
  rfl

/-- `X` on the distinct wires of `l` flips those bits. -/
lemma act_xList (l : List (Fin n)) (hl : l.Nodup) (y : Qubits n) :
    act (Circuit.eval (fun _ g => g.mat) (l.map fun i => (⟨Gate.X, wire i⟩ : Instr Gate n)))
        (ket y) = ket (fun j => if j ∈ l then 1 - y j else y j) := by
  induction l generalizing y with
  | nil => simp [act_one]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, act_mul_apply]
    show act _ (act (embed (wire i) Gate.X.mat) (ket y)) = _
    rw [act_X_wire, ih hl.2]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hl.1]
    · simp [hj]

/-- The `X` layer flips every bit. -/
lemma act_xLayer (y : Qubits n) :
    act (Circuit.eval (fun _ g => g.mat) (xLayer n)) (ket y) = ket (fun j => 1 - y j) := by
  rw [xLayer, act_xList _ (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-! ## `R_π` with `k` controls -/

/-- `−1` on `|1⋯1⟩` and `1` on the other basis states. -/
def allOnesSign {a : ℕ} (z : Qubits a) : ℂ :=
  if ∀ i, z i = 1 then -1 else 1

lemma act_phasePi (z : Qubits 1) :
    act (Gate.phase Real.pi).mat (ket z) = allOnesSign z • ket z := by
  have hz : z = ![z 0] := qubits1_eq z
  generalize z 0 = b at hz
  subst hz
  show act (op1 (phaseMat Real.pi)) (ket ![b]) = _
  rw [act_op1_ket]
  fin_cases b <;> simp [phaseMat, Complex.exp_pi_mul_I, allOnesSign]

/-- Controlling an operator that is `allOnesSign` on basis states gives one that is
`allOnesSign` on the larger register. -/
lemma act_controlled_allOnes {a : ℕ} (U : Op a)
    (hU : ∀ t, act U (ket t) = allOnesSign t • ket t) (z : Qubits (1 + a)) :
    act (controlled U) (ket z) = allOnesSign z • ket z := by
  obtain ⟨b, t, rfl⟩ : ∃ (b : Fin 2) (t : Qubits a), z = Fin.append ![b] t := by
    refine ⟨z (Fin.castAdd a 0), fun j => z (Fin.natAdd 1 j), (eq_append_iff _ _ _).2 ⟨?_, rfl⟩⟩
    funext i
    fin_cases i
    rfl
  have hsign : allOnesSign (Fin.append ![b] t) = if b = 1 then allOnesSign t else 1 := by
    simp only [allOnesSign, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
      Fin.forall_fin_one]
    by_cases hb : b = 1 <;> simp [hb]
  rw [hsign, ← tensor_ket, act_controlled_tensor]
  fin_cases b
  · simp [act_one]
  · simp [hU, tensor_smul_right]

/-- `R_π` with `k` controls multiplies `|1⋯1⟩` by `−1` and fixes the other basis states. -/
lemma act_mcz : ∀ (k : ℕ) (z : Qubits (mcz k).1), act (mcz k).2.mat (ket z) = allOnesSign z • ket z
  | 0, z => act_phasePi z
  | k + 1, z => act_controlled_allOnes (mcz k).2.mat (act_mcz k) z

/-- The multi-controlled gate on all wires. -/
lemma act_mcz_wires (k : ℕ) (y : Qubits (k + 1)) :
    act (embed (finCongr (mcz_arity k)).toEmbedding (mcz k).2.mat) (ket y) =
      allOnesSign y • ket y := by
  rw [act_embed_ket_of_diag _ _ (act_mcz k)]
  congr 1
  unfold allOnesSign
  congr 1
  apply propext
  constructor
  · intro h j
    have := h ((finCongr (mcz_arity k)).symm j)
    simpa using this
  · intro h i
    exact h _

/-! ## `−I` on wire `0` -/

lemma op1_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : op1 (c • A) = c • op1 A := by
  ext x y
  rfl

lemma eval_negOne (k : ℕ) : Circuit.eval (fun _ g => g.mat) (negOne k) = -1 := by
  have hm : pauliXMat * phaseMat Real.pi * pauliXMat * phaseMat Real.pi = (-1 : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliXMat, phaseMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_pi_mul_I]
  show ((((1 * embed (wire 0) (op1 pauliXMat)) * embed (wire 0) (op1 (phaseMat Real.pi))) *
      embed (wire 0) (op1 pauliXMat)) * embed (wire 0) (op1 (phaseMat Real.pi))) = -1
  rw [one_mul, ← embed_mul, ← embed_mul, ← embed_mul, ← op1_mul, ← op1_mul, ← op1_mul, hm,
    op1_smul, op1_one, embed_smul, embed_one, neg_one_smul]

/-! ## The whole circuit -/

lemma act_zeroRefl_ket (n : ℕ) (y : Qubits n) :
    act (Circuit.eval (fun _ g => g.mat) (zeroRefl n)) (ket y) =
      (if y = 0 then 1 else -1 : ℂ) • ket y := by
  cases n with
  | zero =>
    rw [zeroRefl, Circuit.eval_nil, act_one, one_apply_eq_self, ite_eq_left (Subsingleton.elim _ _),
      one_smul]
  | succ k =>
    rw [zeroRefl, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, eval_negOne,
      act_mul_apply, act_mul_apply, act_mul_apply, act_xLayer]
    rw [Circuit.eval_cons, Circuit.eval_nil, one_mul]
    show act (-1) (act _ (act (embed (finCongr (mcz_arity k)).toEmbedding (mcz k).2.mat)
      (ket fun j => 1 - y j))) = _
    rw [act_mcz_wires, map_smul, act_xLayer]
    have hflip : (fun j => 1 - (1 - y j)) = y := funext fun j => sub_sub_cancel 1 (y j)
    have hall : (∀ j, 1 - y j = 1) ↔ y = 0 := by
      constructor
      · intro h
        funext j
        have := h j
        rw [sub_eq_self] at this
        exact this
      · rintro rfl j
        simp
    rw [hflip, act_neg, act_one, map_smul, _root_.neg_apply, one_apply_eq_self,
      smul_neg, ← neg_smul]
    congr 1
    unfold allOnesSign
    by_cases hy : y = 0
    · rw [ite_eq_left (hall.2 hy), ite_eq_left hy, neg_neg]
    · rw [ite_eq_right fun h => hy (hall.1 h), ite_eq_right hy]

/-- **`zeroRefl n` is `2|0⟩⟨0| − I = −S₀`.** -/
theorem eval_zeroRefl (n : ℕ) :
    Circuit.eval (fun _ g => g.mat) (zeroRefl n) = (2 : ℂ) • proj 0 - 1 := by
  refine op_ext fun y => ?_
  rw [act_zeroRefl_ket, act_sub, act_smul, act_one, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, act_proj, ket_apply]
  by_cases hy : y = 0
  · subst hy
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [one_smul, two_smul, add_sub_cancel_right]
  · rw [ite_eq_right hy, ite_eq_right (Ne.symm hy), zero_smul, smul_zero, zero_sub, neg_one_smul]

end

end QCertBench.AA
