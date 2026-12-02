import QCertBench.QFTADDER.Statement
import QCertBench.QFT.Main

/-!
# QFTADDER: the rotation stage on product states (Draper §5)

Draper's trace (arXiv:quant-ph/0008033v1, p. 6): while the register `b` holds basis bits, each
conditional rotation `R_{j+1}` from `b_{k-j}` multiplies the `|1⟩` amplitude of `|φ_k(a)⟩` by
`e(b_{k-j}/2^{j+1})`, so after the rotations on one wire its phase has grown by
`0.b_k b_{k-1} ⋯ b_1`, the binary fraction of the last `k` bits of `b` (item QFT's `binFrac`).
Then `e(0.a_k ⋯ a_1 + 0.b_k ⋯ b_1) = e((a + b)/2^k)`, which does not depend on the representative of
`a + b` modulo `2^n`. The tools are item QFT's: product states, `act_embed_prodState` (a gate on
some wires of a product state), `qubitPhase_step` (a conditional rotation on `(|0⟩ + e(θ)|1⟩)/√2`)
and `exp_toNat_div`.
-/

namespace QCertBench.QFTADDER

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

/-! ## Joined registers -/

/-- A circuit on the second of two joined registers acts on `u ⊗ v` as `u ⊗ U_C v`. -/
lemma act_mapWires_natAdd {m : ℕ} (C : Circuit Gate n) (u : State m) (v : State n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (Circuit.mapWires (Fin.natAddEmb m) C))
        (tensor u v) =
      tensor u (act (Circuit.eval (fun _ g => Gate.mat g) C) v) := by
  rw [Circuit.eval_mapWires_natAdd, act_reindex_kronecker, act_one]
  rfl

lemma append_update_right {α : Type*} {m k : ℕ} (u : Fin m → α) (v : Fin k → α) (t : Fin k)
    (x : α) :
    Fin.append u (Function.update v t x) = Function.update (Fin.append u v) (Fin.natAdd m t) x := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Function.update_of_ne (castAdd_ne_natAdd i t), Fin.append_left]
  | right j =>
    rw [Fin.append_right]
    by_cases h : j = t
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h,
        Function.update_of_ne (fun h' => h (by simpa [Fin.ext_iff] using h')), Fin.append_right]

/-- `|b⟩ ⊗ ⨂_t v_t` is the product state of the bits of `b` followed by the `v_t`. -/
lemma tensor_ket_prodState (b : Qubits n) (v : Fin n → Fin 2 → ℂ) :
    tensor (ket b) (prodState v) = prodState (Fin.append (fun i => basisVec (b i)) v) := by
  rw [prodState_append, ket_eq_prodState]

/-! ## One conditional rotation -/

/-- The control wire of `addInstr t j`: wire `t + j` of the register `b`. -/
def ctrlB (t : Fin n) (j : Fin (n - t)) : Fin (n + n) :=
  Fin.castAdd n ⟨(t : ℕ) + j, by omega⟩

lemma ctrlB_ne (t : Fin n) (j : Fin (n - t)) : ctrlB t j ≠ Fin.natAdd n t :=
  castAdd_ne_natAdd _ _

/-- `R_{j+1}` from the basis bit `|c⟩` on wire `t + j` of `b` multiplies the `|1⟩` amplitude of
wire `t` of `a` by `e(c/2^{j+1})`. -/
lemma act_addInstr (t : Fin n) (j : Fin (n - t)) (w : Fin (n + n) → Fin 2 → ℂ) (c : Fin 2)
    (hc : w (ctrlB t j) = basisVec c) :
    act ((addInstr t j).eval (fun _ g => Gate.mat g)) (prodState w) =
      prodState (Function.update w (Fin.natAdd n t)
        (if c = 1 then phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 1)) *ᵥ w (Fin.natAdd n t)
          else w (Fin.natAdd n t))) := by
  have h := act_embed_prodState (wire2 (ctrlB t j) (Fin.natAdd n t) (ctrlB_ne t j))
    (controlled (op1 (phaseMat (2 * Real.pi / 2 ^ ((j : ℕ) + 1))))) w _
    (by rw [comp_wire2, hc]; exact act_controlled_op1_prodState _ c (w (Fin.natAdd n t)))
  rw [extend_wire2, ← hc, Function.update_eq_self] at h
  exact h

/-! ## The rotations on one wire -/

/-- The rotations `J` on wire `t` of `a`, while the register `b` holds the basis bits of `b`. -/
lemma act_addControls (t : Fin n) (b : Qubits n) (w : Fin (n + n) → Fin 2 → ℂ)
    (hw : ∀ i : Fin n, w (Fin.castAdd n i) = basisVec (b i)) :
    ∀ (J : List (Fin (n - t))) (θ : ℝ),
      act (Circuit.eval (fun _ g => Gate.mat g) (J.map (addInstr t)))
          (prodState (Function.update w (Fin.natAdd n t) (qubitPhase θ))) =
        prodState (Function.update w (Fin.natAdd n t) (qubitPhase (θ + (J.map fun j : Fin (n - t) =>
          ((b ⟨(t : ℕ) + j, by have := j.isLt; omega⟩ : ℕ) : ℝ) / 2 ^ ((j : ℕ) + 1)).sum))) := by
  intro J
  induction J with
  | nil =>
    intro θ
    simp [act_one]
  | cons j J ih =>
    intro θ
    rw [List.map_cons, Circuit.eval_cons, act_mul_apply,
      act_addInstr t j _ (b ⟨(t : ℕ) + j, by omega⟩)
        (by rw [Function.update_of_ne (ctrlB_ne t j), ctrlB, hw]),
      Function.update_self, Function.update_idem, qubitPhase_step, ih, List.map_cons,
      List.sum_cons, add_assoc]

/-- The binary fraction of the last `n - t` bits of `b`, read from wire `t` on:
`0.b_{n-t} ⋯ b_1 = Σ_j b_{n-t-j}/2^{j+1}`, where Draper's `b_{n-t-j}` is wire `t + j`. -/
lemma binFrac_eq_sum (b : Qubits n) (t : Fin n) :
    binFrac b (n - t) =
      ∑ j : Fin (n - t), ((b ⟨(t : ℕ) + j, by omega⟩ : ℕ) : ℝ) / 2 ^ ((j : ℕ) + 1) := by
  have ht := t.isLt
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i : Fin n, g i = ((b i : ℕ) : ℝ) / 2 ^ ((i : ℕ) + 1 - t) :=
    ⟨fun i => if h : i < n then ((b ⟨i, h⟩ : ℕ) : ℝ) / 2 ^ (i + 1 - t) else 0,
      fun i => by simp [i.isLt]⟩
  have hL : binFrac b (n - t) = ∑ i ∈ Finset.Ico (t : ℕ) n, g i := by
    have hnt : n - (n - (t : ℕ)) = t := by omega
    rw [binFrac, hnt, Finset.sum_filter]
    simp_rw [← hg]
    rw [Fin.sum_univ_eq_sum_range (fun i => if (t : ℕ) ≤ i then g i else 0) n,
      ← Finset.sum_range_add_sum_Ico _ ht.le,
      Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.1 hi; omega),
      zero_add]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_Ico.1 hi).1
  rw [hL, Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => g (t + j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hg ⟨(t : ℕ) + j, by omega⟩
  rw [hj, show (t : ℕ) + (j : ℕ) + 1 - t = (j : ℕ) + 1 by omega]

/-- **Draper §5, one wire**: the rotations on wire `t` of `a` add `0.b_{n-t} ⋯ b_1` to its phase. -/
lemma act_addPass (t : Fin n) (b : Qubits n) (w : Fin (n + n) → Fin 2 → ℂ)
    (hw : ∀ i : Fin n, w (Fin.castAdd n i) = basisVec (b i)) (θ : ℝ) :
    act (Circuit.eval (fun _ g => Gate.mat g) (addPass t))
        (prodState (Function.update w (Fin.natAdd n t) (qubitPhase θ))) =
      prodState (Function.update w (Fin.natAdd n t) (qubitPhase (θ + binFrac b (n - t)))) := by
  rw [addPass, act_addControls t b w hw, binFrac_eq_sum, ← Fin.sum_univ_def]

/-! ## The rotation stage -/

lemma act_addStage_list (b : Qubits n) :
    ∀ T : List (Fin n), T.Nodup → ∀ θ : Fin n → ℝ,
      act (Circuit.eval (fun _ g => Gate.mat g) (T.flatMap addPass))
          (tensor (ket b) (prodState fun t => qubitPhase (θ t))) =
        tensor (ket b) (prodState fun t =>
          qubitPhase (if t ∈ T then θ t + binFrac b (n - t) else θ t)) := by
  intro T
  induction T with
  | nil =>
    intro _ θ
    simp [act_one]
  | cons t T ih =>
    intro hT θ
    rw [List.nodup_cons] at hT
    have hstep : act (Circuit.eval (fun _ g => Gate.mat g) (addPass t))
        (tensor (ket b) (prodState fun s => qubitPhase (θ s))) =
        tensor (ket b) (prodState fun s =>
          qubitPhase (Function.update θ t (θ t + binFrac b (n - t)) s)) := by
      have e2 : (fun s => qubitPhase (Function.update θ t (θ t + binFrac b (n - t)) s)) =
          Function.update (fun s => qubitPhase (θ s)) t (qubitPhase (θ t + binFrac b (n - t))) := by
        funext s
        by_cases hs : s = t
        · subst hs
          simp
        · simp [Function.update_of_ne hs]
      have hL : tensor (ket b) (prodState fun s => qubitPhase (θ s)) =
          prodState (Function.update (Fin.append (fun i => basisVec (b i)) fun s => qubitPhase (θ s))
            (Fin.natAdd n t) (qubitPhase (θ t))) := by
        rw [tensor_ket_prodState, ← append_update_right]
        simp only [Function.update_eq_self]
      have hR : tensor (ket b)
            (prodState fun s => qubitPhase (Function.update θ t (θ t + binFrac b (n - t)) s)) =
          prodState (Function.update (Fin.append (fun i => basisVec (b i)) fun s => qubitPhase (θ s))
            (Fin.natAdd n t) (qubitPhase (θ t + binFrac b (n - t)))) := by
        rw [tensor_ket_prodState, ← append_update_right, e2]
      rw [hL, hR]
      exact act_addPass t b _ (fun i => Fin.append_left _ _ i) (θ t)
    rw [List.flatMap_cons, Circuit.eval_append, act_mul_apply, hstep, ih hT.2]
    congr 2
    funext s
    by_cases hs : s = t
    · subst hs
      simp [hT.1]
    · simp [hs]

/-- **Draper §5**: the rotation stage adds `0.b_{n-t} ⋯ b_1` to the phase of wire `t` of `a`, for
every `t`, while `|b⟩` is unchanged. -/
lemma act_addStage (b : Qubits n) (θ : Fin n → ℝ) :
    act (Circuit.eval (fun _ g => Gate.mat g) (addStage n))
        (tensor (ket b) (prodState fun t => qubitPhase (θ t))) =
      tensor (ket b) (prodState fun t => qubitPhase (θ t + binFrac b (n - t))) := by
  rw [addStage, act_addStage_list b _ (List.nodup_finRange n) θ]
  simp

/-! ## The phases of `a + b` -/

lemma exp_add_nat (y : ℝ) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((y + k : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_natCast,
    show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `e(X/2^m) = e((X mod 2^n)/2^m)` for `m ≤ n`: Draper's `a + b ∈ Z_{2^n}`. -/
lemma exp_div_mod (X : ℕ) {m : ℕ} (hm : m ≤ n) :
    Complex.exp (2 * Real.pi * Complex.I * (((X : ℝ) / 2 ^ m : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((((X % 2 ^ n : ℕ) : ℝ) / 2 ^ m : ℝ) : ℂ)) := by
  have hX : ((X % 2 ^ n : ℕ) : ℝ) + 2 ^ n * ((X / 2 ^ n : ℕ) : ℝ) = X := by
    exact_mod_cast Nat.mod_add_div X (2 ^ n)
  have h2 : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hx : (X : ℝ) / 2 ^ m =
      ((X % 2 ^ n : ℕ) : ℝ) / 2 ^ m + ((2 ^ (n - m) * (X / 2 ^ n) : ℕ) : ℝ) := by
    rw [← hX, h2]
    push_cast
    field_simp
  rw [hx, exp_add_nat]

/-- **Draper §5**: `e(0.a_m ⋯ a_1 + 0.b_m ⋯ b_1) = e(((a + b) mod 2^n)/2^m)` for `m ≤ n`. -/
lemma exp_binFrac_add (a b : Qubits n) {m : ℕ} (hm : m ≤ n) :
    Complex.exp (2 * Real.pi * Complex.I * ((binFrac a m + binFrac b m : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((toNat a + toNat b) % 2 ^ n : ℕ) : ℝ) / 2 ^ m : ℝ)) := by
  rw [← exp_div_mod _ hm, Complex.ofReal_add, mul_add, Complex.exp_add, ← exp_toNat_div a hm,
    ← exp_toNat_div b hm, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  push_cast
  ring

/-! ## The inverse QFT -/

/-- The inverse circuit of §3's circuit undoes it. -/
lemma act_inverse_passes (s : Qubits n) :
    act (Circuit.eval (fun _ g => Gate.mat g) (Circuit.inverse (fun _ g => g.adjoint) (passes n)))
        (act (Circuit.eval (fun _ g => Gate.mat g) (passes n)) (ket s)) = ket s := by
  have hU := Circuit.eval_mem_unitaryGroup (fun _ g => Gate.mat g)
    (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) (passes n)
  rw [Circuit.eval_inverse (fun _ g => Gate.mat g) (fun _ g => g.adjoint) hadj, ← act_mul_apply,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, act_one]
  rfl

end

end QCertBench.QFTADDER
