import QCertBench.QFT.Product
import QCertBench.CIRCUIT.Gates

/-!
# QFT: the circuit's gates on product states

The argument of de Wolf §4.5 and CEMM §4 (arXiv:quant-ph/9708016v1, p. 9) tracks product states:
a gate on some wires of a product state changes only the factors of those wires, a Hadamard on a
basis bit `|b⟩` gives `(1/√2)(|0⟩ + e^{2πi b/2}|1⟩)`, a controlled-`R_s` whose control is the
basis bit `|b⟩` multiplies the `|1⟩` amplitude of its target by `e^{2πi b/2^s}`, and a SWAP
exchanges two factors.
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

variable {k n : ℕ}

/-! ## A gate on some wires of a product state -/

lemma prod_eq_compl_mul_map (e : Fin k ↪ Fin n) (f : Fin n → ℂ) :
    ∏ i, f i = (∏ i ∈ (Finset.univ.map e)ᶜ, f i) * ∏ j, f (e j) := by
  rw [← Finset.prod_compl_mul_prod (Finset.univ.map e), Finset.prod_map]

lemma not_exists_of_mem_compl {e : Fin k ↪ Fin n} {i : Fin n}
    (hi : i ∈ (Finset.univ.map e)ᶜ) : ¬ ∃ j, e j = i := by
  rintro ⟨j, rfl⟩
  exact Finset.mem_compl.1 hi (Finset.mem_map_of_mem e (Finset.mem_univ j))

/-- A `k`-qubit gate `U` on the wires `e` of a product state `⨂_i w_i`: if `U` maps the product of
the factors on its wires, `⨂_j w_{e j}`, to the product `⨂_j u_j`, then the gate replaces those
factors by `u` and keeps the others. -/
lemma act_embed_prodState (e : Fin k ↪ Fin n) (U : Op k) (w : Fin n → Fin 2 → ℂ)
    (u : Fin k → Fin 2 → ℂ) (h : act U (prodState (w ∘ e)) = prodState u) :
    act (embed e U) (prodState w) = prodState (Function.extend e u w) := by
  ext x
  rw [act_apply, sum_agree e x _ fun z hz => by rw [embed_apply, ite_eq_right hz, zero_mul]]
  have hfill : ∀ v : Qubits k, prodState w (fill e v x) =
      (∏ i ∈ (Finset.univ.map e)ᶜ, w i (x i)) * ∏ j, w (e j) (v j) := by
    intro v
    rw [prodState_apply, prod_eq_compl_mul_map e]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [fill, Function.extend_apply' _ _ _ (not_exists_of_mem_compl hi)]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [fill, e.injective.extend_apply]
  have hU := congrArg (fun φ : State k => φ (x ∘ e)) h
  simp only [act_apply, prodState_apply, Function.comp_apply] at hU
  simp only [embed_apply, ite_eq_left (agree_fill e _ x), fill_comp, hfill]
  rw [prodState_apply, prod_eq_compl_mul_map e]
  have hc : ∏ i ∈ (Finset.univ.map e)ᶜ, Function.extend e u w i (x i) =
      ∏ i ∈ (Finset.univ.map e)ᶜ, w i (x i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.extend_apply' _ _ _ (not_exists_of_mem_compl hi)]
  have he : ∏ j, Function.extend e u w (e j) (x (e j)) = ∏ j, u j (x (e j)) :=
    Finset.prod_congr rfl fun j _ => by rw [e.injective.extend_apply]
  rw [hc, he, ← hU, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma extend_wire1 (t : Fin n) (p : Fin 2 → ℂ) (w : Fin n → Fin 2 → ℂ) :
    Function.extend (wire1 t) (fun _ => p) w = Function.update w t p := by
  funext i
  by_cases hi : i = t
  · subst hi
    rw [Function.update_self]
    exact (wire1 i).injective.extend_apply (fun _ => p) w 0
  · rw [Function.update_of_ne hi, Function.extend_apply']
    rintro ⟨j, hj⟩
    exact hi hj.symm

lemma extend_wire2 (a b : Fin n) (h : a ≠ b) (p q : Fin 2 → ℂ) (w : Fin n → Fin 2 → ℂ) :
    Function.extend (wire2 a b h) ![p, q] w = Function.update (Function.update w a p) b q := by
  funext i
  by_cases hb : i = b
  · subst hb
    rw [Function.update_self]
    exact (wire2 a i h).injective.extend_apply ![p, q] w 1
  · rw [Function.update_of_ne hb]
    by_cases ha : i = a
    · subst ha
      rw [Function.update_self]
      exact (wire2 i b h).injective.extend_apply ![p, q] w 0
    · rw [Function.update_of_ne ha, Function.extend_apply']
      rintro ⟨j, hj⟩
      fin_cases j
      · exact ha hj.symm
      · exact hb hj.symm

lemma comp_wire1 (t : Fin n) (w : Fin n → Fin 2 → ℂ) : w ∘ wire1 t = fun _ => w t :=
  rfl

lemma comp_wire2 (a b : Fin n) (h : a ≠ b) (w : Fin n → Fin 2 → ℂ) :
    w ∘ wire2 a b h = ![w a, w b] := by
  funext j
  fin_cases j <;> rfl

/-! ## The three gates on product states -/

/-- A one-qubit operator `A` maps the one-qubit vector `u` to `A u`. -/
lemma act_op1_prodState (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 1 → Fin 2 → ℂ) :
    act (op1 A) (prodState u) = prodState (fun _ => A *ᵥ u 0) := by
  ext x
  rw [act_apply, prodState_apply, ← qubit1Equiv.sum_comp, Fin.sum_univ_two]
  simp [qubit1Equiv_apply, op1, prodState_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- `SWAP (u₀ ⊗ u₁) = u₁ ⊗ u₀`. -/
lemma act_swapMat_prodState (u : Fin 2 → Fin 2 → ℂ) :
    act swapMat (prodState u) = prodState ![u 1, u 0] := by
  ext x
  rw [act_apply, Finset.sum_eq_single (swapLabel x)]
  · rw [swapMat_apply, ite_eq_left (swapLabel_swapLabel x).symm, one_mul, prodState_apply,
      prodState_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    simp [swapLabel, mul_comm]
  · intro y _ hy
    rw [swapMat_apply, ite_eq_right fun h => hy (by rw [h, swapLabel_swapLabel]), zero_mul]
  · simp

lemma prodState_append {m : ℕ} (v : Fin m → Fin 2 → ℂ) (w : Fin k → Fin 2 → ℂ) :
    prodState (Fin.append v w) = tensor (prodState v) (prodState w) := by
  ext z
  rw [prodState_apply, tensor_apply, prodState_apply, prodState_apply, Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma prodState_basisVec (b : Fin 2) : prodState ![basisVec b] = ket ![b] := by
  rw [ket_eq_prodState]
  congr 1
  funext ℓ
  fin_cases ℓ
  rfl

/-- A controlled one-qubit gate whose control is the basis bit `|b⟩`:
`|b⟩ ⊗ u ↦ |b⟩ ⊗ A^b u` (CIRCUIT's `Controlled`). -/
lemma act_controlled_op1_prodState (A : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) (u : Fin 2 → ℂ) :
    act (controlled (op1 A)) (prodState ![basisVec b, u]) =
      prodState ![basisVec b, if b = 1 then A *ᵥ u else u] := by
  have h2 : ∀ p q : Fin 2 → ℂ, (![p, q] : Fin (1 + 1) → Fin 2 → ℂ) = Fin.append ![p] ![q] := by
    intro p q
    funext j
    fin_cases j <;> rfl
  have h1 : ∀ p : Fin 2 → ℂ, (fun _ : Fin 1 => p) = ![p] := by
    intro p
    funext j
    fin_cases j
    rfl
  rw [h2, h2, prodState_append, prodState_append, prodState_basisVec,
    act_controlled_tensor]
  congr 1
  fin_cases b
  · simp [act_one]
  · simp [act_op1_prodState, h1]

/-! ## The one-qubit vectors of the circuit -/

/-- `H|b⟩ = (1/√2)(|0⟩ + (-1)^b|1⟩) = (1/√2)(|0⟩ + e^{2πi b/2}|1⟩)` (de Wolf: "observe that
`(-1)^{k₃} = e^{2πi 0.k₃}`"). -/
lemma hadamardMat_mulVec_basisVec (b : Fin 2) :
    hadamardMat *ᵥ basisVec b = qubitPhase ((b : ℕ) / 2) := by
  funext a
  have hπ : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * 2⁻¹) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 2⁻¹ = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  fin_cases b <;> fin_cases a <;>
    simp [hadamardMat, basisVec, qubitPhase, mulVec, dotProduct, hπ]

/-- `R_s (1/√2)(|0⟩ + e^{2πiθ}|1⟩) = (1/√2)(|0⟩ + e^{2πi(θ + 1/2^s)}|1⟩)`. -/
lemma phaseMat_mulVec_qubitPhase (s : ℕ) (θ : ℝ) :
    phaseMat (2 * Real.pi / 2 ^ s) *ᵥ qubitPhase θ = qubitPhase (θ + 1 / 2 ^ s) := by
  funext a
  fin_cases a
  · simp [phaseMat, qubitPhase, mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [phaseMat, qubitPhase, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul,
      zero_add]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end

end QCertBench.QFT
