import QAlgLib.CTADAPTIVE.Statement
import QAlgLib.CTMODEL.Compose
import QAlgLib.DENSITY.Sanity

/-!
# CTADAPTIVE: words, branches and their probabilities

Local facts about the definitions of `Model.lean`:
* the operator and the T-count of a word (`stepsOp`, `stepsT`);
* the branches of a circuit, by its first measurement (`kraus_cons`, `branchT_cons`);
* `ρ ⊗ |0^a⟩⟨0^a| = J ρ J†` with item `EXACTUNIV`'s isometry `J|x⟩ = |x⟩|0^a⟩`, so that
  `K_r (ρ ⊗ |0^a⟩⟨0^a|) K_r† = k_r ρ k_r†` with `k_r = K_r J` (`red`);
* `p_r(ρ)` is the trace of this operator, it is nonnegative for a state, and for a pure input `χ` it
  is `‖K_r(χ ⊗ |0^a⟩)‖²`.
-/

namespace QAlgLib.CTADAPTIVE

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.DENSITY
open scoped ComplexOrder

noncomputable section

variable {n a N : ℕ}

lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

/-! ### Words -/

lemma stepsOp_append (w w' : List (Step N)) : stepsOp (w ++ w') = stepsOp w' * stepsOp w := by
  induction w with
  | nil => rw [List.nil_append, stepsOp, Matrix.mul_one]
  | cons s w ih => rw [List.cons_append, stepsOp, ih, stepsOp, Matrix.mul_assoc]

lemma stepsT_append (w w' : List (Step N)) : stepsT (w ++ w') = stepsT w + stepsT w' :=
  List.countP_append

lemma stepsOp_gates (C : Program N) : stepsOp (C.map Step.gate) = progOp C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [List.map_cons, stepsOp, ih]
    rfl

lemma stepsT_gates (C : Program N) : stepsT (C.map Step.gate) = tCount C := by
  rw [stepsT, List.countP_map]
  rfl

lemma stepsOp_round (C : Program N) (q : Fin N) (b : Fin 2) (w : List (Step N)) :
    stepsOp (C.map Step.gate ++ .meas q b :: w) =
      stepsOp w * embed (AA.wire q) (proj ![b]) * progOp C := by
  rw [stepsOp_append, stepsOp_gates, stepsOp]
  rfl

lemma stepsT_round (C : Program N) (q : Fin N) (b : Fin 2) (w : List (Step N)) :
    stepsT (C.map Step.gate ++ .meas q b :: w) = tCount C + stepsT w := by
  rw [stepsT_append, stepsT_gates, stepsT, List.countP_cons_of_neg (by simp [Step.isT])]
  rfl

/-! ### Branches -/

namespace AdaptiveCircuit

variable (𝒜 : AdaptiveCircuit n a)

lemma branch_nil_of_none (h : 𝒜.next [] = none) :
    𝒜.branch [] = some ((𝒜.gates []).map .gate) := by
  rw [branch, h]

lemma branch_nil_of_some {q : Fin (n + a)} (h : 𝒜.next [] = some q) : 𝒜.branch [] = none := by
  rw [branch, h]

lemma branch_cons_of_none (h : 𝒜.next [] = none) (b : Fin 2) (r : List (Fin 2)) :
    𝒜.branch (b :: r) = none := by
  rw [branch, h]

lemma branch_cons_of_some {q : Fin (n + a)} (h : 𝒜.next [] = some q) (b : Fin 2)
    (r : List (Fin 2)) : 𝒜.branch (b :: r) =
      ((𝒜.after b).branch r).map fun w => (𝒜.gates []).map .gate ++ .meas q b :: w := by
  rw [branch, h]

lemma kraus_of_branch {r : List (Fin 2)} {w : List (Step (n + a))} (h : 𝒜.branch r = some w) :
    𝒜.kraus r = stepsOp w := by
  rw [kraus, h, Option.elim_some]

lemma kraus_of_none {r : List (Fin 2)} (h : 𝒜.branch r = none) : 𝒜.kraus r = 0 := by
  rw [kraus, h, Option.elim_none]

lemma branchT_of_branch {r : List (Fin 2)} {w : List (Step (n + a))} (h : 𝒜.branch r = some w) :
    𝒜.branchT r = stepsT w := by
  rw [branchT, h, Option.elim_some]

lemma branchT_of_none {r : List (Fin 2)} (h : 𝒜.branch r = none) : 𝒜.branchT r = 0 := by
  rw [branchT, h, Option.elim_none]

/-- The Kraus operator of a branch through the first measurement. -/
lemma kraus_cons {q : Fin (n + a)} (h : 𝒜.next [] = some q) (b : Fin 2) (r : List (Fin 2)) :
    𝒜.kraus (b :: r) =
      (𝒜.after b).kraus r * embed (AA.wire q) (proj ![b]) * progOp (𝒜.gates []) := by
  rw [kraus, 𝒜.branch_cons_of_some h, kraus]
  cases (𝒜.after b).branch r with
  | none =>
    rw [Option.map_none, Option.elim_none, Matrix.zero_mul, Matrix.zero_mul]
  | some w => rw [Option.map_some, Option.elim_some, Option.elim_some, stepsOp_round]

/-- The T-count of a branch through the first measurement. -/
lemma branchT_cons {q : Fin (n + a)} (h : 𝒜.next [] = some q) {b : Fin 2} {r : List (Fin 2)}
    (hr : (𝒜.after b).branch r ≠ none) :
    𝒜.branchT (b :: r) = tCount (𝒜.gates []) + (𝒜.after b).branchT r := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hr
  rw [(𝒜.after b).branchT_of_branch hw, branchT, 𝒜.branch_cons_of_some h, hw, Option.map_some,
    Option.elim_some, stepsT_round]

end AdaptiveCircuit

/-! ### `ρ ⊗ |0^a⟩⟨0^a|` -/

/-- `ρ ⊗ |0^a⟩⟨0^a| = J ρ J†`. -/
lemma kron_proj_zero (M : Op n) :
    kron M (proj (0 : Qubits a)) = EXACTUNIV.J n a * M * (EXACTUNIV.J n a)ᴴ := by
  refine op_ext_append fun x x' y y' => ?_
  rw [kron_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, J_apply, append_inj, proj, single_apply]
  by_cases hy : y = 0
  · by_cases hy' : y' = 0
    · simp [hy, hy']
    · simp [hy, hy', Ne.symm hy']
  · simp [hy, Ne.symm hy]

/-- `|χ⟩⟨χ| ⊗ |0^a⟩⟨0^a|` is the projector of `χ ⊗ |0^a⟩`. -/
lemma kron_ketbra_zero (χ : State n) :
    kron (ketbra χ) (proj (0 : Qubits a)) = ketbra (tensor χ (ket 0)) := by
  rw [ketbra_tensor, ketbra_ket]

/-- `K (|χ⟩⟨χ| ⊗ |0^a⟩⟨0^a|) K†` is the projector of `K(χ ⊗ |0^a⟩)`. -/
lemma conj_ketbra_zero (K : Op (n + a)) (χ : State n) :
    K * kron (ketbra χ) (proj (0 : Qubits a)) * Kᴴ = ketbra (act K (tensor χ (ket 0))) := by
  rw [kron_ketbra_zero, ketbra_act]

/-- `k M k† = ∑_{u,v} M_{uv} k |u⟩⟨v| k†`. -/
lemma conj_eq_sum (k : Matrix (Qubits N) (Qubits n) ℂ) (M : Op n) :
    k * M * kᴴ = ∑ u, ∑ v, M u v • (k * Matrix.single u v (1 : ℂ) * kᴴ) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]

/-! ### The magic states -/

lemma norm_omega : ‖ω‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma norm_inv_sqrt_two_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- `|T⟩^{⊗t}` is a unit vector. -/
lemma norm_magic (t : ℕ) : ‖magic t‖ = 1 := by
  have hx : ∀ x : Qubits t, ‖magic t x‖ ^ 2 = (1 / 2) ^ t := fun x => by
    change ‖∏ j, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω ^ (x j : ℕ)‖ ^ 2 = _
    rw [norm_prod, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => by
      rw [norm_mul, norm_pow, norm_omega, one_pow, mul_one, norm_inv_sqrt_two_sq], Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h : ‖magic t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const,
      Finset.card_univ, card_qubits, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

namespace AdaptiveCircuit

variable (𝒜 : AdaptiveCircuit n a)

/-- `k_r = K_r J`, the Kraus operator as a map from the `n` input qubits. -/
def red (r : List (Fin 2)) : Matrix (Qubits (n + a)) (Qubits n) ℂ :=
  𝒜.kraus r * EXACTUNIV.J n a

/-- `K_r (M ⊗ |0^a⟩⟨0^a|) K_r† = k_r M k_r†`. -/
lemma kraus_conj (r : List (Fin 2)) (M : Op n) :
    𝒜.kraus r * kron M (proj (0 : Qubits a)) * (𝒜.kraus r)ᴴ = 𝒜.red r * M * (𝒜.red r)ᴴ := by
  rw [kron_proj_zero, red, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `p_r(ρ)` is the (real part of the) trace of `k_r ρ k_r†`. -/
lemma prob_eq (r : List (Fin 2)) (ρ : Op n) :
    𝒜.prob r ρ = (trace (𝒜.red r * ρ * (𝒜.red r)ᴴ)).re := by
  rw [prob, ← kraus_conj, Matrix.mul_assoc, trace_mul_comm]

lemma posSemidef_conj (r : List (Fin 2)) {ρ : Op n} (hρ : ρ.PosSemidef) :
    (𝒜.red r * ρ * (𝒜.red r)ᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same _

lemma ofReal_prob (r : List (Fin 2)) {ρ : Op n} (hρ : ρ.PosSemidef) :
    ((𝒜.prob r ρ : ℝ) : ℂ) = trace (𝒜.red r * ρ * (𝒜.red r)ᴴ) := by
  rw [prob_eq]
  exact (Complex.eq_re_of_ofReal_le (r := 0)
    (by rw [Complex.ofReal_zero]; exact (𝒜.posSemidef_conj r hρ).trace_nonneg)).symm

lemma prob_nonneg (r : List (Fin 2)) {ρ : Op n} (hρ : ρ.PosSemidef) : 0 ≤ 𝒜.prob r ρ := by
  rw [prob_eq]
  exact (Complex.nonneg_iff.1 (𝒜.posSemidef_conj r hρ).trace_nonneg).1

/-- For a pure input `χ`, `p_r = ‖K_r(χ ⊗ |0^a⟩)‖²`. -/
lemma prob_ketbra (r : List (Fin 2)) (χ : State n) :
    𝒜.prob r (ketbra χ) = ‖act (𝒜.kraus r) (tensor χ (ket 0))‖ ^ 2 := by
  rw [prob_eq, ← kraus_conj, conj_ketbra_zero, trace_ketbra, Complex.ofReal_re]

lemma prob_of_none {r : List (Fin 2)} (h : 𝒜.branch r = none) (ρ : Op n) : 𝒜.prob r ρ = 0 := by
  rw [prob, 𝒜.kraus_of_none h, Matrix.mul_zero, Matrix.zero_mul, trace_zero, Complex.zero_re]

end AdaptiveCircuit

end

end QAlgLib.CTADAPTIVE
