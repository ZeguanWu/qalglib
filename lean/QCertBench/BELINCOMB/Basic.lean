import QCertBench.BELINCOMB.Statement
import QCertBench.LCUEXACT.Basic

/-!
# BELINCOMB: the block of `W̃` and the error bound

The proof is GSLW's display (arXiv:1806.01838v1, p. 46), with its third and fourth lines corrected
as in issue BE-4.

* The block of `W̃`: `block_encOp_apply` writes it in coordinates, `block_encOp_select` is the
  display's first equality.
* The bound, `lemma52`. Term by term in the labels `x` with `toNat x < m`,
  `y_x A_x − αβ c_x^*d_x B_x = y_x (A_x − α B_x) + α (y_x − β c_x^*d_x) B_x` for `B_x` the block of
  `U_x`, so its norm is at most `|y_x| ε₂ + α |β c_x^*d_x − y_x|`, using `‖B_x‖ ≤ 1`. Summing gives
  `‖y‖₁ ε₂ + α ε₁ ≤ β ε₂ + α ε₁`.

Lemmas that later items can reuse: `embed_index_apply`, `embed_assoc_apply`, `sum_embed_right`,
`sum_embed_left`, `block_encOp_apply`, `block_encOp_select`, `encOp_mem_unitaryGroup`,
`program_eval`.
-/

namespace QCertBench.BELINCOMB

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT QCertBench.Query
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {m b a s : ℕ}

/-! ## Labels of the three registers -/

/-- `P ⊗ I_a ⊗ I_s` on the labels of the index register, the ancillas and the system. -/
lemma embed_index_apply (Q : Op b) (x x' : Qubits b) (t t' : Qubits a) (y y' : Qubits s) :
    embed (indexWires b a s) Q (Fin.append (Fin.append x t) y) (Fin.append (Fin.append x' t') y') =
      Q x x' * (1 : Op a) t t' * (1 : Op s) y y' := by
  rw [indexWires, embed_trans_castAdd, reindex_kronecker_apply, embed_castAddEmb,
    reindex_kronecker_apply]

/-- `assocWires` carries the labels of `(b + a) + s` qubits to the same labels of
`b + (a + s)` qubits. -/
lemma append_comp_assocWires (x : Qubits b) (t : Qubits a) (y : Qubits s) :
    Fin.append (Fin.append x t) y ∘ assocWires b a s = Fin.append x (Fin.append t y) := by
  refine (eq_append_iff _ x _).2 ⟨funext fun i => ?_, (eq_append_iff _ t y).2
    ⟨funext fun i => ?_, funext fun j => ?_⟩⟩
  · have h : assocWires b a s (Fin.castAdd (a + s) i) = Fin.castAdd s (Fin.castAdd a i) := rfl
    simp only [Function.comp_apply, h, Fin.append_left]
  · have h : assocWires b a s (Fin.natAdd b (Fin.castAdd s i)) =
        Fin.castAdd s (Fin.natAdd b i) := rfl
    simp only [Function.comp_apply, h, Fin.append_left, Fin.append_right]
  · have h : assocWires b a s (Fin.natAdd b (Fin.natAdd a j)) = Fin.natAdd (b + a) j :=
      Fin.ext (by
        simp only [assocWires, Function.Embedding.coeFn_mk, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega)
    simp only [Function.comp_apply, h, Fin.append_right]

/-- Every wire of `b + a + s` qubits is a wire of `assocWires`, so `embed` only relabels. -/
lemma agree_assocWires (z z' : Qubits (b + a + s)) : Agree (assocWires b a s) z z' := by
  intro j hj
  exact absurd (Fin.ext rfl : assocWires b a s ⟨j.val, by have := j.isLt; omega⟩ = j) (hj _)

lemma embed_assoc_apply (W : Op (b + (a + s))) (x x' : Qubits b) (t t' : Qubits a)
    (y y' : Qubits s) :
    embed (assocWires b a s) W (Fin.append (Fin.append x t) y)
        (Fin.append (Fin.append x' t') y') =
      W (Fin.append x (Fin.append t y)) (Fin.append x' (Fin.append t' y')) := by
  rw [embed_apply, ite_eq_left (agree_assocWires _ _), append_comp_assocWires, append_comp_assocWires]

/-- Summing a column of `Q ⊗ I_a ⊗ I_s`. -/
lemma sum_embed_right (Q : Op b) (F : Qubits (b + a + s) → ℂ) (x' : Qubits b) (t' : Qubits a)
    (y' : Qubits s) :
    ∑ v, F v * embed (indexWires b a s) Q v (Fin.append (Fin.append x' t') y') =
      ∑ x, F (Fin.append (Fin.append x t') y') * Q x x' := by
  rw [sum_append (b := b + a), sum_append (b := b) (s := a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single t', Finset.sum_eq_single y']
  · rw [embed_index_apply]
    simp
  · intro y'' _ hy
    rw [embed_index_apply]
    simp [hy]
  · simp
  · intro t'' _ ht
    refine Finset.sum_eq_zero fun y'' _ => ?_
    rw [embed_index_apply]
    simp [ht]
  · simp

/-- Summing a row of `Q ⊗ I_a ⊗ I_s`. -/
lemma sum_embed_left (Q : Op b) (F : Qubits (b + a + s) → ℂ) (x : Qubits b) (t : Qubits a)
    (y : Qubits s) :
    ∑ u, embed (indexWires b a s) Q (Fin.append (Fin.append x t) y) u * F u =
      ∑ x', Q x x' * F (Fin.append (Fin.append x' t) y) := by
  rw [sum_append (b := b + a), sum_append (b := b) (s := a)]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single t, Finset.sum_eq_single y]
  · rw [embed_index_apply]
    simp
  · intro y'' _ hy
    rw [embed_index_apply]
    simp [Ne.symm hy]
  · simp
  · intro t'' _ ht
    refine Finset.sum_eq_zero fun y'' _ => ?_
    rw [embed_index_apply]
    simp [Ne.symm ht]
  · simp

lemma act_ket_zero_apply (P : Op b) (x : Qubits b) : act P (ket 0) x = P x 0 := by
  rw [act_ket]

lemma zero_eq_append : (0 : Qubits (b + a)) = Fin.append (0 : Qubits b) (0 : Qubits a) :=
  (eq_append_iff _ _ _).2 ⟨rfl, rfl⟩

/-! ## The block of `W̃` -/

/-- The block of `W̃` in coordinates: with `c = P_L|0⟩` and `d = P_R|0⟩`, its entry `(y, y')` is
`∑_{x,x'} c_x^* W_{(x, 0, y), (x', 0, y')} d_{x'}`. -/
lemma block_encOp_apply (PL PR : Op b) (W : Op (b + (a + s))) (y y' : Qubits s) :
    block (encOp PL PR W) y y' =
      ∑ x', ∑ x, star (act PL (ket 0) x) *
        W (Fin.append x (Fin.append 0 y)) (Fin.append x' (Fin.append 0 y')) *
          act PR (ket 0) x' := by
  rw [block_apply, zero_eq_append, encOp, Matrix.mul_apply, sum_embed_right]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Matrix.mul_apply, sum_embed_left, Finset.sum_mul, act_ket_zero_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [embed_assoc_apply, conjTranspose_apply, act_ket_zero_apply, mul_assoc]

/-- **The first equality of the display in the proof of GSLW Lemma 52.** Only `c_x^*d_x = 0` on the
unused labels is needed. -/
theorem block_encOp_select (PL PR : Op b) (U : Fin m → Op (a + s))
    (h0 : ∀ x : Qubits b, m ≤ toNat x → pairWeight PL PR x = 0) :
    block (encOp PL PR (select b U)) =
      ∑ x : Qubits b, if h : toNat x < m then pairWeight PL PR x • block (U ⟨toNat x, h⟩) else 0 := by
  ext y y'
  rw [block_encOp_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single x']
  · rw [select_apply, ite_eq_left rfl]
    by_cases h : toNat x' < m
    · rw [dite_eq_left h, Matrix.smul_apply, smul_eq_mul, block_apply, selOp, dite_eq_left h, pairWeight]
      ring
    · rw [dite_eq_right h, Matrix.zero_apply]
      have hw := h0 x' (not_lt.1 h)
      rw [pairWeight] at hw
      calc star (act PL (ket 0) x') * selOp U x' (Fin.append 0 y) (Fin.append 0 y') *
              act PR (ket 0) x'
          = (star (act PL (ket 0) x') * act PR (ket 0) x') *
              selOp U x' (Fin.append 0 y) (Fin.append 0 y') := by ring
        _ = 0 := by rw [hw, zero_mul]
  · intro x _ hx
    rw [select_apply, ite_eq_right hx, mul_zero, zero_mul]
  · simp

theorem blockIdentity : BlockIdentity := by
  intro m b a s β ε₁ y U PL PR h
  exact block_encOp_select PL PR U h.2.2.2.2.2

/-! ## The error -/

lemma encOp_mem_unitaryGroup {PL PR : Op b} {W : Op (b + (a + s))}
    (hPL : PL ∈ unitaryGroup (Qubits b) ℂ) (hPR : PR ∈ unitaryGroup (Qubits b) ℂ)
    (hW : W ∈ unitaryGroup (Qubits (b + (a + s))) ℂ) :
    encOp PL PR W ∈ unitaryGroup (Qubits (b + a + s)) ℂ := by
  have hPLh : PLᴴ ∈ unitaryGroup (Qubits b) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hPL
  exact mul_mem (mul_mem (embed_mem_unitaryGroup _ hPLh) (embed_mem_unitaryGroup _ hW))
    (embed_mem_unitaryGroup _ hPR)

/-- The corrected third and fourth lines of the display, for one label: the term of the label with
weight `w = c^*d` is `y(A − αB) + α(y − βw)B`, of norm at most `|y|ε₂ + α|βw − y|`. -/
lemma norm_term_le {α β ε₂ : ℝ} (hα : 0 < α) (yj w : ℂ) (Aj B : Op s)
    (hA : ‖Aj - (α : ℂ) • B‖ ≤ ε₂) (hB : ‖B‖ ≤ 1) :
    ‖yj • Aj - ((α * β : ℝ) : ℂ) • (w • B)‖ ≤ ‖yj‖ * ε₂ + α * ‖(β : ℂ) * w - yj‖ := by
  have hsplit : yj • Aj - ((α * β : ℝ) : ℂ) • (w • B) =
      yj • (Aj - (α : ℂ) • B) - (α : ℂ) • (((β : ℂ) * w - yj) • B) := by
    simp only [smul_sub, smul_smul, sub_smul]
    push_cast
    rw [mul_comm yj (α : ℂ), mul_assoc (α : ℂ) (β : ℂ) w]
    abel
  rw [hsplit]
  calc ‖yj • (Aj - (α : ℂ) • B) - (α : ℂ) • (((β : ℂ) * w - yj) • B)‖
      ≤ ‖yj • (Aj - (α : ℂ) • B)‖ + ‖(α : ℂ) • (((β : ℂ) * w - yj) • B)‖ := norm_sub_le _ _
    _ = ‖yj‖ * ‖Aj - (α : ℂ) • B‖ + α * (‖(β : ℂ) * w - yj‖ * ‖B‖) := by
        rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    _ ≤ ‖yj‖ * ε₂ + α * (‖(β : ℂ) * w - yj‖ * 1) := by
        gcongr
    _ = ‖yj‖ * ε₂ + α * ‖(β : ℂ) * w - yj‖ := by rw [mul_one]

/-- **GSLW Lemma 52, with the error its proof gives** (issue BE-4). -/
theorem lemma52 : Lemma52 := by
  intro m b a s α β ε₁ ε₂ y A U PL PR hα hβ hε hP hE
  obtain ⟨hPL, hPR, hm, hyβ, hsum, h0⟩ := hP
  have hε₁ : 0 ≤ ε₁ := by
    refine le_trans (Finset.sum_nonneg fun x _ => ?_) hsum
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  refine ⟨encOp_mem_unitaryGroup hPL hPR (select_mem_unitaryGroup fun j => (hE j).1),
    mul_pos hα hβ, by positivity, ?_⟩
  rw [block_encOp_select PL PR U h0]
  have hlabels : lincomb y A =
      ∑ x : Qubits b, if h : toNat x < m then y ⟨toNat x, h⟩ • A ⟨toNat x, h⟩ else 0 :=
    (sum_labels hm fun j => y j • A j).symm
  have hdiff : lincomb y A - ((α * β : ℝ) : ℂ) • (∑ x : Qubits b,
        if h : toNat x < m then pairWeight PL PR x • block (U ⟨toNat x, h⟩) else 0) =
      ∑ x : Qubits b, if h : toNat x < m then
        y ⟨toNat x, h⟩ • A ⟨toNat x, h⟩ -
          ((α * β : ℝ) : ℂ) • (pairWeight PL PR x • block (U ⟨toNat x, h⟩)) else 0 := by
    rw [hlabels, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · rw [smul_zero, sub_zero]
  rw [hdiff]
  calc ‖∑ x : Qubits b, if h : toNat x < m then
          y ⟨toNat x, h⟩ • A ⟨toNat x, h⟩ -
            ((α * β : ℝ) : ℂ) • (pairWeight PL PR x • block (U ⟨toNat x, h⟩)) else 0‖
      ≤ ∑ x : Qubits b, ((if h : toNat x < m then ‖y ⟨toNat x, h⟩‖ else 0) * ε₂ +
          α * (if h : toNat x < m then
            ‖(β : ℂ) * pairWeight PL PR x - y ⟨toNat x, h⟩‖ else 0)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        by_cases h : toNat x < m
        · simp only [dite_eq_left h]
          exact norm_term_le hα _ _ _ _ (hE _).2.2.2 (norm_block_le_one (hE _).1)
        · simp [dite_eq_right h]
    _ = (∑ j, ‖y j‖) * ε₂ + α * ∑ x : Qubits b, (if h : toNat x < m then
            ‖(β : ℂ) * pairWeight PL PR x - y ⟨toNat x, h⟩‖ else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_labels hm fun j => ‖y j‖]
    _ ≤ β * ε₂ + α * ε₁ := by
        gcongr
    _ = α * ε₁ + β * ε₂ := add_comm _ _

/-! ## The use counts -/

/-- The operator of the circuit: `P_L†`, `W` and `P_R` in the printed order. -/
lemma program_eval (PLdag PR : Op b) (W : Op (b + (a + s))) :
    (program b a s).eval (boxes W PR PLdag) =
      embed (indexWires b a s) PLdag * embed (assocWires b a s) W * embed (indexWires b a s) PR := by
  change 1 * embed (indexWires b a s) PLdag * embed (assocWires b a s) W *
    embed (indexWires b a s) PR = _
  rw [Matrix.one_mul]

/-- **GSLW Lemma 52, "with a single use of `W`, `P_R` and `P_L†`".** -/
theorem singleUse : SingleUse := by
  intro b a s
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun PL PR W => ?_⟩
  rw [program_eval, encOp]

end

end QCertBench.BELINCOMB
