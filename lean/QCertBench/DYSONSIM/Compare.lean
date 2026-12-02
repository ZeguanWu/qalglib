import QCertBench.DYSONSIM.Series
import QCertBench.DYSONSIM.Gadget

/-!
# DYSONSIM: the triangular operator `LT`, LW18 (B8)–(B10), corrected

Registers `e` (`d` wires), `f` (one wire), then the time register and the system. `LT` is
`U†_e SWAP_de COMP U_e`, as in (B10). `COMP` flips `f` when `e ≤ d`, where (B9) has `e ≥ d`: that is the
correction of issue DSIM-2. `csPerm` is `SWAP_de COMP`, as one permutation of the labels.

* `block_ltOp`: `(⟨0|_{ef} ⊗ 𝟙) LT (|0⟩_{ef} ⊗ 𝟙) = G ⊗ 𝟙`, the second line of (B10).
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

variable {d s : ℕ}

/-- `⟨a|U†|b⟩ = ⟨Ua|b⟩`. -/
lemma inner_act_conj {n : ℕ} (U : Op n) (a b : State n) :
    ⟪a, act Uᴴ b⟫_ℂ = ⟪act U a, b⟫_ℂ := by
  rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- `⟨ξ'|⟨0|X|0⟩|ξ⟩` is `⟨0, ξ'|X|0, ξ⟩`. -/
lemma inner_block {a n : ℕ} (X : Op (a + n)) (ξ' ξ : State n) :
    ⟪ξ', act (block X) ξ⟫_ℂ = ⟪tensor (ket 0) ξ', act X (tensor (ket 0) ξ)⟫_ℂ := by
  rw [OAA2D.act_block, QUBITIZATION.inner_tensor_mv]
  rfl

/-- An entry of an operator, as an inner product. -/
lemma entry_eq_inner {n : ℕ} (X : Op n) (z' z : Qubits n) : X z' z = ⟪ket z', act X (ket z)⟫_ℂ := by
  rw [AA.inner_ket_left, act_ket]

/-- The tuple `((e, f), (x, y))` of a label. -/
abbrev TupE (d s : ℕ) : Type := (Qubits d × Qubits 1) × (Qubits d × Qubits s)

/-- The label of a tuple. -/
def tupE (d s : ℕ) : TupE d s ≃ Qubits ((d + 1) + (d + s)) :=
  (Equiv.prodCongr (Fin.appendEquiv d 1) (Fin.appendEquiv d s)).trans (Fin.appendEquiv (d + 1) (d + s))

lemma tupE_apply (e : Qubits d) (f : Qubits 1) (x : Qubits d) (y : Qubits s) :
    tupE d s ((e, f), (x, y)) = Fin.append (Fin.append e f) (Fin.append x y) :=
  rfl

/-- `COMP`'s bit, corrected: `1` when `e ≤ x`. -/
def cmpBit (e x : Qubits d) : Fin 2 :=
  if toNat e ≤ toNat x then 1 else 0

/-- `SWAP_de COMP`: `|e⟩|f⟩|x⟩ ↦ |x⟩|f ⊕ (e ≤ x)⟩|e⟩`. -/
def csTup (d s : ℕ) : Equiv.Perm (TupE d s) where
  toFun t := ((t.2.1, ![t.1.2 0 + cmpBit t.1.1 t.2.1]), (t.1.1, t.2.2))
  invFun t := ((t.2.1, ![t.1.2 0 + cmpBit t.2.1 t.1.1]), (t.1.1, t.2.2))
  left_inv t := by
    obtain ⟨⟨e, f⟩, x, y⟩ := t
    have hadd : ∀ a b : Fin 2, a + b + b = a := by decide
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    rw [Subsingleton.elim i 0]
    exact hadd _ _
  right_inv t := by
    obtain ⟨⟨e, f⟩, x, y⟩ := t
    have hadd : ∀ a b : Fin 2, a + b + b = a := by decide
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    rw [Subsingleton.elim i 0]
    exact hadd _ _

/-- `csTup` on the labels. -/
def csPerm (d s : ℕ) : Equiv.Perm (Qubits ((d + 1) + (d + s))) :=
  (tupE d s).symm.trans ((csTup d s).trans (tupE d s))

/-- `U_e`: the state preparation on the register `e`. -/
def onE (Ud : Op d) : Op ((d + 1) + (d + s)) :=
  embed (Fin.castAddEmb (d + s)) (embed (Fin.castAddEmb 1) Ud)

/-- **`LT` of (B10)**, with `COMP` corrected. -/
def ltOp (Ud : Op d) : Op ((d + 1) + (d + s)) :=
  (onE Ud)ᴴ * permOp (csPerm d s) * onE Ud

lemma realizable_ltOp {Ud : Op d} (hU : Realizable Ud) : Realizable (ltOp (s := s) Ud) := by
  have hE : Realizable (onE (s := s) Ud) := (hU.embed _).embed _
  exact (hE.conjTranspose.mul (realizable_perm _ _)).mul hE

/-- `U_e|0⟩|0⟩|x⟩|y⟩ = ∑_e u_e|e⟩|0⟩|x⟩|y⟩`. -/
lemma act_onE {Ud : Op d} {M : ℕ} (hU : act Ud (ket 0) = uState M d) (x : Qubits d) (y : Qubits s) :
    act (onE Ud) (tensor (ket 0) (ket (Fin.append x y))) =
      ∑ e : Qubits d, uState M d e • ket (tupE d s ((e, ![0]), (x, y))) := by
  have h0 : (ket (0 : Qubits (d + 1))) = tensor (ket (0 : Qubits d)) (ket ![0]) := by
    rw [tensor_ket]
    congr 1
    funext i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right, Subsingleton.elim c 0]; rfl
  rw [h0, onE, UNCOMPUTE.act_embed_castAdd_tensor, UNCOMPUTE.act_embed_castAdd_tensor, hU]
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket (uState M d), UNCOMPUTE.tensor_sum_left, UNCOMPUTE.tensor_sum_left]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tensor_smul_left, tensor_smul_left, tensor_ket, tensor_ket, tupE_apply]

/-- **The second line of (B10), corrected**: `(⟨0|_{ef} ⊗ 𝟙) LT (|0⟩_{ef} ⊗ 𝟙) = G ⊗ 𝟙`. -/
theorem block_ltOp {Ud : Op d} {M : ℕ} (hM : 0 < M) (hU : act Ud (ket 0) = uState M d) :
    block (ltOp (s := s) Ud) = embed (Fin.castAddEmb s) (gMat M d) := by
  ext z' z
  obtain ⟨⟨x', y'⟩, rfl⟩ := (Fin.appendEquiv d s).surjective z'
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv d s).surjective z
  show block (ltOp (s := s) Ud) (Fin.append x' y') (Fin.append x y) =
    embed (Fin.castAddEmb s) (gMat M d) (Fin.append x' y') (Fin.append x y)
  rw [entry_eq_inner (block (ltOp (s := s) Ud)), entry_eq_inner (embed (Fin.castAddEmb s) (gMat M d)), inner_block, ltOp, AA.act_mul_apply, AA.act_mul_apply,
    inner_act_conj, act_onE hU, act_onE hU, map_sum, ← tensor_ket x' y', ← tensor_ket x y,
    UNCOMPUTE.act_embed_castAdd_tensor, QUBITIZATION.inner_tensor, UNCOMPUTE.inner_ket_ket, AA.inner_ket_left,
    act_ket]
  simp only [map_smul, act_permOp_ket, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    UNCOMPUTE.inner_ket_ket]
  have hcs : ∀ e : Qubits d, csPerm d s (tupE d s ((e, ![0]), (x, y))) =
      tupE d s ((x, ![cmpBit e x]), (e, y)) := by
    intro e
    show tupE d s (csTup d s ((tupE d s).symm _)) = _
    rw [Equiv.symm_apply_apply]
    show tupE d s ((x, ![(0 : Fin 2) + cmpBit e x]), (e, y)) = _
    rw [zero_add]
  simp only [hcs, (tupE d s).apply_eq_iff_eq, Prod.mk.injEq]
  rw [Finset.sum_eq_single x']
  · rw [Finset.sum_eq_single x]
    · have hy : (y' = y) ↔ ((1 : Op s) y' y = 1) := by
        by_cases h : y' = y <;> simp [Matrix.one_apply, h]
      by_cases h1 : y' = y
      · by_cases h2 : toNat x < toNat x'
        · have hc : cmpBit x' x = 0 := by
            rw [cmpBit, if_neg (by omega)]
          have hz : (![0] : Qubits 1) = ![cmpBit x' x] := by rw [hc]
          by_cases h3 : toNat x' < M
          · have hx : toNat x < M := h2.trans h3
            simp only [h1, hz, and_self, if_true, uState_apply, if_pos hx, if_pos h3, gMat, of_apply,
              if_pos (And.intro h2 h3), Matrix.one_apply_eq, mul_one, Complex.conj_ofReal]
            exact rM_mul_self hM
          · simp [uState_apply, h3, gMat, h1, h2]
        · have hc : cmpBit x' x = 1 := by
            rw [cmpBit, if_pos (by omega)]
          have hz : (![0] : Qubits 1) ≠ ![cmpBit x' x] := by
            rw [hc]
            exact vec1_zero_ne_one
          simp [hz, gMat, h2, h1]
      · simp [h1, Matrix.one_apply]
    · intro e _ he
      simp [he]
    · simp
  · intro e _ he
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun e' _ => ?_)
    simp [Ne.symm he]
  · simp

end

end QCertBench.DYSONSIM
