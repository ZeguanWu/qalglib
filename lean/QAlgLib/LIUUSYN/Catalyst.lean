import QAlgLib.LIUUSYN.StatementPart1

/-!
# LIUUSYN, part 1: the catalyst comparison

`catalystComparison : CatalystComparison` (p. 11: "Comparing the complete circuit with an exactly
initialized catalyst bounds the combined error by `2δ_c`"; App. E2 "Error analysis", p. 24).

With `y = x ⊗ |0^w⟩`, `g = Gx ⊗ |0^w⟩` and `Φ′ = P|0^c⟩`:
`V(y ⊗ Φ′) = V(y ⊗ Φ) + V(y ⊗ (Φ′ − Φ))` and `V(y ⊗ Φ) = g ⊗ Φ + r` with `‖r‖ ≤ e‖x‖`, so
`V(y ⊗ Φ′) − g ⊗ Φ′ = r + V(y ⊗ (Φ′ − Φ)) + g ⊗ (Φ − Φ′)`, of norm at most `(e + 2δ)‖x‖`
(`‖y‖ = ‖x‖`, `‖g‖ ≤ ‖x‖`, `V` unitary). `P†` on the catalyst wires maps `g ⊗ Φ′` to `g ⊗ |0^c⟩`
and preserves norms.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## States and operators -/

lemma tensor_sub_right' {m k : ℕ} (u : State m) (v v' : State k) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z
  simp [tensor_apply, mul_sub]

lemma tensor_sub_left' {m k : ℕ} (u u' : State m) (v : State k) :
    tensor (u - u') v = tensor u v - tensor u' v := by
  ext z
  simp [tensor_apply, sub_mul]

lemma norm_act_le' {n : ℕ} (M : Op n) (v : State n) : ‖act M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ _

lemma act_mul_apply {n : ℕ} (A B : Op n) (v : State n) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

lemma act_one_apply {n : ℕ} (v : State n) : act (1 : Op n) v = v := by
  rw [act_one]
  rfl

/-- A unitary preserves norms. -/
lemma norm_act_of_unitary {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (v : State n) : ‖act U v‖ = ‖v‖ := by
  have h1 : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have hUH : Uᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have h2 : ‖Uᴴ‖ = 1 := CStarRing.norm_of_mem_unitary hUH
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  apply le_antisymm
  · calc ‖act U v‖ ≤ ‖U‖ * ‖v‖ := norm_act_le' U v
      _ = ‖v‖ := by rw [h1, one_mul]
  · calc ‖v‖ = ‖act (Uᴴ * U) v‖ := by rw [hUU, act_one_apply]
      _ = ‖act Uᴴ (act U v)‖ := by rw [act_mul_apply]
      _ ≤ ‖Uᴴ‖ * ‖act U v‖ := norm_act_le' _ _
      _ = ‖act U v‖ := by rw [h2, one_mul]

/-- `P` on the last wires acts on the second factor of a product state. -/
lemma act_onLast_tensor {k c : ℕ} (P : Op c) (y : State k) (z : State c) :
    act (onLast k P) (tensor y z) = tensor y (act P z) := by
  have h := (tensor_claim k c 1 P).2.2 y z
  rw [embed_one, one_mul, act_one_apply] at h
  exact h

lemma onLast_mem_unitaryGroup {k c : ℕ} {P : Op c} (hP : P ∈ unitaryGroup (Qubits c) ℂ) :
    onLast k P ∈ unitaryGroup (Qubits (k + c)) ℂ :=
  embed_mem_unitaryGroup _ hP

/-! ## The comparison -/

/-- **The catalyst comparison** (p. 11; App. E2, p. 24). -/
theorem catalystComparison : CatalystComparison := by
  intro k w c V G P Φ e δ hV hP hG hVΦ hprep x
  have hPH : Pᴴ ∈ unitaryGroup (Qubits c) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hP
  have hPP : Pᴴ * P = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hP
  set y : State (k + w) := tensor x (ket (0 : Qubits w)) with hy
  set g : State (k + w) := tensor (act G x) (ket (0 : Qubits w)) with hg
  set z0 : State c := ket (0 : Qubits c) with hz0
  set Φ' : State c := act P z0 with hΦ'
  have hny : ‖y‖ = ‖x‖ := by rw [hy, norm_tensor, norm_ket, mul_one]
  have hng : ‖g‖ ≤ ‖x‖ := by
    rw [hg, norm_tensor, norm_ket, mul_one]
    calc ‖act G x‖ ≤ ‖G‖ * ‖x‖ := norm_act_le' G x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hδ : ‖Φ' - Φ‖ ≤ δ := hprep
  -- the error with the exact catalyst
  set r : State ((k + w) + c) := act V (tensor y Φ) - tensor g Φ with hr
  have hnr : ‖r‖ ≤ e * ‖x‖ := hVΦ x
  -- the decomposition
  have hdec : act V (tensor y Φ') - tensor g Φ' =
      r + act V (tensor y (Φ' - Φ)) + tensor g (Φ - Φ') := by
    rw [hr, tensor_sub_right', tensor_sub_right', map_sub]
    abel
  have hnorm : ‖act V (tensor y Φ') - tensor g Φ'‖ ≤ (e + 2 * δ) * ‖x‖ := by
    rw [hdec]
    have h1 : ‖act V (tensor y (Φ' - Φ))‖ ≤ δ * ‖x‖ := by
      rw [norm_act_of_unitary hV, norm_tensor, hny, mul_comm]
      exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
    have h2 : ‖tensor g (Φ - Φ')‖ ≤ δ * ‖x‖ := by
      rw [norm_tensor, norm_sub_rev]
      calc ‖g‖ * ‖Φ' - Φ‖ ≤ ‖x‖ * δ :=
            mul_le_mul hng hδ (norm_nonneg _) (norm_nonneg _)
        _ = δ * ‖x‖ := mul_comm _ _
    calc ‖r + act V (tensor y (Φ' - Φ)) + tensor g (Φ - Φ')‖
        ≤ ‖r‖ + ‖act V (tensor y (Φ' - Φ))‖ + ‖tensor g (Φ - Φ')‖ := norm_add₃_le
      _ ≤ e * ‖x‖ + δ * ‖x‖ + δ * ‖x‖ := by linarith
      _ = (e + 2 * δ) * ‖x‖ := by ring
  -- undo the preparation
  have hlhs : act (onLast (k + w) Pᴴ * V * onLast (k + w) P) (tensor y z0) =
      act (onLast (k + w) Pᴴ) (act V (tensor y Φ')) := by
    rw [act_mul_apply, act_mul_apply, act_onLast_tensor]
  have hrhs : tensor g z0 = act (onLast (k + w) Pᴴ) (tensor g Φ') := by
    rw [act_onLast_tensor, hΦ', ← act_mul_apply, hPP, act_one_apply]
  rw [hlhs, hrhs, ← map_sub, norm_act_of_unitary (onLast_mem_unitaryGroup hPH)]
  exact hnorm

end

end QAlgLib.LIUUSYN
