import QCertBench.LCUCW.Chain

/-!
# LCUCW: the analysis for any two chains and one subtraction

Theorem 3's algorithm for any chains `W_A` (on `m` qubits and `jA` ancillas) and `W_B` (on `W_A`'s
register and `jB` more ancillas) with blocks `A` and `I ⊗ B`: LCU2's `protocol κ (I ⊗ W_A) (−W_B)`
(`algoG`), the three-outcome measurement (`M3`), and

* `twoChain_probs`: outcome `0` leaves `|0⟩|0…0⟩ ((κA − B)/(κ+1)) ψ`, outcome `1` has probability
  `κ‖(A + B)ψ‖²/(κ+1)²`, the three probabilities sum to `1`;
* `twoChainMain`: with `(κA − B)/(κ+1) = V/c`, `‖A‖, ‖B‖ ≤ 1` and the chain bounds
  `1 − ‖Aψ‖² ≤ xΔ²/4`, `1 − ‖Bψ‖² ≤ yΔ²/4`, every claim of Theorem 3: `P₊ + P₋ = 1 − ‖Vψ‖²/c²`,
  `P₊ ≤ (x + y + 1)Δ²/4`, `P₋ ≤ 4κ/(κ+1)²`, success probability `‖Vψ‖²/c²` and state.

The joint analysis: `(κ+1)²(p₀ + p₁) = ‖κs − u‖² + κ‖s + u‖² = (κ+1)(κ‖s‖² + ‖u‖²)` for `s = Aψ`,
`u = Bψ`, so `(κ+1)P₊ = κ(1 − ‖s‖²) + (1 − ‖u‖²)`.

`oneChain`: one chain and the two-outcome measurement (all `C_q` of one sign).
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Projections -/

lemma act_neg' {s : ℕ} (A : Op s) : act (-A) = -act A :=
  map_neg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits s)) A

lemma isStarProjection_act {s : ℕ} {M : Op s} (h1 : M * M = M) (h2 : Mᴴ = M) :
    IsStarProjection (act M) := by
  rw [isStarProjection_iff]
  exact ⟨by rw [IsIdempotentElem, ← act_mul, h1], by rw [IsSelfAdjoint, star_act, h2]⟩

lemma comm_proj {s : ℕ} {P Q : Op s} (hP : P * P = P) (hQ : Q * Q = Q) (hPh : Pᴴ = P)
    (hQh : Qᴴ = Q) (hc : P * Q = Q * P) : (P * Q) * (P * Q) = P * Q ∧ (P * Q)ᴴ = P * Q := by
  refine ⟨?_, ?_⟩
  · calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [hc]
      _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
      _ = P * Q := by rw [hP, hQ]
  · rw [conjTranspose_mul, hPh, hQh, hc]

lemma one_sub_proj {s : ℕ} {P : Op s} (hP : P * P = P) (hPh : Pᴴ = P) :
    (1 - P) * (1 - P) = 1 - P ∧ (1 - P)ᴴ = 1 - P := by
  refine ⟨?_, ?_⟩
  · rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one, hPh]

lemma lift_conjTranspose {m : ℕ} (j : ℕ) (M : Op m) : (lift m j M)ᴴ = lift m j Mᴴ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (embed_conjTranspose _ _).symm.trans (congrArg (embed (Fin.natAddEmb 1)) ih)

lemma qubit1_cases (x : Qubits 1) : x = 0 ∨ x = 1 := by
  have hx : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases h2 (x 0) with h | h
  · left
    rw [hx, h, qubit1_zero]
  · right
    rw [hx, h, qubit1_one]

lemma qubit1_one_ne_zero : (1 : Qubits 1) ≠ 0 := by
  rw [qubit1_zero, qubit1_one]
  simp [vec1_inj]

lemma proj_zero_add_one : proj (0 : Qubits 1) + proj 1 = 1 := by
  rw [← sum_proj (m := 1)]
  refine (Fintype.sum_eq_add 0 1 qubit1_one_ne_zero.symm fun x hx => ?_).symm
  rcases qubit1_cases x with h | h
  · exact absurd h hx.1
  · exact absurd h hx.2

/-! ## Two chains and one subtraction -/

section TwoChains

variable {m jA jB : ℕ}

/-- Every addition ancilla in `|0⟩`. -/
def azG (m jA jB : ℕ) : Op (layers (layers m jA) jB) :=
  pZero (layers m jA) jB * lift (layers m jA) jB (pZero m jA)

/-- `|0…0⟩|0…0⟩ψ`. -/
def zzG (m jA jB : ℕ) (ψ : State m) : State (layers (layers m jA) jB) :=
  zeros (layers m jA) jB (zeros m jA ψ)

/-- The block with every addition ancilla in `|0⟩`. -/
def fbG (m jA jB : ℕ) (W : Op (layers (layers m jA) jB)) : Op m :=
  blockAll m jA (blockAll (layers m jA) jB W)

/-- The three outcomes: success, failing the subtraction, failing an addition. -/
def M3 (m jA jB : ℕ) :
    Fin 3 → (State (1 + layers (layers m jA) jB) →L[ℂ] State (1 + layers (layers m jA) jB)) :=
  ![act (embed (Fin.castAddEmb _) (proj 0) * embed (Fin.natAddEmb 1) (azG m jA jB)),
    act (embed (Fin.castAddEmb _) (proj 1) * embed (Fin.natAddEmb 1) (azG m jA jB)),
    act (1 - embed (Fin.natAddEmb 1) (azG m jA jB))]

/-- The subtraction `κA − B`: LCU2's `protocol κ (I ⊗ W_A) (−W_B)`. -/
def algoG (κ : ℝ) (WA : Op (layers m jA)) (WB : Op (layers (layers m jA) jB)) :
    Op (1 + layers (layers m jA) jB) :=
  protocol κ (lift (layers m jA) jB WA) (-WB)

lemma fbG_add (W W' : Op (layers (layers m jA) jB)) :
    fbG m jA jB (W + W') = fbG m jA jB W + fbG m jA jB W' := by
  simp only [fbG, blockAll_add]

lemma fbG_smul (c : ℂ) (W : Op (layers (layers m jA) jB)) :
    fbG m jA jB (c • W) = c • fbG m jA jB W := by
  simp only [fbG, blockAll_smul]

lemma fbG_neg (W : Op (layers (layers m jA) jB)) : fbG m jA jB (-W) = -fbG m jA jB W := by
  simp only [fbG, blockAll_neg]

lemma fbG_sub (W W' : Op (layers (layers m jA) jB)) :
    fbG m jA jB (W - W') = fbG m jA jB W - fbG m jA jB W' := by
  rw [sub_eq_add_neg, fbG_add, fbG_neg, ← sub_eq_add_neg]

lemma norm_zzG (ψ : State m) : ‖zzG m jA jB ψ‖ = ‖ψ‖ := by
  simp only [zzG, norm_zeros]

lemma zzG_smul (c : ℂ) (ψ : State m) : zzG m jA jB (c • ψ) = c • zzG m jA jB ψ := by
  simp only [zzG, zeros_smul]

lemma azG_act (W : Op (layers (layers m jA) jB)) (ψ : State m) :
    act (azG m jA jB) (act W (zzG m jA jB ψ)) = zzG m jA jB (act (fbG m jA jB W) ψ) := by
  rw [azG, pZero_comm_lift, act_mul, ContinuousLinearMap.mul_apply, zzG, pZero_act_zeros,
    act_lift_zeros, pZero_act_zeros, fbG]
  rfl

lemma azG_proj : azG m jA jB * azG m jA jB = azG m jA jB ∧ (azG m jA jB)ᴴ = azG m jA jB :=
  comm_proj (pZero_mul_self jB) (by rw [← lift_mul, pZero_mul_self])
    (pZero_conjTranspose jB) (by rw [lift_conjTranspose, pZero_conjTranspose]) (pZero_comm_lift jB _)

theorem isProjMeas_M3 : IsProjMeas (M3 m jA jB) := by
  obtain ⟨h1, h2⟩ := azG_proj (m := m) (jA := jA) (jB := jB)
  have hZ1 : embed (Fin.natAddEmb 1) (azG m jA jB) * embed (Fin.natAddEmb 1) (azG m jA jB) =
      embed (Fin.natAddEmb 1) (azG m jA jB) := by rw [← embed_mul, h1]
  have hZ2 : (embed (Fin.natAddEmb 1) (azG m jA jB))ᴴ = embed (Fin.natAddEmb 1) (azG m jA jB) := by
    rw [← embed_conjTranspose, h2]
  have hE : ∀ a : Qubits 1,
      embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj a) *
          embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj a) =
        embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj a) ∧
      (embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj a))ᴴ =
        embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj a) := fun a =>
    ⟨by rw [← embed_mul, proj_mul_self], by rw [← embed_conjTranspose, proj_conjTranspose]⟩
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · obtain ⟨p1, p2⟩ := comm_proj (hE 0).1 hZ1 (hE 0).2 hZ2 (embed_castAdd_comm_natAdd _ _)
      exact isStarProjection_act p1 p2
    · obtain ⟨p1, p2⟩ := comm_proj (hE 1).1 hZ1 (hE 1).2 hZ2 (embed_castAdd_comm_natAdd _ _)
      exact isStarProjection_act p1 p2
    · obtain ⟨p1, p2⟩ := one_sub_proj hZ1 hZ2
      exact isStarProjection_act p1 p2
  · rw [Fin.sum_univ_three]
    show act (embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj 0) *
          embed (Fin.natAddEmb 1) (azG m jA jB)) +
        act (embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj 1) *
          embed (Fin.natAddEmb 1) (azG m jA jB)) +
        act (1 - embed (Fin.natAddEmb 1) (azG m jA jB)) = 1
    rw [← act_add, ← act_add, ← add_mul, ← embed_add, proj_zero_add_one, embed_one, one_mul,
      add_sub_cancel, act_one]

lemma M3_zero_apply (X Y : State (layers (layers m jA) jB)) :
    M3 m jA jB 0 (tensor (ket 0) X + tensor (ket 1) Y) = tensor (ket 0) (act (azG m jA jB) X) := by
  show act (embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj 0) *
    embed (Fin.natAddEmb 1) (azG m jA jB)) _ = _
  rw [act_mul, ContinuousLinearMap.mul_apply, map_add, act_embed_natAdd_tensor,
    act_embed_natAdd_tensor, ← measProj_eq, map_add, CIRCUIT.measProj_tensor_ket,
    CIRCUIT.measProj_tensor_ket, if_pos rfl, if_neg qubit1_one_ne_zero, add_zero]

lemma M3_one_apply (X Y : State (layers (layers m jA) jB)) :
    M3 m jA jB 1 (tensor (ket 0) X + tensor (ket 1) Y) = tensor (ket 1) (act (azG m jA jB) Y) := by
  show act (embed (Fin.castAddEmb (layers (layers m jA) jB)) (proj 1) *
    embed (Fin.natAddEmb 1) (azG m jA jB)) _ = _
  rw [act_mul, ContinuousLinearMap.mul_apply, map_add, act_embed_natAdd_tensor,
    act_embed_natAdd_tensor, ← measProj_eq, map_add, CIRCUIT.measProj_tensor_ket,
    CIRCUIT.measProj_tensor_ket, if_neg qubit1_one_ne_zero.symm, if_pos rfl, zero_add]

lemma algoG_mem {κ : ℝ} (hκ : 0 ≤ κ) {WA : Op (layers m jA)} {WB : Op (layers (layers m jA) jB)}
    (hA : WA ∈ unitaryGroup (Qubits (layers m jA)) ℂ)
    (hB : WB ∈ unitaryGroup (Qubits (layers (layers m jA) jB)) ℂ) :
    algoG κ WA WB ∈ unitaryGroup (Qubits (1 + layers (layers m jA) jB)) ℂ :=
  protocol_mem_unitaryGroup hκ (lift_mem_unitaryGroup jB hA) (neg_mem_unitaryGroup hB)

lemma fbG_zero_branch {κ : ℝ} {WA : Op (layers m jA)} {WB : Op (layers (layers m jA) jB)}
    {A B : Op m} (hbA : blockAll m jA WA = A) (hbB : blockAll (layers m jA) jB WB = lift m jA B) :
    fbG m jA jB (((κ / (κ + 1) : ℝ) : ℂ) • lift (layers m jA) jB WA + ((1 / (κ + 1) : ℝ) : ℂ) • -WB) =
      ((κ / (κ + 1) : ℝ) : ℂ) • A - ((1 / (κ + 1) : ℝ) : ℂ) • B := by
  rw [fbG_add, fbG_smul, fbG_smul, fbG_neg]
  simp only [fbG]
  rw [blockAll_lift, hbA, hbB, blockAll_lift, smul_neg, ← sub_eq_add_neg]

lemma fbG_block_algoG {κ : ℝ} (hκ : 0 ≤ κ) {WA : Op (layers m jA)}
    {WB : Op (layers (layers m jA) jB)} (hA : WA ∈ unitaryGroup (Qubits (layers m jA)) ℂ)
    (hB : WB ∈ unitaryGroup (Qubits (layers (layers m jA) jB)) ℂ) {A B : Op m}
    (hbA : blockAll m jA WA = A) (hbB : blockAll (layers m jA) jB WB = lift m jA B) :
    fbG m jA jB (BLOCKENC.block (a := 1) (algoG κ WA WB)) =
      ((κ / (κ + 1) : ℝ) : ℂ) • A - ((1 / (κ + 1) : ℝ) : ℂ) • B := by
  rw [algoG, block_protocol hκ (lift_mem_unitaryGroup jB hA) (neg_mem_unitaryGroup hB),
    fbG_zero_branch hbA hbB]

theorem twoChain_probs {κ : ℝ} (hκ : 0 ≤ κ) {WA : Op (layers m jA)}
    {WB : Op (layers (layers m jA) jB)} (hA : WA ∈ unitaryGroup (Qubits (layers m jA)) ℂ)
    (hB : WB ∈ unitaryGroup (Qubits (layers (layers m jA) jB)) ℂ) {A B : Op m}
    (hbA : blockAll m jA WA = A) (hbB : blockAll (layers m jA) jB WB = lift m jA B)
    (ψ : State m) (hψ : ‖ψ‖ = 1) :
    M3 m jA jB 0 (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) =
        tensor (ket 0) (zzG m jA jB (act (((κ / (κ + 1) : ℝ) : ℂ) • A - ((1 / (κ + 1) : ℝ) : ℂ) • B) ψ)) ∧
    prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 1 =
        κ / (κ + 1) ^ 2 * ‖act (A + B) ψ‖ ^ 2 ∧
    prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 0 +
        prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 1 +
        prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 2 = 1 := by
  have hLA := lift_mem_unitaryGroup jB hA
  have hnB := neg_mem_unitaryGroup hB
  have hT := LCU2.transform _ κ _ _ (zzG m jA jB ψ) hκ hLA hnB
  have hfb1 : fbG m jA jB (((Real.sqrt κ / (κ + 1) : ℝ) : ℂ) • (-WB - lift (layers m jA) jB WA)) =
      ((Real.sqrt κ / (κ + 1) : ℝ) : ℂ) • -(A + B) := by
    rw [fbG_smul, fbG_sub, fbG_neg]
    simp only [fbG]
    rw [blockAll_lift, hbA, hbB, blockAll_lift]
    congr 1
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [algoG, hT, M3_zero_apply, azG_act, fbG_zero_branch hbA hbB]
  · rw [prob, algoG, hT, M3_one_apply, azG_act, hfb1, norm_tensor, norm_ket, one_mul, norm_zzG,
      act_smul, act_neg', ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, norm_smul,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hκ]
  · have hP := isProjMeas_M3 (m := m) (jA := jA) (jB := jB)
    have hφ : ‖act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))‖ = 1 := by
      rw [norm_act_of_mem (algoG_mem hκ hA hB), norm_tensor, norm_ket, one_mul, norm_zzG, hψ]
    have h := (born_rule _ _ (M3 m jA jB) _ hP hφ).2.1
    rwa [Fin.sum_univ_three] at h

/-- The arithmetic of `P₊`. -/
lemma pplus_arith {κ p0 p1 p2 a2 b2 x y D : ℝ} (hκ : 0 ≤ κ) (hsum : p0 + p1 + p2 = 1)
    (hpair : (κ + 1) ^ 2 * (p0 + p1) = (κ + 1) * (κ * a2 + b2)) (ha : 1 - a2 ≤ x * D)
    (hb : 1 - b2 ≤ y * D) (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D) : p2 ≤ (x + y + 1) * D := by
  have hpos : 0 < κ + 1 := by linarith
  have h1 : (κ + 1) * (p0 + p1) = κ * a2 + b2 := by
    have h := hpair
    rw [sq, mul_assoc] at h
    exact mul_left_cancel₀ hpos.ne' h
  have h3 : κ * (p0 + p1 + p2) = κ * 1 := by rw [hsum]
  have h2 : (κ + 1) * p2 = κ * (1 - a2) + (1 - b2) := by linarith
  have f1 : κ * (1 - a2) ≤ κ * (x * D) := mul_le_mul_of_nonneg_left ha hκ
  have f2 : 0 ≤ κ * y * D := mul_nonneg (mul_nonneg hκ hy) hD
  have f3 : 0 ≤ κ * D := mul_nonneg hκ hD
  have f4 : 0 ≤ x * D := mul_nonneg hx hD
  have key : (κ + 1) * p2 ≤ (κ + 1) * ((x + y + 1) * D) := by nlinarith
  exact le_of_mul_le_mul_left key hpos

/-- **Theorem 3 for any two chains.** -/
theorem twoChainMain {κ : ℝ} (hκ : 0 ≤ κ) {WA : Op (layers m jA)}
    {WB : Op (layers (layers m jA) jB)} (hA : WA ∈ unitaryGroup (Qubits (layers m jA)) ℂ)
    (hB : WB ∈ unitaryGroup (Qubits (layers (layers m jA) jB)) ℂ) {A B : Op m}
    (hbA : blockAll m jA WA = A) (hbB : blockAll (layers m jA) jB WB = lift m jA B)
    {V : Op m} {c : ℝ} (hc : 0 < c)
    (hV : ((κ / (κ + 1) : ℝ) : ℂ) • A - ((1 / (κ + 1) : ℝ) : ℂ) • B = ((c : ℝ) : ℂ)⁻¹ • V)
    (hAn : ‖A‖ ≤ 1) (hBn : ‖B‖ ≤ 1) {x y kk Δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hkk : x + y + 1 = kk)
    (hbndA : ∀ ψ : State m, ‖ψ‖ = 1 → 1 - ‖act A ψ‖ ^ 2 ≤ x * Δ ^ 2 / 4)
    (hbndB : ∀ ψ : State m, ‖ψ‖ = 1 → 1 - ‖act B ψ‖ ^ 2 ≤ y * Δ ^ 2 / 4) :
    algoG κ WA WB ∈ unitaryGroup (Qubits (1 + layers (layers m jA) jB)) ℂ ∧
    IsProjMeas (M3 m jA jB) ∧
    fbG m jA jB (BLOCKENC.block (a := 1) (algoG κ WA WB)) = ((c : ℝ) : ℂ)⁻¹ • V ∧
    ∀ ψ : State m, ‖ψ‖ = 1 →
      prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 2 +
          prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 1 =
        1 - ‖act V ψ‖ ^ 2 / c ^ 2 ∧
      prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 2 ≤ kk * Δ ^ 2 / 4 ∧
      prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 1 ≤
        4 * κ / (κ + 1) ^ 2 ∧
      prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 0 =
        ‖act V ψ‖ ^ 2 / c ^ 2 ∧
      (prob (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 0 ≠ 0 →
        post (M3 m jA jB) (act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ))) 0 =
          tensor (ket 0) (zzG m jA jB ((((‖act V ψ‖ : ℝ) : ℂ))⁻¹ • act V ψ))) := by
  refine ⟨algoG_mem hκ hA hB, isProjMeas_M3, (fbG_block_algoG hκ hA hB hbA hbB).trans hV,
    fun ψ hψ => ?_⟩
  obtain ⟨h0, h1, hsum⟩ := twoChain_probs hκ hA hB hbA hbB ψ hψ
  set φ := act (algoG κ WA WB) (tensor (ket 0) (zzG m jA jB ψ)) with hφ
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hpos : 0 < κ + 1 := by linarith
  -- outcome `0`
  have hT : tensor (ket (0 : Qubits 1)) (zzG m jA jB (act (((c : ℝ) : ℂ)⁻¹ • V) ψ)) =
      ((c : ℝ) : ℂ)⁻¹ • tensor (ket (0 : Qubits 1)) (zzG m jA jB (act V ψ)) := by
    rw [act_smul, ContinuousLinearMap.smul_apply, zzG_smul, tensor_smul_right]
  have hN : ‖tensor (ket (0 : Qubits 1)) (zzG m jA jB (act V ψ))‖ = ‖act V ψ‖ := by
    rw [norm_tensor, norm_ket, one_mul, norm_zzG]
  have h0V : M3 m jA jB 0 φ = ((c : ℝ) : ℂ)⁻¹ • tensor (ket 0) (zzG m jA jB (act V ψ)) := by
    rw [h0, hV, hT]
  have hp0 : prob (M3 m jA jB) φ 0 = ‖act V ψ‖ ^ 2 / c ^ 2 := by
    rw [prob, h0V, norm_smul, hN, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow,
      inv_pow, inv_mul_eq_div]
  -- outcome `1`
  have hAB : ‖act (A + B) ψ‖ ≤ 2 := by
    calc ‖act (A + B) ψ‖ ≤ ‖A + B‖ * ‖ψ‖ := norm_act_le _ _
      _ ≤ ‖A‖ + ‖B‖ := by rw [hψ, mul_one]; exact norm_add_le _ _
      _ ≤ 2 := by linarith
  have hp1 : prob (M3 m jA jB) φ 1 ≤ 4 * κ / (κ + 1) ^ 2 := by
    rw [h1]
    have h4 : ‖act (A + B) ψ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (act (A + B) ψ)]
    calc κ / (κ + 1) ^ 2 * ‖act (A + B) ψ‖ ^ 2 ≤ κ / (κ + 1) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * κ / (κ + 1) ^ 2 := by ring
  -- the pair `p₀ + p₁`
  have hs : act (((κ / (κ + 1) : ℝ) : ℂ) • A - ((1 / (κ + 1) : ℝ) : ℂ) • B) ψ =
      (((κ + 1)⁻¹ : ℝ) : ℂ) • (((κ : ℝ) : ℂ) • act A ψ + ((1 : ℝ) : ℂ) • -act B ψ) := by
    rw [act_sub', act_smul, act_smul]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    push_cast
    module
  have hp0' : prob (M3 m jA jB) φ 0 =
      ((κ + 1)⁻¹) ^ 2 * ‖((κ : ℝ) : ℂ) • act A ψ + ((1 : ℝ) : ℂ) • -act B ψ‖ ^ 2 := by
    rw [prob, h0, norm_tensor, norm_ket, one_mul, norm_zzG, hs, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
  have hid := norm_comb_sq κ 1 (act A ψ) (-act B ψ)
  rw [sub_neg_eq_add, norm_neg] at hid
  have hp1' : prob (M3 m jA jB) φ 1 = κ / (κ + 1) ^ 2 * ‖act A ψ + act B ψ‖ ^ 2 := by
    rw [h1, act_add, ContinuousLinearMap.add_apply]
  have hpair : (κ + 1) ^ 2 * (prob (M3 m jA jB) φ 0 + prob (M3 m jA jB) φ 1) =
      (κ + 1) * (κ * ‖act A ψ‖ ^ 2 + ‖act B ψ‖ ^ 2) := by
    rw [hp0', hp1']
    have e : (κ + 1) ^ 2 * ((κ + 1)⁻¹ ^ 2 *
          ‖((κ : ℝ) : ℂ) • act A ψ + ((1 : ℝ) : ℂ) • -act B ψ‖ ^ 2 +
        κ / (κ + 1) ^ 2 * ‖act A ψ + act B ψ‖ ^ 2) =
        ‖((κ : ℝ) : ℂ) • act A ψ + ((1 : ℝ) : ℂ) • -act B ψ‖ ^ 2 +
          κ * 1 * ‖act A ψ + act B ψ‖ ^ 2 := by
      field_simp
    rw [e, hid]
    ring
  refine ⟨by linarith, ?_, hp1, hp0, fun _ => ?_⟩
  · have hA' : 1 - ‖act A ψ‖ ^ 2 ≤ x * (Δ ^ 2 / 4) := by linarith [hbndA ψ hψ]
    have hB' : 1 - ‖act B ψ‖ ^ 2 ≤ y * (Δ ^ 2 / 4) := by linarith [hbndB ψ hψ]
    have hP := pplus_arith hκ hsum hpair hA' hB' hx hy (by positivity : (0 : ℝ) ≤ Δ ^ 2 / 4)
    calc prob (M3 m jA jB) φ 2 ≤ (x + y + 1) * (Δ ^ 2 / 4) := hP
      _ = kk * Δ ^ 2 / 4 := by rw [hkk]; ring
  · rw [post, h0V, norm_smul, hN, smul_smul, zzG_smul, tensor_smul_right, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
    congr 1
    push_cast
    rw [mul_inv, inv_inv, mul_comm ((c : ℝ) : ℂ), mul_assoc, mul_inv_cancel₀ hc', mul_one]

end TwoChains

/-! ## One chain -/

section OneChain

variable {m j : ℕ}

/-- Two outcomes: every ancilla in `|0⟩` (success), or not. -/
def M2 (m j : ℕ) : Fin 2 → (State (layers m j) →L[ℂ] State (layers m j)) :=
  ![act (pZero m j), act (1 - pZero m j)]

theorem oneChain {W : Op (layers m j)} (hW : W ∈ unitaryGroup (Qubits (layers m j)) ℂ) {B : Op m}
    (hb : blockAll m j W = B) :
    IsProjMeas (M2 m j) ∧ ∀ ψ : State m, ‖ψ‖ = 1 →
      M2 m j 0 (act W (zeros m j ψ)) = zeros m j (act B ψ) ∧
      prob (M2 m j) (act W (zeros m j ψ)) 1 = 1 - ‖act B ψ‖ ^ 2 := by
  have hP : IsProjMeas (M2 m j) := by
    obtain ⟨p1, p2⟩ := one_sub_proj (pZero_mul_self (m := m) j) (pZero_conjTranspose j)
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact isStarProjection_act (pZero_mul_self j) (pZero_conjTranspose j)
      · exact isStarProjection_act p1 p2
    · rw [Fin.sum_univ_two]
      show act (pZero m j) + act (1 - pZero m j) = 1
      rw [← act_add, add_sub_cancel, act_one]
  refine ⟨hP, fun ψ hψ => ?_⟩
  have h0 : M2 m j 0 (act W (zeros m j ψ)) = zeros m j (act B ψ) := by
    show act (pZero m j) (act W (zeros m j ψ)) = _
    rw [pZero_act_zeros, hb]
  refine ⟨h0, ?_⟩
  have hφ : ‖act W (zeros m j ψ)‖ = 1 := by rw [norm_act_of_mem hW, norm_zeros, hψ]
  have h := (born_rule _ _ (M2 m j) _ hP hφ).2.1
  rw [Fin.sum_univ_two] at h
  have hp0 : prob (M2 m j) (act W (zeros m j ψ)) 0 = ‖act B ψ‖ ^ 2 := by
    rw [prob, h0, norm_zeros]
  linarith

end OneChain

end

end QCertBench.LCUCW
