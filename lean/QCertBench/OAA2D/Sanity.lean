import QCertBench.OAA2D.Main
import QCertBench.CROT.Rotation
import QCertBench.QUBITIZATION.Construction

/-!
# OAA2D: sanity checks

1. **The hypotheses hold together** (`setup_holds`): for every `μ = 1 + k`, every `n`, every
   `p ∈ (0, 1)` and every unitary `V` there is a unitary `U` with `Setup U V p`, namely `U` rotating
   the first ancilla wire after `V` acts on the system.
2. **`μ = 0` is empty** (`not_setup_zero`): with no ancilla `Π = 𝟙`, so `Π|Φ^⊥⟩ = 0` contradicts
   `‖Φ^⊥‖ = 1`. The source does not exclude `μ = 0`; the statement does not either.
3. **The reading of "state" for `Φ^⊥`** (`norm_of_split`): its unit norm follows from (8) and
   `Π|Φ^⊥⟩ = 0`, so requiring it narrows nothing.
4. **`Π` is the measurement of the first register** (`zeroProj_eq_measProj`), and `p` is the Born
   probability of the outcome `0^μ` (`prob_zero`), in CIRCUIT's measurement model.
5. **"For any state" is essential** (`forall_needed`, issue OAA-1): for every `p ∈ (0, 1)` there are
   a unitary `U` on `1 + 1` qubits and one state `ψ` with (8) and `Π|Φ^⊥⟩ = 0` for that `ψ` alone,
   where the solution of (9) has `Π|Ψ^⊥⟩ ≠ 0`.
6. **Two remarks recorded in issue OAA-4; neither is in the source or the statement.** For a fixed
   unitary `V`, an amplitude that depends on `ψ` in (8) is automatically constant
   (`amplitude_constant`). And (8) for every `ψ` says at once that the top-left block of `U` is
   `√p V` (`block_eq`), so `U` is a `(1/√p, μ, 0)`-block-encoding of `V` in BLOCKENC's sense
   (`isBlockEncoding`).
-/

namespace QCertBench.OAA2D

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QUBITIZATION
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {μ n : ℕ}

/-! ## 1. The hypotheses hold together -/

lemma ket_zero_one_add (k : ℕ) : (ket 0 : State (1 + k)) = tensor (ket ![0]) (ket 0) := by
  rw [ket_eq_tensor (a := 1) (s := k) 0]
  have h0 : (fun i : Fin 1 => (0 : Qubits (1 + k)) (Fin.castAdd k i)) = ![0] := by
    funext i
    fin_cases i
    rfl
  rw [h0]
  rfl

lemma norm_ket_label {m : ℕ} (x : Qubits m) : ‖(ket x : State m)‖ = 1 := by
  simp [ket]

/-- The rotation that sends `|0⟩` to `√p|0⟩ + √(1 − p)|1⟩`. -/
def rotOp (p : ℝ) : Op 1 :=
  op1 (ryMat (2 * Real.arccos (Real.sqrt p)))

lemma cos_arccos_sqrt {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Real.cos (Real.arccos (Real.sqrt p)) = Real.sqrt p :=
  Real.cos_arccos (by linarith [Real.sqrt_nonneg p])
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp1.le)

lemma sin_arccos_sqrt {p : ℝ} (hp : 0 < p) :
    Real.sin (Real.arccos (Real.sqrt p)) = Real.sqrt (1 - p) := by
  rw [Real.sin_arccos, Real.sq_sqrt hp.le]

lemma rotOp_mem (p : ℝ) : rotOp p ∈ unitaryGroup (Qubits 1) ℂ :=
  CROT.op1_ryMat_mem_unitaryGroup _

lemma act_rotOp_zero {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    act (rotOp p) (ket ![0]) =
      ((Real.sqrt p : ℝ) : ℂ) • ket ![0] + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ket ![1] := by
  rw [rotOp, CROT.act_ryMat_ket_zero, CROT.rotState, cos_arccos_sqrt hp hp1, sin_arccos_sqrt hp]

/-- `|1⟩|0^k⟩` is orthogonal to `|0^{1+k}⟩`. -/
lemma inner_zero_one (k : ℕ) :
    ⟪(ket 0 : State (1 + k)), tensor (ket ![1]) (ket 0)⟫_ℂ = 0 := by
  rw [ket_zero_one_add, inner_tensor]
  have h : ⟪(ket ![0] : State 1), ket ![1]⟫_ℂ = 0 := by
    simp [ket, EuclideanSpace.inner_single_left]
  rw [h, zero_mul]

/-- For every `μ = 1 + k`, `n`, `p ∈ (0, 1)` and unitary `V`, the operator
`(R ⊗ 𝟙 ⊗ 𝟙)(𝟙 ⊗ V)` has (8) for every `ψ`, with `|Φ^⊥⟩ = |1⟩|0^k⟩V|ψ⟩`. -/
theorem setup_holds (k n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {V : Op n}
    (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    ∃ U : Op ((1 + k) + n), Setup U V p := by
  refine ⟨onAnc n (onAnc k (rotOp p)) * embed (Fin.natAddEmb (1 + k)) V,
    mul_mem (embed_mem_unitaryGroup _ (embed_mem_unitaryGroup _ (rotOp_mem p)))
      (embed_mem_unitaryGroup _ hV), hV, hp, hp1, fun ψ hψ =>
    ⟨tensor (tensor (ket ![1]) (ket 0)) (act V ψ), ?_, ?_, ?_⟩⟩
  · rw [norm_tensor, norm_tensor, norm_ket_label, norm_ket_label, AA.norm_act_unitary hV, hψ]
    norm_num
  · rw [zeroProj_eq_zero_iff]
    change mv (ancIn n (ket 0))ᴴ _ = 0
    rw [mv_ancIn_conjTranspose_tensor, inner_zero_one, zero_smul]
  · rw [AA.act_mul_apply, act_embed_natAdd_tensor, act_onAnc_tensor]
    have h0 : act (onAnc k (rotOp p)) (ket 0) =
        ((Real.sqrt p : ℝ) : ℂ) • ket 0 +
          ((Real.sqrt (1 - p) : ℝ) : ℂ) • tensor (ket ![1]) (ket 0) := by
      rw [ket_zero_one_add, act_onAnc_tensor, act_rotOp_zero hp hp1, tensor_add_left,
        tensor_smul_left, tensor_smul_left]
    rw [h0, tensor_add_left, tensor_smul_left, tensor_smul_left]

/-! ## 2. No ancilla -/

/-- With `μ = 0` the hypotheses cannot hold: `Π = 𝟙`, so no unit `Φ^⊥` has `Π|Φ^⊥⟩ = 0`. -/
theorem not_setup_zero {U : Op (0 + n)} {V : Op n} {p : ℝ} : ¬ Setup U V p := by
  rintro ⟨_, _, _, _, hsplit⟩
  obtain ⟨Φ, hΦ1, hΦ2, _⟩ := hsplit (ket 0) (norm_ket_label 0)
  have h0 : Φ = 0 := by
    ext z
    have h1 := congrArg (fun χ : State n => χ (fun j => z (Fin.natAdd 0 j)))
      ((zeroProj_eq_zero_iff Φ).1 hΦ2)
    simp only [mv_apply, zeroIn_conjTranspose_apply] at h1
    rw [Finset.sum_eq_single z] at h1
    · have hz : z = Fin.append 0 fun j => z (Fin.natAdd 0 j) := by
        conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
        congr 1
        exact Subsingleton.elim _ _
      rw [ite_eq_left hz, one_mul] at h1
      exact h1
    · intro b _ hb
      have hz : b ≠ Fin.append 0 fun j => z (Fin.natAdd 0 j) := by
        intro hb'
        apply hb
        rw [hb']
        conv_rhs => rw [← Fin.append_castAdd_natAdd (f := z)]
        congr 1
        exact Subsingleton.elim _ _
      rw [ite_eq_right hz, zero_mul]
    · simp
  rw [h0, norm_zero] at hΦ1
  exact zero_ne_one hΦ1

/-! ## 3. The unit norm of `Φ^⊥` -/

/-- The unit norm of `Φ^⊥` follows from (8) and `Π|Φ^⊥⟩ = 0`. -/
theorem norm_of_split {U : Op (μ + n)} {V : Op n} {p : ℝ} {ψ : State n} {Φ : State (μ + n)}
    (hU : U ∈ unitaryGroup (Qubits (μ + n)) ℂ) (hV : V ∈ unitaryGroup (Qubits n) ℂ) (hp : 0 < p)
    (hp1 : p < 1) (hψ : ‖ψ‖ = 1) (hΦ : act (zeroProj μ n) Φ = 0)
    (h : act U (tensor (ket 0) ψ) =
      ((Real.sqrt p : ℝ) : ℂ) • tensor (ket 0) (act V ψ) + ((Real.sqrt (1 - p) : ℝ) : ℂ) • Φ) :
    ‖Φ‖ = 1 := by
  have hgood : ‖tensor (ket (0 : Qubits μ)) (act V ψ)‖ = 1 :=
    norm_tensor_zero (by rwa [AA.norm_act_unitary hV])
  have h1 : ⟪tensor (ket (0 : Qubits μ)) (act V ψ), Φ⟫_ℂ = 0 := inner_tensor_of_zeroProj _ hΦ
  have h2 : ⟪Φ, tensor (ket (0 : Qubits μ)) (act V ψ)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h1, map_zero]
  have h3 : ⟪act U (tensor (ket 0) ψ), act U (tensor (ket 0) ψ)⟫_ℂ = 1 := by
    rw [AA.inner_act_unitary hU]
    exact inner_self_eq_one (norm_tensor_zero hψ)
  rw [h] at h3
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_eq_one hgood, h1, h2, Complex.conj_ofReal, mul_zero, zero_add, add_zero,
    mul_one] at h3
  have hsum := sqrt_sq_add hp hp1
  have hs : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) ≠ 0 := by
    have : ((Real.sqrt (1 - p) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
    exact mul_ne_zero this this
  have h4 : ⟪Φ, Φ⟫_ℂ = 1 := by
    apply mul_left_cancel₀ hs
    linear_combination h3 - hsum
  have h5 : ‖Φ‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Φ, h4]
    simp
  exact (sq_eq_sq₀ (norm_nonneg Φ) zero_le_one).1 (by rw [h5]; norm_num)

/-! ## 4. `Π` as a measurement -/

/-- `Π` is CIRCUIT's projector for the outcome `0^μ` of measuring the first `μ` wires. -/
theorem zeroProj_eq_measProj (φ : State (μ + n)) :
    act (zeroProj μ n) φ = measProj (Fin.castAddEmb n) (0 : Qubits μ) φ := by
  refine LCUEXACT.state_ext_append fun x y => ?_
  rw [act_zeroProj, LCUEXACT.tensor_append, measProj_apply, ket_apply]
  have hw : Fin.append x y ∘ Fin.castAddEmb n = x := funext fun i => Fin.append_left x y i
  rw [hw]
  split_ifs with hx
  · subst hx
    rw [one_mul, mv_apply, Finset.sum_eq_single (Fin.append 0 y)]
    · rw [zeroIn_conjTranspose_apply, ite_eq_left rfl, one_mul]
    · intro b _ hb
      rw [zeroIn_conjTranspose_apply, ite_eq_right hb, zero_mul]
    · simp
  · rw [zero_mul]

/-- `p` is the Born probability of the outcome `0^μ` on `U|0^μ⟩|ψ⟩`. -/
theorem prob_zero {U : Op (μ + n)} {V : Op n} {p : ℝ} (hS : Setup U V p) {ψ : State n}
    (hψ : ‖ψ‖ = 1) :
    prob (measProj (Fin.castAddEmb n)) (act U (tensor (ket 0) ψ)) (0 : Qubits μ) = p := by
  obtain ⟨_, hV, hp, _, hsplit⟩ := id hS
  obtain ⟨Φ, hΦ⟩ := hsplit ψ hψ
  rw [prob, ← zeroProj_eq_measProj]
  exact norm_zeroProj_act hV hp hψ hΦ

/-! ## 5. "For any state" is essential -/

/-- `SWAP` on basis states. -/
lemma act_swapMat_ket (y : Qubits 2) : act swapMat (ket y) = ket (swapLabel y) := by
  ext x
  rw [act_apply, Finset.sum_eq_single y]
  · rw [swapMat_apply, ket_apply, ket_apply, ite_eq_left rfl, mul_one]
  · intro b _ hb
    rw [ket_apply, ite_eq_right hb, mul_zero]
  · simp

/-- The operator of the counterexample: `SWAP`, then `R` on the first wire. -/
def swapRot (p : ℝ) : Op (1 + 1) :=
  onAnc 1 (rotOp p) * swapMat

lemma swap_ket (a b : Fin 2) :
    act (swapMat : Op (1 + 1)) (tensor (ket ![a]) (ket ![b])) = tensor (ket ![b]) (ket ![a]) := by
  rw [tensor_ket, tensor_ket]
  refine (act_swapMat_ket _).trans ?_
  congr 1
  funext i
  fin_cases i <;> rfl

lemma act_rotOp_one {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    act (rotOp p) (ket ![1]) =
      (-((Real.sqrt (1 - p) : ℝ) : ℂ)) • ket ![0] + ((Real.sqrt p : ℝ) : ℂ) • ket ![1] := by
  rw [rotOp, act_op1_ket, CROT.ryMat_two_mul, cos_arccos_sqrt hp hp1, sin_arccos_sqrt hp]
  simp

/-- **"For any state" cannot be weakened to one state.** For every `p ∈ (0, 1)`, the unitary
`swapRot p` and `V = 𝟙` satisfy (8) with `Π|Φ^⊥⟩ = 0` for the state `|0⟩`, but the solution
`Ψ = −|0⟩|1⟩` of (9) has `Π|Ψ⟩ ≠ 0`. -/
theorem forall_needed {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    swapRot p ∈ unitaryGroup (Qubits (1 + 1)) ℂ ∧
    ∃ (ψ : State 1) (Φ Ψ : State (1 + 1)), ‖ψ‖ = 1 ∧ IsSplit (swapRot p) 1 p ψ Φ ∧
      IsComplement (swapRot p) 1 p ψ Φ Ψ ∧ act (zeroProj 1 1) Ψ ≠ 0 := by
  have h00 : (ket 0 : State 1) = ket ![0] := by
    congr 1
    funext i
    fin_cases i
    rfl
  have hd : ∀ w : State 1, act (zeroProj 1 1) (tensor (ket 0) w) = 0 → w = 0 := fun w hw => by
    have := (zeroProj_eq_zero_iff _).1 hw
    rwa [down_tensor] at this
  refine ⟨mul_mem (embed_mem_unitaryGroup _ (rotOp_mem p)) (gate_mat_mem_unitaryGroup_and_adjoint
      Gate.SWAP).1, ket ![0], tensor (ket ![1]) (ket ![0]), -tensor (ket ![0]) (ket ![1]),
    norm_ket_label _, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [norm_tensor, norm_ket_label, norm_ket_label]
    norm_num
  · rw [zeroProj_eq_zero_iff]
    change mv (ancIn 1 (ket 0))ᴴ _ = 0
    rw [mv_ancIn_conjTranspose_tensor, h00]
    simp [ket, EuclideanSpace.inner_single_left]
  · rw [h00, swapRot, AA.act_mul_apply, swap_ket, act_onAnc_tensor, act_rotOp_zero hp hp1,
      act_one, one_apply_eq_self, tensor_add_left, tensor_smul_left, tensor_smul_left]
  · rw [IsComplement, h00, swapRot, AA.act_mul_apply, map_neg, swap_ket, map_neg, act_onAnc_tensor,
      act_rotOp_one hp hp1, act_one, one_apply_eq_self, tensor_add_left,
      tensor_smul_left, tensor_smul_left, neg_smul]
    abel
  · intro h
    rw [map_neg, neg_eq_zero, ← h00] at h
    have h1 := hd _ h
    have h2 := norm_ket_label (![1] : Qubits 1)
    rw [h1, norm_zero] at h2
    exact zero_ne_one h2

/-! ## 6. Two remarks (issue OAA-4) -/

/-- Eq. (8) for every state says that the top-left block of `U` is `√p V`. -/
theorem block_eq {U : Op (μ + n)} {V : Op n} {p : ℝ} (hS : Setup U V p) :
    block U = ((Real.sqrt p : ℝ) : ℂ) • V := by
  obtain ⟨_, _, _, _, hsplit⟩ := hS
  refine AA.op_ext fun y => ?_
  obtain ⟨Φ, hΦ⟩ := hsplit (ket y) (norm_ket_label y)
  rw [act_block_of_split hΦ, act_smul]
  rfl

/-- `U` is a `(1/√p, μ, 0)`-block-encoding of `V`. -/
theorem isBlockEncoding {U : Op (μ + n)} {V : Op n} {p : ℝ} (hS : Setup U V p) :
    IsBlockEncoding (Real.sqrt p)⁻¹ μ 0 V U := by
  have hne : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hS.2.2.1).ne'
  refine ⟨hS.1, inv_pos.2 (Real.sqrt_pos.2 hS.2.2.1), le_rfl, ?_⟩
  rw [block_eq hS, Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_self, norm_zero]

/-- For a fixed unitary `V`, an amplitude that may depend on `ψ` in (8) is constant: every unit
vector is an eigenvector of `V†⟨0|U|0⟩`, so that operator is a scalar. -/
theorem amplitude_constant {U : Op (μ + n)} {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ)
    {q : State n → ℝ} (hq : ∀ ψ, ‖ψ‖ = 1 → 0 ≤ q ψ)
    (h : ∀ ψ : State n, ‖ψ‖ = 1 → ∃ Φ : State (μ + n), IsSplit U V (q ψ) ψ Φ) {ψ φ : State n}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : q ψ = q φ := by
  have hB : ∀ v : State n, ‖v‖ = 1 → act (Vᴴ * block U) v = ((Real.sqrt (q v) : ℝ) : ℂ) • v := by
    intro v hv
    obtain ⟨Φ, hΦ⟩ := h v hv
    rw [AA.act_mul_apply, act_block_of_split hΦ, map_smul, adjoint_act_act hV]
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := (act (Vᴴ * block U) : State n →L[ℂ] State n).toLinearMap) (fun v hind => by
      have hv : v ≠ 0 := by simpa using hind.ne_zero 0
      have hnv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
      have hu : ‖((‖v‖ : ℂ))⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      have h1 := hB _ hu
      rw [map_smul] at h1
      have h2 : act (Vᴴ * block U) v =
          ((Real.sqrt (q (((‖v‖ : ℂ))⁻¹ • v)) : ℝ) : ℂ) • v := by
        have h3 := congrArg (fun χ : State n => (‖v‖ : ℂ) • χ) h1
        simp only [smul_smul, mul_inv_cancel₀ hnv, one_smul] at h3
        rw [h3, mul_comm, mul_assoc, inv_mul_cancel₀ hnv, mul_one]
      refine (LinearIndependent.pair_iff.1 hind) ((Real.sqrt (q (((‖v‖ : ℂ))⁻¹ • v)) : ℝ) : ℂ) (-1)
        ?_ |>.2 |> fun h4 => one_ne_zero (neg_eq_zero.1 h4)
      simp only [ContinuousLinearMap.coe_coe, h2, neg_smul, one_smul, add_neg_cancel])
  have hval : ∀ v : State n, ‖v‖ = 1 → ((Real.sqrt (q v) : ℝ) : ℂ) = a := by
    intro v hv
    have h1 := hB v hv
    have h2 : act (Vᴴ * block U) v = a • v := by
      have := congrArg (fun f : State n →ₗ[ℂ] State n => f v) ha
      simpa using this
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv
      exact zero_ne_one hv
    rw [h2] at h1
    exact (smul_left_injective ℂ hv0 h1).symm
  have h5 : Real.sqrt (q ψ) = Real.sqrt (q φ) := by
    have := (hval ψ hψ).trans (hval φ hφ).symm
    exact_mod_cast this
  exact (Real.sqrt_inj (hq ψ hψ) (hq φ hφ)).1 h5

end

end QCertBench.OAA2D
