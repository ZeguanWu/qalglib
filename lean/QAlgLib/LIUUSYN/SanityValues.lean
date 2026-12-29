import QAlgLib.LIUUSYN.MainPart2
import QAlgLib.LIUUSYN.Sanity
import QAlgLib.LIUUSYN.SanityPart2
import QAlgLib.LIUSELECT.Sanity

/-!
# LIUUSYN, part 1: witnesses at the paper's values

Added 2026-12-14, after the coordinating session's check of 2026-12-10 (finding 5; `ITEM.md`,
"Reviews"): the witnesses of `Sanity.lean` for the claims of part 1 are degenerate (zero operators,
empty data, `φ = 0`, `δ = 0`, `q = 0`). This file adds witnesses with the kind of values the paper
uses (`AGENTS.md` §4, well-formedness). Nothing here is frozen.

* `residualData_hyps_Z`: `R = Z` is unitary and its principal logarithm is not zero.
* `expLipschitz_hyps_Z`: `X = Z` and `Y = I`, Hermitian and different.
* `eq9_hyps_pos`: one piece `A = I`, its rounding `K̃ = 2I` with `‖K̃ − A‖ = 1 = rα`
  (`r = α = 1`), two samples, `E` the unrounded product and `e = 1/8` (`ε₀/2`).
* `residualUpdate_hyps_general`: for all unitaries `U`, `W`, every real orthogonal `Q` and every
  phase `φ`, `E = e^{−iφ} Q U W† Qᵀ` is unitary and `UW† = e^{iφ} Qᵀ E Q`.
* `catalystComparison_hyps_catalyst`: for every unitary `V` and `G`, with `Φ` the catalyst `|Ψ⟩`
  and `e = 2` (valid for every unit-norm `Φ`), and the unitary `P = R₀ ⊗ ⋯ ⊗ R_B`, which prepares
  `|Ψ⟩` exactly, so that `δ = ε/16` (App. E2, p. 24) works for every `ε > 0`.
* `catalystPrep_range_paper`: `B = 3n + 3 ≥ 2` and `δ_c = ε/16 ∈ (0, 1)` for `ε ∈ (0, 1/2)`.
* `segmentCompile_hyps_lemma9`: the unitary `U` and the four programs of Lemma 9's block
  encoding at a correction (part 2's `correctionStep` at the data of
  `SanityPart2.correctionStep_hyps`: one qubit, `U = Z`, `W = I`, `B = 6`), with a T-count bound
  `q ≥ 1`.
-/

namespace QAlgLib.LIUUSYN.SanityValues

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- `Z ≠ I`. -/
lemma zOp_ne_one : LIUQDRIFT.Sanity2.zOp ≠ 1 := by
  intro h
  have e1 := congrFun (congrFun h (fun _ => 1)) (fun _ => 1)
  rw [SanityPart2.zOp_apply_one, Matrix.one_apply_eq] at e1
  norm_num at e1

/-- **`ResidualData` at a nonzero logarithm**: `R = Z` is unitary, and its principal logarithm is
not zero. -/
theorem residualData_hyps_Z :
    LIUQDRIFT.Sanity2.zOp ∈ unitaryGroup (Qubits 1) ℂ ∧
      ∃ H : Op 1, H.IsHermitian ∧ PrincipalRange H ∧ QDRIFT.expI H 1 = LIUQDRIFT.Sanity2.zOp ∧
        H ≠ 0 := by
  have hZ := SanityPart2.zOp_mem
  obtain ⟨H, hH, hP, hexp⟩ := exists_principal_log hZ
  refine ⟨hZ, H, hH, hP, hexp, fun h0 => zOp_ne_one ?_⟩
  rw [← hexp, h0]
  simp [QDRIFT.expI]

/-- **`ExpLipschitz` at two different Hermitian operators**: `X = Z`, `Y = I`. -/
theorem expLipschitz_hyps_Z :
    LIUQDRIFT.Sanity2.zOp.IsHermitian ∧ (1 : Op 1).IsHermitian ∧ LIUQDRIFT.Sanity2.zOp ≠ 1 :=
  ⟨LIUQDRIFT.Sanity2.zOp_isHermitian, isHermitian_one, zOp_ne_one⟩

/-- **`Eq9` with a nonzero rounding error**: one piece `A = I`, its rounding `K̃ = 2I` with
`‖K̃ − A‖ = 1 = rα` (`r = α = 1`), two samples, `E` the unrounded product and `e = 1/8`. -/
theorem eq9_hyps_pos (n : ℕ) :
    let A : Unit → Op n := fun _ => 1
    let Kt : Unit → Op n := fun _ => 1 + 1
    let α : Unit → ℝ := fun _ => 1
    (∀ k, (A k).IsHermitian) ∧ (∀ k, (Kt k).IsHermitian) ∧ (∀ k, ‖Kt k - A k‖ ≤ 1 * α k) ∧
      (∀ k, Kt k - A k ≠ 0) ∧
      ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A 2) (fun _ : Fin 2 => ()) -
          LIUQDRIFT.orderedProd (LIUQDRIFT.segment A 2) (fun _ : Fin 2 => ())‖ ≤ 1 / 8 := by
  intro A Kt α
  refine ⟨fun _ => isHermitian_one, fun _ => isHermitian_one.add isHermitian_one, fun _ => ?_,
    fun _ => ?_, ?_⟩
  · show ‖(1 + 1 : Op n) - 1‖ ≤ 1 * 1
    rw [add_sub_cancel_right, LIUSELECT.norm_one_op]
    norm_num
  · show (1 + 1 : Op n) - 1 ≠ 0
    rw [add_sub_cancel_right]
    intro h
    have e0 := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at e0
    exact one_ne_zero e0
  · rw [sub_self, norm_zero]
    norm_num

/-- `e^{iφ} e^{−iφ} = 1`. -/
lemma eI_mul_eI_neg (φ : ℝ) : eI φ * eI (-φ) = 1 := by
  unfold eI
  rw [← Complex.exp_add,
    show (φ : ℂ) * Complex.I + ((-φ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero]

/-- **`ResidualUpdate` for any unitaries, any real orthogonal `Q` and any phase**: with
`E = e^{−iφ} Q U W† Qᵀ`, `E` is unitary and `UW† = e^{iφ} Qᵀ E Q`. -/
theorem residualUpdate_hyps_general (n : ℕ) (U W : Op n) (Q : Matrix (Qubits n) (Qubits n) ℝ)
    (φ : ℝ) (hU : U ∈ unitaryGroup (Qubits n) ℂ) (hW : W ∈ unitaryGroup (Qubits n) ℂ)
    (hQ : Qᵀ * Q = 1) :
    eI (-φ) • (realOp Q * (U * Wᴴ) * (realOp Q)ᵀ) ∈ unitaryGroup (Qubits n) ℂ ∧
      U * Wᴴ =
        eI φ • ((realOp Q)ᵀ * (eI (-φ) • (realOp Q * (U * Wᴴ) * (realOp Q)ᵀ)) * realOp Q) := by
  have hWH : Wᴴ ∈ unitaryGroup (Qubits n) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hW
  have hUW : U * Wᴴ ∈ unitaryGroup (Qubits n) ℂ := Submonoid.mul_mem _ hU hWH
  refine ⟨smul_mem_unitaryGroup (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (realOp_mem_unitaryGroup hQ) hUW) (realOp_transpose_mem_unitaryGroup hQ)) (-φ), ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, conj_conj hQ, smul_smul, eI_mul_eI_neg, one_smul]

/-! ## An exact preparation of the catalyst -/

/-- The product operator `R₀ ⊗ R₁ ⊗ ⋯ ⊗ R_{N−1}`, the first wire first. -/
def prodOp (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : (N : ℕ) → Op N
  | 0 => 1
  | N + 1 => embed (Fin.castAddEmb 1) (prodOp R N) * embed (Fin.natAddEmb N) (op1 (R N))

lemma act_prodOp (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ N : ℕ, act (prodOp R N) (ket (0 : Qubits N)) = prodSt R N
  | 0 => act_one_apply _
  | N + 1 => by
    rw [prodOp, act_mul_apply, ket_zero_succ, act_natAdd_tensor, act_castAdd_tensor,
      act_prodOp R N]
    rfl

lemma prodOp_mem (R : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (hR : ∀ i, R i * (R i)ᴴ = 1) :
    ∀ N : ℕ, prodOp R N ∈ unitaryGroup (Qubits N) ℂ
  | 0 => one_mem _
  | N + 1 => Submonoid.mul_mem _ (embed_mem_unitaryGroup _ (prodOp_mem R hR N))
      (embed_mem_unitaryGroup _ (op1_mem_unitaryGroup (hR N)))

lemma catR_mul_conjTranspose (i : ℕ) : catR i * (catR i)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (catR_mem i)).1

/-- **`CatalystComparison` at the catalyst**: for every unitary `V` on `k + w` wires and `B + 1`
catalyst wires and every unitary `G` on `k` wires, with `Φ = |Ψ⟩` and `e = 2`, `V` implements `G`
to error `e` given `Φ`; and the unitary `P = R₀ ⊗ ⋯ ⊗ R_B` prepares `|Ψ⟩` exactly, so the
preparation hypothesis holds with `δ = ε/16` for every `ε > 0`. -/
theorem catalystComparison_hyps_catalyst (k w B : ℕ) (V : Op ((k + w) + (B + 1))) (G : Op k)
    (hV : V ∈ unitaryGroup (Qubits ((k + w) + (B + 1))) ℂ) (hG : G ∈ unitaryGroup (Qubits k) ℂ)
    (ε : ℝ) (hε : 0 < ε) :
    ‖G‖ ≤ 1 ∧
      (∀ x : State k,
        ‖act V (tensor (tensor x (ket (0 : Qubits w))) (LIUSELECT.catalyst B)) -
            tensor (tensor (act G x) (ket (0 : Qubits w))) (LIUSELECT.catalyst B)‖ ≤
          2 * ‖x‖) ∧
      prodOp catR (B + 1) ∈ unitaryGroup (Qubits (B + 1)) ℂ ∧
      ‖act (prodOp catR (B + 1)) (ket (0 : Qubits (B + 1))) - LIUSELECT.catalyst B‖ ≤
        ε / 16 := by
  refine ⟨(CStarRing.norm_of_mem_unitary hG).le, fun x => ?_,
    prodOp_mem catR catR_mul_conjTranspose _, ?_⟩
  · have hΦ := LIUSELECT.norm_catalyst B
    calc _ ≤ ‖act V (tensor (tensor x (ket (0 : Qubits w))) (LIUSELECT.catalyst B))‖ +
          ‖tensor (tensor (act G x) (ket (0 : Qubits w))) (LIUSELECT.catalyst B)‖ :=
          norm_sub_le _ _
      _ = ‖x‖ + ‖x‖ := by
          rw [norm_act_of_unitary hV, norm_tensor, norm_tensor, norm_tensor, norm_tensor, norm_ket,
            hΦ, norm_act_of_unitary hG]
          ring
      _ = 2 * ‖x‖ := by ring
  · rw [act_prodOp, prodSt_catR, sub_self, norm_zero]
    exact (div_pos hε (by norm_num)).le

/-- **The range of `CatalystPrep` contains the paper's values**: `B = 3n + 3 ≥ 2` and
`δ_c = ε/16 ∈ (0, 1)` for `ε ∈ (0, 1/2)`, with `B log(B/δ_c) > 0`. -/
theorem catalystPrep_range_paper (n : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    2 ≤ 3 * n + 3 ∧ 0 < ε / 16 ∧ ε / 16 < 1 ∧
      0 < ((3 * n + 3 : ℕ) : ℝ) * Real.log (((3 * n + 3 : ℕ) : ℝ) / (ε / 16)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB : (3 : ℝ) ≤ ((3 * n + 3 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hd0 : 0 < ε / 16 := by linarith
  have hd1 : ε / 16 < 1 := by linarith
  refine ⟨by omega, hd0, hd1, mul_pos (by linarith) (Real.log_pos ?_)⟩
  rw [lt_div_iff₀ hd0]
  linarith

/-- **`SegmentCompile`'s hypotheses with Lemma 9's data**: part 2's `correctionStep` at the data of
`SanityPart2.correctionStep_hyps` (one qubit, `U = Z`, `W = I`, `B = 6`) gives a unitary `Ub` and
four programs that implement `Ub`, `Ub†` and their controlled versions exactly given the catalyst,
with T-count bound `q ≥ 1`: the hypotheses of `SegmentCompile` at `a = 3`, `n = 1`, `B = 6`. -/
theorem segmentCompile_hyps_lemma9 :
    ∃ (Ub : Op (((1 + 1) + 1) + (1 + 0))) (w w₁ w₂ w₃ w₄ q : ℕ)
      (C₁ : Program (((((1 + 1) + 1) + (1 + 0)) + w₁) + (6 + 1)))
      (C₂ : Program (((((1 + 1) + 1) + (1 + 0)) + w₂) + (6 + 1)))
      (C₃ : Program (((1 + (((1 + 1) + 1) + (1 + 0))) + w₃) + (6 + 1)))
      (C₄ : Program (((1 + (((1 + 1) + 1) + (1 + 0))) + w₄) + (6 + 1))),
      Ub ∈ unitaryGroup (Qubits (((1 + 1) + 1) + (1 + 0))) ℂ ∧
        w₁ ≤ w ∧ w₂ ≤ w ∧ w₃ ≤ w ∧ w₄ ≤ w ∧
        LIUSELECT.ExactOp C₁ Ub ∧ LIUSELECT.ExactOp C₂ Ubᴴ ∧
        LIUSELECT.ExactOp C₃ (controlled Ub) ∧ LIUSELECT.ExactOp C₄ (controlled Ubᴴ) ∧
        tCount C₁ ≤ q ∧ tCount C₂ ≤ q ∧ tCount C₃ ≤ q ∧ tCount C₄ ≤ q ∧ 0 < q := by
  obtain ⟨hZ, h1, hB, G, hG, hP, hexp, hG0⟩ := SanityPart2.correctionStep_hyps
  obtain ⟨Q, α, Gt, Ub, -, -, -, -, -, hUenc, hcost, -, -, -⟩ :=
    correctionStep 1 0 6 LIUQDRIFT.Sanity2.zOp 1 G hZ h1 hG hP hexp hG0 hB
  obtain ⟨⟨w₁, C₁, -, -, hE₁⟩, ⟨w₂, C₂, -, -, hE₂⟩, ⟨w₃, C₃, -, -, hE₃⟩,
    ⟨w₄, C₄, -, -, hE₄⟩⟩ := hcost
  refine ⟨Ub, max (max w₁ w₂) (max w₃ w₄), w₁, w₂, w₃, w₄,
    max 1 (max (max (tCount C₁) (tCount C₂)) (max (tCount C₃) (tCount C₄))), C₁, C₂, C₃, C₄,
    hUenc.1, (le_max_left w₁ w₂).trans (le_max_left _ _),
    (le_max_right w₁ w₂).trans (le_max_left _ _), (le_max_left w₃ w₄).trans (le_max_right _ _),
    (le_max_right w₃ w₄).trans (le_max_right _ _), hE₁, hE₂, hE₃, hE₄,
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    lt_of_lt_of_le Nat.one_pos (le_max_left _ _)⟩

end

end QAlgLib.LIUUSYN.SanityValues
