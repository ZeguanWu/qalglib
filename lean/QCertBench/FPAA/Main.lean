import QCertBench.FPAA.Program

/-!
# FPAA: main theorem

`statement` is the theorem of item `FPAA`: the frozen `Statement` (`Statement.lean`; SHA-256 in
`items/FPAA/FROZEN.sha256`). The proof (`items/FPAA/ITEM.md`, "Proof route"):
* `Trace.lean`: the trace of `∏_{k<L} (uζ^kP₊ + ζ^{−k}P₋)A` is a polynomial in `u` invariant under
  `u ↦ ζ²u`, so only its constant and top terms survive;
* `Pal.lean`, `Kmat.lean`: the palindromic product `K = R E_{L−1} R ⋯ E_1 R` has `X K X = Kᵀ`, so
  `K₀₀ = tr K/2 = (−1)^l V_L(x, (1 − g²)/4)` (Lucas sequence);
* `Phases.lean`: YLC's phases (11) are the ratios `−z̄_k/z_k` (YLC's (13) in this form);
* `Amp.lean`: the failure amplitude is `(∏ c_j) V_L(x, ·)` with `|∏ c_j| = 1/|V_L(1, ·)|`, so
  `|w₀|² = δ² T_L(T_{1/L}(1/δ)√(1 − λ))²` (YLC's asserted identity, FPAA-1), and `|w₁|² = 1 − |w₀|²`;
* `Cheb.lean`: `T_{1/L}`, `γ`, the width and its bound;
* `Eq1.lean`: Eq. (1) on any inner product space, the fixed point, no overcooking, Eq. (3), `δ = 1`;
* `Program.lean`: the program's queries and its run.
`queryBound_proof` takes `C = 6`.
-/

namespace QCertBench.FPAA

open QCertBench.CIRCUIT QCertBench.Query

/-- **Claim `QueryBound`**, with `C = 6`: `l = ⌈B/2⌉` for `B = log(2/δ)/√w`. -/
theorem queryBound_proof : QueryBound := by
  refine ⟨6, fun n w δ hw0 hw1 hδ0 hδ1 => ?_⟩
  set B := Real.log (2 / δ) / Real.sqrt w with hB
  have h2δ : 2 ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) h2δ
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw0
  have hsw1 : Real.sqrt w ≤ 1 := Real.sqrt_le_one.mpr hw1
  have hBlog : Real.log (2 / δ) ≤ B := by
    rw [hB, le_div_iff₀ hsw]
    nlinarith
  have hB6 : (0.6 : ℝ) ≤ B := by
    have := Real.log_two_gt_d9
    linarith
  set l := ⌈B / 2⌉₊ with hl
  have hl1 : B / 2 ≤ l := Nat.le_ceil _
  have hl2 : (l : ℝ) < B / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨l, ?_, (programClaim_proof n l δ).1, fun A O K hA hO hw => ?_⟩
  · push_cast
    linarith
  obtain ⟨hrun, hsucc⟩ := (programClaim_proof n l δ).2.2.2.2 A O K hA hO
  refine ⟨_, hrun, ?_⟩
  have hlam0 : 0 < ROT2.succProb K (act A (ket 0)) := lt_of_lt_of_le hw0 hw
  rw [hsucc hδ0 hδ1 hlam0]
  refine succFormula_ge (succProb_le_one K (AA.norm_act_ket_zero hA)) ?_
  refine width_le_of_log (by omega) hδ0 hδ1 hlam0 ?_
  have hsl : Real.sqrt w ≤ Real.sqrt (ROT2.succProb K (act A (ket 0))) := Real.sqrt_le_sqrt hw
  calc Real.log (2 / δ) / Real.sqrt (ROT2.succProb K (act A (ket 0))) ≤ B :=
        div_le_div_of_nonneg_left hlog0 hsw hsl
    _ ≤ ((2 * l + 1 : ℕ) : ℝ) := by push_cast; linarith

/-- **The theorem of item `FPAA`**: YLC Eq. (1) with the phases of Eq. (11), and the rest of the
frozen `Statement`. -/
theorem statement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Statement E :=
  ⟨gamma_proof, eq1_proof E, fixedPoint_proof E, noOvercook_proof E, widthBound_proof, eq3_proof E,
    grover_proof E, programClaim_proof, queryBound_proof⟩

end QCertBench.FPAA
