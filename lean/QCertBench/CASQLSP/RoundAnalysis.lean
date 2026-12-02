import QCertBench.CASQLSP.Round

/-!
# CASQLSP: the analysis of one round

`round_analysis`: for unitaries `U_b`, `U_A` with `A = ⟨0^s|U_A|0^s⟩` invertible and `‖A⁻¹‖ ≤ κ`, one
round succeeds with probability at least `1/2`, and after success the natural register is within
`ε` of `|1⟩|0⟩|0^m⟩ ⊗ u·kEnd = |1⟩|0⟩|0^m⟩|0⟩|0⟩ ⊗ u x̂` for a phase `u`, `x̂ = A⁻¹b'/‖A⁻¹b'‖`,
`b' = U_b|0⟩`. The pieces: `adiabatic_stage` (error `1/8`, `σ_z` symmetry), item `QEVT`'s `branch`
(the filter's block is `R_ℓ(H(1))`), `filter_vec` (`‖R_ℓ k‖ ≥ 13/16`, normalized error `ε`).
-/

namespace QCertBench.CASQLSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.BLOCKENC
  QCertBench.DISCADIAB
open QCertBench.QSP (anc)
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv)
open QCertBench.QEVT (avgBlock)
open QCertBench.EIGFILTER (Rpoly)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {s n : ℕ}

lemma tensor_sub_right {a b : ℕ} (u : State a) (v v' : State b) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z; simp [tensor_apply, mul_sub]

lemma PiB_lift0 (k : State (Sy n)) : act (PiB s n) (lift0 k) = lift0 k := by
  rw [lift0_eq, act_eq_mv, PiB, zeroProj, mv_mul, ← mv_mul (zeroIn (Ma s) (Sy n))ᴴ,
    zeroIn_conjTranspose_mul_self]
  congr 1; ext i; simp [mv]

lemma norm_PiB_le : ‖PiB s n‖ ≤ 1 :=
  norm_starProj_le ⟨zeroProj_sq, zeroProj_ct⟩

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

lemma act_walkC (hBu : B ∈ unitaryGroup (Qubits n) ℂ) (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ)
    (κ : ℝ) :
    act ((walkC s n κ).eval (bx B UA)) (ket 0) =
      act (evolution (walk (Rw s n) (Vw (UA ()) (act B (ket 0)) (phis (aκ κ) (Tad κ)))) (Tad κ))
        (lift0 (kStart (act B (ket 0)))) := by
  rw [walkC, AA.Program.eval_append, AA.act_mul_apply, act_prepC, eval_evoC B UA hBu hUA]

/-- **One round: success probability at least `1/2`, error `ε` after success.** -/
theorem round_analysis (hBu : B ∈ unitaryGroup (Qubits n) ℂ)
    (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hA : IsUnit (block (UA ()))) (hAinv : ‖(block (UA ()))⁻¹‖ ≤ κ) :
    1 / 2 ≤ prob (measProj (wM s n)) (act ((roundN s n κ ε).eval (bx B UA)) (ket 0)) (aM s) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧
        ‖post (measProj (wM s n)) (act ((roundN s n κ ε).eval (bx B UA)) (ket 0)) (aM s) -
          tensor (ket ![1]) (tensor (ket ![0]) (lift0 (u • kEnd (block (UA ())) (act B (ket 0)))))‖ ≤
          ε := by
  set b' := act B (ket 0) with hb'def
  have hb' : ‖b'‖ = 1 := AA.norm_act_ket_zero hBu
  set A := block (UA ()) with hAdef
  -- the walk
  set ψ := act ((walkC s n κ).eval (bx B UA)) (ket 0) with hψ
  have hψ' := act_walkC B UA hBu hUA κ
  obtain ⟨hZ, c, hc, hd⟩ := adiabatic_stage hUA hb' hA hκ hAinv
  rw [← hψ', ← hψ] at hZ hd
  set k := mv (zeroIn (Ma s) (Sy n))ᴴ ψ with hk
  have hPi : act (PiB s n) ψ = lift0 k := by
    rw [hk, lift0_eq, act_eq_mv, ← mv_mul]; rfl
  have hZk : act (anc Zm 1) k = k := by
    have hcomm : act (Zbe s n) (act (PiB s n) ψ) = act (PiB s n) (act (Zbe s n) ψ) := by
      have hR := Rw_Zbe (s := s) (n := n)
      have hP : Zbe s n * PiB s n = PiB s n * Zbe s n := by
        have e : PiB s n = (1 / 2 : ℂ) • (Rw s n + 1) := by
          rw [Rw, Rz, sub_add_cancel, smul_smul]; norm_num
        rw [e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← hR, mul_one, one_mul]
      rw [← AA.act_mul_apply, hP, AA.act_mul_apply]
    rw [hZ, hPi, Zbe_lift0] at hcomm
    exact lift0_inj hcomm
  have hkc : ‖k - c • kEnd A b'‖ ≤ 1 / 8 := by
    have e : lift0 (s := s) (k - c • kEnd A b') = act (PiB s n) (ψ - c • lift0 (kEnd A b')) := by
      rw [map_sub, map_smul, hPi, PiB_lift0, lift0, lift0, lift0, tensor_sub_right, tensor_smul_right]
    have h1 := norm_lift0 (s := s) (k - c • kEnd A b')
    rw [e] at h1
    rw [← h1]
    refine (norm_act_le _ _).trans ?_
    calc ‖PiB s n‖ * ‖ψ - c • lift0 (kEnd A b')‖ ≤ 1 * (1 / 8) :=
          mul_le_mul norm_PiB_le hd (norm_nonneg _) zero_le_one
      _ = 1 / 8 := one_mul _
  -- the filter's block
  have hBE : IsBlockEncoding 1 (Ma s) 0 (Hfin A b') (Vfin B UA) := by
    refine ⟨Vfin_mem B UA hBu hUA, one_pos, le_rfl, ?_⟩
    rw [Vfin, block_Vw, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  have hH := Htil_isHermitian (Real.pi / 2) A (Pb_ct b')
  have hHn := EIGFILTER.norm_le_of_exact hBE
  obtain ⟨Qc, hre, hAch⟩ := phasesF_good hκ hε hε1
  have hbr := QEVT.branch hBE hH hHn hre hAch (hasParity_R κ ε hκ)
  have havg : avgBlock (act (Vfin B UA)) (phasesF κ ε) = Rfil A b' κ ε := by
    have h0 : ‖avgBlock (act (Vfin B UA)) (phasesF κ ε) -
        aeval (((1 : ℝ) : ℂ)⁻¹ • Hfin A b') (Rpoly (ellF κ ε) (dtF κ))‖ ≤ 0 := by
      simpa using hbr
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h0), Complex.ofReal_one, inv_one, one_smul]
    rfl
  -- the filter on `k`
  obtain ⟨hw, u, hu, hout⟩ := filter_vec hA hb' hκ hAinv hHn hε hε1 hZk hc hkc
  have hm := measured_roundN B UA hBu hUA κ ε
  rw [← hψ, ← hk, havg] at hm
  set w := act (Rfil A b' κ ε) k with hwdef
  have hnorm : ‖measProj (wM s n) (aM s) (act ((roundN s n κ ε).eval (bx B UA)) (ket 0))‖ = ‖w‖ := by
    rw [hm, norm_tensor, norm_tensor, norm_ket, norm_ket, norm_lift0, one_mul, one_mul]
  refine ⟨?_, u, hu, ?_⟩
  · rw [prob, hnorm]
    nlinarith
  · rw [post, hnorm, hm, ← tensor_smul_right, ← tensor_smul_right, ← lift0_smul, ← tensor_sub_right,
      ← tensor_sub_right, lift0, lift0, ← tensor_sub_right, norm_tensor, norm_tensor, norm_tensor,
      norm_ket, norm_ket, norm_ket, one_mul, one_mul, one_mul]
    exact hout

end Eval

end

end QCertBench.CASQLSP
