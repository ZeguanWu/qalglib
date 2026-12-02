import QCertBench.SSOSIM.Error
import QCertBench.SSOSIM.Implement

/-!
# SSOSIM: the main theorem

`error` (claim (1) of block `ssosim`), `ssosim`, `ssogates` and `statement` (the frozen `Statement.lean`).
-/

namespace QCertBench.SSOSIM

open Matrix QCertBench.CIRCUIT QCertBench.Query QCertBench.DENSITY QCertBench.TRACEDIST
open QCertBench.SSOORACLE (Box size access sys selV Ubar IsValXor)
open QCertBench.QLSP (IsQLSPMatrix solState)

noncomputable section

/-- **Claim (1) of block `ssosim`**: the output is a density operator within `ε` of `|x⟩⟨x|`. -/
theorem error {n p d w CM : ℕ} {code : Sparse.ValueCode p} {κ ε : ℝ}
    {Mx My : ℕ → Circuit Gate (((1 + 1 + p) + 1) + w)} (I : Impl n p)
    (hD : Data n d p w CM code κ ε Mx My) (hI : I.IsValid d CM code κ ε)
    (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : ∀ i, Op (size n p i)) (b : State n)
    (hA : IsQLSPMatrix κ A) (hb : ‖b‖ = 1) (hval : IsValXor code A (O .val))
    (hpos : Sparse.IsPositionOracle (s := d) A pos (O .pos)) (hUb : SSOLCU.IsU (O .ub))
    (hb' : act (O .ub) (ket 0) = b) :
    IsDensity (I.output d κ ε O) ∧ traceDist (I.output d κ ε O) (ketbra (solState A b)) ≤ ε := by
  obtain ⟨-, -, hκ, hε0, hε1, -⟩ := hD
  have hex : ∀ j, ∃ Ux Uy : Op ((1 + n) + SSOLCU.L n), j ∈ Finset.Icc 1 (steps κ ε) →
      SSOLCU.IsU Ux ∧ SSOLCU.IsU Uy ∧ SSOLCU.IsPad d A (sPt κ ε j) (SSOORACLE.padF d pos) ∧
        SSOLCU.IsUx d A (sPt κ ε j) (SSOORACLE.padF d pos) SSOLCU.gX Ux ∧
        SSOLCU.IsUy d A (sPt κ ε j) (SSOORACLE.padF d pos) Uy ∧
        MCGATE.CleanImpl (interp O) (I.CS j) (controlled (selV Ux Uy (Ubar (O .ub)))) ∧
        MCGATE.CleanImpl (interp O) (I.CSi j) (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ) := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 (steps κ ε)
    · obtain ⟨Ux, Uy, h⟩ := (hI.2 j hj).2.2.2.2.2.2 A pos O b hA.2.1 hval hpos hUb hb'
      exact ⟨Ux, Uy, fun _ => h⟩
    · exact ⟨1, 1, fun h => absurd h hj⟩
  choose Ux Uy hU using hex
  have hSL := SSOLCU.statement
  set Ht : ℕ → Op (sys n) := fun j => kron (SSOHAM.H' A b (sPt κ ε j)) (SSOLCU.P n) with hHt
  have hHh : ∀ j, (Ht j).IsHermitian := fun j => hSL.2.2.2.2.2.2.2.2.1 n A b (sPt κ ε j) hA.2.1
  have hH : ∀ j ∈ Finset.Icc 1 (steps κ ε),
      TAYLORSIM.ham (fun _ => weight d) (Hs (Ux j) (Uy j) (Ubar (O .ub))) = Ht j := fun j hj => by
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hU j hj
    exact ham_eq (hSL.2.2.2.2.2.2.1 n d A b (sPt κ ε j) (SSOORACLE.padF d pos) (Ux j) (Uy j) (Ubar (O .ub))
      hA.2.1 h3 h1 h2 h4 h5 hb (isU_Ubar hUb) (act_Ubar hb'))
  set δ := TAYLORSIM.stepError (totalSegs d κ ε * Real.log 2) (ε / 2) with hδ
  set ψ₀ : State (sys n) := tensor (tensor (ket 0 : State 1) (tensor ONEBITTELE.minus b)) (SSOLCU.zt n) with hψ₀
  have hstart : Program.run O I.start (ket 0) = ψ₀ := hI.1.2.2.2 O b hb'
  have hψ : ‖ψ₀‖ = 1 := by
    rw [hψ₀, norm_tensor, norm_tensor, norm_tensor, norm_ket, SSOHAM.norm_minus, hb, SSOLCU.zt, norm_ket]
    norm_num
  set G : ℕ → Op (sys n) := RMWEAK.state (I.step d κ ε O) (Program.run O I.start (ket 0)) with hG
  set Id : ℕ → Op (sys n) := RMWEAK.state (fun j σ => RANDDEPHASE.randEvol (Ht j) (tau κ ε j) σ) ψ₀ with hId
  have hIdD := SSOQLSP.isDensity_state Ht (tau κ ε) ψ₀ hψ (steps κ ε) (fun j _ => ⟨hHh j, tau_pos hκ j⟩)
  have key : ∀ k ≤ steps κ ε,
      traceDist (G k) (Id k) ≤ 28 * δ * ∑ j ∈ Finset.Icc 1 k, (segs d κ ε j : ℝ) ∧ IsDensity (G k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : G 0 = Id 0 := by
        show ketbra _ = ketbra _
        rw [hstart]
      refine ⟨by rw [h0]; simp [traceDist, DIAMOND.traceNorm_zero], ?_⟩
      show IsDensity (ketbra _)
      rw [hstart]
      exact isDensity_ketbra hψ
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hj : k + 1 ∈ Finset.Icc 1 (steps κ ε) := Finset.mem_Icc.2 ⟨by omega, hk⟩
      obtain ⟨h1, h2, -, -, -, h6, h7⟩ := hU (k + 1) hj
      have hb1 := step_bound I hκ hε0 O (k + 1) h1 h2 hUb h6 h7 (hH (k + 1) hj) (hHh (k + 1)) (G k) (Id k)
        (hIdD k (by omega))
      refine ⟨?_, step_density I hκ O (k + 1) h1 h2 hUb h6 h7 ih2⟩
      show traceDist (I.step d κ ε O (k + 1) (G k))
        (RANDDEPHASE.randEvol (Ht (k + 1)) (tau κ ε (k + 1)) (Id k)) ≤ _
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith
  obtain ⟨hq1, hq2⟩ := key (steps κ ε) le_rfl
  have hq1' : (1 : ℝ) ≤ steps κ ε := by
    exact_mod_cast (SSOHAM.statement.2.2.2.2.2 κ (ε / 2) hκ (by linarith)).1
  have hR1 : (1 : ℝ) ≤ totalSegs d κ ε := hq1'.trans (le_totalSegs hκ)
  have hsum : ∑ j ∈ Finset.Icc 1 (steps κ ε), (segs d κ ε j : ℝ) = totalSegs d κ ε := by
    unfold totalSegs
    push_cast
    rfl
  have hδR : 28 * δ * totalSegs d κ ε = ε / 2 := by
    rw [hδ, TAYLORSIM.stepError, numSeg_totalSegs, max_eq_left hR1]
    field_simp
  obtain ⟨hWF, -, herr, -⟩ := SSOQLSP.statement.2.2.2.1 n κ (ε / 2) A b hA hb (by linarith) (by linarith)
  have hout : (SSOQLSP.alg2 κ (ε / 2) A b).output =
      RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (SSOHAM.H' A b (sPt κ ε j)) (tau κ ε j) ρ)
        (tensor (ket 0) (tensor ONEBITTELE.minus b)) (steps κ ε) :=
    SSOQLSP.RMProg.output_eq_state _ fun j hj => ⟨(hWF j hj).1, (hWF j hj).2.2⟩
  have hIdq : Id (steps κ ε) = kron (SSOQLSP.alg2 κ (ε / 2) A b).output (SSOLCU.P n) := by
    rw [hout]
    exact ideal_eq (fun j => SSOHAM.H' A b (sPt κ ε j)) (tau κ ε)
      (fun j t => (hSL.2.2.2.2.2.2.2.2.2 n A b (sPt κ ε j) t).1) _ _
  have hclose : traceDist (I.output d κ ε O) (SSOQLSP.out2 κ (ε / 2) A b) ≤ ε / 2 := by
    unfold Impl.output SSOQLSP.out2
    rw [← trB_kron_P (SSOQLSP.alg2 κ (ε / 2) A b).output, ← hIdq]
    refine (SSOQLSP.traceDist_trA_le _ _).trans ((SSOQLSP.traceDist_trA_le _ _).trans
      ((traceDist_trB_le _ _).trans ?_))
    rw [← hδR, ← hsum]
    exact hq1
  refine ⟨hq2.trB.trA.trA, ?_⟩
  linarith [TAYLORSIM.traceDist_triangle (I.output d κ ε O) (SSOQLSP.out2 κ (ε / 2) A b)
    (ketbra (solState A b))]

/-- `64/ε ≤ R`. -/
lemma le_totalSegs_64 {d : ℕ} {κ ε : ℝ} (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    64 / ε ≤ totalSegs d κ ε := by
  have hL := two_le_log_twelve_mul hκ
  have hq := (steps_bounds hκ hε0 hε1).1
  have h : 64 / ε ≤ 16 * Real.log (12 * κ) ^ 2 / ε := div_le_div_of_nonneg_right (by nlinarith) hε0.le
  exact h.trans (hq.trans (le_totalSegs hκ))

/-- `KR ≤ 39696 C_K (dκ/ε) log²(12dκ/ε)`, with `K ≥ 1` and `R ≥ 1`. -/
lemma KR_bound {CK : ℝ} (hCK0 : 0 < CK)
    (hCK : ∀ T ε' : ℝ, 0 < ε' → 0 < T → Real.exp 1 * ε' < TAYLORSIM.numSeg T →
      (TAYLORSIM.order T ε' : ℝ) ≤
        CK * (Real.log (TAYLORSIM.numSeg T / ε') / Real.log (Real.log (TAYLORSIM.numSeg T / ε'))))
    {d : ℕ} {κ ε : ℝ} (hd : 1 ≤ d) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (order d κ ε : ℝ) * totalSegs d κ ε ≤ 39696 * CK * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2 ∧
      (1 : ℝ) ≤ order d κ ε ∧ (1 : ℝ) ≤ totalSegs d κ ε := by
  have h64 := le_totalSegs_64 (d := d) hκ hε0 hε1
  have hR1 : (1 : ℝ) ≤ totalSegs d κ ε := le_trans (by rw [le_div_iff₀ hε0]; linarith) h64
  refine ⟨KR_le (by exact_mod_cast hd) hκ hε0 hε1 (sum_tau_nonneg hκ) (sum_tau_le hκ hε0 hε1)
    (steps_bounds hκ hε0 hε1).2 (totalSegs_le hκ) (by linarith) (order_le hCK hCK0 hε0 hε1 h64) hCK0,
    by exact_mod_cast one_le_order d κ hε0, hR1⟩

/-- **Block `ssosim`.** -/
theorem ssosim : Ssosim := by
  obtain ⟨CK, hCK0, hCK⟩ := TAYLORSIM.statement.2.2.2.2.1
  refine ⟨2000000 * CK, by positivity, fun n d p w CM code κ ε Mx My I hD hI A pos O b hA hb hval hpos hUb hb' =>
    ?_⟩
  obtain ⟨h1, h2⟩ := error I hD hI A pos O b hA hb hval hpos hUb hb'
  obtain ⟨hd1, -, hκ, hε0, hε1, -⟩ := hD
  refine ⟨h1, h2, fun t i c => I.calls_eq hI t i c, fun t => I.queries_eq hI t, totalSegs_le hκ,
    sum_tau_eq hκ A b, ?_⟩
  obtain ⟨hKR, hK1, hR1⟩ := KR_bound hCK0 (fun T ε' h₁ h₂ h₃ => (hCK T ε' h₁).2 h₂ h₃) hd1 hκ hε0 hε1
  have hX : 0 ≤ ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : 0 ≤ (d : ℝ) * κ / ε := by positivity
    positivity
  push_cast
  have h43 : 42 * (order d κ ε : ℝ) * totalSegs d κ ε + 1 ≤ 43 * ((order d κ ε : ℝ) * totalSegs d κ ε) := by
    nlinarith
  nlinarith

/-- **Block `ssogates`.** -/
theorem ssogates : Ssogates := by
  obtain ⟨CK, hCK0, hCK⟩ := TAYLORSIM.statement.2.2.2.2.1
  refine ⟨500000000 * CK, by positivity, fun n d p w CM code κ ε Mx My I hD hI => ?_⟩
  obtain ⟨hd1, -, hκ, hε0, hε1, -⟩ := hD
  obtain ⟨g1, g2⟩ := I.gatesTwoQubit hI hε0
  refine ⟨g1, g2, fun t => ⟨I.gates_le hI hε0 t, ?_⟩⟩
  obtain ⟨hKR, hK1, hR1⟩ := KR_bound hCK0 (fun T ε' h₁ h₂ h₃ => (hCK T ε' h₁).2 h₂ h₃) hd1 hκ hε0 hε1
  have hG : (I.gates d κ ε t : ℝ) ≤ (totalSegs d κ ε : ℝ) *
      (3 * order d κ ε * (4000 * ((n : ℝ) + 1) + 70 * CM) + (480 * order d κ ε + 80)) + 2 := by
    exact_mod_cast I.gates_le hI hε0 t
  set K : ℝ := (order d κ ε : ℝ)
  set R : ℝ := (totalSegs d κ ε : ℝ)
  set N : ℝ := (n : ℝ) + 1 + CM
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCM0 : (0 : ℝ) ≤ CM := Nat.cast_nonneg CM
  have hKR1 : 1 ≤ K * R := by nlinarith
  have hRKR : R ≤ K * R := by nlinarith
  have h5 : 0 ≤ K * R * n := by positivity
  have h6 : 0 ≤ K * R * CM := by positivity
  have hstep : R * (3 * K * (4000 * ((n : ℝ) + 1) + 70 * CM) + (480 * K + 80)) + 2 ≤ 12562 * (K * R) * N := by
    simp only [N]
    nlinarith
  have hN : 1 ≤ N := by simp only [N]; linarith
  have hX : 0 ≤ ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : 0 ≤ (d : ℝ) * κ / ε := by positivity
    positivity
  have hfin : 12562 * (K * R) * N ≤
      12562 * (39696 * CK * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2) * N := by
    have := mul_le_mul_of_nonneg_right hKR (by linarith : (0 : ℝ) ≤ N)
    linarith
  have e : 500000000 * CK * ((d : ℝ) * κ * N / ε) * Real.log (12 * d * κ / ε) ^ 2 =
      500000000 * CK * (((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2) * N := by ring
  calc (I.gates d κ ε t : ℝ) ≤ 12562 * (K * R) * N := hG.trans hstep
    _ ≤ 12562 * (39696 * CK * ((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2) * N := hfin
    _ ≤ 500000000 * CK * (((d : ℝ) * κ / ε) * Real.log (12 * d * κ / ε) ^ 2) * N := by
        have := mul_nonneg (mul_nonneg hCK0.le hX) (by linarith : (0 : ℝ) ≤ N)
        nlinarith
    _ = 500000000 * CK * ((d : ℝ) * κ * N / ε) * Real.log (12 * d * κ / ε) ^ 2 := e.symm

/-- **The main theorem of item `SSOSIM`** (the statement frozen on 2026-11-28). -/
theorem statement : Statement :=
  ⟨implementable, ssosim, ssogates⟩

end

end QCertBench.SSOSIM
