import QCertBench.SSOQLSP.Generic
import QCertBench.SSOQLSP.PartialTrace

/-!
# SSOQLSP: the main theorem

`statement : Statement` proves the frozen statement of item `SSOQLSP` (library block `ssoqlsp`):
* `programFacts` (`Semantics.lean`): the output of every program is `R_q ∘ ⋯ ∘ R_1(|ψ₀⟩⟨ψ₀|)`, a density operator,
  with expected total time `∑_j τ_j/2` and every run in the box at most twice that;
* `steps`: Eq. (8), from `Generic.step_bound` with item SSOHAM's `GeneralFamily`, `PosFamily` and item SSOPATH's
  `GeneralPath`, `PosPath`;
* `algorithm1`, `algorithm2`, `algorithm1Pos`, `algorithm2Pos`: the program is one of the model (SSOHAM's `Spectral`:
  Hermitian, norm at most `1`); its output is the method's state (`programFacts`), which `Generic.method1`,
  `Generic.method2` put within `3ε/4` of `|x(1)⟩⟨x(1)|`, resp. `|0⟩|x(1)⟩⟨0|⟨x(1)|`; discarding the ancillas
  (`traceDist_trA_le`, `trA_ketbra_tensor`) maps these to `|x⟩⟨x|` (SSOHAM: `|x(1)⟩ = |+⟩|x⟩`, resp. `|x⟩` for
  `A > 0`); the expected time is SSOTIME's `T1`, resp. `T2`, bounded by its `MainBounds`, and almost every run is at
  most `2T`.
-/

namespace QCertBench.SSOQLSP

open Matrix Set MeasureTheory QCertBench.CIRCUIT
open QCertBench.DENSITY (ketbra IsDensity trA)
open QCertBench.TRACEDIST (traceDist)
open QCertBench.SSOHAM (Ham Ham' Amat bbar xs xpos gapStar sGrid qSteps delta)
open QCertBench.LTQLSP (Af IsPDQLSPMatrix)
open QCertBench.QLSP (IsQLSPMatrix solState)
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## Eq. (8) -/

/-- **The claim `Steps`** (Eq. (8)). -/
theorem steps : Steps := by
  intro n κ ε A b hκ hε _ hb
  refine ⟨delta_sq_le hκ hε, fun hA j hj => ?_, fun hA j hj => ?_⟩
  · exact step_bound hκ hε (SSOHAM.generalFamily n κ A b hA hb).1 (SSOPATH.generalPath n κ A b hA hb).2.2.2 hj
  · exact step_bound hκ hε (fun s hs => ((SSOHAM.posFamily n κ A b hA hb).1 s hs).2.2.2.2.2.2.2.1)
      (SSOPATH.posPath n κ A b hA hb).2.2 hj

/-! ## The times -/

lemma tmax1_pos {κ : ℝ} (hκ : 1 ≤ κ) (ε : ℝ) (j : ℕ) : 0 < 2 * Real.pi / gapStar κ (sGrid κ ε j) :=
  div_pos (by positivity) (SSOTIME.gapStar_pos hκ _)

lemma tmax2_pos {κ : ℝ} (hκ : 1 ≤ κ) (ε : ℝ) (j : ℕ) : 0 < 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j)) :=
  div_pos (by positivity) (Real.sqrt_pos.2 (SSOTIME.gapStar_pos hκ _))

/-- The expected total time of a program on the schedule of algorithm 1 is SSO19's `T` (item SSOTIME's `T1`). -/
lemma expectedTime_eq_T1 {N : ℕ} {κ ε : ℝ} (hκ : 1 ≤ κ) (P : RMProg N) (hq : P.q = qSteps κ ε)
    (ht : ∀ j, P.tmax j = 2 * Real.pi / gapStar κ (sGrid κ ε j)) :
    P.expectedTime = SSOTIME.T1 κ (qSteps κ ε) := by
  have hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j := fun j _ => by rw [ht]; exact tmax1_pos hκ ε j
  rw [P.expectedTime_eq_sum_meanTime hpos, SSOTIME.T1, hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  rfl

/-- The expected total time of a program on the schedule of algorithm 2 is SSO19's `T` (item SSOTIME's `T2`). -/
lemma expectedTime_eq_T2 {N : ℕ} {κ ε : ℝ} (hκ : 1 ≤ κ) (P : RMProg N) (hq : P.q = qSteps κ ε)
    (ht : ∀ j, P.tmax j = 2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) :
    P.expectedTime = SSOTIME.T2 κ (qSteps κ ε) := by
  have hpos : ∀ j ∈ Finset.Icc 1 P.q, 0 < P.tmax j := fun j _ => by rw [ht]; exact tmax2_pos hκ ε j
  rw [P.expectedTime_eq_sum_meanTime hpos, SSOTIME.T2, hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  rfl

/-! ## Algorithm 1 -/

/-- **The claim `Algorithm1`** (p. 3; Eqs. (2), (9)). -/
theorem algorithm1 : Algorithm1 := by
  intro n κ ε A b hA hb hε hε1
  have hκ : 1 ≤ κ := hA.1
  obtain ⟨hgen, -, hx0, hx1⟩ := SSOHAM.generalFamily n κ A b hA hb
  have hpath := (SSOPATH.generalPath n κ A b hA hb).2.2.2
  obtain ⟨-, -, -, -, -, hs0, hsq, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hwf : (alg1 κ ε A b).WellFormed := fun j hj => by
    have hS := hgen _ (hsmem j (Finset.mem_Icc.1 hj).2)
    exact ⟨hS.2.1.isHermitian, hS.2.2.1, tmax1_pos hκ ε j⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (alg1 κ ε A b).q, 0 < (alg1 κ ε A b).tmax j := fun j hj => (hwf j hj).2.2
  have hHT : ∀ j ∈ Finset.Icc 1 (alg1 κ ε A b).q,
      ((alg1 κ ε A b).ham j).IsHermitian ∧ 0 < (alg1 κ ε A b).tmax j := fun j hj => ⟨(hwf j hj).1, (hwf j hj).2.2⟩
  have hET := expectedTime_eq_T1 hκ (alg1 κ ε A b) rfl fun _ => rfl
  refine ⟨hwf, hx0.symm, ?_, hET, ?_, (alg1 κ ε A b).ae_runTime_le hpos⟩
  · have hm := method1 hκ hε hε1 hgen hpath
    rw [hs0, hsq] at hm
    have hout : (alg1 κ ε A b).output =
        RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham (Amat A (sGrid κ ε j)) (bbar b))
          (2 * Real.pi / gapStar κ (sGrid κ ε j)) ρ) (solState (Amat A 0) (bbar b)) (qSteps κ ε) := by
      rw [(alg1 κ ε A b).output_eq_state hHT]
      show RMWEAK.state _ (tensor ONEBITTELE.minus b) (qSteps κ ε) = _
      rw [← hx0]
      rfl
    have htgt : ketbra (solState A b) = trA (ketbra (solState (Amat A 1) (bbar b))) := by
      show ketbra (solState A b) = trA (ketbra (xs A b 1))
      rw [hx1, trA_ketbra_tensor SSOHAM.norm_plus]
    calc traceDist (out1 κ ε A b) (ketbra (solState A b))
        = traceDist (trA (alg1 κ ε A b).output) (trA (ketbra (solState (Amat A 1) (bbar b)))) := by
          rw [htgt]
          rfl
      _ ≤ traceDist (alg1 κ ε A b).output (ketbra (solState (Amat A 1) (bbar b))) := traceDist_trA_le _ _
      _ ≤ 3 / 4 * ε := by rw [hout]; exact hm
      _ ≤ ε := by linarith
  · rw [hET]
    exact (SSOTIME.mainBounds κ ε hκ hε hε1).2.2.1

/-! ## Algorithm 2 -/

/-- **The claim `Algorithm2`** (p. 3; Eqs. (2), (12)). -/
theorem algorithm2 : Algorithm2 := by
  intro n κ ε A b hA hb hε hε1
  have hκ : 1 ≤ κ := hA.1
  obtain ⟨hgen, -, hx0, hx1⟩ := SSOHAM.generalFamily n κ A b hA hb
  have hpath := (SSOPATH.generalPath n κ A b hA hb).2.2.2
  obtain ⟨-, -, -, -, -, hs0, hsq, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hwf : (alg2 κ ε A b).WellFormed := fun j hj => by
    have hS := hgen _ (hsmem j (Finset.mem_Icc.1 hj).2)
    exact ⟨hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, tmax2_pos hκ ε j⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (alg2 κ ε A b).q, 0 < (alg2 κ ε A b).tmax j := fun j hj => (hwf j hj).2.2
  have hHT : ∀ j ∈ Finset.Icc 1 (alg2 κ ε A b).q,
      ((alg2 κ ε A b).ham j).IsHermitian ∧ 0 < (alg2 κ ε A b).tmax j := fun j hj => ⟨(hwf j hj).1, (hwf j hj).2.2⟩
  have hET := expectedTime_eq_T2 hκ (alg2 κ ε A b) rfl fun _ => rfl
  have hinit : (alg2 κ ε A b).init = tensor (ket (0 : Qubits 1)) (xs A b 0) := by
    show tensor (ket (0 : Qubits 1)) (tensor ONEBITTELE.minus b) = _
    rw [hx0]
  refine ⟨hwf, hinit, ?_, hET, ?_, (alg2 κ ε A b).ae_runTime_le hpos⟩
  · have hm := method2 hκ hε hε1 (SSOHAM.norm_bbar hb) hgen hpath
    rw [hs0, hsq] at hm
    have hout : (alg2 κ ε A b).output =
        RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham' (Amat A (sGrid κ ε j)) (bbar b))
          (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ)
          (tensor (ket (0 : Qubits 1)) (solState (Amat A 0) (bbar b))) (qSteps κ ε) := by
      rw [(alg2 κ ε A b).output_eq_state hHT, hinit]
      rfl
    have htgt : ketbra (solState A b) =
        trA (trA (ketbra (tensor (ket (0 : Qubits 1)) (solState (Amat A 1) (bbar b))))) := by
      show ketbra (solState A b) = trA (trA (ketbra (tensor (ket (0 : Qubits 1)) (xs A b 1))))
      rw [trA_ketbra_tensor (norm_ket _), hx1, trA_ketbra_tensor SSOHAM.norm_plus]
    calc traceDist (out2 κ ε A b) (ketbra (solState A b))
        = traceDist (trA (trA (alg2 κ ε A b).output))
            (trA (trA (ketbra (tensor (ket (0 : Qubits 1)) (solState (Amat A 1) (bbar b)))))) := by
          rw [htgt]
          rfl
      _ ≤ traceDist (trA (alg2 κ ε A b).output)
            (trA (ketbra (tensor (ket (0 : Qubits 1)) (solState (Amat A 1) (bbar b))))) :=
          traceDist_trA_le _ _
      _ ≤ traceDist (alg2 κ ε A b).output
            (ketbra (tensor (ket (0 : Qubits 1)) (solState (Amat A 1) (bbar b)))) := traceDist_trA_le _ _
      _ ≤ 3 / 4 * ε := by rw [hout]; exact hm
      _ ≤ ε := by linarith
  · rw [hET]
    exact (SSOTIME.mainBounds κ ε hκ hε hε1).2.2.2

/-! ## The `A > 0` variants -/

/-- **The claim `Algorithm1Pos`** (Supp. p. 8, issue SSO-14). -/
theorem algorithm1Pos : Algorithm1Pos := by
  intro n κ ε A b hA hb hε hε1
  have hκ : 1 ≤ κ := hA.1.1
  obtain ⟨hfam, hx0, hx1⟩ := SSOHAM.posFamily n κ A b hA hb
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, SSOHAM.Spectral (Af A s) b (gapStar κ s) :=
    fun s hs => (hfam s hs).2.2.2.2.2.2.2.1
  have hpath := (SSOPATH.posPath n κ A b hA hb).2.2
  obtain ⟨-, -, -, -, -, hs0, hsq, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hwf : (alg1pos κ ε A b).WellFormed := fun j hj => by
    have hS := hgen _ (hsmem j (Finset.mem_Icc.1 hj).2)
    exact ⟨hS.2.1.isHermitian, hS.2.2.1, tmax1_pos hκ ε j⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (alg1pos κ ε A b).q, 0 < (alg1pos κ ε A b).tmax j :=
    fun j hj => (hwf j hj).2.2
  have hHT : ∀ j ∈ Finset.Icc 1 (alg1pos κ ε A b).q,
      ((alg1pos κ ε A b).ham j).IsHermitian ∧ 0 < (alg1pos κ ε A b).tmax j :=
    fun j hj => ⟨(hwf j hj).1, (hwf j hj).2.2⟩
  have hET := expectedTime_eq_T1 hκ (alg1pos κ ε A b) rfl fun _ => rfl
  refine ⟨hwf, hx0.symm, ?_, hET, ?_, (alg1pos κ ε A b).ae_runTime_le hpos⟩
  · have hm := method1 hκ hε hε1 hgen hpath
    rw [hs0, hsq] at hm
    have hout : (alg1pos κ ε A b).output =
        RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham (Af A (sGrid κ ε j)) b)
          (2 * Real.pi / gapStar κ (sGrid κ ε j)) ρ) (solState (Af A 0) b) (qSteps κ ε) := by
      have hx0' : solState (Af A 0) b = b := hx0
      rw [(alg1pos κ ε A b).output_eq_state hHT, hx0']
      rfl
    have htgt : ketbra (solState A b) = ketbra (solState (Af A 1) b) := by
      show ketbra (solState A b) = ketbra (xpos A b 1)
      rw [hx1]
    calc traceDist (out1pos κ ε A b) (ketbra (solState A b))
        = traceDist (alg1pos κ ε A b).output (ketbra (solState (Af A 1) b)) := by
          rw [htgt]
          rfl
      _ ≤ 3 / 4 * ε := by rw [hout]; exact hm
      _ ≤ ε := by linarith
  · rw [hET]
    exact (SSOTIME.mainBounds κ ε hκ hε hε1).2.2.1

/-- **The claim `Algorithm2Pos`** (Supp. p. 8, issue SSO-14). -/
theorem algorithm2Pos : Algorithm2Pos := by
  intro n κ ε A b hA hb hε hε1
  have hκ : 1 ≤ κ := hA.1.1
  obtain ⟨hfam, hx0, hx1⟩ := SSOHAM.posFamily n κ A b hA hb
  have hgen : ∀ s ∈ Icc (0 : ℝ) 1, SSOHAM.Spectral (Af A s) b (gapStar κ s) :=
    fun s hs => (hfam s hs).2.2.2.2.2.2.2.1
  have hpath := (SSOPATH.posPath n κ A b hA hb).2.2
  obtain ⟨-, -, -, -, -, hs0, hsq, -, hsmem⟩ := SSOHAM.grid κ ε hκ hε
  have hwf : (alg2pos κ ε A b).WellFormed := fun j hj => by
    have hS := hgen _ (hsmem j (Finset.mem_Icc.1 hj).2)
    exact ⟨hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, tmax2_pos hκ ε j⟩
  have hpos : ∀ j ∈ Finset.Icc 1 (alg2pos κ ε A b).q, 0 < (alg2pos κ ε A b).tmax j :=
    fun j hj => (hwf j hj).2.2
  have hHT : ∀ j ∈ Finset.Icc 1 (alg2pos κ ε A b).q,
      ((alg2pos κ ε A b).ham j).IsHermitian ∧ 0 < (alg2pos κ ε A b).tmax j :=
    fun j hj => ⟨(hwf j hj).1, (hwf j hj).2.2⟩
  have hET := expectedTime_eq_T2 hκ (alg2pos κ ε A b) rfl fun _ => rfl
  have hinit : (alg2pos κ ε A b).init = tensor (ket (0 : Qubits 1)) (xpos A b 0) := by
    show tensor (ket (0 : Qubits 1)) b = _
    rw [hx0]
  refine ⟨hwf, hinit, ?_, hET, ?_, (alg2pos κ ε A b).ae_runTime_le hpos⟩
  · have hm := method2 hκ hε hε1 hb hgen hpath
    rw [hs0, hsq] at hm
    have hout : (alg2pos κ ε A b).output =
        RMWEAK.state (fun j ρ => RANDDEPHASE.randEvol (Ham' (Af A (sGrid κ ε j)) b)
          (2 * Real.pi / Real.sqrt (gapStar κ (sGrid κ ε j))) ρ)
          (tensor (ket (0 : Qubits 1)) (solState (Af A 0) b)) (qSteps κ ε) := by
      rw [(alg2pos κ ε A b).output_eq_state hHT, hinit]
      rfl
    have htgt : ketbra (solState A b) = trA (ketbra (tensor (ket (0 : Qubits 1)) (solState (Af A 1) b))) := by
      show ketbra (solState A b) = trA (ketbra (tensor (ket (0 : Qubits 1)) (xpos A b 1)))
      rw [trA_ketbra_tensor (norm_ket _), hx1]
    calc traceDist (out2pos κ ε A b) (ketbra (solState A b))
        = traceDist (trA (alg2pos κ ε A b).output)
            (trA (ketbra (tensor (ket (0 : Qubits 1)) (solState (Af A 1) b)))) := by
          rw [htgt]
          rfl
      _ ≤ traceDist (alg2pos κ ε A b).output (ketbra (tensor (ket (0 : Qubits 1)) (solState (Af A 1) b))) :=
          traceDist_trA_le _ _
      _ ≤ 3 / 4 * ε := by rw [hout]; exact hm
      _ ≤ ε := by linarith
  · rw [hET]
    exact (SSOTIME.mainBounds κ ε hκ hε hε1).2.2.2

/-! ## The main theorem -/

/-- **The statement of item `SSOQLSP`**: the two algorithms of SSO19 in the Hamiltonian-evolution model, for
general `A` and for `A > 0`, with the error (2), the step bound (8), the expected times (9), (12) and the run bound
`2T`, together with the semantics and cost of every program of the model. -/
theorem statement : Statement :=
  ⟨programFacts, steps, algorithm1, algorithm2, algorithm1Pos, algorithm2Pos⟩

end

end QCertBench.SSOQLSP
