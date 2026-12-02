import QCertBench.AGGWTOMO.Prop22a

/-!
# AGGWTOMO: Proposition 22

* `fAmp_eq_dot`: the diagonal of `Ŵ` is `⟨x, g⟩` with `g_j = ℜ(ζα_j)/√d`, exactly.
* `runProg`: Corollary 9's run with `W = Ŵ` inlined, calling `U`; `runZ_bad_le`: each coordinate of
  one run misses `8g_j` by more than `24/B` with probability at most `1/3`; `queries_runProg`: the run
  makes `2Q` calls of `U` (all controlled) for Corollary 9's `Q` calls of `W`.
* `proposition22`: AGGW22 Proposition 22, first part.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD QCertBench.KPTOMO Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

section Lin

variable {m d b : ℕ}

/-- The gradient `g_j = ℜ(ζ α_j)/√d` of the diagonal of `Ŵ`. -/
def gZ (ζ : ℂ) (U : Op m) (d : ℕ) : Fin d → ℝ :=
  fun j => (ζ * amp U (labelOf m j)).re / Real.sqrt d

lemma fAmp_eq_dot (hdm : d ≤ 2 ^ m) (ζ : ℂ) (U : Op m) (x : Qubits (d * b)) :
    fAmp ζ U x = gZ ζ U d ⬝ᵥ gridVec x := by
  have hc : cAmp U x = ∑ i, amp U i * (((Real.sqrt d)⁻¹ * coef x i : ℝ) : ℂ) := by
    rw [cAmp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, phiAmp_apply]
    simp [amp, Complex.conj_ofReal]
  rw [fAmp, hc, Finset.mul_sum, Complex.re_sum]
  simp_rw [← mul_assoc, Complex.re_mul_ofReal]
  have hterm : ∀ i : Qubits m, (ζ * amp U i).re * ((Real.sqrt d)⁻¹ * coef x i) =
      if h : toNat i < d then gZ ζ U d ⟨toNat i, h⟩ * gridVec x ⟨toNat i, h⟩ else 0 := by
    intro i
    unfold coef gZ
    split_ifs with h
    · rw [labelOf_toNat]
      ring
    · simp
  simp_rw [hterm]
  rw [sum_dLabels hdm (fun j => gZ ζ U d j * gridVec x j), dotProduct]

lemma nearLinear_fAmp (hdm : d ≤ 2 ^ m) {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) (U : Op m) :
    NearLinear (d := d) (b := b) ε (fAmp ζ U) (gZ ζ U d) := by
  classical
  unfold NearLinear
  have h : ∀ x : Qubits (d * b),
      |fAmp ζ U x - gZ ζ U d ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) := by
    intro x
    rw [fAmp_eq_dot hdm, sub_self, abs_zero]
    have := Real.pi_pos
    unfold cor9Beta
    positivity
  have h0 : (Finset.univ.filter fun x : Qubits (d * b) =>
      ¬ |fAmp ζ U x - gZ ζ U d ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ => not_not.2 (h x)
  rw [h0, Finset.card_empty, Nat.cast_zero]
  unfold cor9Beta
  positivity

end Lin

/-! ## One run -/

section Run

variable {m d : ℕ}

/-- Corollary 9's run with `W = Ŵ` (phase `ζ`) replaced by programs calling `U`. -/
def runProg (m d : ℕ) (hd : 1 ≤ d) (ε9 : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (P : Prog (1 + (1 + (1 + m)) + d * gradBits ε9)
      ((1 + (1 + (1 + (1 + (1 + m))))) + d * gradBits ε9)) :
    Prog m (1 + ((1 + (1 + (1 + (1 + (1 + m))))) + d * gradBits ε9)) :=
  inline (cor9Run d (gradBits ε9) (1 + (1 + (1 + m))) P)
    (cProg m (d * gradBits ε9) hζ fun x => (ampU_spec (m := m) hd x).1)
    (dProg m (d * gradBits ε9) hζ fun x => (ampU_spec (m := m) hd x).1)

/-- The `j`-th coordinate of a run's outcome, read as `8k_j`. -/
def readout {m d b : ℕ} (j : Fin d) (z : Qubits (1 + ((1 + (1 + (1 + (1 + (1 + m))))) + d * b))) :
    ℝ :=
  8 * gridVec (sysPart (sysPart z)) j

theorem runZ_bad_le (hd : 1 ≤ d) (hdm : d ≤ 2 ^ m) {ε9 : ℝ} (hε : 0 < ε9) (hε1 : ε9 ≤ 1 / 6)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (P : Prog (1 + (1 + (1 + m)) + d * gradBits ε9)
      ((1 + (1 + (1 + (1 + (1 + m))))) + d * gradBits ε9))
    (hP : ∀ (A : Op (d * gradBits ε9)) (W : Op (1 + (1 + (1 + m)) + d * gradBits ε9)),
      IsBlockEncoding 1 (1 + (1 + (1 + m))) 0 A W → A.IsHermitian →
      IsBlockEncoding 1 (1 + (1 + (1 + (1 + (1 + m))))) eps5
        (NormedSpace.exp ((Complex.I * (time9 (gradBits ε9) : ℂ)) • A))
        (QAlg.eval (fun _ => W) P))
    (hPf : Prog.calls .fwd P = 0) (hPi : Prog.calls .inv P = 0)
    {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (j : Fin d) :
    setProb (act (QAlg.eval (fun _ => U) (runProg m d hd ε9 hζ P)) (ket 0))
        (univ.filter fun z => sysPart z ∈
          badSet d (1 + (1 + (1 + m))) (gradBits ε9) (gZ ζ U d) j) ≤ 1 / 3 := by
  classical
  obtain ⟨-, hB2⟩ := gradBits_bounds hε hε1
  have hb4 : 4 ≤ gradBits ε9 := (gradBits_ge hε hε1).trans' (by norm_num)
  have hV : ∀ x : Qubits (d * gradBits ε9), ampU m hd x ∈ unitaryGroup (Qubits (1 + m)) ℂ :=
    fun x => (ampU_spec hd x).1
  have hf : Prog.calls .fwd (cor9Run d (gradBits ε9) (1 + (1 + (1 + m))) P) = 0 := by
    rw [calls_cor9Run, hPf]
  have hi : Prog.calls .inv (cor9Run d (gradBits ε9) (1 + (1 + (1 + m))) P) = 0 := by
    rw [calls_cor9Run, hPi]
  have hrun := act_inline U (What ζ U (ampU m hd)) _ _ (act_cProg hζ hV U) (act_dProg hζ hV U)
    (cor9Run d (gradBits ε9) (1 + (1 + (1 + m))) P) hf hi (ket 0)
  rw [runProg, ket_zero_eq_tensor, hrun]
  rw [setProb_tensor_mem]
  have h := run_bad_le hε hε1 hb4 hB2 P hP (What ζ U (ampU m hd)) (fAmp ζ U) (gZ ζ U d)
    (block_what hd hζ hU) (nearLinear_fAmp hdm hε ζ U) j
  rw [setProb] at h
  exact h

lemma queries_inline_two {k N : ℕ} (P : Prog k N) (C D : Prog m (1 + (1 + k)))
    (hf : Prog.calls .fwd P = 0) (hi : Prog.calls .inv P = 0)
    (hC : Prog.calls .fwd C = 0 ∧ Prog.calls .inv C = 0 ∧ Prog.calls .ctrl C = 1 ∧
      Prog.calls .ctrlInv C = 1)
    (hD : Prog.calls .fwd D = 0 ∧ Prog.calls .inv D = 0 ∧ Prog.calls .ctrl D = 1 ∧
      Prog.calls .ctrlInv D = 1) :
    QAlg.queries (inline P C D) = 2 * QAlg.queries P ∧
      Prog.calls .fwd (inline P C D) = 0 ∧ Prog.calls .inv (inline P C D) = 0 := by
  rw [queries_eq_calls, queries_eq_calls P, calls_inline _ _ _ _ hf hi,
    calls_inline _ _ _ _ hf hi, calls_inline _ _ _ _ hf hi, calls_inline _ _ _ _ hf hi, hf, hi,
    hC.1, hC.2.1, hC.2.2.1, hC.2.2.2, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2]
  refine ⟨by ring, by ring, by ring⟩

lemma counts_ctrlImpl (m s : ℕ) (b₁ b₂ : Fin 2)
    (G₁ G₂ G₃ : {M : Op (1 + (1 + (1 + m)) + s) // M ∈ unitaryGroup (Qubits _) ℂ}) :
    Prog.calls .fwd (ctrlImpl m s b₁ b₂ G₁ G₂ G₃) = 0 ∧
      Prog.calls .inv (ctrlImpl m s b₁ b₂ G₁ G₂ G₃) = 0 ∧
      Prog.calls .ctrl (ctrlImpl m s b₁ b₂ G₁ G₂ G₃) = 1 ∧
      Prog.calls .ctrlInv (ctrlImpl m s b₁ b₂ G₁ G₂ G₃) = 1 :=
  counts_five _ _ _ _

lemma queries_runProg (hd : 1 ≤ d) (ε9 : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (P : Prog (1 + (1 + (1 + m)) + d * gradBits ε9)
      ((1 + (1 + (1 + (1 + (1 + m))))) + d * gradBits ε9))
    (hPf : Prog.calls .fwd P = 0) (hPi : Prog.calls .inv P = 0) :
    QAlg.queries (runProg m d hd ε9 hζ P) = 2 * QAlg.queries P ∧
      Prog.calls .fwd (runProg m d hd ε9 hζ P) = 0 ∧
      Prog.calls .inv (runProg m d hd ε9 hζ P) = 0 := by
  have hV : ∀ x : Qubits (d * gradBits ε9), ampU m hd x ∈ unitaryGroup (Qubits (1 + m)) ℂ :=
    fun x => (ampU_spec hd x).1
  have hC : Prog.calls .fwd (cProg m (d * gradBits ε9) hζ hV) = 0 ∧
      Prog.calls .inv (cProg m (d * gradBits ε9) hζ hV) = 0 ∧
      Prog.calls .ctrl (cProg m (d * gradBits ε9) hζ hV) = 1 ∧
      Prog.calls .ctrlInv (cProg m (d * gradBits ε9) hζ hV) = 1 := by
    unfold cProg ctrlImpl
    exact counts_five _ _ _ _
  have hD : Prog.calls .fwd (dProg m (d * gradBits ε9) hζ hV) = 0 ∧
      Prog.calls .inv (dProg m (d * gradBits ε9) hζ hV) = 0 ∧
      Prog.calls .ctrl (dProg m (d * gradBits ε9) hζ hV) = 1 ∧
      Prog.calls .ctrlInv (dProg m (d * gradBits ε9) hζ hV) = 1 := by
    unfold dProg ctrlImpl
    exact counts_five _ _ _ _
  have h := queries_inline_two (cor9Run d (gradBits ε9) (1 + (1 + (1 + m))) P)
    (cProg m (d * gradBits ε9) hζ hV) (dProg m (d * gradBits ε9) hζ hV)
    (by rw [calls_cor9Run, hPf]) (by rw [calls_cor9Run, hPi]) hC hD
  rw [queries_cor9Run] at h
  exact h

end Run

/-! ## Constants -/

lemma q5_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 6) :
    |time9 (gradBits ε)| + Real.log (1 / eps5) + 1 ≤ 41 * (1 / ε) := by
  obtain ⟨-, hB2⟩ := gradBits_bounds hε hε1
  have ht : |time9 (gradBits ε)| ≤ 12 * Real.pi * (1 / ε) := by
    rw [time9, abs_of_nonneg (by positivity)]
    have : (2 : ℝ) ^ gradBits ε ≤ 48 / ε := hB2.le
    calc 2 * Real.pi * ((2 : ℝ) ^ gradBits ε / 8) ≤ 2 * Real.pi * (48 / ε / 8) := by gcongr
      _ = 12 * Real.pi * (1 / ε) := by ring
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hinv : 6 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have := log_inv_eps5
  nlinarith

end

end QCertBench.AGGWTOMO
