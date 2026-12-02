import QCertBench.CKSFOURIER.Terms
import QCertBench.LCUNONUNIT.Sanity
import QCertBench.QLSP.Sanity
import QCertBench.CAUCHY.Main

/-!
# CKSFOURIER: sanity checks (not part of the proof)

* **`theorem3_hyps`**: the hypotheses of `Theorem3` hold together, for every `κ ≥ 1`, every Fourier data
  `J, K ≥ 1`, `Δ_y, Δ_z > 0` (in particular those that `Theorem3` provides), every `m` with `J·2K ≤ 2^m`, every `t`,
  `s` and every `1 < c`: `A = I` (a QLSP matrix), `|b⟩ = |0⟩`, `P_B = I`, `U_i = T_i(1)·I` (a unitary whose block is
  `T_i(I)`, since `|T_i(1)| = 1`), `U` item LCUEXACT's SELECT and `V` a unitary with `V|0⟩ = prepState m α` (LCUEXACT's
  `exists_prepare`); and QSearch runs exist for these boxes (item LCUNONUNIT's `Sanity.exists_run`). Then
  `0 < m + (t + s)` holds as well (`m_pos`).
* **`lemma8_hyps`**: Lemma 8's hypothesis holds for `Y = I`.
-/

namespace QCertBench.CKSFOURIER.Sanity

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.CKSFOURIER Matrix

noncomputable section

variable {m t s : ℕ}

/-- The eigenvalues of `I` are `1`. -/
lemma eigenvalues_one (hA : (1 : Op s).IsHermitian) (j : Qubits s) : hA.eigenvalues j = 1 := by
  have h := hA.eigenvalues_mem_spectrum_real j
  rwa [spectrum.one_eq, Set.mem_singleton_iff] at h

/-- `g(I) = g(1)·I`. -/
lemma funOf_one_eq (hA : (1 : Op s).IsHermitian) (g : ℝ → ℂ) :
    QLSFROMAPPROX.funOf hA g = g 1 • (1 : Op s) := by
  unfold QLSFROMAPPROX.funOf
  rw [CAUCHY.hermFun_congr hA (g' := fun _ => g 1) fun j => by simp [eigenvalues_one hA j],
    CAUCHY.hermFun_const]

/-- `|T_i(x)| = 1`. -/
lemma norm_lcuTerm (K : ℕ) (Δy Δz : ℝ) (i : ℕ) (x : ℝ) : ‖lcuTerm K Δy Δz i x‖ = 1 := by
  have hk := termK_ne_zero K i
  have hsign : ‖((termK K i).sign : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; simp
    · rw [Int.sign_eq_one_of_pos h]; simp
  have hexp : ‖Complex.exp (-Complex.I * ((x * simTime K Δy Δz i : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((x * simTime K Δy Δz i : ℝ) : ℂ) =
      ((-(x * simTime K Δy Δz i) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [lcuTerm, norm_mul, norm_mul, Complex.norm_I, hsign, hexp]
  norm_num

/-- A unit scalar times `I` is unitary. -/
lemma smul_one_mem_unitaryGroup {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    z • (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, one_mul]
  have h : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [h, one_smul]

/-- `z·I` on `t + s` qubits has `z·I` on `s` qubits as its `|0^t⟩` block. -/
lemma isBlockOf_smul_one (z : ℂ) : IsBlockOf (z • (1 : Op (t + s))) (z • (1 : Op s)) := by
  intro φ
  refine ⟨0, ?_, map_zero _⟩
  rw [add_zero, act_smul, act_smul, act_one, act_one]
  simp only [_root_.smul_apply, one_apply_eq_self]
  rw [tensor_smul_right]

/-- **The hypotheses of `Theorem3` hold together**, and QSearch runs exist for these boxes. -/
theorem theorem3_hyps {κ : ℝ} (hκ : 1 ≤ κ) {J K : ℕ} {Δy Δz : ℝ} (hJ : 0 < J) (hK : 0 < K) (hy : 0 < Δy)
    (hz : 0 < Δz) (hKm : nTerms J K ≤ 2 ^ m) {c : ℝ} (hc : 1 < c) :
    ∃ (A : Op s) (hA : A.IsHermitian) (Us : Fin (nTerms J K) → Op (t + s)) (PB : Op s)
      (U : Op (m + (t + s))) (V : Op m) (b : State s),
      QLSP.IsQLSPMatrix κ A ∧ ‖b‖ = 1 ∧
      (∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ) ∧
      (∀ i, IsBlockOf (Us i) (QLSFROMAPPROX.funOf hA (lcuTerm K Δy Δz i))) ∧
      PB ∈ unitaryGroup (Qubits s) ℂ ∧ U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ ∧
      V ∈ unitaryGroup (Qubits m) ℂ ∧
      act V (ket 0) = prepState m (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) ∧
      IsSelectOn U Us ∧ act PB (ket 0) = b ∧
      ∃ (P : MeasureTheory.Measure (ℕ → AAUNK.Round (m + (t + s))))
        (_ : MeasureTheory.IsProbabilityMeasure P),
        AAUNK.IsRun c ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) P (fun l ω => ω l) := by
  have hA : (1 : Op s).IsHermitian := isHermitian_one
  set Us : Fin (nTerms J K) → Op (t + s) := fun i => lcuTerm K Δy Δz i 1 • (1 : Op (t + s)) with hUs
  have hUs1 : ∀ i, Us i ∈ unitaryGroup (Qubits (t + s)) ℂ :=
    fun i => smul_one_mem_unitaryGroup (norm_lcuTerm K Δy Δz i 1)
  have hn : 0 < nTerms J K := by unfold nTerms; positivity
  have hα0 : (fun i : Fin (nTerms J K) => lcuCoeff K Δy Δz i) ≠ 0 := fun h =>
    (lcuCoeff_pos (K := K) hy hz 0).ne' (by simpa using congrFun h ⟨0, hn⟩)
  obtain ⟨V, hV, hVk⟩ := exists_prepare hKm (fun i => (lcuCoeff_pos hy hz i).le) hα0
  have hU := select_mem_unitaryGroup (b := m) hUs1
  obtain ⟨P, hP, hrun⟩ := LCUNONUNIT.Sanity.exists_run (one_mem _) hU hV hc
  refine ⟨1, hA, Us, 1, select m Us, V, ket 0, QLSP.isQLSPMatrix_one hκ, norm_ket _, hUs1, fun i => ?_,
    one_mem _, hU, hV, hVk, select_isSelectOn _, by rw [act_one]; rfl, P, hP, hrun⟩
  rw [funOf_one_eq hA]
  exact isBlockOf_smul_one _

/-- With `J, K ≥ 1` and `J·2K ≤ 2^m`, the index register is not empty, so `0 < m + (t + s)`. -/
lemma m_pos {J K : ℕ} (hJ : 0 < J) (hK : 0 < K) (hKm : nTerms J K ≤ 2 ^ m) : 0 < m + (t + s) := by
  have h2 : 2 ≤ nTerms J K := by unfold nTerms; nlinarith
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hKm
    omega
  omega

/-- **Lemma 8's hypothesis holds** (`Y = I`). -/
theorem lemma8_hyps : (1 : Op s) ∈ unitaryGroup (Qubits s) ℂ := one_mem _

end

end QCertBench.CKSFOURIER.Sanity
