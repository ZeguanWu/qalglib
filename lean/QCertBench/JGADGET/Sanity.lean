import QCertBench.JGADGET.Statement
import QCertBench.PATTERNSEM.Sanity

/-!
# JGADGET: sanity checks

Not part of the proof. They show that the definitions are the source's objects and that the
claims are not vacuous:

* **The printed patterns.** For any qubits, `jPattern` and `hPattern` are item `PATTERN`'s
  `ofPrinted` of DKP07's printed sequences (Eq. (7); p. 7), by `rfl`.
* **The source's instance.** On `Q = ℕ` with `i = 1`, `j = 2`, `𝔍(α)` is DKP07's Eq. (7) on
  `V = {1, 2}`, `I = {1}`, `O = {2}`: it is valid (so the claims apply to it), its run prepares
  qubit `2` and then runs `E_12`, `M_1^{-α}`, `X_2^{s_1}`, and that run is the run of item
  `PATTERNSEM`'s sanity example `jPat α` (the gadget with `N_2` written). `𝓗` on `1, 2` is valid.
* **`J(α)` is the printed matrix**: its four entries are `1/√2`, `e^{iα}/√2`, `1/√2`, `-e^{iα}/√2`,
  so it is not zero, and neither is `liftMat 1 2 (J(α))`: the branch maps of `JBranchMaps` are not
  zero.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

noncomputable section

/-- **`𝔍(α)` is DKP07's Eq. (7) as printed**, through item `PATTERN`'s `ofPrinted`, for any qubits. -/
theorem jPattern_eq_ofPrinted {Q : Type*} [DecidableEq Q] (i j : Q) (h : i ≠ j) (α : ℝ) :
    jPattern i j h α = Pattern.ofPrinted {i, j} {i} {j}
      [Cmd.X j (Signal.out i), Cmd.M i .XY (-α) Signal.zero Signal.zero, Cmd.E i j h] :=
  rfl

/-- **`𝓗` is DKP07's p. 7 pattern as printed**, through item `PATTERN`'s `ofPrinted`. -/
theorem hPattern_eq_ofPrinted {Q : Type*} [DecidableEq Q] (i j : Q) (h : i ≠ j) :
    hPattern i j h = Pattern.ofPrinted {i, j} {i} {j}
      [Cmd.X j (Signal.out i), Cmd.M i .XY 0 Signal.zero Signal.zero, Cmd.E i j h, Cmd.N j] :=
  rfl

lemma one_ne_two' : (1 : ℕ) ≠ 2 := by decide

/-- `𝔍(α)` on the qubits `1, 2` is valid. -/
theorem jPattern_one_two_valid (α : ℝ) : (jPattern 1 2 one_ne_two' α).Valid :=
  of_decide_eq_true (by rfl)

/-- `𝓗` on the qubits `1, 2` is valid. -/
theorem hPattern_one_two_valid : (hPattern 1 2 one_ne_two').Valid :=
  of_decide_eq_true (by rfl)

/-- On `1, 2`, the run of `𝔍(α)` prepares qubit `2`, then runs `E_12`, `M_1^{-α}`, `X_2^{s_1}`. -/
theorem jPattern_one_two_runCmds (α : ℝ) :
    runCmds (jPattern 1 2 one_ne_two' α) =
      [.N 2, .E 1 2 one_ne_two', .M 1 .XY (-α) .zero .zero, .X 2 (.out 1)] := by
  have h : (jPattern 1 2 one_ne_two' α).implicitPrep = {2} := of_decide_eq_true (by rfl)
  simp only [runCmds, startCmds, h, Finset.toList_singleton, List.map_cons, List.map_nil,
    List.singleton_append]
  rfl

/-- The run of `𝔍(α)` on `1, 2` is the run of item `PATTERNSEM`'s sanity example `jPat α`. -/
theorem jPattern_one_two_eq_jPat (α : ℝ) :
    runCmds (jPattern 1 2 one_ne_two' α) = runCmds (QCertBench.PATTERNSEM.jPat α) := by
  rw [jPattern_one_two_runCmds, jPat_runCmds]

/-- **`J(α)` is the printed matrix** `(1/√2) [[1, e^{iα}], [1, -e^{iα}]]`, entry by entry. -/
theorem jMat_entries (α : ℝ) :
    jMat α 0 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      jMat α 0 1 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp ((α : ℂ) * Complex.I) ∧
      jMat α 1 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      jMat α 1 1 = -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp ((α : ℂ) * Complex.I)) := by
  simp [jMat]

/-- `liftMat 1 2 (J(α))` is not zero, so the branch maps of `JBranchMaps` are not zero. -/
theorem liftMat_jMat_ne_zero (α : ℝ) : liftMat (1 : ℕ) 2 (jMat α) ≠ 0 := by
  intro h0
  have h := congrFun (congrFun h0 (fun _ => 0)) (fun _ => 0)
  simp only [liftMat, Matrix.of_apply, Matrix.zero_apply, (jMat_entries α).1] at h
  have hs : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 hs) h

end

end QCertBench.JGADGET
