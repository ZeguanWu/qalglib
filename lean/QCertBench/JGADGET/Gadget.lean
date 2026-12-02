import QCertBench.JGADGET.Statement
import QCertBench.PATTERNSEM.Main
import QCertBench.PATTERNSEM.Steps

/-!
# JGADGET: the run of the gadget in coordinates

Proof module. Both patterns run the same four commands, `N_j`, `E_ij`, `M_i^β`, `X_j^{s_i}`
(`gadgetCmds`), with `β = -α` for `𝔍(α)` and `β = 0` for `𝓗`. In coordinates, for every outcome map
`σ`, the run sends `|x⟩` to the vector with entries `⟨y|…|x⟩ = ½ e^{-iβx} (-1)^{xy}`
(`gadget_apply`): after `N_j` and `E_ij` the state is `Σ_w (-1)^{xw} |x⟩|w⟩/√2`, the bra
`⟨b_β|` of the outcome `b = σ i` gives `(1/√2) ((-1)^b e^{-iβ})^x`, and `X_j^{b}` cancels the sign
`(-1)^{bx}`. This is DKP07's computation of p. 12 for every angle (footnote 4), the route of item
`PATTERNSEM`'s `Sanity.jPat_branchMap_apply` on general qubits.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH
  QCertBench.PATTERNSEM

noncomputable section

variable {Q : Type*} [DecidableEq Q] {i j : Q} (h : i ≠ j)

/-- The first three commands of the run: `N_j`, `E_ij`, `M_i^β`. -/
abbrev cmds3 (β : ℝ) : List (Cmd Q) :=
  [.N j, .E i j h, .M i .XY β .zero .zero]

/-- The four commands of the run of both patterns. -/
abbrev gadgetCmds (β : ℝ) : List (Cmd Q) :=
  [.N j, .E i j h, .M i .XY β .zero .zero, .X j (.out i)]

lemma mem_live3 (β : ℝ) : j ∈ liveAfter (cmds3 h β) {i} := by
  simp [liveAfter, nextLive, h.symm]

lemma liveAfter_gadget (β : ℝ) : liveAfter (gadgetCmds h β) {i} = {j} := by
  ext a
  simp only [liveAfter, nextLive, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, rfl | rfl⟩
    · rfl
    · exact absurd rfl ha
  · rintro rfl
    exact ⟨h.symm, Or.inl rfl⟩

/-- The first three commands in coordinates: the bit `w` of qubit `j` gets
`(1/√2) (-1)^{x w} ⟨σ_i, β|x⟩`. -/
lemma run3_apply (σ : Q → Fin 2) (β : ℝ) (x : VQubits {a // a ∈ ({i} : Finset Q)})
    (w : VQubits {a // a ∈ liveAfter (cmds3 h β) {i}}) :
    run σ (cmds3 h β) {i} (vket x) w =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (if x ⟨i, Finset.mem_singleton_self i⟩ = 1 ∧ w ⟨j, mem_live3 h β⟩ = 1 then -1 else 1) *
          starRingEnd ℂ (ketPlane .XY β (σ i) ![x ⟨i, Finset.mem_singleton_self i⟩]) := by
  rw [run_cons_apply, run_cons_apply, run_cons_apply, run_nil_apply,
    step_M_apply σ .XY β .zero .zero (S := nextLive (.E i j h) (nextLive (.N j) {i}))
      (by simp [nextLive])]
  simp only [step_E_apply σ h (S := nextLive (.N j) ({i} : Finset Q)) (by simp [nextLive])
      (by simp [nextLive]),
    step_N_apply σ (show j ∉ ({i} : Finset Q) by simpa using h.symm), vket_apply,
    label_eq_iff (T := ({i} : Finset Q)) (i := i) (by simp) (by simp), eval_zero,
    planeAngle_zero_zero]
  rw [Fin.sum_univ_two]
  generalize x ⟨i, _⟩ = x1
  generalize hw : w ⟨j, _⟩ = w2
  have h1 : i ∉ (nextLive (.E i j h) (nextLive (.N j) ({i} : Finset Q))).erase i := by
    simp
  have h2 : j ∈ (nextLive (.E i j h) (nextLive (.N j) ({i} : Finset Q))).erase i := by
    simp [nextLive, h.symm]
  simp only [h1, h2, dite_false, dite_true, hw]
  fin_cases x1 <;> simp [mul_comm]

/-- **The run of the gadget in coordinates**: `⟨y| run |x⟩ = ½ e^{-iβx} (-1)^{xy}`, for every
outcome map. -/
lemma gadget_apply (σ : Q → Fin 2) (β : ℝ) (x : VQubits {a // a ∈ ({i} : Finset Q)})
    (y : VQubits {a // a ∈ ({j} : Finset Q)}) :
    castReg (liveAfter (gadgetCmds h β) {i}) {j} (run σ (gadgetCmds h β) {i} (vket x)) y =
      (1 / 2 : ℂ) * Complex.exp (-(β : ℂ) * Complex.I) ^ (x ⟨i, Finset.mem_singleton_self i⟩ : ℕ) *
        (-1) ^ ((x ⟨i, Finset.mem_singleton_self i⟩ : ℕ) *
          (y ⟨j, Finset.mem_singleton_self j⟩ : ℕ)) := by
  rw [castReg_apply (liveAfter_gadget h β)]
  rw [show run σ (gadgetCmds h β) {i} (vket x) =
      step σ (.X j (.out i)) (liveAfter (cmds3 h β) {i}) (run σ (cmds3 h β) {i} (vket x)) from rfl]
  rw [step_X_apply _ (.out i) (mem_live3 h β), run3_apply, eval_out, star_ketPlane_XY]
  simp only [Function.update_apply, ite_true]
  generalize x ⟨i, _⟩ = x1
  generalize y ⟨j, _⟩ = y2
  generalize σ i = b
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := sqrt_two_inv_sq
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = r at hr2 ⊢
  fin_cases x1 <;> fin_cases y2 <;> fin_cases b <;>
    simp <;> ring_nf <;> (try rw [hr2]) <;> ring

end

end QCertBench.JGADGET
