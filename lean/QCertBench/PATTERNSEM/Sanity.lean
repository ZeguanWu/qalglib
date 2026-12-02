import QCertBench.PATTERNSEM.Steps

/-!
# PATTERNSEM: sanity checks

Direct computations, not part of the proof. They show that the definitions give the source's
answers, and that the hypotheses of the claims can hold together:

* **The empty pattern** on any `V = I = O` is valid, has the identity as its only branch map, and
  realizes the identity map of density matrices.
* **The J(α) gadget** (DKP07 Eq. (7), with its preparation `N_2` written,
  `X_2^{s_1} M_1^{-α} E_12 N_2` on `V = {1, 2}`, `I = {1}`, `O = {2}`): both branch maps have the
  entries `⟨y|A_𝐬|x⟩ = ½ e^{iαx} (-1)^{xy}`, i.e. `A_𝐬 = J(α)/√2` with
  `J(α) = (1/√2) [[1, e^{iα}], [1, -e^{iα}]]` (DKP07 §4 and footnote 4; block `jgadget`). So the
  pattern is valid and strongly deterministic, exactly and up to a phase, for every angle: the
  hypotheses of `UnitaryEmbedding` and `UnitaryEmbeddingUpToPhase` hold together, and the pattern
  is uniformly strongly deterministic.
* **A pattern that is not deterministic** (DKP07 §3.3, p. 12: `M_1^0 E_12` on the same spaces, with
  `N_2` written; "Both branches end up with non proportional outputs, so the pattern is not
  deterministic"): its branch maps have the entries `⟨y|A_𝐬|x⟩ = ½ (-1)^{x(y + s_1)}`, and the input
  `(|0⟩ + |1⟩)/√2` goes to a state that is not pure (`I/2`).

The computations use the step formulas in coordinates of the proof module `Steps` (until the freeze
commit they were proved in this file).
-/

namespace QCertBench.PATTERNSEM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY QCertBench.VREG
  QCertBench.GRAPHSTATE QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.CPTP
open scoped InnerProductSpace

noncomputable section

/-! ## The empty pattern -/

section Empty

variable {Q : Type*} [DecidableEq Q] (S : Finset Q)

/-- The empty pattern on `V = I = O = S`. -/
abbrev emptyPat : Pattern Q :=
  ⟨S, S, S, []⟩

lemma emptyPat_valid : (emptyPat S).Valid := by
  refine ⟨⟨subset_rfl, subset_rfl, by simp⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Pattern.D0, Pattern.D1, Pattern.D2, Pattern.D3, Pattern.PrepFresh, measuredIn, preparedIn]

lemma emptyPat_runCmds : runCmds (emptyPat S) = [] := by
  simp [runCmds, startCmds, Pattern.implicitPrep, preparedIn]

/-- **The empty pattern realizes the identity**: it is valid, its only branch map is the
identity, its matrix is `1`, and the realized map is the identity. -/
lemma emptyPat_realizes_id :
    (emptyPat S).Valid ∧
    (∀ s, branchMap (emptyPat S) s = LinearMap.id) ∧
    (∀ s, branchMat (emptyPat S) s = 1) ∧
    ∀ ρ, realize (emptyPat S) ρ = ρ := by
  have hid' : ∀ s (v : Reg S), branchMap (emptyPat S) s v = v := fun s v => by
    ext y
    rw [branchMap_apply_eq (emptyPat_runCmds S), castReg_apply rfl, run_nil_apply]
  have hid : ∀ s, branchMap (emptyPat S) s = LinearMap.id := fun s =>
    LinearMap.ext (hid' s)
  have hmat : ∀ s, branchMat (emptyPat S) s = 1 := fun s => by
    ext y x
    rw [branchMat, linMat, Matrix.of_apply, hid' s, vket_apply, Matrix.one_apply]
  refine ⟨emptyPat_valid S, hid, hmat, fun ρ => ?_⟩
  have hu : Fintype.card (Outcomes (emptyPat S)) = 1 := by
    simp [Outcomes]
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.1 hu
  change ∑ s, branchMat (emptyPat S) s * ρ * (branchMat (emptyPat S) s)ᴴ = ρ
  rw [Fintype.sum_eq_single s₀ fun s hs => absurd (hs₀ s) hs, hmat]
  simp

end Empty

/-! ## The J(α) gadget and a pattern that is not deterministic -/

section Examples

open Cmd Signal

lemma one_ne_two : (1 : ℕ) ≠ 2 := by decide

/-- **The J(α) gadget** (DKP07 Eq. (7), `𝔍(α) := X_2^{s_1} M_1^{-α} E_12`, here with its preparation
`N_2` written), on `V = {1, 2}`, `I = {1}`, `O = {2}`; the commands in run order. -/
abbrev jPat (α : ℝ) : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [N 2, E 1 2 one_ne_two, M 1 .XY (-α) zero zero, X 2 (out 1)]⟩

/-- `jPat α` is DKP07's printed `X_2^{s_1} M_1^{-α} E_12 N_2` (block `pattern`'s `ofPrinted`). -/
lemma jPat_eq_ofPrinted (α : ℝ) :
    jPat α = Pattern.ofPrinted {1, 2} {1} {2}
      [X 2 (out 1), M 1 .XY (-α) zero zero, E 1 2 one_ne_two, N 2] :=
  rfl

/-- **DKP07 §3.3, p. 12**: `M_1^0 E_12` (here with `N_2` written), on the same spaces: the pattern
`𝓗` without its correction. -/
abbrev ndPat : Pattern ℕ :=
  ⟨{1, 2}, {1}, {2}, [N 2, E 1 2 one_ne_two, M 1 .XY 0 zero zero]⟩

lemma jPat_valid (α : ℝ) : (jPat α).Valid :=
  of_decide_eq_true (by rfl)

lemma ndPat_valid : ndPat.Valid := by
  decide

lemma jPat_runCmds (α : ℝ) :
    runCmds (jPat α) = [N 2, E 1 2 one_ne_two, M 1 .XY (-α) zero zero, X 2 (out 1)] := by
  have h : (jPat α).implicitPrep = ∅ := of_decide_eq_true (by rfl)
  simp only [runCmds, startCmds, h, Finset.toList_empty, List.map_nil, List.nil_append]

lemma ndPat_runCmds : runCmds ndPat = [N 2, E 1 2 one_ne_two, M 1 .XY 0 zero zero] := by
  have h : ndPat.implicitPrep = ∅ := by decide
  simp only [runCmds, startCmds, h, Finset.toList_empty, List.map_nil, List.nil_append]

lemma mem_live3_two (β : ℝ) : (2 : ℕ) ∈ liveAfter [N 2, E 1 2 one_ne_two, M 1 .XY β zero zero] {1} := by
  simp [liveAfter, nextLive]

/-- The first three commands, `N_2`, `E_12`, `M_1^β`, in coordinates: the bit `w` of qubit 2 gets
`(1/√2) (-1)^{x w} ⟨σ₁_β|x⟩`. -/
lemma run3_apply (σ : ℕ → Fin 2) (β : ℝ) (x : VQubits {a // a ∈ ({1} : Finset ℕ)})
    (w : VQubits {a // a ∈ liveAfter [N 2, E 1 2 one_ne_two, M 1 .XY β zero zero] {1}}) :
    run σ [N 2, E 1 2 one_ne_two, M 1 .XY β zero zero] {1} (vket x) w =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (if x ⟨1, by simp⟩ = 1 ∧ w ⟨2, mem_live3_two β⟩ = 1 then -1 else 1) *
          starRingEnd ℂ (ketPlane .XY β (σ 1) ![x ⟨1, by simp⟩]) := by
  rw [run_cons_apply, run_cons_apply, run_cons_apply, run_nil_apply,
    step_M_apply σ .XY β zero zero (S := nextLive (E 1 2 one_ne_two) (nextLive (N 2) {1}))
      (by simp [nextLive])]
  simp only [step_E_apply σ one_ne_two (S := nextLive (N 2) ({1} : Finset ℕ)) (by simp [nextLive])
    (by simp [nextLive]), step_N_apply σ (show (2 : ℕ) ∉ ({1} : Finset ℕ) by simp), vket_apply,
    label_eq_iff (T := ({1} : Finset ℕ)) (i := 1) (by simp) (by simp), eval_zero,
    planeAngle_zero_zero]
  rw [Fin.sum_univ_two]
  generalize hx : x ⟨1, _⟩ = x1
  generalize hw : w ⟨2, _⟩ = w2
  have h1 : ¬ ((1 : ℕ) ∈ (nextLive (E 1 2 one_ne_two) (nextLive (N 2) ({1} : Finset ℕ))).erase 1) := by
    simp
  have h2 : (2 : ℕ) ∈ (nextLive (E 1 2 one_ne_two) (nextLive (N 2) ({1} : Finset ℕ))).erase 1 := by
    simp [nextLive]
  simp only [h1, h2, dite_false, dite_true, hx, hw]
  fin_cases x1 <;> simp [mul_comm]

/-- **The branch maps of the J(α) gadget**: `⟨y|A_𝐬|x⟩ = ½ e^{iαx} (-1)^{xy}` for both outcomes,
i.e. `A_𝐬 = J(α)/√2` (DKP07 §4; block `jgadget`). -/
lemma jPat_branchMap_apply (α : ℝ) (s : Outcomes (jPat α)) (x : VQubits {a // a ∈ ({1} : Finset ℕ)})
    (y : VQubits {a // a ∈ ({2} : Finset ℕ)}) :
    branchMap (jPat α) s (vket x) y =
      (1 / 2 : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ^ (x ⟨1, by simp⟩ : ℕ) *
        (-1) ^ ((x ⟨1, by simp⟩ : ℕ) * (y ⟨2, by simp⟩ : ℕ)) := by
  rw [branchMap_apply_eq (jPat_runCmds α), castReg_apply (by ext a; simp [liveAfter, nextLive]; omega)]
  rw [show run (outcomeMap (jPat α) s) [N 2, E 1 2 one_ne_two, M 1 .XY (-α) zero zero, X 2 (out 1)]
      (jPat α).I (vket x) = step (outcomeMap (jPat α) s) (X 2 (out 1))
        (liveAfter [N 2, E 1 2 one_ne_two, M 1 .XY (-α) zero zero] {1})
        (run (outcomeMap (jPat α) s) [N 2, E 1 2 one_ne_two, M 1 .XY (-α) zero zero] {1}
          (vket x)) from rfl]
  rw [step_X_apply _ (out 1) (mem_live3_two (-α)), run3_apply, eval_out, star_ketPlane_XY]
  have hs : outcomeMap (jPat α) s 1 = s ⟨1, by simp⟩ := by
    simp [outcomeMap]
  rw [hs]
  simp only [Function.update_apply, if_true]
  generalize x ⟨1, _⟩ = x1
  generalize y ⟨2, _⟩ = y2
  generalize s ⟨1, _⟩ = b
  have hc : ((-(-α : ℝ) : ℂ)) = (α : ℂ) := by push_cast; ring
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := sqrt_two_inv_sq
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = r at hr2 ⊢
  fin_cases x1 <;> fin_cases y2 <;> fin_cases b <;>
    simp [hc] <;> ring_nf <;> (try rw [hr2]) <;> ring

/-- The J(α) gadget is valid and strongly deterministic (exactly), for every angle. -/
lemma jPat_stronglyDeterministic (α : ℝ) :
    (jPat α).Valid ∧ StronglyDeterministic (jPat α) ∧ StronglyDeterministicUpToPhase (jPat α) := by
  have hsd : StronglyDeterministic (jPat α) := fun s s' =>
    linearMap_ext_vket fun x => by
      ext y
      rw [jPat_branchMap_apply, jPat_branchMap_apply]
  exact ⟨jPat_valid α, hsd, fun s s' => ⟨1, by simp, by rw [one_smul, hsd s s']⟩⟩

/-- The J(α) gadget is uniformly strongly deterministic: changing the angle of its measurement
gives the J gadget of another angle. -/
lemma jPat_uniformly (α : ℝ) :
    Uniformly StronglyDeterministic (jPat α) ∧ Uniformly StronglyDeterministicUpToPhase (jPat α) := by
  have h : ∀ β : ℕ → ℝ, withAngles (jPat α) β = jPat (-β 1) := fun β => by
    simp [withAngles, setAngle]
  exact ⟨fun β => h β ▸ (jPat_stronglyDeterministic _).2.1,
    fun β => h β ▸ (jPat_stronglyDeterministic _).2.2⟩

/-- **The hypotheses of `UnitaryEmbedding` and `UnitaryEmbeddingUpToPhase` hold together.** -/
example : ∃ P : Pattern ℕ, P.Valid ∧ StronglyDeterministic P ∧ StronglyDeterministicUpToPhase P :=
  ⟨jPat 0, jPat_stronglyDeterministic 0⟩

/-- **The branch maps of `M_1^0 E_12`** (DKP07 §3.3): `⟨y|A_𝐬|x⟩ = ½ (-1)^{x(y + s_1)}`. -/
lemma ndPat_branchMap_apply (s : Outcomes ndPat) (x : VQubits {a // a ∈ ({1} : Finset ℕ)})
    (y : VQubits {a // a ∈ ({2} : Finset ℕ)}) :
    branchMap ndPat s (vket x) y =
      (1 / 2 : ℂ) * (-1) ^ ((x ⟨1, by simp⟩ : ℕ) * ((y ⟨2, by simp⟩ : ℕ) + (s ⟨1, by simp⟩ : ℕ))) := by
  rw [branchMap_apply_eq ndPat_runCmds, castReg_apply (by ext a; simp [liveAfter, nextLive]; omega)]
  rw [run3_apply, star_ketPlane_XY]
  have hs : outcomeMap ndPat s 1 = s ⟨1, by simp⟩ := by
    simp [outcomeMap]
  rw [hs]
  generalize x ⟨1, _⟩ = x1
  generalize y ⟨2, _⟩ = y2
  generalize s ⟨1, _⟩ = b
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := sqrt_two_inv_sq
  generalize ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = r at hr2 ⊢
  fin_cases x1 <;> fin_cases y2 <;> fin_cases b <;>
    simp <;> ring_nf <;> (try rw [hr2]) <;> ring

/-- The input `(|0⟩ + |1⟩)/√2` of qubit 1. -/
def plusIn : VState {a // a ∈ ({1} : Finset ℕ)} :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma norm_plusIn : ‖plusIn‖ = 1 := by
  have h : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [EuclideanSpace.norm_eq,
    sum_labels_single (T := ({1} : Finset ℕ)) (i := 1) (by simp) (by simp)]
  simp only [plusIn, PiLp.toLp_apply, h, Fin.sum_univ_two]
  norm_num

lemma star_sqrt_two_inv : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- `M_1^0 E_12` on `(|0⟩ + |1⟩)/√2`: the branch `𝐬` leaves `|s_1⟩/√2` on qubit 2. -/
lemma ndPat_branchMap_plusIn (s : Outcomes ndPat) (y : VQubits {a // a ∈ ({2} : Finset ℕ)}) :
    branchMap ndPat s plusIn y =
      if y ⟨2, by simp⟩ = s ⟨1, by simp⟩ then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [apply_eq_sum_linMat, sum_labels_single (T := ({1} : Finset ℕ)) (i := 1) (by simp) (by simp)]
  rw [Fin.sum_univ_two]
  simp only [linMat, Matrix.of_apply]
  rw [ndPat_branchMap_apply, ndPat_branchMap_apply]
  simp only [plusIn, PiLp.toLp_apply]
  generalize y ⟨2, _⟩ = a
  generalize s ⟨1, _⟩ = b
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

/-- The realized map of `M_1^0 E_12` sends `(|0⟩ + |1⟩)/√2` to `I/2`. -/
lemma ndPat_realize_plusIn (y y' : VQubits {a // a ∈ ({2} : Finset ℕ)}) :
    realize ndPat (ketbra plusIn) y y' =
      if y ⟨2, by simp⟩ = y' ⟨2, by simp⟩ then (1 / 2 : ℂ) else 0 := by
  change (∑ s, branchMat ndPat s * ketbra plusIn * (branchMat ndPat s)ᴴ) y y' = _
  simp only [branchMat, linMat_mul_ketbra, Matrix.sum_apply]
  rw [sum_labels_single (T := ndPat.V \ ndPat.O) (i := 1) (by simp) (by simp), Fin.sum_univ_two]
  simp only [ketbra, Matrix.of_apply]
  rw [ndPat_branchMap_plusIn, ndPat_branchMap_plusIn, ndPat_branchMap_plusIn,
    ndPat_branchMap_plusIn]
  generalize y ⟨2, _⟩ = a
  generalize y' ⟨2, _⟩ = b
  fin_cases a <;> fin_cases b <;> simp [star_sqrt_two_inv, sqrt_two_inv_mul_self]

/-- **`M_1^0 E_12` is not deterministic** (DKP07 §3.3, p. 12): it is valid, and its realized map
sends the pure state `(|0⟩ + |1⟩)/√2` to `I/2`, which is not `|v⟩⟨v|` for any vector `v`. -/
lemma ndPat_not_deterministic : ndPat.Valid ∧ ¬ Deterministic ndPat := by
  refine ⟨ndPat_valid, fun hdet => ?_⟩
  obtain ⟨v, -, hv⟩ := hdet plusIn norm_plusIn
  have h : ∀ y y', v y * star (v y') = if y ⟨2, by simp⟩ = y' ⟨2, by simp⟩ then (1 / 2 : ℂ) else 0 :=
    fun y y' => (congrFun (congrFun hv y) y').symm.trans (ndPat_realize_plusIn y y')
  have h00 := h (fun _ => 0) (fun _ => 0)
  have h01 := h (fun _ => 0) (fun _ => 1)
  have h11 := h (fun _ => 1) (fun _ => 1)
  simp only [if_true, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, if_false] at h00 h01 h11
  have h01' : v (fun _ => 0) = 0 ∨ v (fun _ => 1) = 0 := by simpa using h01
  rcases h01' with h0 | h1
  · rw [h0, zero_mul] at h00
    norm_num at h00
  · rw [h1, star_zero, mul_zero] at h11
    norm_num at h11

end Examples

end

end QCertBench.PATTERNSEM
