import QCertBench.CZCNOTPAT.Statement
import QCertBench.PATTERNSEM.Steps
import QCertBench.PATTERNSEM.Valid
import QCertBench.PATTERNSEM.Embed

/-!
# CZCNOTPAT: runs on total assignments (proof)

Item PATTERNSEM's run moves between registers of live sets. Read at a total assignment
`z : Q → Fin 2` (`tot v z = v (z|_S)`), each command is an operator on functions of total
assignments that does not mention registers (`tstep`), and a run is their composite (`trun`,
`tot_run`, for command lists that fit). This gives the branch maps of a pattern in coordinates
(`branchMat_eq`): the preparations at the start are a factor `1/√2` per qubit, whatever their
order, and the pattern's commands act on that function. `realize_of_branches` and
`upToPhase_of_branches` turn branch maps that are phases of one matrix into the realized map and
into strong determinism up to a global phase.
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.OPENGRAPH

noncomputable section

variable {Q : Type*} [DecidableEq Q]

/-- The entry of a vector of the register of `S` at a total assignment. -/
def tot {S : Finset Q} (v : Reg S) (z : Q → Fin 2) : ℂ :=
  v (fun a => z a.1)

/-- **One command on functions of total assignments**, for the outcome map `σ` (item PATTERNSEM's
`step` in coordinates). -/
def tstep (σ : Q → Fin 2) : Cmd Q → ((Q → Fin 2) → ℂ) → ((Q → Fin 2) → ℂ)
  | .N _, F => fun z => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * F z
  | .E i j _, F => fun z => (if z i = 1 ∧ z j = 1 then -1 else 1) * F z
  | .M i p α s t, F => fun z => ∑ c : Fin 2,
      starRingEnd ℂ (ketPlane p (planeAngle p α (s.eval σ) (t.eval σ)) (σ i) ![c]) *
        F (Function.update z i c)
  | .X i s, F => fun z => F (Function.update z i (z i + s.eval σ))
  | .Z i s, F => fun z => (-1 : ℂ) ^ ((s.eval σ : ℕ) * (z i : ℕ)) * F z

/-- A command list on functions of total assignments, first command first. -/
def trun (σ : Q → Fin 2) : List (Cmd Q) → ((Q → Fin 2) → ℂ) → ((Q → Fin 2) → ℂ)
  | [], F => F
  | c :: l, F => trun σ l (tstep σ c F)

lemma tot_step (σ : Q → Fin 2) (c : Cmd Q) {S : Finset Q} (h : c.LiveStep S (nextLive c S))
    (v : Reg S) : tot (step σ c S v) = tstep σ c (tot v) := by
  funext z
  cases c with
  | N i =>
    obtain ⟨hi, -⟩ := h
    simp only [tot, tstep]
    rw [step_N_apply σ hi, mul_comm]
  | E i j hij =>
    obtain ⟨hi, hj, -⟩ := h
    simp only [tot, tstep]
    rw [step_E_apply σ hij hi hj]
  | M i p α s t =>
    obtain ⟨hi, -⟩ := h
    simp only [tot, tstep]
    rw [step_M_apply σ p α s t hi]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hf : (fun a : {a // a ∈ S} =>
        if h : a.1 ∈ S.erase i then (fun b : {b // b ∈ S.erase i} => z b.1) ⟨a.1, h⟩ else c) =
          fun a => Function.update z i c a.1 := by
      funext a
      by_cases ha : a.1 = i
      · rw [dite_eq_right (by simp [ha]), ha, Function.update_self]
      · rw [dite_eq_left (Finset.mem_erase.2 ⟨ha, a.2⟩), Function.update_of_ne ha]
    rw [hf]
  | X i s =>
    obtain ⟨hi, -⟩ := h
    simp only [tot, tstep]
    rw [step_X_apply σ s hi]
    refine congrArg (WithLp.ofLp v) (funext fun a => ?_)
    by_cases ha : a.1 = i
    · have : a = ⟨i, hi⟩ := Subtype.ext ha
      subst this
      simp
    · rw [Function.update_of_ne (fun h => ha (congrArg Subtype.val h)), Function.update_of_ne ha]
  | Z i s =>
    obtain ⟨hi, -⟩ := h
    simp only [tot, tstep]
    rw [step_Z_apply σ s hi]

/-- **A run on total assignments.** -/
theorem tot_run (σ : Q → Fin 2) : ∀ (l : List (Cmd Q)) (S : Finset Q), FitsAll l S →
    ∀ v : Reg S, tot (run σ l S v) = trun σ l (tot v)
  | [], _, _, _ => rfl
  | c :: l, S, ⟨hc, hl⟩, v => by
    show tot (run σ l (nextLive c S) (step σ c S v)) = trun σ l (tstep σ c (tot v))
    rw [tot_run σ l _ hl, tot_step σ c hc]

lemma trun_append (σ : Q → Fin 2) : ∀ (l₁ l₂ : List (Cmd Q)) (F : (Q → Fin 2) → ℂ),
    trun σ (l₁ ++ l₂) F = trun σ l₂ (trun σ l₁ F)
  | [], _, _ => rfl
  | c :: l₁, l₂, F => trun_append σ l₁ l₂ (tstep σ c F)

/-- Preparations multiply by `1/√2` each, in any order. -/
lemma trun_map_N (σ : Q → Fin 2) : ∀ (ns : List Q) (F : (Q → Fin 2) → ℂ),
    trun σ (ns.map Cmd.N) F = fun z => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ns.length * F z
  | [], F => by
    funext z
    simp [trun]
  | a :: ns, F => by
    show trun σ (ns.map Cmd.N) (tstep σ (.N a) F) = _
    rw [trun_map_N σ ns]
    funext z
    simp only [tstep, List.length_cons, pow_succ]
    ring

/-- The total assignment of a label of the register of `S`, `0` off `S`. -/
def ext {S : Finset Q} (y : VQubits {a // a ∈ S}) (a : Q) : Fin 2 :=
  if h : a ∈ S then y ⟨a, h⟩ else 0

lemma ext_of_mem {S : Finset Q} (y : VQubits {a // a ∈ S}) {a : Q} (h : a ∈ S) :
    ext y a = y ⟨a, h⟩ :=
  dite_eq_left h

lemma tot_vket {S : Finset Q} (x : VQubits {a // a ∈ S}) (z : Q → Fin 2) :
    tot (vket x) z = if (fun a : {a // a ∈ S} => z a.1) = x then 1 else 0 := by
  rw [tot, vket_apply]

/-- **The branch maps of a valid pattern in coordinates.** -/
theorem branchMat_eq (P : Pattern Q) (hP : P.Valid) (s : Outcomes P)
    (y : VQubits {a // a ∈ P.O}) (x : VQubits {a // a ∈ P.I}) :
    branchMat P s y x = trun (outcomeMap P s) P.cmds
      (fun z => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ P.implicitPrep.card * tot (vket x) z) (ext y) := by
  obtain ⟨hfit, hO, -, -, -⟩ := runCmds_facts P hP
  have h1 : branchMat P s y x =
      run (outcomeMap P s) (runCmds P) P.I (vket x) (fun a => y ⟨a.1, hO ▸ a.2⟩) := by
    show branchMap P s (vket x) y = _
    rw [branchMap, LinearMap.comp_apply, castReg_apply hO]
  have h2 : (fun a : {a // a ∈ liveAfter (runCmds P) P.I} => y ⟨a.1, hO ▸ a.2⟩) =
      fun a => ext y a.1 := by
    funext a
    rw [ext_of_mem y (hO ▸ a.2)]
  rw [h1, h2]
  change tot (run (outcomeMap P s) (runCmds P) P.I (vket x)) (ext y) = _
  rw [tot_run _ _ _ hfit, runCmds, trun_append, startCmds, trun_map_N, Finset.length_toList]

/-! ## From branch maps to the realized map -/

lemma mul_star_of_norm_one {c : ℂ} (hc : ‖c‖ = 1) : c * star c = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

/-- **Branch maps that are unit phases of `k W`** realize `ρ ↦ W ρ W†` when `Σ_𝐬 |k|² = 1`. -/
theorem realize_of_branches {P : Pattern Q}
    (W : Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ) (k : ℂ)
    (c : Outcomes P → ℂ) (hc : ∀ s, ‖c s‖ = 1)
    (hk : (Fintype.card (Outcomes P) : ℂ) * (k * star k) = 1)
    (hB : ∀ s, branchMat P s = (c s * k) • W) (ρ) : realize P ρ = W * ρ * Wᴴ := by
  change ∑ s, branchMat P s * ρ * (branchMat P s)ᴴ = W * ρ * Wᴴ
  have hs : ∀ s, branchMat P s * ρ * (branchMat P s)ᴴ = (k * star k) • (W * ρ * Wᴴ) := by
    intro s
    rw [hB, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [star_mul', show c s * k * (star (c s) * star k) = (c s * star (c s)) * (k * star k) by
      ring, mul_star_of_norm_one (hc s), one_mul]
  rw [Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hk, one_smul]

/-- **Strong determinism up to a global phase** (BKMP07) from branch maps that are unit phases of
one matrix. -/
theorem upToPhase_of_branches {P : Pattern Q}
    (W : Matrix (VQubits {a // a ∈ P.O}) (VQubits {a // a ∈ P.I}) ℂ) (k : ℂ)
    (c : Outcomes P → ℂ) (hc : ∀ s, ‖c s‖ = 1) (hB : ∀ s, branchMat P s = (c s * k) • W) :
    StronglyDeterministicUpToPhase P := by
  intro s s'
  have hc' : c s' ≠ 0 := fun h => by simpa [h] using hc s'
  refine ⟨c s / c s', by rw [norm_div, hc, hc, div_one], linMat_injective ?_⟩
  rw [linMat_smul]
  change branchMat P s = (c s / c s') • branchMat P s'
  rw [hB, hB, smul_smul]
  congr 1
  field_simp

end

end QCertBench.CZCNOTPAT
