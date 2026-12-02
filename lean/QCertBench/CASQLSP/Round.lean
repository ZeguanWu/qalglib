import QCertBench.CASQLSP.FilterProg
import QCertBench.CASQLSP.AdStage

/-!
# CASQLSP: one round of the algorithm, on its natural register

The natural register is `q | f | a₂, a₃, anc | a₄, a₁, sys` (`NR s n = 1 + (1 + BL s n)`): a flag `q`,
the ancilla `f` of the filter, and the block-encoding layout. One round (`roundN κ ε`) is, in time
order:
* the preparation and `T = Tad κ` walk steps on the block-encoding layout (`walkC`);
* the flag (`flagC`): `NOT` on `q` controlled on the ancillas of the walk being `|0^m⟩`
  (`cnotPiC` on `q` and the layout). It records that the walk's ancillas are in `|0^m⟩` before the
  filter: without it, the filter circuit's off-diagonal block would carry the part of the state
  outside `|0^m⟩` into the success branch (R9, owner check);
* the filter (`coreC` with the phases `phasesF κ ε` of LT20's `R_ℓ`) on `f` and the layout.

Success is the outcome `q = 1`, `f = 0`, ancillas `|0^m⟩` on the wires `wM` (`aM`).
`measured_roundN`: the measured vector is `|1⟩|0⟩|0^m⟩ ⊗ (avgBlock k)` with `|0^m⟩k = Πψ`, where `ψ` is
the state after the walk.
-/

namespace QCertBench.CASQLSP

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.Query QCertBench.QLSP QCertBench.BLOCKENC
  QCertBench.DISCADIAB
open QCertBench.QSP (anc anc_one anc_mul act_anc_tensor)
open QCertBench.QUBSIM (liftW)
open QCertBench.QUBITIZATION (mv mv_mul act_eq_mv)
open QCertBench.QEVT (compress avgBlock)
open QCertBench.EIGFILTER (Rpoly)
open scoped InnerProductSpace

noncomputable section

/-! ## The phases of the filter -/

/-- Phases `Φ` of `2ℓ` angles whose circuit's real part is `R_ℓ(·; Δ̃)` (item `QSPREAL`'s
Corollary 10; chosen when they exist, which they do for `κ ≥ 1`, `0 < ε ≤ 1/2`). -/
def GoodPhases (κ ε : ℝ) (Φ : Fin (2 * ellF κ ε) → ℝ) : Prop :=
  ∃ Qc : ℂ[X], QSPCHAR.IsRePart (Rpoly (ellF κ ε) (dtF κ)) Qc ∧ QSPREAL.Achieves Φ Qc

open Classical in
/-- The phases of the filter. -/
def phasesF (κ ε : ℝ) : Fin (2 * ellF κ ε) → ℝ :=
  if h : ∃ Φ, GoodPhases κ ε Φ then Classical.choose h else fun _ => 0

lemma one_le_ellF {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : 1 ≤ ellF κ ε := by
  unfold ellF
  have h6 : 1 < 6 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hl : 0 < Real.log (6 / ε) := Real.log_pos h6
  have : 0 < 3 * κ * Real.log (6 / ε) := by positivity
  exact Nat.one_le_iff_ne_zero.2 (fun h => by rw [Nat.ceil_eq_zero] at h; linarith)

lemma dtF_lt_one {κ : ℝ} (hκ : 1 ≤ κ) : dtF κ < 1 := by
  refine (dtF_le hκ).trans_lt ?_
  rw [div_lt_one (by positivity)]
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma hasParity_R (κ ε : ℝ) (hκ : 1 ≤ κ) :
    QSPCHAR.HasParity (Rpoly (ellF κ ε) (dtF κ)) ((2 * ellF κ ε : ℕ) : ℤ) :=
  Or.inl ⟨⟨ellF κ ε, by push_cast; ring⟩, (EIGFILTER.shape _ _ (dtF_pos hκ) (dtF_lt_one hκ)).2⟩

lemma phasesF_good {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    GoodPhases κ ε (phasesF κ ε) := by
  have hsh := EIGFILTER.shape (ellF κ ε) (dtF κ) (dtF_pos hκ) (dtF_lt_one hκ)
  have hdeg : (Rpoly (ellF κ ε) (dtF κ)).degree ≤ ((2 * ellF κ ε : ℕ) : WithBot ℕ) :=
    degree_le_of_natDegree_le hsh.1.le
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(Rpoly (ellF κ ε) (dtF κ)).eval x| ≤ 1 := fun x hx =>
    EIGFILTER.lemma2iii _ _ (dtF_pos hκ) (dtF_lt_one hκ) x (abs_le.2 hx)
  have hl := one_le_ellF hκ hε hε1
  obtain ⟨Qc, hre, -, Φ, hAch⟩ := QSPREAL.corollary10_of_le (2 * ellF κ ε) (by omega) _ hdeg
    (hasParity_R κ ε hκ) hb
  have h : ∃ Φ, GoodPhases κ ε Φ := ⟨Φ, Qc, hre, hAch⟩
  unfold phasesF
  rw [dif_pos h]
  exact Classical.choose_spec h

/-! ## The round -/

variable (s n)

/-- The natural register `q | f | BL`. -/
abbrev NR (s n : ℕ) : ℕ := 1 + (1 + BL s n)

/-- The block-encoding layout inside the natural register. -/
def wBL : Fin (BL s n) ↪ Fin (NR s n) := (Fin.natAddEmb 1).trans (Fin.natAddEmb 1)

/-- The preparation and the walk. -/
def walkC (κ : ℝ) : Prog s n (BL s n) := prepC s n ++ evoC s n (phis (aκ κ) (Tad κ)) (Tad κ)

/-- The flag: `NOT` on `q` controlled on the ancillas being `|0^m⟩`. -/
def flagC : Prog s n (NR s n) := Circuit.mapWires (liftW (Fin.natAddEmb 1)) (cnotPiC s n)

/-- **One round on the natural register.** -/
def roundN (κ ε : ℝ) : Prog s n (NR s n) :=
  Circuit.mapWires (wBL s n) (walkC s n κ) ++ flagC s n ++
    Circuit.mapWires (Fin.natAddEmb 1) (coreC s n (phasesF κ ε))

/-- The measured wires: `q`, `f` and the ancillas. -/
def wM : Fin (1 + (1 + Ma s)) ↪ Fin (NR s n) := liftW (liftW (Fin.castAddEmb (Sy n)))

/-- Success: `q = 1`, `f = 0`, ancillas `|0^m⟩`. -/
def aM : Qubits (1 + (1 + Ma s)) := Fin.append ![1] 0

variable {s n}

/-! ## Operators -/

lemma proj_append_one {k : ℕ} (z : Qubits k) :
    (proj (Fin.append ![(1 : Fin 2)] z) : Op (1 + k)) = anc P1 (proj z) := by
  ext x y
  obtain ⟨a, x', rfl⟩ := exists_append x
  obtain ⟨b, y', rfl⟩ := exists_append y
  rw [QSP.anc_apply]
  simp only [Fin.append_left, Fin.append_right, CIRCUIT.proj, Matrix.single_apply, op1, Matrix.of_apply,
    P1]
  have e : ∀ c (w : Qubits k), (Fin.append ![(1 : Fin 2)] z = Fin.append ![c] w) ↔ (1 = c ∧ z = w) := by
    intro c w
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrFun h (Fin.castAdd k 0); simpa using this
      · funext j; have := congrFun h (Fin.natAdd 1 j); simpa using this
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [e]
  fin_cases a <;> fin_cases b <;> simp

lemma proj_append_zero {k : ℕ} (z : Qubits k) :
    (proj (Fin.append ![(0 : Fin 2)] z) : Op (1 + k)) = anc P0 (proj z) := by
  ext x y
  obtain ⟨a, x', rfl⟩ := exists_append x
  obtain ⟨b, y', rfl⟩ := exists_append y
  rw [QSP.anc_apply]
  simp only [Fin.append_left, Fin.append_right, CIRCUIT.proj, Matrix.single_apply, op1, Matrix.of_apply,
    P0]
  have e : ∀ c (w : Qubits k), (Fin.append ![(0 : Fin 2)] z = Fin.append ![c] w) ↔ (0 = c ∧ z = w) := by
    intro c w
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have := congrFun h (Fin.castAdd k 0); simpa using this
      · funext j; have := congrFun h (Fin.natAdd 1 j); simpa using this
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [e]
  fin_cases a <;> fin_cases b <;> simp

lemma zero_eq_append {k : ℕ} : (0 : Qubits (1 + k)) = Fin.append ![(0 : Fin 2)] 0 := by
  funext i
  refine Fin.addCases (fun i0 => ?_) (fun j => ?_) i
  · have : i0 = 0 := Subsingleton.elim _ _
    subst this; simp
  · simp

/-- The success projection is `|1⟩⟨1| ⊗ |0⟩⟨0| ⊗ Π`. -/
lemma embed_wM : embed (wM s n) (proj (aM s)) = anc P1 (anc P0 (PiB s n)) := by
  rw [wM, aM, proj_append_one, embed_liftW_anc, zero_eq_append, proj_append_zero, embed_liftW_anc,
    ← zeroProj_eq_embed]

section Eval

variable (B : Op n) (UA : Unit → Op (s + n))

lemma eval_flagC : (flagC s n).eval (bx B UA) =
    anc Xm (anc 1 (PiB s n)) + anc 1 (anc 1 (1 - PiB s n)) := by
  rw [flagC, Program.eval, AE.eval_mapWires, ← Program.eval, eval_cnotPiC]
  have hc : QSVT.cNot (PiB s n) = anc Xm (PiB s n) + anc 1 (1 - PiB s n) := by
    rw [QSVT.cNot_eq_add]
    congr 1
    simp only [QSP.anc, op1_one]
  rw [hc, embed_add, embed_liftW_anc, embed_liftW_anc, embed_natAdd1, embed_natAdd1]

lemma act_op1_ket' (M : M2) (c : Fin 2) :
    act (op1 M) (ket ![c]) = M 0 c • ket ![0] + M 1 c • ket ![1] := EIGFILTER.act_op1_ket M c

lemma ket0_NR : (ket 0 : State (NR s n)) = tensor (ket ![0]) (tensor (ket ![0]) (ket 0)) := by
  rw [tensor_ket, tensor_ket]
  congr 1
  funext i
  refine Fin.addCases (fun i0 => ?_) (fun j => ?_) i
  · have : i0 = 0 := Subsingleton.elim _ _
    subst this; simp
  · refine Fin.addCases (fun i0 => ?_) (fun k => ?_) j
    · have : i0 = 0 := Subsingleton.elim _ _
      subst this; simp
    · simp

/-- **The measured vector of a round.** With `ψ` the state after the walk and `Πψ = |0^m⟩k`, the
success projection of the final state is `|1⟩|0⟩|0^m⟩ ⊗ (avgBlock k)`. -/
theorem measured_roundN (hBu : B ∈ unitaryGroup (Qubits n) ℂ)
    (hUA : UA () ∈ unitaryGroup (Qubits (s + n)) ℂ) (κ ε : ℝ) :
    measProj (wM s n) (aM s) (act ((roundN s n κ ε).eval (bx B UA)) (ket 0)) =
      tensor (ket ![1]) (tensor (ket ![0]) (lift0 (act (avgBlock (act (Vfin B UA)) (phasesF κ ε))
        (mv (zeroIn (Ma s) (Sy n))ᴴ (act ((walkC s n κ).eval (bx B UA)) (ket 0)))))) := by
  set ψ := act ((walkC s n κ).eval (bx B UA)) (ket 0) with hψ
  set k := mv (zeroIn (Ma s) (Sy n))ᴴ ψ with hk
  have hPi : act (PiB s n) ψ = lift0 k := by
    rw [hk, lift0_eq, act_eq_mv, ← mv_mul]; rfl
  have hev : (roundN s n κ ε).eval (bx B UA) =
      anc 1 ((coreC s n (phasesF κ ε)).eval (bx B UA)) *
        (anc Xm (anc 1 (PiB s n)) + anc 1 (anc 1 (1 - PiB s n))) *
        anc 1 (anc 1 ((walkC s n κ).eval (bx B UA))) := by
    rw [roundN, AA.Program.eval_append, AA.Program.eval_append, eval_flagC]
    simp only [Program.eval, AE.eval_mapWires]
    rw [embed_natAdd1, wBL, QUBITIZATION.embed_trans, embed_natAdd1, embed_natAdd1]
    exact (mul_assoc _ _ _).symm
  have hx : act (op1 Xm) (ket ![0]) = ket ![1] := by rw [act_op1_ket']; simp [Xm]
  have hp1 : act (op1 P1) (ket ![1]) = ket ![1] := by rw [act_op1_ket']; simp [P1]
  have hp0 : act (op1 P1) (ket ![0]) = 0 := by rw [act_op1_ket']; simp [P1]
  rw [measProj, embed_wM, hev, ket0_NR, AA.act_mul_apply, AA.act_mul_apply]
  simp only [act_anc_tensor, op1_one, act_one, one_apply_eq_self, ← hψ, act_add,
    _root_.add_apply, map_add, hx, hp1, hp0, tensor_zero_left, add_zero, hPi]
  rw [act_coreC B UA hBu hUA]

end Eval

end

end QCertBench.CASQLSP
