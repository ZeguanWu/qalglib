import QCertBench.SSOORACLE.SelC
import QCertBench.SSOORACLE.SelS
import QCertBench.SSOORACLE.SelG
import QCertBench.SSOORACLE.SelA

/-!
# SSOORACLE part 2: the controlled select and its inverse (claim `ControlledSelect`)

`csProg` is the product of the twelve factor programs F1 … F12 in time order on the data register
`Dr n` and the work register `wkS` (shared by all factors). Each factor cleanly implements an
operator with a block form on control and labels; the blocks multiply to the block of
`controlled (select)` (`target_eq`), so `csProg` cleanly implements `controlled (select)`
(`cleanImpl_csProg`). The inverse program implements its adjoint (`cleanImpl_inv`). Calls: 4 value,
3 + 3 position, 2 + 2 of `U_b`, none controlled; gates at most `614 n + 594 + 66 C_M`.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n p w : ℕ}

/-! ## The work register -/

/-- The work register of the select: `Y`'s work, `C`'s work with the extra qubit of `ctrl(M)`, and
`n + 3` wires for the reflections and phase gates. -/
abbrev wkS (n p w : ℕ) : ℕ := (n + 1) + ((WC p w + 1) + (n + 3))

def fY (n p w : ℕ) : Fin (n + 1) ↪ Fin (wkS n p w) := Fin.castAddEmb _
def fC (n p w : ℕ) : Fin (WC p w + 1) ↪ Fin (wkS n p w) :=
  (Fin.castAddEmb (n + 3)).trans (Fin.natAddEmb (n + 1))
def fR (n p w : ℕ) : Fin (n + 3) ↪ Fin (wkS n p w) :=
  (Fin.natAddEmb (WC p w + 1)).trans (Fin.natAddEmb (n + 1))
def fR2 (n p w : ℕ) : Fin (n + 2) ↪ Fin (wkS n p w) :=
  (⟨fun i => ⟨i, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ :
    Fin (n + 2) ↪ Fin (n + 3)).trans (fR n p w)
def wz (n p w : ℕ) : Fin (wkS n p w) := fR n p w 0

/-! ## The program -/

/-- **The controlled select**: F1 … F12 in time order. -/
def csProg (n p d : ℕ) (Mx My : Circuit Gate (WC p w)) :
    Program Box (size n p) access (Dr n + wkS n p w) :=
  g1Fac n p (fR2 n p w) ++
    Program.ofCircuit (eCirc n 3 (fR n p w)) ++
    Program.ofCircuit ((f3Circ n).mapWires (Fin.castAddEmb (wkS n p w))) ++
    yFac n p d (fY n p w) ++
    cFac n p My (fC n p w) ++
    Program.ofCircuit ((f6Circ n).mapWires (Fin.castAddEmb (wkS n p w))) ++
    cxhFac n p Mx (fC n p w) ++
    yhFac n p d (fY n p w) ++
    Program.ofCircuit (eCirc n 2 (fR n p w)) ++
    g10Fac n p (fR2 n p w) ++
    (Program.ofCircuit (zaCirc n (wz n p w)) ++
      Program.ofCircuit ((xaCirc n).mapWires (Fin.castAddEmb (wkS n p w)))) ++
    Program.ofCircuit (sgnCirc n (wz n p w))

/-! ## Correctness -/

theorem cleanImpl_csProg {d : ℕ} (hd : 1 ≤ d) {code : Sparse.ValueCode p} {s : ℝ} {CM : ℕ}
    {Mx My : Circuit Gate (WC p w)} (hMx : IsArith code s SSOLCU.gX CM Mx) (hMy : IsArith code s gY CM My)
    {A : Op n} {pos : Qubits n → Qubits n → Qubits n} {O : ∀ i, Op (size n p i)}
    (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) (hO : IsValXor code A (O .val))
    (hP : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    MCGATE.CleanImpl (interp O) (csProg n p d Mx My)
      (controlled (selV (cOp hMx hO * yOp d pos (O .pos : Op (n + n)))
        (stOp n * (cOp hMy hO * (yOp d pos (O .pos : Op (n + n)) * stOp n))) (Ubar (O .ub)))) := by
  have c1 := cleanImpl_gFac hU hO (cs1 n) (rs1 n) (r1top n) (fR2 n p w) (reflWires1 _)
  have c2 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (eCirc n 3 (fR n p w)) : Program Box (size n p) access _)
      (Matrix.diagonal (dE n 3)) := cleanImpl_ofCircuit (cleanImpl_eCirc 3 _)
  have c3 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit ((f3Circ n).mapWires (Fin.castAddEmb (wkS n p w))) :
        Program Box (size n p) access _) (MBU.gateOp (f3Circ n)) :=
    cleanImpl_ofCircuit (cleanImpl_dataGates _)
  have c4 := cleanImpl_Yfac hd (fY n p w) hP
  have c5 := cleanImpl_cFac hMy hO (fC n p w)
  have c6 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit ((f6Circ n).mapWires (Fin.castAddEmb (wkS n p w))) :
        Program Box (size n p) access _) (MBU.gateOp (f6Circ n)) :=
    cleanImpl_ofCircuit (cleanImpl_dataGates _)
  have c7 := cleanImpl_cxhFac hU hMx hO (fC n p w)
  have c8 := cleanImpl_YHfac hd (fY n p w) hU hO hP
  have c9 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (eCirc n 2 (fR n p w)) : Program Box (size n p) access _)
      (Matrix.diagonal (dE n 2)) := cleanImpl_ofCircuit (cleanImpl_eCirc 2 _)
  have c10 := cleanImpl_gFac hU hO (cs10 n) (r1rest n) (r1top n) (fR2 n p w) (reflWires10 _)
  have c11a : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (zaCirc n (wz n p w)) : Program Box (size n p) access _)
      (Matrix.diagonal (dZ [dq n, dl n 1] (da1 n))) := cleanImpl_ofCircuit (cleanImpl_zaCirc _)
  have c11b : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit ((xaCirc n).mapWires (Fin.castAddEmb (wkS n p w))) :
        Program Box (size n p) access _) (MBU.gateOp (xaCirc n)) :=
    cleanImpl_ofCircuit (cleanImpl_dataGates _)
  have c12 : MCGATE.CleanImpl (interp O)
      (Program.ofCircuit (sgnCirc n (wz n p w)) : Program Box (size n p) access _)
      (Matrix.diagonal (d12 n)) := cleanImpl_ofCircuit (cleanImpl_sgnCirc _)
  have hC := MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) (MCGATE.cleanImpl_append (I := interp O)
    (MCGATE.cleanImpl_append (I := interp O) c1 c2) c3) c4) c5) c6) c7) c8) c9) c10)
    (MCGATE.cleanImpl_append (I := interp O) c11a c11b)) c12
  have hB := (((((((((((blk_g1 hU).mul (blk_dE 3)).mul blk_f3).mul
    (blk_eRgD (yOp d pos (O .pos : Op (n + n))))).mul (blk_ctrlK (uR (cOp hMy hO)))).mul blk_f6).mul
    (blk_ctrlK (uR (cOp hMx hO)ᴴ))).mul (blk_eRgD (yOp d pos (O .pos : Op (n + n)))ᴴ)).mul (blk_dE 2)).mul
    (blk_g10 hU)).mul blk_f11).mul blk_f12
  have hY : star (yOp d pos (O .pos : Op (n + n))) * yOp d pos (O .pos : Op (n + n)) = 1 :=
    mem_unitaryGroup_iff'.1 (isU_yOp hd hU hP)
  have hT := Blk.congr hB fun q l =>
    (target_eq (cOp hMx hO) (cOp hMy hO) (yOp d pos (O .pos : Op (n + n))) (Ubar (O .ub : Op n))
      hY q l).symm
  rw [Blk.eq hT (blk_controlled_sel _)] at hC
  exact hC

/-! ## Calls, gates, two-qubit gates -/

lemma calls_csProg (d : ℕ) (Mx My : Circuit Gate (WC p w)) (i : Box) (c : Call) :
    Program.calls i c (csProg n p d Mx My) = callCount i c := by
  simp only [csProg, g1Fac, g10Fac, yFac, yhFac, cFac, cxhFac, calls_append, calls_ofCircuit,
    calls_gFac, calls_inverse, calls_mapWires, calls_yProg, calls_ccProg]
  cases i <;> cases c <;> rfl

lemma calls_csInv (d : ℕ) (Mx My : Circuit Gate (WC p w)) (i : Box) (c : Call) :
    Program.calls i c (Circuit.inverse qadj (csProg n p d Mx My)) = callCount i c := by
  rw [calls_inverse, calls_csProg]
  cases i <;> cases c <;> rfl

lemma gateCount_csProg {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {code : Sparse.ValueCode p} {s : ℝ}
    {CM : ℕ} {Mx My : Circuit Gate (WC p w)} (hMx : IsArith code s SSOLCU.gX CM Mx)
    (hMy : IsArith code s gY CM My) :
    gateCount (csProg n p d Mx My) ≤ 4000 * (n + 1) + 70 * CM := by
  have e1 := gateCount_g1Fac (p := p) (fR2 n p w)
  have e10 := gateCount_g10Fac (p := p) (fR2 n p w)
  have e2 : Circuit.size (eCirc n 3 (fR n p w)) = 34 * n + 103 := size_eCirc 3 _
  have e9 : Circuit.size (eCirc n 2 (fR n p w)) = 34 * n + 103 := size_eCirc 2 _
  have e3 : Circuit.size (f3Circ n) ≤ 18 := size_fred_le _ _ _
  have e4 := gateCount_yProg (n := n) (p := p) hd hdn
  have e5 := gateCount_ccProg (n := n) hMy
  have e7 := gateCount_ccProg (n := n) hMx
  have e6 := size_f6_le (n := n)
  have e11 : Circuit.size (zaCirc n (wz n p w)) ≤ 33 := size_zaCirc_le _
  have e11' : Circuit.size (xaCirc n) ≤ 1 := size_ctrlC_le _ _ _
  have e12 := size_sgnCirc_le (n := n) (wz n p w)
  simp only [csProg, yFac, yhFac, cFac, cxhFac, gateCount_append, gateCount_ofCircuit,
    gateCount_inverse, gateCount_mapWires, MCGATE.size_mapWires]
  omega

lemma gatesTwoQubit_csProg (d : ℕ) {code : Sparse.ValueCode p} {s : ℝ} {CM : ℕ}
    {Mx My : Circuit Gate (WC p w)} (hMx : IsArith code s SSOLCU.gX CM Mx)
    (hMy : IsArith code s gY CM My) : GatesTwoQubit (csProg n p d Mx My) := by
  have t12 : MCGATE.TwoQubit (sgnCirc n (wz n p w)) :=
    MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2
      ⟨twoQubit_zD _ _ _, twoQubit_zD _ _ _⟩, twoQubit_zD _ _ _⟩, twoQubit_zD _ _ _⟩
  have tY := gatesTwoQubit_mapWires (MCGATE.sumEmb (eRgD n) (fY n p w)) (gatesTwoQubit_yProg (n := n)
    (p := p) d)
  have tC5 := gatesTwoQubit_mapWires
    (MCGATE.sumEmb (Function.Embedding.refl (Fin (Dr n))) (fC n p w)) (gatesTwoQubit_ccProg hMy)
  have tC7 := gatesTwoQubit_mapWires
    (MCGATE.sumEmb (Function.Embedding.refl (Fin (Dr n))) (fC n p w)) (gatesTwoQubit_ccProg hMx)
  exact gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append
    (gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append
    (gatesTwoQubit_append (gatesTwoQubit_append (gatesTwoQubit_append
      (gatesTwoQubit_gFac _ _ _ _)
      (gatesTwoQubit_ofCircuit (twoQubit_eCirc 3 _)))
      (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_mapWires _ (twoQubit_fred _ _ _))))
      tY) tC5)
      (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_mapWires _ twoQubit_f6)))
      (gatesTwoQubit_inverse tC7)) (gatesTwoQubit_inverse tY))
      (gatesTwoQubit_ofCircuit (twoQubit_eCirc 2 _))) (gatesTwoQubit_gFac _ _ _ _))
      (gatesTwoQubit_append (gatesTwoQubit_ofCircuit (twoQubit_zD _ _ _))
        (gatesTwoQubit_ofCircuit (MCGATE.twoQubit_mapWires _ (MCGATE.twoQubit_ctrlC _ _ _)))))
      (gatesTwoQubit_ofCircuit t12)

/-! ## Claim `ControlledSelect` -/

/-- The walk operators, the padding, and the two clean implementations, for fixed oracles. -/
theorem select_spec {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {code : Sparse.ValueCode p} {s : ℝ}
    {CM : ℕ} {Mx My : Circuit Gate (WC p w)} (hMx : IsArith code s SSOLCU.gX CM Mx)
    (hMy : IsArith code s gY CM My) {A : Op n} {pos : Qubits n → Qubits n → Qubits n}
    {O : ∀ i, Op (size n p i)} (hA : A.IsHermitian) (hO : IsValXor code A (O .val))
    (hP : Sparse.IsPositionOracle (s := d) A pos (O .pos)) (hUb : SSOLCU.IsU (O .ub)) :
    ∃ Ux Uy : Op ((1 + n) + SSOLCU.L n), SSOLCU.IsU Ux ∧ SSOLCU.IsU Uy ∧
      SSOLCU.IsPad d A s (padF d pos) ∧ SSOLCU.IsUx d A s (padF d pos) SSOLCU.gX Ux ∧
      SSOLCU.IsUy d A s (padF d pos) Uy ∧
      MCGATE.CleanImpl (interp O) (csProg n p d Mx My) (controlled (selV Ux Uy (Ubar (O .ub)))) ∧
      MCGATE.CleanImpl (interp O) (Circuit.inverse qadj (csProg n p d Mx My))
        (controlled (selV Ux Uy (Ubar (O .ub)))ᴴ) := by
  have hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ := by
    intro i
    cases i
    · exact hO.1
    · exact hP.1
    · exact hUb
  have hCS := cleanImpl_csProg hd hMx hMy hU hO hP
  have hV := isU_of_cleanImpl hCS (Circuit.eval_mem_unitaryGroup _ (interp_mem_unitaryGroup hU) _)
  have hI := cleanImpl_inv hU hO hV hCS
  rw [controlled_conjTranspose] at hI
  refine ⟨cOp hMx hO * yOp d pos (O .pos : Op (n + n)),
    stOp n * (cOp hMy hO * (yOp d pos (O .pos : Op (n + n)) * stOp n)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_mem (isU_cOp hMx hU hO) (isU_yOp hd hU hP)
  · exact mul_mem isU_stOp (mul_mem (isU_cOp hMy hU hO) (mul_mem (isU_yOp hd hU hP) isU_stOp))
  · exact isPad hdn hP s
  · exact isUx hd hdn hMx hO hP
  · exact isUy hd hdn hMy hA hO hP
  · exact hCS
  · exact hI

/-- **Claim `ControlledSelect`.** -/
theorem controlledSelect : ControlledSelect := fun n d p w _ _ _ Mx My hd hdn hMx hMy =>
  ⟨wkS n p w, csProg n p d Mx My, Circuit.inverse qadj (csProg n p d Mx My),
    calls_csProg d Mx My, calls_csInv d Mx My, gateCount_csProg hd hdn hMx hMy,
    (gateCount_inverse _).trans_le (gateCount_csProg hd hdn hMx hMy),
    gatesTwoQubit_csProg d hMx hMy, gatesTwoQubit_inverse (gatesTwoQubit_csProg d hMx hMy),
    fun _ _ _ _ hA hO hP hUb _ => select_spec hd hdn hMx hMy hA hO hP hUb⟩

end

end QCertBench.SSOORACLE
