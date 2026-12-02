import QCertBench.HUBBARDMBQC.PanelAux

/-!
# HUBBARDMBQC: panel V realizes (S58)

The pattern of Fig. S5(a) is glued from its 18 pieces in time order (`ITEM.md`, R2): the legs of qubits
`2j − 1`, `2j + 1`; the first `R_zzz^{(2j−1,2j,2j+1)}` pattern; the legs between; the second; the four
three-qubit chains; the two `R_zzz^{(2j,2j+1,2j+2)}` patterns with the legs between; the last legs; the `R_zz`
pattern. Each piece enters with the frame left by the pieces before it (`frame_glue`), its angles are
`hAngle`'s (the sums of `Model.lean` are the frames, by `gf2`), and the pieces with an input at the end of
a red arrow are placed by `hMerge` (item KITAEVGEN's `map_spec`). The glued pattern has the qubits, edges,
inputs and outputs of `panelPat false`; the frames after it are (S74)–(S82); the gates compose to (S58).

Panel W (Fig. S5(b)) consists of the same 18 pieces and two more (a leg on row 5 and an `R_zz` pattern on
rows 5–7). The 18 pieces are measured alike in both panels except at `(40,7)` (`φ̄^+_{2N}` in place of
`ψ̄^3_{2j+2}`), which changes only the first angle of wire 3's last leg (`xi3`). So the assembly is stated
once for both (`panel18_realizes`, with `last`), for reuse by item HUBBARDEND, and `panelV_realizes` is its case
`last = false`.
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-- **The first angle of wire 3's last leg** (row 7, columns 39–43; measured at `(40,7)`): `−γ` in Fig. S5(a)
(`ψ̄^3_{2j+2}`), `−gφ − γ` in Fig. S5(b) (`φ̄^+_{2N}`). -/
def xi3 (last : Bool) (φ g : ℝ) : ℝ :=
  if last then -(g * φ) - γE else -γE

/-- **The gate of panel V's 18 pieces**, with `ξ` the first angle of wire 3's last leg: (S58) for `ξ = −γ`
(`gate18_vGate`); for `ξ = −gφ − γ`, the part of (S59) that panel W's first 18 pieces apply. -/
def gate18 (φ g ξ : ℝ) : Op 4 :=
  rzzW 4 0 (g * φ) * onW 4 0 (rzMat (g * φ)) * eulW 4 1 (-(g * φ) - γE) (-βE) (-αE) *
    eulW 4 3 ξ (-βE) (-αE) * hopPart 4 0 φ

lemma gate18_vGate (φ g : ℝ) : gate18 φ g (xi3 false φ g) = vGate 4 0 φ g :=
  rfl

/-- The angle at `(40,7)`, in the form wire 3's last leg needs (`sPhiPd` and `sPsi3d` are the same sum). -/
lemma hA_40_7_eq (last : Bool) (φ g : ℝ) (f : ExpsN) (t : Site 2 → Fin 2) :
    hAngle last φ g f t (sq 40 7) = psign (sPsi3d f t) * -xi3 last φ g := by
  cases last
  · hang
    show psign (sPsi3d f t) * γE = psign (sPsi3d f t) * -(-γE)
    ring
  · hang
    show psign (sPsi3d f t) * (g * φ + γE) = psign (sPsi3d f t) * -(-(g * φ) - γE)
    ring

/-- **The gates of the 18 pieces, in time order, compose to `gate18`** ((S58) for `ξ = −γ`). -/
lemma gate18_eq (φ g ξ : ℝ) :
    rzzW 4 0 (g * φ) * (onW 4 3 (eulerMat ξ (-βE) (-αE)) * (onW 4 1 (eulerMat (-(g * φ) - γE) (-βE) (-αE)) * (onW 4 0 (eulerMat (0) (g * φ) (0)) * (rzzzW 4 1 φ * (onW 4 1 (eulerMat (lamE + αE) (βE) (γE)) * (onW 4 3 (eulerMat (lamE + αE) (βE) (γE)) * (rzzzW 4 1 φ * (onW 4 3 (rxMat (-lamE)) * (onW 4 2 (rxMat (lamE)) * (onW 4 1 (rxMat (-lamE)) * (onW 4 0 (rxMat (lamE)) * (rzzzW 4 0 φ * (onW 4 0 (eulerMat (-γE) (-βE) (-lamE - αE)) * (onW 4 2 (eulerMat (-γE) (-βE) (-lamE - αE)) * (rzzzW 4 0 φ * (onW 4 2 (eulerMat (αE) (βE) (γE)) * (onW 4 0 (eulerMat (αE) (βE) (γE)) * (1)))))))))))))))))) = gate18 φ g ξ := by
  have eul : ∀ i a b c, eulW 4 i a b c = onW 4 i (eulerMat a b c) := fun i a b c => by
    rw [eulW, onW_mul, onW_mul]
    rfl
  have rz : eulerMat 0 (g * φ) 0 = rzMat (g * φ) := by
    rw [eulerMat, rxMat_zero, Matrix.one_mul, Matrix.mul_one]
  have cm : ∀ i j : ℕ, i ≠ j → ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      onW 4 i A * onW 4 j B = onW 4 j B * onW 4 i A := by
    intro i j hij A B
    rw [onW_eq, onW_eq]
    refine prodOp_comm _ _ fun k => ?_
    by_cases h1 : (k : ℕ) = i
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hij (h1 ▸ h2), Matrix.mul_one, Matrix.one_mul]
    · rw [ite_eq_right h1, Matrix.one_mul, Matrix.mul_one]
  have lam : lamE = αE := rfl
  rw [gate18, hopPart]
  simp only [eul, Nat.zero_add, rz, lam, Matrix.mul_assoc, Matrix.mul_one]
  rw [swap_mul (cm 3 1 (by norm_num) _ _), swap_mul (cm 3 0 (by norm_num) _ _),
    swap_mul (cm 1 0 (by norm_num) _ _)]
  rw [swap_mul (cm 3 2 (by norm_num) (rxMat (-αE)) (rxMat αE)),
    swap_mul (cm 3 1 (by norm_num) (rxMat (-αE)) (rxMat (-αE))),
    swap_mul (cm 3 0 (by norm_num) (rxMat (-αE)) (rxMat αE)),
    swap_mul (cm 2 1 (by norm_num) (rxMat αE) (rxMat (-αE))),
    swap_mul (cm 2 0 (by norm_num) (rxMat αE) (rxMat αE)),
    swap_mul (cm 1 0 (by norm_num) (rxMat (-αE)) (rxMat αE))]
  rw [cm 2 0 (by norm_num) (eulerMat αE βE γE) (eulerMat αE βE γE)]

set_option maxHeartbeats 0 in
/-- **Panel V's 18 pieces, for either panel** (SM §III.B, Fig. S5, (S58), (S60)–(S82); `last`: the angles of
Fig. S5(b)): glued on the drawn sites of Fig. S5(a) with the red arrows identified, entered with any byproduct
`f`, they realize `U_Σ G f†`, with `G` (S58) for panel V and with wire 3's last leg at `xi3 true` for panel W,
and `U_Σ` the byproduct (S74)–(S82) (the same for both: the frames do not depend on the angles). -/
theorem panel18_realizes (last : Bool) (φ g : ℝ) (f : ExpsN) (s : Site 2 → Fin 2) :
    ∃ P : OPat (Site 2) 4, OSpec P (vSites.image hMerge) ((latEdges vSites).image (Sym2.map hMerge)) hIn
        ![sq 47 3, sq 47 1, sq 39 5, sq 43 7] ∧
      P.Realizes (hDir last φ g f fun p => s (hMerge p)) s
        (uSigmaN 4 (panelOut false f fun p => s (hMerge p)) * gate18 φ g (xi3 last φ g) * (uSigmaN 4 f)ᴴ) := by
  set t : Site 2 → Fin 2 := fun p => s (hMerge p) with ht
  set r : Site 2 → EuclideanSpace ℝ (Fin 3) := hDir last φ g f t with hr
  set Rd : Site 2 → EuclideanSpace ℝ (Fin 3) := fun p => r (hMerge p) with hRd
  have hD : ∀ p ∈ vSymbols, Rd p = xyDir (hAngle last φ g f t p) := fun p hp => dir_sym last φ g f t hp
  have dX : ∀ p, hMerge p ∉ wSymbols → Rd p = xDir := fun p hp => dir_x last φ g f t hp
  have hR0 : (OPat.idle w4).Realizes r s (frm 4 f.z f.x * 1 * (frm 4 f.z f.x)ᴴ) := by
    rw [Matrix.mul_one, frm_mul_conjTranspose]
    exact idleWires (Site 2) 4 w4 r s
  have hA_2_1 : hAngle last φ g f t (sq 2 1) = psign (sPsiM1a f t) * (-αE) := by
    hang
  have hA_3_1 : hAngle last φ g f t (sq 3 1) = psign (sPsiM2a f t) * (-βE) := by
    hang
  have hA_4_1 : hAngle last φ g f t (sq 4 1) = psign (sPsiM3a f t) * (-γE) := by
    hang
  have hA_12_1 : hAngle last φ g f t (sq 12 1) = psign (sPsi3c f t) * γE := by
    hang
  have hA_13_1 : hAngle last φ g f t (sq 13 1) = psign (sPsi2c f t) * βE := by
    hang
  have hA_14_1 : hAngle last φ g f t (sq 14 1) = psign (sChiPc f t) * (lamE + αE) := by
    hang
  have hA_22_1 : hAngle last φ g f t (sq 22 1) = psign (sPsiM4a f t) * (-lamE) := by
    hang
  have hA_41_1 : hAngle last φ g f t (sq 41 1) = -(psign (sPhiMa f t) * (g * φ)) := by
    hang
  have hA_44_2 : hAngle last φ g f t (sq 44 2) = -(psign (sPhi01 f t) * (g * φ)) := by
    hang
  have hA_7_3 : hAngle last φ g f t (sq 7 3) = -(psign (sPhiM012 f t) * φ) := by
    hang
  have hA_17_3 : hAngle last φ g f t (sq 17 3) = -(psign (sPhiP012 f t) * φ) := by
    hang
  have hA_22_3 : hAngle last φ g f t (sq 22 3) = psign (sPsi4b f t) * lamE := by
    hang
  have hA_30_3 : hAngle last φ g f t (sq 30 3) = -(psign (sChiMd f t) * (lamE + αE)) := by
    hang
  have hA_31_3 : hAngle last φ g f t (sq 31 3) = psign (sPsiM2d f t) * (-βE) := by
    hang
  have hA_32_3 : hAngle last φ g f t (sq 32 3) = psign (sPsiM3d f t) * (-γE) := by
    hang
  have hA_40_3 : hAngle last φ g f t (sq 40 3) = psign (sPhiPb f t) * (g * φ + γE) := by
    hang
  have hA_41_3 : hAngle last φ g f t (sq 41 3) = psign (sPsi2b f t) * βE := by
    hang
  have hA_42_3 : hAngle last φ g f t (sq 42 3) = psign (sPsi1b f t) * αE := by
    hang
  have hA_2_5 : hAngle last φ g f t (sq 2 5) = psign (sPsiM1c f t) * (-αE) := by
    hang
  have hA_3_5 : hAngle last φ g f t (sq 3 5) = psign (sPsiM2c f t) * (-βE) := by
    hang
  have hA_4_5 : hAngle last φ g f t (sq 4 5) = psign (sPsiM3c f t) * (-γE) := by
    hang
  have hA_12_5 : hAngle last φ g f t (sq 12 5) = psign (sPsi3a f t) * γE := by
    hang
  have hA_13_5 : hAngle last φ g f t (sq 13 5) = psign (sPsi2a f t) * βE := by
    hang
  have hA_14_5 : hAngle last φ g f t (sq 14 5) = psign (sChiPa f t) * (lamE + αE) := by
    hang
  have hA_22_5 : hAngle last φ g f t (sq 22 5) = psign (sPsiM4c f t) * (-lamE) := by
    hang
  have hA_25_5 : hAngle last φ g f t (sq 25 5) = -(psign (sPhiM123 f t) * φ) := by
    hang
  have hA_35_5 : hAngle last φ g f t (sq 35 5) = -(psign (sPhiP123 f t) * φ) := by
    hang
  have hA_22_7 : hAngle last φ g f t (sq 22 7) = psign (sPsi4d f t) * lamE := by
    hang
  have hA_30_7 : hAngle last φ g f t (sq 30 7) = -(psign (sChiMb f t) * (lamE + αE)) := by
    hang
  have hA_31_7 : hAngle last φ g f t (sq 31 7) = psign (sPsiM2b f t) * (-βE) := by
    hang
  have hA_32_7 : hAngle last φ g f t (sq 32 7) = psign (sPsiM3b f t) * (-γE) := by
    hang
  have hA_40_7 := hA_40_7_eq last φ g f t
  have hA_41_7 : hAngle last φ g f t (sq 41 7) = psign (sPsi2d f t) * βE := by
    hang
  have hA_42_7 : hAngle last φ g f t (sq 42 7) = psign (sPsi1d f t) * αE := by
    hang
  -- step 1: Euler leg, wire 0, row 1, columns 1–5
  obtain ⟨P1, hP1, hR1⟩ := legF 1 1 Rd t (αE) (βE) (γE) (f.z 0) (f.x 0)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 2 1) (by decide +kernel)).trans (congrArg xyDir hA_2_1)) (by hsums) (by ring))
    (dir_fix ((hD (sq 3 1) (by decide +kernel)).trans (congrArg xyDir hA_3_1)) (by hsums) (by ring))
    (dir_fix ((hD (sq 4 1) (by decide +kernel)).trans (congrArg xyDir hA_4_1)) (by hsums) (by ring))
  have hRr1 := realizes_merge (by rw [hP1.1]; decide +kernel) hR1
  obtain ⟨A1, hA1, hRA1⟩ := frame_glue (PAULI.wire 0) idle4Spec hP1 hR0 hRr1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 5 1, sq 5 3, sq 1 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 0 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 2: Euler leg, wire 2, row 5, columns 1–5
  obtain ⟨P2, hP2, hR2⟩ := legF 1 5 Rd t (αE) (βE) (γE) (f.z 2) (f.x 2)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 2 5) (by decide +kernel)).trans (congrArg xyDir hA_2_5)) (by hsums) (by ring))
    (dir_fix ((hD (sq 3 5) (by decide +kernel)).trans (congrArg xyDir hA_3_5)) (by hsums) (by ring))
    (dir_fix ((hD (sq 4 5) (by decide +kernel)).trans (congrArg xyDir hA_4_5)) (by hsums) (by ring))
  have hRr2 := realizes_merge (by rw [hP2.1]; decide +kernel) hR2
  obtain ⟨A2, hA2, hRA2⟩ := frame_glue (PAULI.wire 2) hA1 hP2 hRA1 hRr2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 5 1, sq 5 3, sq 5 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 2 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 3: R_zzz pattern moved by (4, 0), wires 0,1,2
  obtain ⟨P3, hP3, hR3⟩ := zzzF 4 0 Rd t φ ![t (sq 1 1) + t (sq 3 1) + f.z 0, f.z 1, t (sq 1 5) + t (sq 3 5) + f.z 2]
    ![t (sq 2 1) + t (sq 4 1) + f.x 0, f.x 1, t (sq 2 5) + t (sq 4 5) + f.x 2]
    (dir_fixC ((hD (sq 7 3) (by decide +kernel)).trans (congrArg xyDir hA_7_3)) (by hsumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzzX 4 0, hMerge p ∉ wSymbols) p hp))
  have hRr3 := realizes_merge (by rw [hP3.1]; decide +kernel) hR3
  obtain ⟨A3, hA3, hRA3⟩ := frame_glue σ012 hA2 hP3 hRA2 hRr3 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 11 5, sq 11 3, sq 11 1, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb3' σ012 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _
      (fun k => by fin_cases k <;> fsum) (fun k => by fin_cases k <;> fsum) φ)
  -- step 4: Euler leg, wire 2, row 1, columns 11–15
  obtain ⟨P4, hP4, hR4⟩ := legF 11 1 Rd t (-γE) (-βE) (-lamE - αE) (t (sq 1 5) + t (sq 3 5) + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + f.z 2) (t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) + f.x 2)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 12 1) (by decide +kernel)).trans (congrArg xyDir hA_12_1)) (by hsums) (by ring))
    (dir_fix ((hD (sq 13 1) (by decide +kernel)).trans (congrArg xyDir hA_13_1)) (by hsums) (by ring))
    (dir_fix ((hD (sq 14 1) (by decide +kernel)).trans (congrArg xyDir hA_14_1)) (by hsums) (by ring))
  have hRr4 := realizes_merge (by rw [hP4.1]; decide +kernel) hR4
  obtain ⟨A4, hA4, hRA4⟩ := frame_glue (PAULI.wire 2) hA3 hP4 hRA3 hRr4 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 11 5, sq 11 3, sq 15 1, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 2 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 5: Euler leg, wire 0, row 5, columns 11–15
  obtain ⟨P5, hP5, hR5⟩ := legF 11 5 Rd t (-γE) (-βE) (-lamE - αE) (t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + f.z 0) (t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) + f.x 0)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 12 5) (by decide +kernel)).trans (congrArg xyDir hA_12_5)) (by hsums) (by ring))
    (dir_fix ((hD (sq 13 5) (by decide +kernel)).trans (congrArg xyDir hA_13_5)) (by hsums) (by ring))
    (dir_fix ((hD (sq 14 5) (by decide +kernel)).trans (congrArg xyDir hA_14_5)) (by hsums) (by ring))
  have hRr5 := realizes_merge (by rw [hP5.1]; decide +kernel) hR5
  obtain ⟨A5, hA5, hRA5⟩ := frame_glue (PAULI.wire 0) hA4 hP5 hRA4 hRr5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 15 5, sq 11 3, sq 15 1, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 0 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 6: R_zzz pattern moved by (14, 0), wires 2,1,0
  obtain ⟨P6, hP6, hR6⟩ := zzzF 14 0 Rd t φ ![t (sq 1 5) + t (sq 3 5) + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + t (sq 11 1) + t (sq 13 1) + f.z 2, t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + f.z 1, t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + t (sq 11 5) + t (sq 13 5) + f.z 0]
    ![t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) + t (sq 12 1) + t (sq 14 1) + f.x 2, t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + f.x 1, t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) + t (sq 12 5) + t (sq 14 5) + f.x 0]
    (dir_fixC ((hD (sq 17 3) (by decide +kernel)).trans (congrArg xyDir hA_17_3)) (by hsumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzzX 14 0, hMerge p ∉ wSymbols) p hp))
  obtain ⟨Q6, hQ6, hRQ6⟩ := map_spec hP6 hMerge (hMerge_injOn (by decide +kernel)) (r' := r) (s' := s)
    (fun _ _ => rfl) (fun _ _ => rfl) hR6
  obtain ⟨A6, hA6, hRA6⟩ := frame_glue σ210 hA5 hQ6 hRA5 hRQ6 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 21 1, sq 21 3, sq 21 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb3' σ210 0 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _
      (fun k => by fin_cases k <;> fsum) (fun k => by fin_cases k <;> fsum) φ)
  -- step 7: three-qubit chain, wire 0, row 1, columns 21–23
  obtain ⟨P7, hP7, hR7⟩ := chainF 21 1 Rd t (lamE) (t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + t (sq 11 5) + t (sq 13 5) + t (sq 15 5) + t (sq 16 4) + t (sq 17 3) + t (sq 18 2) + t (sq 19 1) + f.z 0) (t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) + t (sq 12 5) + t (sq 14 5) + t (sq 16 5) + t (sq 17 4) + t (sq 18 3) + t (sq 19 2) + t (sq 20 1) + f.x 0)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 22 1) (by decide +kernel)).trans (congrArg xyDir hA_22_1)) (by hsums) (by ring))
  have hRr7 := realizes_merge (by rw [hP7.1]; decide +kernel) hR7
  obtain ⟨A7, hA7, hRA7⟩ := frame_glue (PAULI.wire 0) hA6 hP7 hRA6 hRr7 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 21 3, sq 21 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 0 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 8: three-qubit chain, wire 1, row 3, columns 21–23
  obtain ⟨P8, hP8, hR8⟩ := chainF 21 3 Rd t (-lamE) (t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + f.z 1) (t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + f.x 1)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 22 3) (by decide +kernel)).trans (congrArg xyDir hA_22_3)) (by hsums) (by ring))
  have hRr8 := realizes_merge (by rw [hP8.1]; decide +kernel) hR8
  obtain ⟨A8, hA8, hRA8⟩ := frame_glue (PAULI.wire 1) hA7 hP8 hRA7 hRr8 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 23 3, sq 21 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 1 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 9: three-qubit chain, wire 2, row 5, columns 21–23
  obtain ⟨P9, hP9, hR9⟩ := chainF 21 5 Rd t (lamE) (t (sq 1 5) + t (sq 3 5) + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + t (sq 11 1) + t (sq 13 1) + t (sq 15 1) + t (sq 16 2) + t (sq 17 3) + t (sq 18 4) + t (sq 19 5) + f.z 2) (t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) + t (sq 20 5) + f.x 2)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 22 5) (by decide +kernel)).trans (congrArg xyDir hA_22_5)) (by hsums) (by ring))
  have hRr9 := realizes_merge (by rw [hP9.1]; decide +kernel) hR9
  obtain ⟨A9, hA9, hRA9⟩ := frame_glue (PAULI.wire 2) hA8 hP9 hRA8 hRr9 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 23 3, sq 23 5, sq 21 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 2 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 10: three-qubit chain, wire 3, row 7, columns 21–23
  obtain ⟨P10, hP10, hR10⟩ := chainF 21 7 Rd t (-lamE) (f.z 3) (f.x 3)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 22 7) (by decide +kernel)).trans (congrArg xyDir hA_22_7)) (by hsums) (by ring))
  have hRr10 := realizes_merge (by rw [hP10.1]; decide +kernel) hR10
  obtain ⟨A10, hA10, hRA10⟩ := frame_glue (PAULI.wire 3) hA9 hP10 hRA9 hRr10 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 23 3, sq 23 5, sq 23 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 3 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 11: R_zzz pattern moved by (22, 2), wires 1,2,3
  obtain ⟨P11, hP11, hR11⟩ := zzzF 22 2 Rd t φ ![t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + f.z 1, t (sq 1 5) + t (sq 3 5) + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + t (sq 11 1) + t (sq 13 1) + t (sq 15 1) + t (sq 16 2) + t (sq 17 3) + t (sq 18 4) + t (sq 19 5) + t (sq 21 5) + f.z 2, t (sq 21 7) + f.z 3]
    ![t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + f.x 1, t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) + t (sq 20 5) + t (sq 22 5) + f.x 2, t (sq 22 7) + f.x 3]
    (dir_fixC ((hD (sq 25 5) (by decide +kernel)).trans (congrArg xyDir hA_25_5)) (by hsumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzzX 22 2, hMerge p ∉ wSymbols) p hp))
  have hRr11 := realizes_merge (by rw [hP11.1]; decide +kernel) hR11
  obtain ⟨A11, hA11, hRA11⟩ := frame_glue σ123 hA10 hP11 hRA10 hRr11 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 29 7, sq 29 5, sq 29 3]
    (by decide +kernel) (by decide +kernel)
    (emb3' σ123 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _
      (fun k => by fin_cases k <;> fsum) (fun k => by fin_cases k <;> fsum) φ)
  -- step 12: Euler leg, wire 3, row 3, columns 29–33
  obtain ⟨P12, hP12, hR12⟩ := legF 29 3 Rd t (lamE + αE) (βE) (γE) (t (sq 21 7) + t (sq 23 7) + t (sq 24 6) + t (sq 25 5) + t (sq 26 4) + t (sq 27 3) + f.z 3) (t (sq 22 7) + t (sq 24 7) + t (sq 25 6) + t (sq 26 5) + t (sq 27 4) + t (sq 28 3) + f.x 3)
    (dX _ (by decide +kernel))
    (dir_fixN ((hD (sq 30 3) (by decide +kernel)).trans (congrArg xyDir hA_30_3)) (by hsums) (by ring))
    (dir_fix ((hD (sq 31 3) (by decide +kernel)).trans (congrArg xyDir hA_31_3)) (by hsums) (by ring))
    (dir_fix ((hD (sq 32 3) (by decide +kernel)).trans (congrArg xyDir hA_32_3)) (by hsums) (by ring))
  have hRr12 := realizes_merge (by rw [hP12.1]; decide +kernel) hR12
  obtain ⟨A12, hA12, hRA12⟩ := frame_glue (PAULI.wire 3) hA11 hP12 hRA11 hRr12 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 29 7, sq 29 5, sq 33 3]
    (by decide +kernel) (by decide +kernel)
    (emb1' 3 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 13: Euler leg, wire 1, row 7, columns 29–33
  obtain ⟨P13, hP13, hR13⟩ := legF 29 7 Rd t (lamE + αE) (βE) (γE) (t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + t (sq 23 3) + t (sq 24 4) + t (sq 25 5) + t (sq 26 6) + t (sq 27 7) + f.z 1) (t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + t (sq 24 3) + t (sq 25 4) + t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + f.x 1)
    (dX _ (by decide +kernel))
    (dir_fixN ((hD (sq 30 7) (by decide +kernel)).trans (congrArg xyDir hA_30_7)) (by hsums) (by ring))
    (dir_fix ((hD (sq 31 7) (by decide +kernel)).trans (congrArg xyDir hA_31_7)) (by hsums) (by ring))
    (dir_fix ((hD (sq 32 7) (by decide +kernel)).trans (congrArg xyDir hA_32_7)) (by hsums) (by ring))
  have hRr13 := realizes_merge (by rw [hP13.1]; decide +kernel) hR13
  obtain ⟨A13, hA13, hRA13⟩ := frame_glue (PAULI.wire 1) hA12 hP13 hRA12 hRr13 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 33 7, sq 29 5, sq 33 3]
    (by decide +kernel) (by decide +kernel)
    (emb1' 1 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 14: R_zzz pattern moved by (32, 2), wires 3,2,1
  obtain ⟨P14, hP14, hR14⟩ := zzzF 32 2 Rd t φ ![t (sq 21 7) + t (sq 23 7) + t (sq 24 6) + t (sq 25 5) + t (sq 26 4) + t (sq 27 3) + t (sq 29 3) + t (sq 31 3) + f.z 3, t (sq 1 5) + t (sq 3 5) + t (sq 5 5) + t (sq 6 4) + t (sq 7 3) + t (sq 8 2) + t (sq 9 1) + t (sq 11 1) + t (sq 13 1) + t (sq 15 1) + t (sq 16 2) + t (sq 17 3) + t (sq 18 4) + t (sq 19 5) + t (sq 21 5) + t (sq 23 5) + t (sq 24 4) + t (sq 24 6) + t (sq 25 3) + t (sq 25 5) + t (sq 25 7) + t (sq 26 4) + t (sq 26 6) + t (sq 27 5) + f.z 2, t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + t (sq 23 3) + t (sq 24 4) + t (sq 25 5) + t (sq 26 6) + t (sq 27 7) + t (sq 29 7) + t (sq 31 7) + f.z 1]
    ![t (sq 22 7) + t (sq 24 7) + t (sq 25 6) + t (sq 26 5) + t (sq 27 4) + t (sq 28 3) + t (sq 30 3) + t (sq 32 3) + f.x 3, t (sq 2 5) + t (sq 4 5) + t (sq 6 5) + t (sq 7 4) + t (sq 8 3) + t (sq 9 2) + t (sq 10 1) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) + t (sq 17 2) + t (sq 18 3) + t (sq 19 4) + t (sq 20 5) + t (sq 22 5) + t (sq 24 5) + t (sq 25 4) + t (sq 25 6) + t (sq 26 3) + t (sq 26 5) + t (sq 26 7) + t (sq 27 4) + t (sq 27 6) + t (sq 28 5) + f.x 2, t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + t (sq 24 3) + t (sq 25 4) + t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + t (sq 30 7) + t (sq 32 7) + f.x 1]
    (dir_fixC ((hD (sq 35 5) (by decide +kernel)).trans (congrArg xyDir hA_35_5)) (by hsumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzzX 32 2, hMerge p ∉ wSymbols) p hp))
  obtain ⟨Q14, hQ14, hRQ14⟩ := map_spec hP14 hMerge (hMerge_injOn (by decide +kernel)) (r' := r) (s' := s)
    (fun _ _ => rfl) (fun _ _ => rfl) hR14
  obtain ⟨A14, hA14, hRA14⟩ := frame_glue σ321 hA13 hQ14 hRA13 hRQ14 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 23 1, sq 39 3, sq 39 5, sq 39 7]
    (by decide +kernel) (by decide +kernel)
    (emb3' σ321 1 (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _
      (fun k => by fin_cases k <;> fsum) (fun k => by fin_cases k <;> fsum) φ)
  -- step 15: Euler leg, wire 0, row 1, columns 39–43
  obtain ⟨P15, hP15, hR15⟩ := legF 39 1 Rd t (0) (g * φ) (0) (t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + t (sq 11 5) + t (sq 13 5) + t (sq 15 5) + t (sq 16 4) + t (sq 17 3) + t (sq 18 2) + t (sq 19 1) + t (sq 21 1) + f.z 0) (t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) + t (sq 12 5) + t (sq 14 5) + t (sq 16 5) + t (sq 17 4) + t (sq 18 3) + t (sq 19 2) + t (sq 20 1) + t (sq 22 1) + f.x 0)
    (dX _ (by decide +kernel))
    (dir_zero _ (dX _ (by decide +kernel)))
    (dir_fixN ((hD (sq 41 1) (by decide +kernel)).trans (congrArg xyDir hA_41_1)) (by hsums) (by ring))
    (dir_zero _ (dX _ (by decide +kernel)))
  obtain ⟨Q15, hQ15, hRQ15⟩ := map_spec hP15 hMerge (hMerge_injOn (by decide +kernel)) (r' := r) (s' := s)
    (fun _ _ => rfl) (fun _ _ => rfl) hR15
  obtain ⟨A15, hA15, hRA15⟩ := frame_glue (PAULI.wire 0) hA14 hQ15 hRA14 hRQ15 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 43 1, sq 39 3, sq 39 5, sq 39 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 0 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 16: Euler leg, wire 1, row 3, columns 39–43
  obtain ⟨P16, hP16, hR16⟩ := legF 39 3 Rd t (-(g * φ) - γE) (-βE) (-αE) (t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + t (sq 23 3) + t (sq 24 4) + t (sq 25 5) + t (sq 26 6) + t (sq 27 7) + t (sq 29 7) + t (sq 31 7) + t (sq 33 7) + t (sq 34 6) + t (sq 35 5) + t (sq 36 4) + t (sq 37 3) + f.z 1) (t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + t (sq 24 3) + t (sq 25 4) + t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + t (sq 30 7) + t (sq 32 7) + t (sq 34 7) + t (sq 35 6) + t (sq 36 5) + t (sq 37 4) + t (sq 38 3) + f.x 1)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 40 3) (by decide +kernel)).trans (congrArg xyDir hA_40_3)) (by hsums) (by ring))
    (dir_fix ((hD (sq 41 3) (by decide +kernel)).trans (congrArg xyDir hA_41_3)) (by hsums) (by ring))
    (dir_fix ((hD (sq 42 3) (by decide +kernel)).trans (congrArg xyDir hA_42_3)) (by hsums) (by ring))
  have hRr16 := realizes_merge (by rw [hP16.1]; decide +kernel) hR16
  obtain ⟨A16, hA16, hRA16⟩ := frame_glue (PAULI.wire 1) hA15 hP16 hRA15 hRr16 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 43 1, sq 43 3, sq 39 5, sq 39 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 1 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 17: Euler leg, wire 3, row 7, columns 39–43
  obtain ⟨P17, hP17, hR17⟩ := legF 39 7 Rd t (xi3 last φ g) (-βE) (-αE) (t (sq 21 7) + t (sq 23 7) + t (sq 24 6) + t (sq 25 5) + t (sq 26 4) + t (sq 27 3) + t (sq 29 3) + t (sq 31 3) + t (sq 33 3) + t (sq 34 4) + t (sq 35 5) + t (sq 36 6) + t (sq 37 7) + f.z 3) (t (sq 22 7) + t (sq 24 7) + t (sq 25 6) + t (sq 26 5) + t (sq 27 4) + t (sq 28 3) + t (sq 30 3) + t (sq 32 3) + t (sq 34 3) + t (sq 35 4) + t (sq 36 5) + t (sq 37 6) + t (sq 38 7) + f.x 3)
    (dX _ (by decide +kernel))
    (dir_fix ((hD (sq 40 7) (by decide +kernel)).trans (congrArg xyDir hA_40_7)) (by hsums) rfl)
    (dir_fix ((hD (sq 41 7) (by decide +kernel)).trans (congrArg xyDir hA_41_7)) (by hsums) (by ring))
    (dir_fix ((hD (sq 42 7) (by decide +kernel)).trans (congrArg xyDir hA_42_7)) (by hsums) (by ring))
  have hRr17 := realizes_merge (by rw [hP17.1]; decide +kernel) hR17
  obtain ⟨A17, hA17, hRA17⟩ := frame_glue (PAULI.wire 3) hA16 hP17 hRA16 hRr17 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 43 1, sq 43 3, sq 39 5, sq 43 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 3 _ _ _ _ _ (by fsum) (by fsum) _ _)
  -- step 18: R_zz pattern moved by (42, 0), wires 0,1
  obtain ⟨P18, hP18, hR18⟩ := zzF 42 0 Rd t (g * φ) ![t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) + t (sq 11 5) + t (sq 13 5) + t (sq 15 5) + t (sq 16 4) + t (sq 17 3) + t (sq 18 2) + t (sq 19 1) + t (sq 21 1) + t (sq 39 1) + t (sq 41 1) + f.z 0, t (sq 5 3) + t (sq 6 2) + t (sq 6 4) + t (sq 7 1) + t (sq 7 3) + t (sq 7 5) + t (sq 8 2) + t (sq 8 4) + t (sq 9 3) + t (sq 15 3) + t (sq 16 2) + t (sq 16 4) + t (sq 17 1) + t (sq 17 3) + t (sq 17 5) + t (sq 18 2) + t (sq 18 4) + t (sq 19 3) + t (sq 21 3) + t (sq 23 3) + t (sq 24 4) + t (sq 25 5) + t (sq 26 6) + t (sq 27 7) + t (sq 29 7) + t (sq 31 7) + t (sq 33 7) + t (sq 34 6) + t (sq 35 5) + t (sq 36 4) + t (sq 37 3) + t (sq 39 3) + t (sq 41 3) + f.z 1]
    ![t (sq 2 1) + t (sq 4 1) + t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + t (sq 9 4) + t (sq 10 5) + t (sq 12 5) + t (sq 14 5) + t (sq 16 5) + t (sq 17 4) + t (sq 18 3) + t (sq 19 2) + t (sq 20 1) + t (sq 22 1) + t (sq 40 1) + t (sq 42 1) + f.x 0, t (sq 6 3) + t (sq 7 2) + t (sq 7 4) + t (sq 8 1) + t (sq 8 3) + t (sq 8 5) + t (sq 9 2) + t (sq 9 4) + t (sq 10 3) + t (sq 16 3) + t (sq 17 2) + t (sq 17 4) + t (sq 18 1) + t (sq 18 3) + t (sq 18 5) + t (sq 19 2) + t (sq 19 4) + t (sq 20 3) + t (sq 22 3) + t (sq 24 3) + t (sq 25 4) + t (sq 26 5) + t (sq 27 6) + t (sq 28 7) + t (sq 30 7) + t (sq 32 7) + t (sq 34 7) + t (sq 35 6) + t (sq 36 5) + t (sq 37 4) + t (sq 38 3) + t (sq 40 3) + t (sq 42 3) + f.x 1]
    (dir_fixC ((hD (sq 44 2) (by decide +kernel)).trans (congrArg xyDir hA_44_2)) (by hsumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzX 42 0, hMerge p ∉ wSymbols) p hp))
  have hRr18 := realizes_merge (by rw [hP18.1]; decide +kernel) hR18
  obtain ⟨A18, hA18, hRA18⟩ := frame_glue (pairW 4 1 (by omega) (by omega)) hA17 hP18 hRA17 hRr18 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 47 3, sq 47 1, sq 39 5, sq 43 7]
    (by decide +kernel) (by decide +kernel)
    (emb2' _ _ _ _ _ _ (fun k => by fin_cases k <;> fsum) (fun k => by fin_cases k <;> fsum) _)

  -- the panel: the glued pieces have the qubits and edges of the drawn panel
  have hV : vSites = Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3 ∪ legSites 39 7 ∪ zzSites 42 0 := by
    decide +kernel
  have u18 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3 ∪ legSites 39 7 ∪ zzSites 42 0) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3 ∪ legSites 39 7) ∪ latEdges (zzSites 42 0) :=
    latEdges_union (by decide +kernel)
  have u17 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3 ∪ legSites 39 7) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3) ∪ latEdges (legSites 39 7) :=
    latEdges_union (by decide +kernel)
  have u16 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1 ∪ legSites 39 3) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1) ∪ latEdges (legSites 39 3) :=
    latEdges_union (by decide +kernel)
  have u15 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2 ∪ legSites 39 1) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2) ∪ latEdges (legSites 39 1) :=
    latEdges_union (by decide +kernel)
  have u14 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ zzzSites 32 2) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7) ∪ latEdges (zzzSites 32 2) :=
    latEdges_union (by decide +kernel)
  have u13 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3) ∪ latEdges (legSites 29 7) :=
    latEdges_union (by decide +kernel)
  have u12 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2) ∪ latEdges (legSites 29 3) :=
    latEdges_union (by decide +kernel)
  have u11 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7) ∪ latEdges (zzzSites 22 2) :=
    latEdges_union (by decide +kernel)
  have u10 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5) ∪ latEdges (c3Sites 21 7) :=
    latEdges_union (by decide +kernel)
  have u9 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3) ∪ latEdges (c3Sites 21 5) :=
    latEdges_union (by decide +kernel)
  have u8 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1 ∪ c3Sites 21 3) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1) ∪ latEdges (c3Sites 21 3) :=
    latEdges_union (by decide +kernel)
  have u7 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0 ∪ c3Sites 21 1) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0) ∪ latEdges (c3Sites 21 1) :=
    latEdges_union (by decide +kernel)
  have u6 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ zzzSites 14 0) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5) ∪ latEdges (zzzSites 14 0) :=
    latEdges_union (by decide +kernel)
  have u5 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1) ∪ latEdges (legSites 11 5) :=
    latEdges_union (by decide +kernel)
  have u4 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0) ∪ latEdges (legSites 11 1) :=
    latEdges_union (by decide +kernel)
  have u3 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5) ∪ latEdges (zzzSites 4 0) :=
    latEdges_union (by decide +kernel)
  have u2 : latEdges (Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5) =
      latEdges (Finset.univ.map w4 ∪ legSites 1 1) ∪ latEdges (legSites 1 5) :=
    latEdges_union (by decide +kernel)
  have u1 : latEdges (Finset.univ.map w4 ∪ legSites 1 1) =
      latEdges (Finset.univ.map w4) ∪ latEdges (legSites 1 1) :=
    latEdges_union (by decide +kernel)
  have hC : vSites.image hMerge = Finset.univ.map w4 ∪ legSites 1 1 ∪ legSites 1 5 ∪ zzzSites 4 0 ∪ legSites 11 1 ∪ legSites 11 5 ∪ (zzzSites 14 0).image hMerge ∪ c3Sites 21 1 ∪ c3Sites 21 3 ∪ c3Sites 21 5 ∪ c3Sites 21 7 ∪ zzzSites 22 2 ∪ legSites 29 3 ∪ legSites 29 7 ∪ (zzzSites 32 2).image hMerge ∪ (legSites 39 1).image hMerge ∪ legSites 39 3 ∪ legSites 39 7 ∪ zzSites 42 0 := by
    rw [hV]
    simp only [Finset.image_union, image_fix (P := Finset.univ.map w4) (by decide +kernel),
      image_fix (P := legSites 1 1) (by decide +kernel),
      image_fix (P := legSites 1 5) (by decide +kernel),
      image_fix (P := zzzSites 4 0) (by decide +kernel),
      image_fix (P := legSites 11 1) (by decide +kernel),
      image_fix (P := legSites 11 5) (by decide +kernel),
      image_fix (P := c3Sites 21 1) (by decide +kernel),
      image_fix (P := c3Sites 21 3) (by decide +kernel),
      image_fix (P := c3Sites 21 5) (by decide +kernel),
      image_fix (P := c3Sites 21 7) (by decide +kernel),
      image_fix (P := zzzSites 22 2) (by decide +kernel),
      image_fix (P := legSites 29 3) (by decide +kernel),
      image_fix (P := legSites 29 7) (by decide +kernel),
      image_fix (P := legSites 39 3) (by decide +kernel),
      image_fix (P := legSites 39 7) (by decide +kernel),
      image_fix (P := zzSites 42 0) (by decide +kernel)]
  have hW : latEdges (Finset.univ.map w4) = ∅ := by
    decide +kernel
  have hE : (latEdges vSites).image (Sym2.map hMerge) = ∅ ∪ latEdges (legSites 1 1) ∪ latEdges (legSites 1 5) ∪ latEdges (zzzSites 4 0) ∪ latEdges (legSites 11 1) ∪ latEdges (legSites 11 5) ∪ (latEdges (zzzSites 14 0)).image (Sym2.map hMerge) ∪ latEdges (c3Sites 21 1) ∪ latEdges (c3Sites 21 3) ∪ latEdges (c3Sites 21 5) ∪ latEdges (c3Sites 21 7) ∪ latEdges (zzzSites 22 2) ∪ latEdges (legSites 29 3) ∪ latEdges (legSites 29 7) ∪ (latEdges (zzzSites 32 2)).image (Sym2.map hMerge) ∪ (latEdges (legSites 39 1)).image (Sym2.map hMerge) ∪ latEdges (legSites 39 3) ∪ latEdges (legSites 39 7) ∪ latEdges (zzSites 42 0) := by
    rw [hV, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1]
    simp only [Finset.image_union, hW, Finset.image_empty,
      image_fixE (P := legSites 1 1) (by decide +kernel),
      image_fixE (P := legSites 1 5) (by decide +kernel),
      image_fixE (P := zzzSites 4 0) (by decide +kernel),
      image_fixE (P := legSites 11 1) (by decide +kernel),
      image_fixE (P := legSites 11 5) (by decide +kernel),
      image_fixE (P := c3Sites 21 1) (by decide +kernel),
      image_fixE (P := c3Sites 21 3) (by decide +kernel),
      image_fixE (P := c3Sites 21 5) (by decide +kernel),
      image_fixE (P := c3Sites 21 7) (by decide +kernel),
      image_fixE (P := zzzSites 22 2) (by decide +kernel),
      image_fixE (P := legSites 29 3) (by decide +kernel),
      image_fixE (P := legSites 29 7) (by decide +kernel),
      image_fixE (P := legSites 39 3) (by decide +kernel),
      image_fixE (P := legSites 39 7) (by decide +kernel),
      image_fixE (P := zzSites 42 0) (by decide +kernel)]
  obtain ⟨h1, h2, h3, h4⟩ := hA18
  refine ⟨A18, ⟨h1.trans hC.symm, h2.trans hE.symm, h3, h4⟩, realizes_congr ?_ hRA18⟩
  rw [uSigmaN_eq, uSigmaN_eq, ← gate18_eq φ g (xi3 last φ g)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (pw_congr fun k hk => ?_) rfl) rfl
  interval_cases k <;> refine congrArg₂ pz ?_ ?_ <;> hfin

/-- **Panel V realizes `U_Σ V_g^{(j)} f†`** (SM §III.B, Fig. S5(a), (S58), (S60)–(S82)): `panel18_realizes` for
`last = false`. -/
theorem panelV_realizes (φ g : ℝ) (f : ExpsN) (s : Site 2 → Fin 2) :
    (panelPat false).Realizes (hDir false φ g f fun p => s (hMerge p)) s
      (uSigmaN 4 (panelOut false f fun p => s (hMerge p)) * vGate 4 0 φ g * (uSigmaN 4 f)ᴴ) := by
  obtain ⟨P, hP, hR⟩ := panel18_realizes false φ g f s
  rw [gate18_vGate] at hR
  have hE : (panelPat false).E = (latEdges vSites).image (Sym2.map hMerge) := by
    rw [show (panelPat false).E = (latEdges (hSites false)).image (Sym2.map hMerge) from rfl, hSites,
      ite_eq_right Bool.false_ne_true]
  exact realizes_of_spec hP ⟨rfl, hE, fun _ => rfl, fun i => by fin_cases i <;> decide⟩ hR

end

end QCertBench.HUBBARDMBQC
