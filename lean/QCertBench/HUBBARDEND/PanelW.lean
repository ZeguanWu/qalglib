import QCertBench.HUBBARDMBQC.Main
import QCertBench.HUBBARDEND.PanelGate

/-!
# HUBBARDEND: panel W realizes (S59)

Fig. S5(b) is Fig. S5(a) with `φ̄^+_{2N} = g_Uφ_M + γ` at `(40,7)` in place of `ψ̄^3_{2j+2} = γ` ((S87); its sum is
(S89) as corrected, MBS-13) and with two more pieces after it (`ITEM.md`, R2, R3). Item HUBBARDMBQC's
`panel18_realizes true` glues the first 18 pieces with the directions of Fig. S5(b): the frame after them is
(S75)–(S82) (frames do not depend on the angles), and their gate is `gate18` with wire 3's last leg
`R_x(−α)R_z(−β)R_x(−g_Uφ_M−γ)`. Then, by `frame_glue`:
* step 19: the Euler leg of qubit `2N − 1` (wire 2) on row 5, columns 39–43, from the output `(39,5)` of
  Fig. S5(a): `R_z(g_Uφ_M)`, with `φ̄^−_{2N−1}` at `(41,5)` and the sum (S88);
* step 20: the `R_zz^{(2N−1,2N)}` pattern on rows 5–7, columns 43–47 (`zzF 42 4`, placed on the wires 2, 3 by
  `emb2W`), with `φ̄_{2N−1,2N}` at `(44,6)` and the sum (S90).

The glued pattern has the qubits, edges, inputs and outputs of `panelPat true`; the frame after it is (S75)–(S78),
(S83)–(S86); the gates compose to (S59) (`wGate_split`).
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN QCertBench.CLUSTERLAYOUT QCertBench.HUBBARDMBQC
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The directions at the boxes of Fig. S5(b) -/

lemma hMerge_symW : ∀ p ∈ wSymbols, hMerge p = p := by
  decide +kernel

lemma dir_symW (φ g : ℝ) (f : ExpsN) (t : Site 2 → Fin 2) {p : Site 2} (hp : p ∈ wSymbols) :
    hDir true φ g f t (hMerge p) = xyDir (hAngle true φ g f t p) := by
  rw [hMerge_symW p hp, hDir, hSymbols, ite_eq_left (rfl : true = true), ite_eq_left hp]

/-! ## The `R_zz` pattern on the wires `2, 3` -/

/-- **The `R_zz` pattern on the wires `2, 3`, with the entering exponents named** (item HUBBARDMBQC's `emb2'`
for the wires `0, 1`). -/
lemma emb2W (E F : Fin 2 → Fin 2) (a b : ℕ → Fin 2) (aw bw : Fin 2 → Fin 2)
    (ha : ∀ k : Fin 2, a ((k : ℕ) + 2) = aw k) (hb : ∀ k : Fin 2, b ((k : ℕ) + 2) = bw k) (θ : ℝ) :
    embed (pairW 4 3 (by omega) (by omega))
        (zxProd (fun k => E k + aw k) (fun k => F k + bw k) * rzz θ * (zxProd aw bw)ᴴ) =
      frm 4 (Function.update (Function.update a 2 (E 0 + aw 0)) 3 (E 1 + aw 1))
        (Function.update (Function.update b 2 (F 0 + bw 0)) 3 (F 1 + bw 1)) * rzzW 4 2 θ * (frm 4 a b)ᴴ := by
  have hp : ∀ k : Fin 2, ((pairW 4 3 (by omega) (by omega) k : Fin 4) : ℕ) = k + 2 := by
    intro k
    fin_cases k <;> rfl
  have haw : aw = fun k => a (pairW 4 (2 + 1) (by omega) (by omega) k) := funext fun k => by
    rw [hp, ha]
  have hbw : bw = fun k => b (pairW 4 (2 + 1) (by omega) (by omega) k) := funext fun k => by
    rw [hp, hb]
  subst haw hbw
  refine emb2 2 (by omega) E F a b _ _ (fun k => ?_) (fun k => ?_) (fun j h0 h1 => ⟨?_, ?_⟩) θ
  · fin_cases k <;> simp [hp]
  · fin_cases k <;> simp [hp]
  · have h1' : (j : ℕ) ≠ 3 := h1
    simp [h0, h1']
  · have h1' : (j : ℕ) ≠ 3 := h1
    simp [h0, h1']

/-! ## The gate -/

/-- **(S59) is `gate18` (with wire 3's leg `R_x(−α)R_z(−β)R_x(−g_Uφ_M−γ)`), then `R_z^{(2N−1)}(g_Uφ_M)`, then
`R_zz^{(2N−1,2N)}(g_Uφ_M)`**: the gates of steps 19 and 20 act on the wires 2, 3 and commute with the first
factors of `gate18`, which act on the wires 0, 1. -/
lemma wGate_split (φ g : ℝ) :
    rzzW 4 2 (g * φ) * (onW 4 2 (eulerMat 0 (g * φ) 0) * gate18 φ g (xi3 true φ g)) =
      HUBBARDMBQC.wGate 4 0 φ g := by
  have eul : ∀ i a b c, eulW 4 i a b c = onW 4 i (eulerMat a b c) := fun i a b c => by
    rw [eulW, onW_mul, onW_mul]
    rfl
  have rz : eulerMat 0 (g * φ) 0 = rzMat (g * φ) := by
    rw [eulerMat, rxMat_zero, Matrix.one_mul, Matrix.mul_one]
  have hx : xi3 true φ g = -(g * φ) - γE := rfl
  rw [gate18, hx, HUBBARDMBQC.wGate]
  simp only [eul, Nat.zero_add, rz, Matrix.mul_assoc]
  rw [swap_mul (onW_comm_rzzW (n := 4) (i := 2) (i' := 0) (by norm_num) (by norm_num) (rzMat (g * φ)) (g * φ)),
    swap_mul (rzzW_comm_rzzW (N := 4) 2 0 (g * φ) (g * φ)),
    swap_mul (onW_comm_onW (n := 4) (i := 2) (i' := 0) (by norm_num) (rzMat (g * φ)) (rzMat (g * φ))),
    swap_mul (onW_comm_rzzW (n := 4) (i := 0) (i' := 2) (by norm_num) (by norm_num) (rzMat (g * φ))
      (g * φ)).symm,
    swap_mul (onW_comm_onW (n := 4) (i := 2) (i' := 1) (by norm_num) (rzMat (g * φ))
      (eulerMat (-(g * φ) - γE) (-βE) (-αE))),
    swap_mul (onW_comm_rzzW (n := 4) (i := 1) (i' := 2) (by norm_num) (by norm_num)
      (eulerMat (-(g * φ) - γE) (-βE) (-αE)) (g * φ)).symm]

/-! ## The assembly -/

/-- Unfold the outcome sums of `HUBBARDMBQC/Model.lean`, evaluate vector entries and compare in `Fin 2`
(item HUBBARDMBQC's `hsumsv`, with the sums that only Fig. S5(b) has). -/
macro "hwSumsv" : tactic => `(tactic| (simp only [sPhiM012, sPhiP012, sPhiM123, sPhiP123, sPhi01, sPsiM1a,
  sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsiM2a, sPsi2a, sPhiMa, sPsi4b, sChiMb, sPsiM3b, sPhiPb, sPsi1b, sPsiM2b,
  sPsi2b, sPsiM1c, sPsiM3c, sPsi3c, sChiPc, sPsiM4c, sPsiM2c, sPsi2c, sPsi4d, sChiMd, sPsiM3d, sPsi3d, sPsi1d,
  sPsiM2d, sPsi2d, sZa, sXa, sZb, sXb, sZc, sXc, sZd, sXd, sZcW, sXcW, sZdW, sXdW, sPhiMc, sPhiPd, sPhi23,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
  Int.reduceAdd] <;> gf2))

set_option maxHeartbeats 0 in
/-- **Panel W realizes `U_Σ W_g^{(N−1)} f†`** (SM §III.B, Fig. S5(b), (S59), (S60), (S83)–(S90)). -/
theorem panelW_realizes (φ g : ℝ) (f : ExpsN) (s : Site 2 → Fin 2) :
    (panelPat true).Realizes (hDir true φ g f fun p => s (hMerge p)) s
      (uSigmaN 4 (panelOut true f fun p => s (hMerge p)) * HUBBARDMBQC.wGate 4 0 φ g * (uSigmaN 4 f)ᴴ) := by
  -- steps 1–18: panel V's pieces, measured as in Fig. S5(b)
  obtain ⟨P18, hP18, hR18⟩ := panel18_realizes true φ g f s
  set t : Site 2 → Fin 2 := fun p => s (hMerge p) with ht
  set r : Site 2 → EuclideanSpace ℝ (Fin 3) := hDir true φ g f t with hr
  set Rd : Site 2 → EuclideanSpace ℝ (Fin 3) := fun p => r (hMerge p) with hRd
  rw [uSigmaN_eq, uSigmaN_eq] at hR18
  have hD : ∀ p ∈ wSymbols, Rd p = xyDir (hAngle true φ g f t p) := fun p hp => dir_symW φ g f t hp
  have dX : ∀ p, hMerge p ∉ wSymbols → Rd p = xDir := fun p hp => dir_x true φ g f t hp
  have hA_41_5 : hAngle true φ g f t (sq 41 5) = -(psign (sPhiMc f t) * (g * φ)) := by
    simp only [hAngle, sq_eq_sq, Int.reduceEq, false_and, and_false, and_self, ↓reduceIte]
  have hA_44_6 : hAngle true φ g f t (sq 44 6) = -(psign (sPhi23 f t) * (g * φ)) := by
    simp only [hAngle, sq_eq_sq, Int.reduceEq, and_false, and_self, ↓reduceIte]
  -- step 19: Euler leg, wire 2, row 5, columns 39–43
  obtain ⟨P19, hP19, hR19⟩ := legF 39 5 Rd t (0) (g * φ) (0) (sZc f t) (sXc f t)
    (dX _ (by decide +kernel))
    (dir_zero _ (dX _ (by decide +kernel)))
    (dir_fixN ((hD (sq 41 5) (by decide +kernel)).trans (congrArg xyDir hA_41_5))
      (by rw [sPhiMc]; exact add_comm _ _) (by ring))
    (dir_zero _ (dX _ (by decide +kernel)))
  have hRr19 := realizes_merge (by rw [hP19.1]; decide +kernel) hR19
  obtain ⟨A19, hA19, hRA19⟩ := frame_glue (PAULI.wire 2) hP18 hP19 hR18 hRr19 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ![sq 47 3, sq 47 1, sq 43 5, sq 43 7]
    (by decide +kernel) (by decide +kernel)
    (emb1' 2 _ _ _ _ _ (by simp [panelOut]) (by simp [panelOut]) _ _)
  -- step 20: R_zz pattern moved by (42, 4), wires 2, 3
  obtain ⟨P20, hP20, hR20⟩ := zzF 42 4 Rd t (g * φ) ![t (sq 39 5) + t (sq 41 5) + sZc f t, sZd f t]
    ![t (sq 40 5) + t (sq 42 5) + sXc f t, sXd f t]
    (dir_fixC ((hD (sq 44 6) (by decide +kernel)).trans (congrArg xyDir hA_44_6)) (by hwSumsv) rfl)
    (fun p hp => dX p ((by decide +kernel : ∀ p ∈ zzX 42 4, hMerge p ∉ wSymbols) p hp))
  have hRr20 := realizes_merge (by rw [hP20.1]; decide +kernel) hR20
  obtain ⟨A20, hA20, hRA20⟩ := frame_glue (pairW 4 3 (by omega) (by omega)) hA19 hP20 hRA19 hRr20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ![sq 47 3, sq 47 1, sq 47 7, sq 47 5]
    (by decide +kernel) (by decide +kernel)
    (emb2W _ _ _ _ _ _ (fun k => by fin_cases k <;> simp [panelOut])
      (fun k => by fin_cases k <;> simp [panelOut]) _)
  -- the panel: the glued pieces have the qubits and edges of `panelPat true`
  have hWS : wSites = vSites ∪ legSites 39 5 ∪ zzSites 42 4 := by
    decide +kernel
  have u2 : latEdges (vSites ∪ legSites 39 5 ∪ zzSites 42 4) =
      latEdges (vSites ∪ legSites 39 5) ∪ latEdges (zzSites 42 4) :=
    latEdges_union (by decide +kernel)
  have u1 : latEdges (vSites ∪ legSites 39 5) = latEdges vSites ∪ latEdges (legSites 39 5) :=
    latEdges_union (by decide +kernel)
  have hC : (panelPat true).C = vSites.image hMerge ∪ legSites 39 5 ∪ zzSites 42 4 := by
    rw [show (panelPat true).C = (hSites true).image hMerge from rfl, hSites, ite_eq_left (rfl : true = true),
      hWS, Finset.image_union, Finset.image_union, image_fix (P := legSites 39 5) (by decide +kernel),
      image_fix (P := zzSites 42 4) (by decide +kernel)]
  have hE : (panelPat true).E = (latEdges vSites).image (Sym2.map hMerge) ∪ latEdges (legSites 39 5) ∪
      latEdges (zzSites 42 4) := by
    rw [show (panelPat true).E = (latEdges (hSites true)).image (Sym2.map hMerge) from rfl, hSites,
      ite_eq_left (rfl : true = true), hWS, u2, u1, Finset.image_union, Finset.image_union,
      image_fixE (P := legSites 39 5) (by decide +kernel), image_fixE (P := zzSites 42 4) (by decide +kernel)]
  refine realizes_congr ?_ (realizes_of_spec hA20 ⟨hC, hE, fun _ => rfl,
    fun i => by fin_cases i <;> decide⟩ hRA20)
  -- the gate is (S59), the frame after the last piece (S75)–(S78), (S83)–(S86)
  rw [uSigmaN_eq, uSigmaN_eq, ← wGate_split φ g]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (pw_congr fun k hk => ?_) rfl) rfl
  interval_cases k <;> refine congrArg₂ pz ?_ ?_ <;>
    simp [panelOut, sZcW, sXcW, sZdW, sXdW] <;> gf2

end

end QCertBench.HUBBARDEND
