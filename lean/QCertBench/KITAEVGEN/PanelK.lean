import QCertBench.KITAEVGEN.Panel

/-!
# KITAEVGEN: panel `j` with the angles (S46) and the sums (S47)–(S53)

`panel_realizes`: panel `j` (Fig. S4(a), (b), (c), or S3(a) for `N = 2`), measured with the frozen
directions `gDir` (the angles of Eq. (4)/(S38)/(S46) with the sums (S47)–(S53)), realizes
`P_out G2 P_in†` on its two wires: the incoming frame is the byproduct that arrives at its two qubits
(qubit `j` from panel `j − 1`, or from the previous step for `j = 1`; qubit `j + 1` from the previous
step), the outgoing frame is (S52). The frozen sums are matched with the frames of `Panel.lean`
(`sums_core`, `sums_low`, `sums_tail`); this is where (S53) and the step-to-step propagation enter.
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## The directions at the sites of a panel -/

section Dirs

variable (N : ℕ) (φ g : ℝ) (j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2)

lemma gDir_sym {p : Site 2} (hp : p ∈ panelSymbols N j) :
    gDir N φ g j e t tp p = xyDir (gAngle N φ g j e t tp p) := by
  rw [gDir, ite_eq_left hp]

lemma gDir_x {p : Site 2} (hp : p ∉ panelSymbols N j) : gDir N φ g j e t tp p = xDir := by
  rw [gDir, ite_eq_right hp]

lemma mem_sym_core {p : Site 2} (hp : p ∈ coreSymbols) : p ∈ panelSymbols N j :=
  Finset.mem_union_left _ (Finset.mem_union_left _ hp)

lemma mem_sym_head {p : Site 2} (hj : j = 1) (hp : p ∈ headSymbols) : p ∈ panelSymbols N j := by
  rw [panelSymbols, ite_eq_left hj]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)

lemma mem_sym_tail {p : Site 2} (hj : j = N - 1) (hp : p ∈ tailSymbols) : p ∈ panelSymbols N j := by
  rw [panelSymbols, ite_eq_left hj]
  exact Finset.mem_union_right _ hp

lemma not_sym {p : Site 2} (hp : p ∉ coreSymbols ∪ headSymbols ∪ tailSymbols) : p ∉ panelSymbols N j := by
  intro h
  apply hp
  rcases Finset.mem_union.1 h with h | h
  · rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · split_ifs at h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact absurd h (Finset.notMem_empty _)
  · split_ifs at h
    · exact Finset.mem_union_right _ h
    · exact absurd h (Finset.notMem_empty _)

lemma gA_2_1 : gAngle N φ g j e t tp (sq 2 1) = psign (sUpM1 j e t) * (-αE) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_3_1 : gAngle N φ g j e t tp (sq 3 1) = psign (sUpM2 j e t) * (-βE) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_4_1 : gAngle N φ g j e t tp (sq 4 1) = -(psign (sUpPhi j e t) * (2 * g * φ + γE)) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_10_3 : gAngle N φ g j e t tp (sq 10 3) = psign (sUp3 N j e t tp) * γE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_11_3 : gAngle N φ g j e t tp (sq 11 3) = psign (sUp2 N j e t tp) * βE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_12_3 : gAngle N φ g j e t tp (sq 12 3) = psign (sUp1 N j e t tp) * αE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_2_3 : gAngle N φ g j e t tp (sq 2 3) = psign (sLoM1 j e t) * (-αE) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_3_3 : gAngle N φ g j e t tp (sq 3 3) = psign (sLoM2 j e t) * (-βE) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_4_3 : gAngle N φ g j e t tp (sq 4 3) = -(psign (sLoPhi j e t) * (2 * g * φ + γE)) := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_10_1 : gAngle N φ g j e t tp (sq 10 1) = psign (sLo3 N j e t) * γE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_11_1 : gAngle N φ g j e t tp (sq 11 1) = psign (sLo2 N j e t) * βE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_12_1 : gAngle N φ g j e t tp (sq 12 1) = psign (sLo1 N j e t) * αE := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]
lemma gA_6_2 : gAngle N φ g j e t tp (sq 6 2) = 2 * psign (sPhiJ N j e t tp) * φ := by
  simp (config := { decide := true }) only [gAngle, ↓reduceIte]

end Dirs

/-! ## The frozen sums are the frames -/

/-- The `Z` exponent of qubit `j` where it enters the `R_zz` pattern of panel `j`: after qubit 1's first
leg for `j = 1`, and `S_{Z_j}^{(j−1)}` from panel `j − 1` otherwise. -/
def upA (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  if j = 1 then t (sq 1 1) + t (sq 3 1) + e.z 0 else sZLo N (j - 1) e tp

/-- The `X` exponent of qubit `j` where it enters the `R_zz` pattern of panel `j`. -/
def upB (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Fin 2 :=
  if j = 1 then t (sq 2 1) + t (sq 4 1) + e.x 0 else sXLo N (j - 1) e tp

/-- **(S47)–(S49), (S52) with (S53) and the incoming byproduct**, as the frames of the core. -/
lemma sums_core (N j : ℕ) (hj : 1 ≤ j) (e : ExpsN) (t tp : Site 2 → Fin 2) :
    sPhiJ N j e t tp = upB N j e t tp + (t (sq 2 3) + t (sq 4 3) + e.x j) +
        (t (sq 6 1) + t (sq 6 3) + t (sq 7 2)) ∧
      sUp3 N j e t tp = t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + upA N j e t tp + t (sq 9 3) ∧
      sUp2 N j e t tp = t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + upB N j e t tp + t (sq 10 3) ∧
      sUp1 N j e t tp = t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + upA N j e t tp + t (sq 9 3) + t (sq 11 3) ∧
      sZUp N j e t tp = t (sq 9 3) + t (sq 11 3) + (t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + upA N j e t tp) ∧
      sXUp N j e t tp = t (sq 10 3) + t (sq 12 3) + (t (sq 6 1) + t (sq 7 2) + t (sq 8 3) + upB N j e t tp) := by
  by_cases h1 : j = 1
  · subst h1
    simp only [sPhiJ, sUp3, sUp2, sUp1, sZUp, sXUp, sUpPhi, sUpM1, sUpM2, upA, upB, ite_true,
      show ¬ (2 ≤ 1) by omega, ite_false, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> abel
  · have h2 : 2 ≤ j := by omega
    simp only [sPhiJ, sUp3, sUp2, sUp1, sZUp, sXUp, sUpPhi, sUpM1, sUpM2, upA, upB, h1, h2, ite_true,
      ite_false, zero_add, add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> abel

/-- (S50)–(S52) for qubit `j + 1` when panel `j` has no second leg on row 1 (`j < N − 1`). -/
lemma sums_low (N j : ℕ) (hj : j ≠ N - 1) (e : ExpsN) (t : Site 2 → Fin 2) :
    sZLo N j e t = t (sq 5 3) + t (sq 6 2) + t (sq 7 1) + (t (sq 1 3) + t (sq 3 3) + e.z j) ∧
      sXLo N j e t = t (sq 6 3) + t (sq 7 2) + t (sq 8 1) + (t (sq 2 3) + t (sq 4 3) + e.x j) := by
  simp only [sZLo, sXLo, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, hj, ite_false, add_zero]
  constructor <;> abel

/-- (S50)–(S52) for qubit `N` in panel `N − 1`, with its second leg on row 1. -/
lemma sums_tail (N j : ℕ) (hj : j = N - 1) (e : ExpsN) (t : Site 2 → Fin 2) :
    sLo3 N j e t = t (sq 5 3) + t (sq 6 2) + t (sq 7 1) + (t (sq 1 3) + t (sq 3 3) + e.z j) + t (sq 9 1) ∧
      sLo2 N j e t = t (sq 6 3) + t (sq 7 2) + t (sq 8 1) + (t (sq 2 3) + t (sq 4 3) + e.x j) +
        t (sq 10 1) ∧
      sLo1 N j e t = t (sq 5 3) + t (sq 6 2) + t (sq 7 1) + (t (sq 1 3) + t (sq 3 3) + e.z j) +
        t (sq 9 1) + t (sq 11 1) ∧
      sZLo N j e t = t (sq 9 1) + t (sq 11 1) +
        (t (sq 5 3) + t (sq 6 2) + t (sq 7 1) + (t (sq 1 3) + t (sq 3 3) + e.z j)) ∧
      sXLo N j e t = t (sq 10 1) + t (sq 12 1) +
        (t (sq 6 3) + t (sq 7 2) + t (sq 8 1) + (t (sq 2 3) + t (sq 4 3) + e.x j)) := by
  simp only [sZLo, sXLo, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, hj, ite_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> abel

/-! ## Panel `j` -/

/-- The inputs of panel `j`: `(1,1)` (`j = 1`) or `(5,1)`, and `(1,3)`. -/
def pIn (j : ℕ) : Fin 2 → Site 2 :=
  ![if j = 1 then sq 1 1 else sq 5 1, sq 1 3]

/-- The outputs of panel `j`: `(13,3)`, and `(13,1)` (`j = N − 1`) or `(9,1)`. -/
def pOut (N j : ℕ) : Fin 2 → Site 2 :=
  ![sq 13 3, if j = N - 1 then sq 13 1 else sq 9 1]

/-- The frame of the byproduct that arrives at panel `j`: qubit `j` from panel `j − 1` (or from the
previous step for `j = 1`), qubit `j + 1` from the previous step. -/
def pinF (N j : ℕ) (e : ExpsN) (tp : Site 2 → Fin 2) : Op 2 :=
  pp (pz (if j = 1 then e.z 0 else sZLo N (j - 1) e tp) (if j = 1 then e.x 0 else sXLo N (j - 1) e tp))
    (pz (e.z j) (e.x j))

/-- The frame of the byproduct that leaves panel `j` (S52). -/
def poutF (N j : ℕ) (e : ExpsN) (t tp : Site 2 → Fin 2) : Op 2 :=
  pp (pz (sZUp N j e t tp) (sXUp N j e t tp)) (pz (sZLo N j e t) (sXLo N j e t))

lemma coreX_not_sym : ∀ p ∈ coreX, p ∉ coreSymbols ∪ headSymbols ∪ tailSymbols := by
  decide

lemma pp_mul_tail (X : Op 2) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : X * pp A B * pp C D = X * pp (A * C) (B * D) := by
  rw [Matrix.mul_assoc, pp_mul]

/-! ### The extra legs: directions, sites, and operators -/

/-- Qubit 1's first leg (panel 1): the angles (S48)–(S49) are the adapted ones. -/
lemma head_dirs (N j : ℕ) (hd : j = 1) (φ g : ℝ) (e : ExpsN) (t tp : Site 2 → Fin 2) :
    gDir N φ g j e t tp (sq 1 1) = xDir ∧
      gDir N φ g j e t tp (sq 2 1) = xyDir (-(psign (e.z 0) * αE) * psign (t (sq 1 1))) ∧
      gDir N φ g j e t tp (sq 3 1) = xyDir (-(psign (e.x 0) * βE) * psign (t (sq 2 1))) ∧
      gDir N φ g j e t tp (sq 4 1) =
        xyDir (-(psign (e.z 0) * (2 * g * φ + γE)) * psign (t (sq 1 1) + t (sq 3 1))) := by
  refine ⟨gDir_x _ _ _ _ _ _ _ (not_sym N j (by decide)), ?_, ?_, ?_⟩
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_head N j hd (by decide)), gA_2_1, sUpM1, ite_eq_left hd,
      psign_add]
    congr 1
    ring
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_head N j hd (by decide)), gA_3_1, sUpM2, ite_eq_left hd,
      psign_add]
    congr 1
    ring
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_head N j hd (by decide)), gA_4_1]
    simp only [sUpPhi, sUpM1, hd, ↓reduceIte]
    rw [psign_add, psign_add, psign_add]
    congr 1
    ring

/-- Qubit `N`'s second leg (panel `N − 1`): the angles (S50)–(S51) are the adapted ones. -/
lemma tail_dirs (N j : ℕ) (tl : j = N - 1) (φ g : ℝ) (e : ExpsN) (t tp : Site 2 → Fin 2) :
    gDir N φ g j e t tp (sq 9 1) = xDir ∧
      gDir N φ g j e t tp (sq 10 1) = xyDir (-(psign (t (sq 5 3) + t (sq 6 2) + t (sq 7 1) +
        (t (sq 1 3) + t (sq 3 3) + e.z j)) * -γE) * psign (t (sq 9 1))) ∧
      gDir N φ g j e t tp (sq 11 1) = xyDir (-(psign (t (sq 6 3) + t (sq 7 2) + t (sq 8 1) +
        (t (sq 2 3) + t (sq 4 3) + e.x j)) * -βE) * psign (t (sq 10 1))) ∧
      gDir N φ g j e t tp (sq 12 1) = xyDir (-(psign (t (sq 5 3) + t (sq 6 2) + t (sq 7 1) +
        (t (sq 1 3) + t (sq 3 3) + e.z j)) * -αE) * psign (t (sq 9 1) + t (sq 11 1))) := by
  obtain ⟨h3, h2, h1, -, -⟩ := sums_tail N j tl e t
  refine ⟨gDir_x _ _ _ _ _ _ _ (not_sym N j (by decide)), ?_, ?_, ?_⟩
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_tail N j tl (by decide)), gA_10_1, h3, psign_add _ (t (sq 9 1))]
    congr 1
    ring
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_tail N j tl (by decide)), gA_11_1, h2, psign_add _ (t (sq 10 1))]
    congr 1
    ring
  · rw [gDir_sym _ _ _ _ _ _ _ (mem_sym_tail N j tl (by decide)), gA_12_1, h1,
      psign_add _ (t (sq 11 1)), psign_add _ (t (sq 9 1)), psign_add (t (sq 9 1))]
    congr 1
    ring

lemma tailH1 : ∀ a ∈ coreSites, a ∈ legSites 9 1 → a = sq 9 1 := by
  decide

lemma tailH2 : ∀ a ∈ coreSites ∪ headSites, a ∈ legSites 9 1 → a = sq 9 1 := by
  decide

lemma tailC1 : coreSites ∪ legSites 9 1 = coreSites ∪ tailSites := by
  decide

lemma tailC2 : coreSites ∪ headSites ∪ legSites 9 1 = coreSites ∪ headSites ∪ tailSites := by
  decide

set_option maxRecDepth 20000 in
lemma tailE1 : latEdges coreSites ∪ latEdges (legSites 9 1) = latEdges (coreSites ∪ tailSites) := by
  decide

set_option maxRecDepth 20000 in
lemma tailE2 : latEdges (coreSites ∪ headSites) ∪ latEdges (legSites 9 1) =
    latEdges (coreSites ∪ headSites ∪ tailSites) := by
  decide

section Ops

variable {P : OPat (Site 2) 2} {r : Site 2 → EuclideanSpace ℝ (Fin 3)} {s : Site 2 → Fin 2}
  {X : Matrix (Fin 2) (Fin 2) ℂ} {zc xc p q p' q' A0 B0 a b : Fin 2} {φ g : ℝ}

/-- Fig. S4(a)'s operator in frame form. -/
lemma head_R (h : P.Realizes r s (pp X (pz zc xc) * Gcore φ g * (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ *
      pp (pz p q * eulerMat (psign A0 * αE) (psign B0 * βE) (psign A0 * (2 * g * φ + γE))) 1)) :
    P.Realizes r s (pp X (pz zc xc) * Gcore φ g * pp (lMat φ g) 1 * (pp (pz A0 B0) (pz a b))ᴴ) := by
  obtain ⟨c, hc, heq⟩ := head_alg one_ne_zero φ g p q A0 B0 a b
    (U := pp X (pz zc xc) * Gcore φ g * (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ)
    (V := pp X (pz zc xc) * Gcore φ g) (one_smul _ _).symm
  exact realizes_of_smul hc (heq ▸ h)

/-- Fig. S4(c)'s operator in frame form. -/
lemma tail_R {V W : Op 2}
    (h : P.Realizes r s (pp 1 (pz p q * eulerMat (psign zc * -γE) (psign xc * -βE) (psign zc * -αE)) *
      (pp X (pz zc xc) * V * W))) :
    P.Realizes r s (pp X (pz (p + zc) (q + xc)) * (pp 1 sMat * V) * W) := by
  obtain ⟨c, hc, heq⟩ := tail_alg one_ne_zero X p q zc xc (U := pp X (pz zc xc) * V * W) (V := V) (W := W)
    (one_smul _ _).symm
  exact realizes_of_smul hc (heq ▸ h)

/-- Fig. S3(a)'s operator in frame form. -/
lemma headtail_R
    (h : P.Realizes r s (pp 1 (pz p' q' * eulerMat (psign zc * -γE) (psign xc * -βE) (psign zc * -αE)) *
      (pp X (pz zc xc) * Gcore φ g * (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ *
        pp (pz p q * eulerMat (psign A0 * αE) (psign B0 * βE) (psign A0 * (2 * g * φ + γE))) 1))) :
    P.Realizes r s (pp X (pz (p' + zc) (q' + xc)) * (pp 1 sMat * (Gcore φ g * pp (lMat φ g) 1)) *
      (pp (pz A0 B0) (pz a b))ᴴ) := by
  obtain ⟨c, hc, heq⟩ := head_alg one_ne_zero φ g p q A0 B0 a b
    (U := pp X (pz zc xc) * Gcore φ g * (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ)
    (V := pp X (pz zc xc) * Gcore φ g) (one_smul _ _).symm
  rw [heq, Matrix.mul_assoc (pp X (pz zc xc)) (Gcore φ g) (pp (lMat φ g) 1)] at h
  obtain ⟨c', hc', heq'⟩ := tail_alg hc X p' q' zc xc
    (U := c • (pp X (pz zc xc) * (Gcore φ g * pp (lMat φ g) 1) * (pp (pz A0 B0) (pz a b))ᴴ))
    (V := Gcore φ g * pp (lMat φ g) 1) (W := (pp (pz A0 B0) (pz a b))ᴴ) rfl
  exact realizes_of_smul hc' (heq' ▸ h)

end Ops

/-- **Panel `j` realizes its gate between the frames** (the computation behind (S46)–(S53)). -/
theorem panel_realizes (N j : ℕ) (hj : 1 ≤ j) (φ g : ℝ) (e : ExpsN)
    (t tp : Site 2 → Fin 2) :
    ∃ P : OPat (Site 2) 2, OSpec P (panelSites N j) (latEdges (panelSites N j)) (pIn j) (pOut N j) ∧
      P.Realizes (gDir N φ g j e t tp) t (poutF N j e t tp * G2 N j φ g * (pinF N j e tp)ᴴ) := by
  set R := gDir N φ g j e t tp with hR
  obtain ⟨hPhi, h3, h2, h1, hZU, hXU⟩ := sums_core N j hj e t tp
  have hsym : ∀ p ∈ coreSymbols, R p = xyDir (gAngle N φ g j e t tp p) := fun p hp =>
    gDir_sym N φ g j e t tp (mem_sym_core N j hp)
  -- the core, Fig. S4(b)
  have hcore := core_realizes R t φ g (upA N j e t tp) (upB N j e t tp) (e.z j) (e.x j)
    (fun p hp => gDir_x N φ g j e t tp (not_sym N j (coreX_not_sym p hp)))
    (by rw [hsym _ (by decide), gA_2_3]; rfl)
    (by rw [hsym _ (by decide), gA_3_3]; rfl)
    (by rw [hsym _ (by decide), gA_4_3]; rfl)
    (by rw [hsym _ (by decide), gA_6_2, hPhi])
    (by rw [hsym _ (by decide), gA_10_3, h3])
    (by rw [hsym _ (by decide), gA_11_3, h2])
    (by rw [hsym _ (by decide), gA_12_3, h1])
  rw [← hZU, ← hXU] at hcore
  by_cases hd : j = 1 <;> by_cases tl : j = N - 1
  · -- `N = 2`: Fig. S3(a)
    have hA : upA N j e t tp = t (sq 1 1) + t (sq 3 1) + e.z 0 := by simp [upA, hd]
    have hB : upB N j e t tp = t (sq 2 1) + t (sq 4 1) + e.x 0 := by simp [upB, hd]
    rw [hA, hB] at hcore
    obtain ⟨d0, d1, d2, d3⟩ := head_dirs N j hd φ g e t tp
    obtain ⟨e0, e1, e2, e3⟩ := tail_dirs N j tl φ g e t tp
    obtain ⟨P, hP, hRP⟩ := tail_glue R t _ _ _ tailH2 (head_glue R t _ _ _ hcore d0 d1 d2 d3) tailE2
      tailC2 e0 e1 e2 e3
    have hpS : panelSites N j = coreSites ∪ headSites ∪ tailSites := by
      rw [panelSites, ite_eq_left hd, ite_eq_left tl]
    refine ⟨P, ?_, realizes_congr ?_ (headtail_R hRP)⟩
    · rw [hpS, pIn, pOut, ite_eq_left hd, ite_eq_left tl]
      exact hP
    · obtain ⟨-, -, -, hZL, hXL⟩ := sums_tail N j tl e t
      rw [poutF, pinF, G2, hZL, hXL, ite_eq_left hd, ite_eq_left tl, ite_eq_left hd, ite_eq_left hd, Gcore]
      simp only [← Matrix.mul_assoc, pp_mul, pp_mul_tail, Matrix.one_mul, Matrix.mul_one]
  · -- Fig. S4(a)
    have hA : upA N j e t tp = t (sq 1 1) + t (sq 3 1) + e.z 0 := by simp [upA, hd]
    have hB : upB N j e t tp = t (sq 2 1) + t (sq 4 1) + e.x 0 := by simp [upB, hd]
    rw [hA, hB] at hcore
    obtain ⟨d0, d1, d2, d3⟩ := head_dirs N j hd φ g e t tp
    obtain ⟨P, hP, hRP⟩ := head_glue R t _ _ _ hcore d0 d1 d2 d3
    have hpS : panelSites N j = coreSites ∪ headSites := by
      rw [panelSites, ite_eq_left hd, ite_eq_right tl, Finset.union_empty]
    refine ⟨P, ?_, realizes_congr ?_ (head_R hRP)⟩
    · rw [hpS, pIn, pOut, ite_eq_left hd, ite_eq_right tl]
      exact hP
    · obtain ⟨hZL, hXL⟩ := sums_low N j tl e t
      rw [poutF, pinF, G2, hZL, hXL, ite_eq_left hd, ite_eq_right tl, ite_eq_left hd, ite_eq_left hd, Gcore]
      simp only [← Matrix.mul_assoc, pp_mul, pp_mul_tail, Matrix.one_mul, Matrix.mul_one]
  · -- Fig. S4(c)
    have hA : upA N j e t tp = sZLo N (j - 1) e tp := by simp [upA, hd]
    have hB : upB N j e t tp = sXLo N (j - 1) e tp := by simp [upB, hd]
    rw [hA, hB] at hcore
    obtain ⟨e0, e1, e2, e3⟩ := tail_dirs N j tl φ g e t tp
    obtain ⟨P, hP, hRP⟩ := tail_glue R t _ _ _ tailH1 hcore tailE1 tailC1 e0 e1 e2 e3
    have hpS : panelSites N j = coreSites ∪ tailSites := by
      rw [panelSites, ite_eq_right hd, ite_eq_left tl, Finset.union_empty]
    refine ⟨P, ?_, realizes_congr ?_ (tail_R hRP)⟩
    · rw [hpS, pIn, pOut, ite_eq_right hd, ite_eq_left tl]
      exact hP
    · obtain ⟨-, -, -, hZL, hXL⟩ := sums_tail N j tl e t
      rw [poutF, pinF, G2, hZL, hXL, ite_eq_right hd, ite_eq_left tl, ite_eq_right hd, ite_eq_right hd,
        Gcore]
      simp only [← Matrix.mul_assoc, pp_mul, Matrix.one_mul, Matrix.mul_one]
  · -- Fig. S4(b)
    have hA : upA N j e t tp = sZLo N (j - 1) e tp := by simp [upA, hd]
    have hB : upB N j e t tp = sXLo N (j - 1) e tp := by simp [upB, hd]
    rw [hA, hB] at hcore
    obtain ⟨P, hP, hRP⟩ := hcore
    have hpS : panelSites N j = coreSites := by
      rw [panelSites, ite_eq_right hd, ite_eq_right tl, Finset.union_empty, Finset.union_empty]
    refine ⟨P, ?_, realizes_congr ?_ hRP⟩
    · rw [hpS, pIn, pOut, ite_eq_right hd, ite_eq_right tl]
      exact hP
    · obtain ⟨hZL, hXL⟩ := sums_low N j tl e t
      rw [poutF, pinF, G2, hZL, hXL, ite_eq_right hd, ite_eq_right tl, ite_eq_right hd, ite_eq_right hd,
        Gcore]

end

end QCertBench.KITAEVGEN
