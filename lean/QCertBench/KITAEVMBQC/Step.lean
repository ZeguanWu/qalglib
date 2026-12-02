import QCertBench.KITAEVMBQC.Parts
import QCertBench.KITAEVMBQC.StepAlg

/-!
# KITAEVMBQC: one step of Fig. S3(a) (the claim `Step`)

Fig. S3(a) is the concatenation (item CLUSTER2DUNIV's `ConcatOutput`) of three parts: the first legs on
columns `1`–`5` of rows `1` and `3` side by side (`SideBySide`), item ZZPATTERN's `R_zz` pattern on columns
`5`–`9`, and the second legs on columns `9`–`13`. Each part reads its pattern and outcomes from `kDir`
and `s`, so the concatenation is the pattern of Fig. S3(a) itself. The legs use the Euler angles
adapted to the byproducts before them, and the `R_zz` pattern the angle adapted to the `X` exponents
before it; this is what the outcome sums (S39)–(S43) (with the incoming byproduct) encode
(`kAngle_*`, `h*` below). The operator is `U'_Σ U_g U_Σ†` by `core` (the byproduct push of
(S37)–(S45)).
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.CLUSTER2DUNIV QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

section Eval

variable (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2)

lemma kDir_sym {p : Site 2} (hp : p ∈ kSymbols) : kDir φ g e s p = xyDir (kAngle φ g e s p) := by
  rw [kDir, ite_eq_left hp]

lemma kDir_x {p : Site 2} (hp : p ∉ kSymbols) : kDir φ g e s p = xDir := by
  rw [kDir, ite_eq_right hp]

end Eval

/-! ## Fig. S3(a) with any leg angles

The pattern of Fig. S3(a) with the leg angles of `L` (`LegAngles`) in place of `α, β, 2gφ + γ` and
`γ, β, α`: the first leg of qubit `q` measured at `−P a1, −P a2, −P a3` and the second at `P b3, P b2, P b1`,
with the signs `P` of the sums (S39)–(S43) as in `kAngle`, and the centre at `2Pφ`. `kAngle` is the case
`L = kitaevLegs φ g` (`kAngleG_kitaev`). -/

/-- The measured angles of Fig. S3(a) with the leg angles `L`. -/
def kAngleG (φ : ℝ) (L : LegAngles) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) : ℝ :=
  if p = sq 2 1 then -(psign (sPsiM1 e s 0) * L.a1 0)
  else if p = sq 3 1 then -(psign (sPsiM2 e s 0) * L.a2 0)
  else if p = sq 4 1 then -(psign (sPhi e s 0) * L.a3 0)
  else if p = sq 10 3 then psign (sPsi3 e s 0) * L.b3 0
  else if p = sq 11 3 then psign (sPsi2 e s 0) * L.b2 0
  else if p = sq 12 3 then psign (sPsi1 e s 0) * L.b1 0
  else if p = sq 2 3 then -(psign (sPsiM1 e s 1) * L.a1 1)
  else if p = sq 3 3 then -(psign (sPsiM2 e s 1) * L.a2 1)
  else if p = sq 4 3 then -(psign (sPhi e s 1) * L.a3 1)
  else if p = sq 10 1 then psign (sPsi3 e s 1) * L.b3 1
  else if p = sq 11 1 then psign (sPsi2 e s 1) * L.b2 1
  else if p = sq 12 1 then psign (sPsi1 e s 1) * L.b1 1
  else if p = sq 6 2 then 2 * psign (sPhi12 e s) * φ
  else 0

/-- The measurement directions of Fig. S3(a) with the leg angles `L`. -/
def kDirG (φ : ℝ) (L : LegAngles) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    EuclideanSpace ℝ (Fin 3) :=
  if p ∈ kSymbols then xyDir (kAngleG φ L e s p) else xDir

lemma kAngleG_kitaev (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    kAngleG φ (kitaevLegs φ g) e s p = kAngle φ g e s p := by
  unfold kAngleG kAngle
  simp only [kitaevLegs, mul_neg]

lemma kDirG_kitaev (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) (p : Site 2) :
    kDirG φ (kitaevLegs φ g) e s p = kDir φ g e s p := by
  rw [kDirG, kDir, kAngleG_kitaev]

section EvalG

variable (φ : ℝ) (L : LegAngles) (e : Exps) (s : Site 2 → Fin 2)

lemma kDirG_sym {p : Site 2} (hp : p ∈ kSymbols) : kDirG φ L e s p = xyDir (kAngleG φ L e s p) := by
  rw [kDirG, ite_eq_left hp]

lemma kDirG_x {p : Site 2} (hp : p ∉ kSymbols) : kDirG φ L e s p = xDir := by
  rw [kDirG, ite_eq_right hp]

lemma kAngleG_2_1 : kAngleG φ L e s (sq 2 1) = -(psign (sPsiM1 e s 0) * L.a1 0) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_3_1 : kAngleG φ L e s (sq 3 1) = -(psign (sPsiM2 e s 0) * L.a2 0) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_4_1 : kAngleG φ L e s (sq 4 1) = -(psign (sPhi e s 0) * L.a3 0) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_10_3 : kAngleG φ L e s (sq 10 3) = psign (sPsi3 e s 0) * L.b3 0 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_11_3 : kAngleG φ L e s (sq 11 3) = psign (sPsi2 e s 0) * L.b2 0 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_12_3 : kAngleG φ L e s (sq 12 3) = psign (sPsi1 e s 0) * L.b1 0 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_2_3 : kAngleG φ L e s (sq 2 3) = -(psign (sPsiM1 e s 1) * L.a1 1) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_3_3 : kAngleG φ L e s (sq 3 3) = -(psign (sPsiM2 e s 1) * L.a2 1) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_4_3 : kAngleG φ L e s (sq 4 3) = -(psign (sPhi e s 1) * L.a3 1) := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_10_1 : kAngleG φ L e s (sq 10 1) = psign (sPsi3 e s 1) * L.b3 1 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_11_1 : kAngleG φ L e s (sq 11 1) = psign (sPsi2 e s 1) * L.b2 1 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_12_1 : kAngleG φ L e s (sq 12 1) = psign (sPsi1 e s 1) * L.b1 1 := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

lemma kAngleG_6_2 : kAngleG φ L e s (sq 6 2) = 2 * psign (sPhi12 e s) * φ := by
  simp (config := { decide := true }) only [kAngleG, ↓reduceIte]

end EvalG


/-! ## Facts about the placed parts -/

lemma n12 : (1 : ℤ) + 1 = 2 := by norm_num
lemma n13 : (1 : ℤ) + 2 = 3 := by norm_num
lemma n14 : (1 : ℤ) + 3 = 4 := by norm_num
lemma n910 : (9 : ℤ) + 1 = 10 := by norm_num
lemma n911 : (9 : ℤ) + 2 = 11 := by norm_num
lemma n912 : (9 : ℤ) + 3 = 12 := by norm_num

lemma disj1 : Disjoint (legSites 1 1) (legSites 1 3) := by decide
lemma disj9 : Disjoint (legSites 9 1) (legSites 9 3) := by decide

lemma noadj1 : ∀ a ∈ legSites 1 1, ∀ b ∈ legSites 1 3, b - a ∉ gamma 2 ∧ a - b ∉ gamma 2 := by
  decide

lemma noadj9 : ∀ a ∈ legSites 9 1, ∀ b ∈ legSites 9 3, b - a ∉ gamma 2 ∧ a - b ∉ gamma 2 := by
  decide

/-- The first legs side by side. -/
abbrev par1 : GateCluster (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2)) 2 :=
  parGate (legGate 1 1) (legGate 1 3) disj1

/-- The second legs side by side. -/
abbrev par9 : GateCluster (legSites 9 1 ∪ legSites 9 3 : Finset (Site 2)) 2 :=
  parGate (legGate 9 1) (legGate 9 3) disj9

lemma hov1 : ∀ a ∈ (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2)), a ∈ gadSites →
    ∃ i, ((par1.out i : (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2))) : Site 2) = a := by
  decide

lemma io1 : ∀ i, ((par1.out i : (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2))) : Site 2) =
    (gadGate.inp i : gadSites) := by
  decide

lemma outs1 : ∀ i j, ((par1.out j : (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2))) : Site 2) -
    (par1.out i : (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2))) ∉ gamma 2 := by
  decide

lemma cross1 : ∀ a ∈ (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2)), a ∉ gadSites →
    ∀ b ∈ gadSites, b ∉ (legSites 1 1 ∪ legSites 1 3 : Finset (Site 2)) →
      b - a ∉ gamma 2 ∧ a - b ∉ gamma 2 := by
  decide

/-- The first legs and the `R_zz` pattern. -/
abbrev seq1 : GateCluster ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2)) 2 :=
  seqGate par1 gadGate hov1

lemma hov2 : ∀ a ∈ ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2)),
    a ∈ (legSites 9 1 ∪ legSites 9 3 : Finset (Site 2)) →
    ∃ i, ((seq1.out i : ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2))) : Site 2) = a := by
  decide

lemma io2 : ∀ i, ((seq1.out i : ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2))) : Site 2) =
    (par9.inp i : (legSites 9 1 ∪ legSites 9 3 : Finset (Site 2))) := by
  decide

lemma outs2 : ∀ i j,
    ((seq1.out j : ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2))) : Site 2) -
      (seq1.out i : ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2))) ∉ gamma 2 := by
  decide

lemma cross2 : ∀ a ∈ ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2)),
    a ∉ (legSites 9 1 ∪ legSites 9 3 : Finset (Site 2)) →
    ∀ b ∈ (legSites 9 1 ∪ legSites 9 3 : Finset (Site 2)),
      b ∉ ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites : Finset (Site 2)) →
      b - a ∉ gamma 2 ∧ a - b ∉ gamma 2 := by
  decide

lemma stepSet : ((legSites 1 1 ∪ legSites 1 3) ∪ gadSites) ∪ (legSites 9 1 ∪ legSites 9 3) = kSites := by
  decide

lemma gadCI : ∀ b ∈ gadGate.CI, (b : Site 2) ∉ kSymbols := by
  decide

lemma par9CI : ∀ b ∈ par9.CI, (b : Site 2) ∉ kSymbols := by
  decide

lemma gadBody : ∀ a ∈ g₂.CM, a ≠ center₂ → planeMap false 4 0 a ∉ kSymbols := by
  decide

lemma gadCenter : planeMap false 4 0 center₂ = sq 6 2 := by
  decide

/-- The gate cluster of the concatenation, read on `kSites`, is `kGate` with its outputs listed in the
order of the rows. -/
lemma kGate_io :
    (∀ i, kGate.inp i = (mapGC (eqIso stepSet).e (seqGate seq1 par9 hov2)).inp i) ∧
      kGate.out 0 = (mapGC (eqIso stepSet).e (seqGate seq1 par9 hov2)).out 1 ∧
      kGate.out 1 = (mapGC (eqIso stepSet).e (seqGate seq1 par9 hov2)).out 0 := by
  decide

lemma s_planeMap (s : Site 2 → Fin 2) (c r : ℤ) (h : sq c r ∈ sites₂) :
    s (planeMap false 4 0 (q2 c r h)) = s (sq (c + 4) r) := by
  rw [show ((q2 c r h : sites₂) : Site 2) = sq c r from rfl, planeMap_sq]

/-! ## One step -/

/-- **One step of Fig. S3(a) with any leg angles** `L` (for reuse by item ANGLEERROR): the pattern
with the directions `kDirG φ L` realizes
`U'_Σ (⊗_q R_x(−b1) R_z(−b2) R_x(−b3)) R_zz(−2φ) (⊗_q R_x(a3) R_z(a2) R_x(a1)) U_Σ†`
for every incoming byproduct `U_Σ = uSigma e` and every outcome string. -/
theorem step_generic (φ : ℝ) (L : LegAngles) (e : Exps) (s : Site 2 → Fin 2) :
    Realizes kSites kGate (fun a => kDirG φ L e s a) (fun a => s a)
      (uSigma (stepOut e s) * ugL φ L * (uSigma e)ᴴ) := by
  obtain ⟨-, hCO, hSB, -⟩ := CLUSTER2DUNIV.statement
  set R : Site 2 → EuclideanSpace ℝ (Fin 3) := kDirG φ L e s with hR
  -- the exponents met by each qubit (qubit 1 is `0`, qubit 2 is `1`)
  set p₀ : Fin 2 := s (sq 1 1) + s (sq 3 1)
  set q₀ : Fin 2 := s (sq 2 1) + s (sq 4 1)
  set p₁ : Fin 2 := s (sq 1 3) + s (sq 3 3)
  set q₁ : Fin 2 := s (sq 2 3) + s (sq 4 3)
  set s' : sites₂ → Fin 2 := fun a => s (planeMap false 4 0 a)
  set g0z : Fin 2 := s' (q2 1 3) + s' (q2 2 2) + s' (q2 3 1)
  set g0x : Fin 2 := s' (q2 2 3) + s' (q2 3 2) + s' (q2 4 1)
  set g1z : Fin 2 := s' (q2 1 1) + s' (q2 2 2) + s' (q2 3 3)
  set g1x : Fin 2 := s' (q2 2 1) + s' (q2 3 2) + s' (q2 4 3)
  set A₀ : Fin 2 := g1z + (p₀ + e.z 0)
  set B₀ : Fin 2 := g1x + (q₀ + e.x 0)
  set A₁ : Fin 2 := g0z + (p₁ + e.z 1)
  set B₁ : Fin 2 := g0x + (q₁ + e.x 1)
  set r₀ : Fin 2 := s (sq 9 3) + s (sq 11 3)
  set t₀ : Fin 2 := s (sq 10 3) + s (sq 12 3)
  set r₁ : Fin 2 := s (sq 9 1) + s (sq 11 1)
  set t₁ : Fin 2 := s (sq 10 1) + s (sq 12 1)
  have hs' : ∀ (c r : ℤ) (h : sq c r ∈ sites₂), s' (q2 c r h) = s (sq (c + 4) r) :=
    fun c r h => s_planeMap s c r h
  have hg0z : g0z = s (sq 5 3) + s (sq 6 2) + s (sq 7 1) := by
    simp only [g0z, hs']
    norm_num
  have hg0x : g0x = s (sq 6 3) + s (sq 7 2) + s (sq 8 1) := by
    simp only [g0x, hs']
    norm_num
  have hg1z : g1z = s (sq 5 1) + s (sq 6 2) + s (sq 7 3) := by
    simp only [g1z, hs']
    norm_num
  have hg1x : g1x = s (sq 6 1) + s (sq 7 2) + s (sq 8 3) := by
    simp only [g1x, hs']
    norm_num
  -- the first legs (adapted to the incoming byproduct)
  have L11 := leg_realizes 1 1 R s (psign (e.z 0) * L.a1 0) (psign (e.x 0) * L.a2 0)
    (psign (e.z 0) * L.a3 0)
    (by rw [n12, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_2_1, sPsiM1, psign_add]
        simp [rowA]; ring_nf)
    (by rw [n12, n13, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_3_1, sPsiM2, psign_add]
        simp [rowA]; ring_nf)
    (by rw [n13, n14, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_4_1, sPhi, sPsiM1, psign_add,
          psign_add, psign_add]
        simp [rowA]; ring_nf)
  have L13 := leg_realizes 1 3 R s (psign (e.z 1) * L.a1 1) (psign (e.x 1) * L.a2 1)
    (psign (e.z 1) * L.a3 1)
    (by rw [n12, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_2_3, sPsiM1, psign_add]
        simp [rowA]; ring_nf)
    (by rw [n12, n13, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_3_3, sPsiM2, psign_add]
        simp [rowA]; ring_nf)
    (by rw [n13, n14, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_4_3, sPhi, sPsiM1, psign_add,
          psign_add, psign_add]
        simp [rowA]; ring_nf)
  rw [n12, n13, n14] at L11 L13
  -- the `R_zz` pattern, its angle adapted to the first legs' `X` exponents
  have G := gad_realizes R s (psign ((q₀ + e.x 0) + (q₁ + e.x 1)) * (-2 * φ))
    (by rw [gadCenter, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_6_2, angle₂]
        congr 1
        have hk : sPhi12 e s = (s' (q2 2 1) + s' (q2 2 3) + s' (q2 3 2)) + ((q₀ + e.x 0) + (q₁ + e.x 1)) := by
          simp only [sPhi12, hs', q₀, q₁]
          norm_num
          abel
        rw [hk, psign_add]
        simp only [psign]
        ring)
    (fun a ha hne => by rw [hR, kDirG_x _ _ _ _ (gadBody a ha hne)])
  -- the second legs (adapted to the byproduct after the `R_zz` pattern)
  have L91 := leg_realizes 9 1 R s (psign A₁ * -L.b3 1) (psign B₁ * -L.b2 1)
    (psign A₁ * -L.b1 1)
    (by
      rw [n910, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_10_1]
      have h : sPsi3 e s 1 = A₁ + s (sq 9 1) := by
        simp only [sPsi3, sPhi, sPsiM1, rowA, rowB, A₁, hg0z, p₁]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
    (by
      rw [n910, n911, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_11_1]
      have h : sPsi2 e s 1 = B₁ + s (sq 10 1) := by
        simp only [sPsi2, sPsiM2, rowA, rowB, B₁, hg0x, q₁]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
    (by
      rw [n911, n912, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_12_1]
      have h : sPsi1 e s 1 = A₁ + (s (sq 9 1) + s (sq 11 1)) := by
        simp only [sPsi1, sPsi3, sPhi, sPsiM1, rowA, rowB, A₁, hg0z, p₁]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
  have L93 := leg_realizes 9 3 R s (psign A₀ * -L.b3 0) (psign B₀ * -L.b2 0)
    (psign A₀ * -L.b1 0)
    (by
      rw [n910, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_10_3]
      have h : sPsi3 e s 0 = A₀ + s (sq 9 3) := by
        simp only [sPsi3, sPhi, sPsiM1, rowA, rowB, A₀, hg1z, p₀]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
    (by
      rw [n910, n911, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_11_3]
      have h : sPsi2 e s 0 = B₀ + s (sq 10 3) := by
        simp only [sPsi2, sPsiM2, rowA, rowB, B₀, hg1x, q₀]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
    (by
      rw [n911, n912, hR, kDirG_sym _ _ _ _ (by decide), kAngleG_12_3]
      have h : sPsi1 e s 0 = A₀ + (s (sq 9 3) + s (sq 11 3)) := by
        simp only [sPsi1, sPsi3, sPhi, sPsiM1, rowA, rowB, A₀, hg1z, p₀]
        norm_num
        abel
      rw [h, psign_add]
      congr 1
      ring)
  rw [n910, n911, n912] at L91 L93
  -- concatenation
  have P1 := hSB 2 1 1 _ _ _ _ disj1 _ _ _ _ _ _ noadj1 L11 L13
  rw [glue_val, glue_val, kron_op1] at P1
  have P9 := hSB 2 1 1 _ _ _ _ disj9 _ _ _ _ _ _ noadj9 L91 L93
  rw [glue_val, glue_val, kron_op1] at P9
  have Q1 := hCO 2 2 _ _ par1 gadGate hov1 _ _ _ _ _ _ io1 outs1 cross1 P1 G
  rw [seqDir_val gadGate R (fun b hb => by rw [hR, kDirG_x _ _ _ _ (gadCI b hb)]), glue_val] at Q1
  have Q2 := hCO 2 2 _ _ seq1 par9 hov2 _ _ _ _ _ _ io2 outs2 cross2 Q1 P9
  rw [seqDir_val par9 R (fun b hb => by rw [hR, kDirG_x _ _ _ _ (par9CI b hb)]), glue_val] at Q2
  have Q3 := realizes_eqSet stepSet R s Q2
  have Q4 := realizes_swapOut kGate_io.1 kGate_io.2.1 kGate_io.2.2 Q3
  -- the operator
  obtain ⟨c, hc, hcore⟩ := core_gen φ L (e.z 0) (e.x 0) (e.z 1) (e.x 1) p₀ q₀ p₁ q₁ g0z g0x g1z g1x
    r₀ t₀ r₁ t₁
  have hbo : byprodOut₂ s' = pp (pz g0z g0x) (pz g1z g1x) := byprodOut₂_eq s'
  have hU : swapMat * (pp (pz r₁ t₁ * legMa L 1 A₁ B₁) (pz r₀ t₀ * legMa L 0 A₀ B₀) *
      (byprodOut₂ s' * rzz (psign ((q₀ + e.x 0) + (q₁ + e.x 1)) * (-2 * φ)) * swapMat *
        pp (pz p₀ q₀ * legPa L 0 (e.z 0) (e.x 0)) (pz p₁ q₁ * legPa L 1 (e.z 1) (e.x 1)))) =
      c • (uSigma (stepOut e s) * ugL φ L * (uSigma e)ᴴ) := by
    have hsig : uSigma (stepOut e s) = pp (pz (r₀ + A₀) (t₀ + B₀)) (pz (r₁ + A₁) (t₁ + B₁)) := by
      rw [uSigma_eq]
      congr 2
      · simp only [stepOut, sPsi1, sPsi3, sPhi, sPsiM1, rowA, rowB, r₀, A₀, hg1z, p₀]
        norm_num
        abel
      · simp only [stepOut, sPsi2, sPsiM2, rowA, rowB, t₀, B₀, hg1x, q₀]
        norm_num
        abel
      · simp only [stepOut, sPsi1, sPsi3, sPhi, sPsiM1, rowA, rowB, r₁, A₁, hg0z, p₁]
        norm_num
        abel
      · simp only [stepOut, sPsi2, sPsiM2, rowA, rowB, t₁, B₁, hg0x, q₁]
        norm_num
        abel
    have h1 : swapMat * (pp (pz r₁ t₁ * legMa L 1 A₁ B₁) (pz r₀ t₀ * legMa L 0 A₀ B₀) *
        (byprodOut₂ s' * rzz (psign ((q₀ + e.x 0) + (q₁ + e.x 1)) * (-2 * φ)) * swapMat *
          pp (pz p₀ q₀ * legPa L 0 (e.z 0) (e.x 0)) (pz p₁ q₁ * legPa L 1 (e.z 1) (e.x 1)))) *
          uSigma e = c • (uSigma (stepOut e s) * ugL φ L) := by
      rw [hbo, uSigma_eq e, hsig]
      exact hcore
    rw [← Matrix.mul_one (swapMat * _), ← uSigma_mul_conjTranspose e,
      ← Matrix.mul_assoc (swapMat * _) (uSigma e), h1, smul_mul_assoc]
  have Q5 : Realizes kSites kGate (fun a => R a) (fun a => s a)
      (c • (uSigma (stepOut e s) * ugL φ L * (uSigma e)ᴴ)) := by
    rw [← hU]
    exact Q4
  have Q6 := realizes_smul (inv_ne_zero hc) Q5
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at Q6

/-- **One step of Fig. S3(a)** (the Kitaev chain's legs, `kitaevLegs`). -/
theorem step_realizes (φ g : ℝ) (e : Exps) (s : Site 2 → Fin 2) :
    Realizes kSites kGate (fun a => kDir φ g e s a) (fun a => s a)
      (uSigma (stepOut e s) * ug φ g * (uSigma e)ᴴ) := by
  have h := step_generic φ (kitaevLegs φ g) e s
  simp only [kDirG_kitaev] at h
  exact h

theorem step : Step := by
  intro w μ t M _ _ _ e s
  rw [trotterStep_two']
  exact step_realizes (phiM w t M) (gMu w μ) e s

end

end QCertBench.KITAEVMBQC
