import QCertBench.HUBBARDMBQC.Chain3

/-!
# HUBBARDMBQC: the pieces of a panel, in frame form

The gate simulations Fig. S5 is made of, placed on their drawn sites and stated in *frame form*: a piece
on `k` of the panel's four wires, entered with the byproduct `Z^a X^b` (its frame) and measured at the
angles adapted to it, realizes `F_out G F_in†` with `F_in` the entering frame, `G` its nominal gate and
`F_out` the frame after it (local derivations, by Pauli propagation; item JORDANWIGNER's
`ByproductPropagation`):
* `legF`: RBB03's Euler leg (item KITAEVGEN's `legPiece`), `G = U_rot(ξ, η, ζ)`;
* `chainF`: the three-qubit chain (`chain3Gadget`), `G = R_x(ξ)`;
* `zzzF`: item ZZPATTERN's `R_zzz` pattern (`RzzzGate`) moved to `(dc, dr)`, its outputs listed so that
  each qubit keeps its wire, `G = R_zzz(φ)`;
* `zzF`: item ZZPATTERN's `R_zz` pattern (`RzzGate`) moved to `(dc, dr)`, likewise, `G = R_zz(θ)`.
`emb_frame` places a piece's frame form on the four wires (`frm 4`, item KITAEVGEN).
-/

namespace QCertBench.HUBBARDMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.KITAEVGEN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Frames on the wires of a piece -/

/-- **The frame on the wires of `σ`**: `⊗_i Z^{a(σ i)} X^{b(σ i)}`. -/
def fk {k : ℕ} (σ : Fin k ↪ Fin 4) (a b : ℕ → Fin 2) : Op k :=
  prodOp fun i => pz (a (σ i)) (b (σ i))

/-- **A piece's frame form on the four wires**: if its gate `G_k` is `G_4` on the wires of `σ` and `G_4`
commutes with every product that is the identity there, and the frames agree off `σ`, then
`F_out G_k F_in†` placed on `σ` is `frm a' b' · G_4 · (frm a b)†`. -/
theorem emb_frame {k : ℕ} (σ : Fin k ↪ Fin 4) (Gk : Op k) (G4 : Op 4) (hE : embed σ Gk = G4)
    (hC : ∀ F : Fin 4 → M2, (∀ i, F (σ i) = 1) → G4 * prodOp F = prodOp F * G4)
    (a b a' b' : ℕ → Fin 2) (hoff : ∀ j : Fin 4, (∀ i, σ i ≠ j) → a' j = a j ∧ b' j = b j) :
    embed σ (fk σ a' b' * Gk * (fk σ a b)ᴴ) = frm 4 a' b' * G4 * (frm 4 a b)ᴴ := by
  classical
  let Fs : (ℕ → Fin 2) → (ℕ → Fin 2) → Fin 4 → M2 := fun a b j =>
    if ∃ i, σ i = j then pz (a j) (b j) else 1
  let Fo : Fin 4 → M2 := fun j => if ∃ i, σ i = j then 1 else pz (a j) (b j)
  have hemb : ∀ a b : ℕ → Fin 2, embed σ (fk σ a b) = prodOp (Fs a b) := fun a b =>
    KITAEVGEN.embed_prodOp σ _ _ (fun i => ite_eq_left ⟨i, rfl⟩) (fun j hj => ite_eq_right fun ⟨i, hi⟩ => hj i hi)
  have hsplit : ∀ a' b' : ℕ → Fin 2, (∀ j : Fin 4, (∀ i, σ i ≠ j) → a' j = a j ∧ b' j = b j) →
      frm 4 a' b' = prodOp (Fs a' b') * prodOp Fo := fun a' b' h => by
    show prodOp _ = _
    rw [prodOp_mul]
    congr 1
    funext j
    by_cases hj : ∃ i, σ i = j
    · simp only [Fs, Fo, ite_eq_left hj, Matrix.mul_one]
    · obtain ⟨ha, hb⟩ := h j fun i hi => hj ⟨i, hi⟩
      simp only [Fs, Fo, ite_eq_right hj, Matrix.one_mul, ha, hb]
  have hoU : prodOp Fo * (prodOp Fo)ᴴ = 1 := by
    rw [prodOp_conjTranspose, prodOp_mul, ← prodOp_one]
    congr 1
    funext j
    by_cases hj : ∃ i, σ i = j
    · simp only [Fo, ite_eq_left hj, Matrix.conjTranspose_one, Matrix.mul_one]
    · simp only [Fo, ite_eq_right hj]
      exact pz_mul_conjTranspose _ _
  have hc := hC Fo fun i => ite_eq_left ⟨i, rfl⟩
  rw [embed_mul, embed_mul, embed_conjTranspose, hemb, hE, hemb, hsplit a' b' hoff,
    hsplit a b fun _ _ => ⟨rfl, rfl⟩, Matrix.conjTranspose_mul]
  calc prodOp (Fs a' b') * G4 * (prodOp (Fs a b))ᴴ
      = prodOp (Fs a' b') * G4 * (prodOp Fo * (prodOp Fo)ᴴ) * (prodOp (Fs a b))ᴴ := by
        rw [hoU, Matrix.mul_one]
    _ = prodOp (Fs a' b') * prodOp Fo * G4 * ((prodOp Fo)ᴴ * (prodOp (Fs a b))ᴴ) := by
        rw [Matrix.mul_assoc (prodOp (Fs a' b')) (prodOp Fo) G4, ← hc]
        simp only [Matrix.mul_assoc]

/-! ## The gates of the pieces on four wires -/

lemma emb_onW (w : Fin 4) (A : M2) : embed (PAULI.wire w) (op1 A) = onW 4 w A := by
  rw [onW, dite_eq_left w.isLt]
  rfl

lemma comm_onW (w : ℕ) (A : M2) (F : Fin 4 → M2) (hF : ∀ k : Fin 4, (k : ℕ) = w → F k = 1) :
    onW 4 w A * prodOp F = prodOp F * onW 4 w A := by
  rw [onW_eq]
  refine prodOp_comm _ _ fun k => ?_
  split_ifs with h
  · rw [hF k h, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.one_mul, Matrix.mul_one]

lemma str3_012 (k : Fin 3) : str3 (0 : Fin 3) 1 2 3 3 3 k = 3 := by
  revert k
  decide

lemma emb_rzzz (σ : Fin 3 ↪ Fin 4) (i : ℕ) (hi : i + 2 < 4)
    (hσ : ∀ j : Fin 4, (∃ k, σ k = j) ↔ ((j : ℕ) = i ∨ (j : ℕ) = i + 1 ∨ (j : ℕ) = i + 2)) (θ : ℝ) :
    embed σ (rzzz θ) = rzzzW 4 i θ := by
  have hs : Function.extend σ (str3 (0 : Fin 3) 1 2 3 3 3) (fun _ => 0) =
      str3 (⟨i, by omega⟩ : Fin 4) ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ 3 3 3 := by
    funext j
    by_cases hj : ∃ k, σ k = j
    · obtain ⟨k, rfl⟩ := hj
      have hk := (hσ (σ k)).1 ⟨k, rfl⟩
      rw [σ.injective.extend_apply, str3_012, str3_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    · have hk : ¬ ((j : ℕ) = i ∨ (j : ℕ) = i + 1 ∨ (j : ℕ) = i + 2) := fun h => hj ((hσ j).2 h)
      rw [Function.extend_apply' _ _ _ hj, str3_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> first | rfl | omega
  rw [rzzz, rzzzW, dite_eq_left hi, pauliRot_closedForm, pauliRot_closedForm, KITAEVGEN.embed_sub,
    embed_smul, embed_smul, embed_one, embed_pauliString, hs]

lemma comm_rzzzW (i : ℕ) (θ : ℝ) (F : Fin 4 → M2)
    (hF : ∀ k : Fin 4, ((k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2) → F k = 1) :
    rzzzW 4 i θ * prodOp F = prodOp F * rzzzW 4 i θ := by
  unfold rzzzW
  split_ifs with hi
  · refine pauliRot_comm _ _ _ fun k hk => hF k ?_
    rw [str3_apply] at hk
    simp only [Fin.ext_iff] at hk
    split_ifs at hk with h1 h2 h3 <;> omega
  · rw [Matrix.one_mul, Matrix.mul_one]

lemma emb_rzz (i : ℕ) (hi : i + 1 < 4) (θ : ℝ) :
    embed (pairW 4 (i + 1) (by omega) hi) (rzz θ) = rzzW 4 i θ := by
  rw [KITAEVGEN.embed_rzz, Nat.add_sub_cancel]

lemma comm_rzzW (i : ℕ) (θ : ℝ) (F : Fin 4 → M2) (hF : ∀ k : Fin 4, ((k : ℕ) = i ∨ (k : ℕ) = i + 1) → F k = 1) :
    rzzW 4 i θ * prodOp F = prodOp F * rzzW 4 i θ :=
  rzzW_comm i θ F hF

/-! ## Euler legs -/

lemma op1_smul_h (c : ℂ) (A : M2) : op1 (c • A) = c • op1 A := by
  ext x y
  rfl

lemma op1_pz_frame (p q a b : Fin 2) (ξ η ζ : ℝ) :
    op1 (pz p q * eulerMat (psign a * ξ) (psign b * η) (psign a * ζ)) =
      ((-1 : ℂ) ^ ((q : ℕ) * (a : ℕ))) • op1 (pz (p + a) (q + b) * eulerMat ξ η ζ * (pz a b)ᴴ) := by
  rw [← op1_smul_h]
  congr 1
  rw [← smul_mul_assoc, ← leg_pz, Matrix.mul_assoc _ (pz a b), pz_mul_conjTranspose, Matrix.mul_one]

/-- **An Euler leg in frame form** (row `r`, columns `c, …, c + 4`): entered with `Z^a X^b`, its angles
adapted to it, it realizes `Z^{p+a} X^{q+b} U_rot(ξ, η, ζ) (Z^a X^b)†` with `p = s_c + s_{c+2}`,
`q = s_{c+1} + s_{c+3}`. -/
theorem legF (c r : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ η ζ : ℝ)
    (a b : Fin 2) (h0 : R (sq c r) = xDir)
    (h1 : R (sq (c + 1) r) = xyDir (psign (S (sq c r) + a) * -ξ))
    (h2 : R (sq (c + 2) r) = xyDir (psign (S (sq (c + 1) r) + b) * -η))
    (h3 : R (sq (c + 3) r) = xyDir (psign (S (sq c r) + S (sq (c + 2) r) + a) * -ζ)) :
    ∃ P : OPat (Site 2) 1, OSpec P (legSites c r) (latEdges (legSites c r)) (fun _ => sq c r)
        (fun _ => sq (c + 4) r) ∧
      P.Realizes R S (op1 (pz (S (sq c r) + S (sq (c + 2) r) + a) (S (sq (c + 1) r) + S (sq (c + 3) r) + b) *
        eulerMat ξ η ζ * (pz a b)ᴴ)) := by
  obtain ⟨P, hP, hR⟩ := legPiece c r R S (psign a * ξ) (psign b * η) (psign a * ζ) h0
    (by rw [h1, psign_add]; congr 1; ring) (by rw [h2, psign_add]; congr 1; ring)
    (by rw [h3, psign_add]; congr 1; ring)
  rw [op1_pz_frame] at hR
  exact ⟨P, hP, realizes_of_smul (pow_ne_zero _ (by norm_num)) hR⟩

/-! ## The chain of three qubits on the plane -/

/-- The sites of a three-qubit chain on row `r`, columns `c, c + 1, c + 2`. -/
abbrev c3Sites (c r : ℤ) : Finset (Site 2) :=
  chain3.map ⟨rowMap (c - 1) r, rowMap_injective _ _⟩

/-- Its gate cluster: input `(c, r)`, output `(c + 2, r)`. -/
def c3Gate (c r : ℤ) : GateCluster (c3Sites c r) 1 :=
  mapGC (rowIso (c - 1) r chain3).e g3c

lemma rowMap_c3Q (c r : ℤ) (k : Fin 3) : rowMap (c - 1) r (c3Q k) = sq (c + (k : ℕ)) r := by
  funext i
  fin_cases i
  · simp [rowMap, c3Q, pos, ZZPATTERN.sq]
    ring
  · simp [rowMap, c3Q, pos, ZZPATTERN.sq]

lemma g3c_CM (a : chain3) (ha : a ∈ g3c.CM) : a = c3Q 1 := by
  revert a
  decide +kernel

/-- **The three-qubit chain on row `r`, columns `c, c + 1, c + 2`**: with `(c + 1, r)` at `−ξ(−1)^{s_c}`, it
realizes `Z^{s_c} X^{s_{c+1}} R_x(ξ)`. -/
theorem c3_realizes (c r : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ : ℝ)
    (h1 : R (sq (c + 1) r) = xyDir (-ξ * psign (S (sq c r)))) :
    CLUSTER2DUNIV.Realizes (c3Sites c r) (c3Gate c r) (fun a => R a) (fun a => S a)
      (op1 (pz (S (sq c r)) (S (sq (c + 1) r)) * rxMat ξ)) := by
  have hq0 : rowMap (c - 1) r (c3Q 0) = sq c r := by simpa using rowMap_c3Q c r 0
  have hq1 : rowMap (c - 1) r (c3Q 1) = sq (c + 1) r := by simpa using rowMap_c3Q c r 1
  have hE := chain3Gadget ξ (fun a => S (rowMap (c - 1) r a))
  simp only [hq0, hq1] at hE
  have hE' : CLUSTER2DUNIV.Realizes chain3 g3c (fun a => R (rowMap (c - 1) r a))
      (fun a => S (rowMap (c - 1) r a)) (op1 (pz (S (sq c r)) (S (sq (c + 1) r)) * rxMat ξ)) := by
    refine realizes_congr_r (fun a ha => ?_) hE
    rw [g3c_CM a ha, r3c, ite_eq_left rfl, hq1, h1, hq0]
    rfl
  exact realizes_transport (rowIso (c - 1) r chain3) (rowMap (c - 1) r) (fun _ => rfl) R S hE'

lemma c3Gate_inp (c r : ℤ) : ((c3Gate c r).inp 0 : Site 2) = sq c r := by
  show rowMap (c - 1) r (c3Q 0) = sq c r
  simpa using rowMap_c3Q c r 0

lemma c3Gate_out (c r : ℤ) : ((c3Gate c r).out 0 : Site 2) = sq (c + 2) r := by
  show rowMap (c - 1) r (c3Q 2) = sq (c + 2) r
  simpa using rowMap_c3Q c r 2

lemma eulerMat_x (ξ : ℝ) : eulerMat ξ 0 0 = rxMat ξ := by
  rw [eulerMat, rxMat_zero, rzMat_zero, Matrix.one_mul, Matrix.one_mul]

/-- **The three-qubit chain in frame form**: entered with `Z^a X^b`, `(c + 1, r)` at `−ξ(−1)^{s_c + a}`, it
realizes `Z^{s_c+a} X^{s_{c+1}+b} R_x(ξ) (Z^a X^b)†`. -/
theorem chainF (c r : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ : ℝ)
    (a b : Fin 2) (h0 : R (sq c r) = xDir)
    (h1 : R (sq (c + 1) r) = xyDir (psign (S (sq c r) + a) * -ξ)) :
    ∃ P : OPat (Site 2) 1, OSpec P (c3Sites c r) (latEdges (c3Sites c r)) (fun _ => sq c r)
        (fun _ => sq (c + 2) r) ∧
      P.Realizes R S (op1 (pz (S (sq c r) + a) (S (sq (c + 1) r) + b) * rxMat ξ * (pz a b)ᴴ)) := by
  have hR := c3_realizes c r R S (psign a * ξ) (by rw [h1, psign_add]; congr 1; ring)
  have hI : ∀ x ∈ (c3Gate c r).CI, R (x : Site 2) = xDir := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    rw [Subsingleton.elim i 0, c3Gate_inp]
    exact h0
  obtain ⟨P, ⟨hC, hE, hi, ho⟩, hRP⟩ := piece (c3Gate c r) R S _ hI hR
  have hop : op1 (pz (S (sq c r)) (S (sq (c + 1) r)) * rxMat (psign a * ξ)) =
      ((-1 : ℂ) ^ (((S (sq (c + 1) r)) : ℕ) * (a : ℕ))) •
        op1 (pz (S (sq c r) + a) (S (sq (c + 1) r) + b) * rxMat ξ * (pz a b)ᴴ) := by
    have h := op1_pz_frame (S (sq c r)) (S (sq (c + 1) r)) a b ξ 0 0
    rw [mul_zero, mul_zero, eulerMat_x, eulerMat_x] at h
    exact h
  rw [hop] at hRP
  exact ⟨P, ⟨hC, hE, fun i => by rw [hi, Subsingleton.elim i 0]; exact c3Gate_inp c r,
    fun i => by rw [ho, Subsingleton.elim i 0]; exact c3Gate_out c r⟩,
    realizes_of_smul (pow_ne_zero _ (by norm_num)) hRP⟩

/-! ## Frames through `Z`-string rotations -/

lemma zxProd_mul_frame {k : ℕ} (e f a b : Fin k → Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧ zxProd e f * zxProd a b = c • zxProd (fun i => e i + a i) (fun i => f i + b i) := by
  refine ⟨∏ i, (-1 : ℂ) ^ ((f i : ℕ) * (a i : ℕ)),
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by norm_num), ?_⟩
  rw [zxProd, zxProd, zxProd, siteProd_mul, ← QCertBench.GRAPHBASIS.siteProd_smul_factor]
  exact siteProd_congr fun i => pz_mul _ _ _ _

lemma zxProd_mul_conjTranspose {k : ℕ} (a b : Fin k → Fin 2) : zxProd a b * (zxProd a b)ᴴ = 1 := by
  show prodOp _ * (prodOp _)ᴴ = 1
  rw [prodOp_conjTranspose, prodOp_mul, ← prodOp_one]
  congr 1
  funext i
  exact pz_mul_conjTranspose _ _

lemma prod_sign_sq {k : ℕ} (b : Fin k → Fin 2) (φ : ℝ) :
    (∏ i, (-1 : ℝ) ^ (b i : ℕ)) * ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ) = φ := by
  have h1 : ∀ i, (-1 : ℝ) ^ (b i : ℕ) * (-1) ^ (b i : ℕ) = 1 := fun i => by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => h1 i,
    Finset.prod_const_one, one_mul]

/-- **A `Z`-string rotation after a frame, in frame form**: with the angle adapted to the `X` exponents of
the entering frame `Z^a X^b`, `Z^e X^f R(εφ) = c · Z^{e+a} X^{f+b} R(φ) (Z^a X^b)†`. -/
lemma zrot_frame {k : ℕ} (zstr : PauliIndex k) (hz : ∀ i, zstr i = 3) (e f a b : Fin k → Fin 2)
    (φ : ℝ) : ∃ c : ℂ, c ≠ 0 ∧
      zxProd e f * pauliRot zstr ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ) =
        c • (zxProd (fun i => e i + a i) (fun i => f i + b i) * pauliRot zstr φ * (zxProd a b)ᴴ) := by
  obtain ⟨c, hc, hm⟩ := zxProd_mul_frame e f a b
  have hrot := rot_mul_zx zstr hz a b ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ)
  rw [prod_sign_sq] at hrot
  refine ⟨c, hc, ?_⟩
  calc zxProd e f * pauliRot zstr ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ)
      = zxProd e f * (pauliRot zstr ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ) *
          (zxProd a b * (zxProd a b)ᴴ)) := by rw [zxProd_mul_conjTranspose, Matrix.mul_one]
    _ = zxProd e f * zxProd a b * pauliRot zstr φ * (zxProd a b)ᴴ := by
        rw [← Matrix.mul_assoc (pauliRot _ _), hrot]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hm, smul_mul_assoc, smul_mul_assoc]

/-! ## Outputs listed the other way round on three wires -/

lemma act_swap13_apply (ψ : State 3) (x : Qubits 3) : act swap13 ψ x = ψ ![x 2, x 1, x 0] := by
  have hrev : ∀ y : Qubits 3, (x = ![y 2, y 1, y 0]) ↔ (y = ![x 2, x 1, x 0]) := fun y => by
    constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> rfl
  rw [act_apply, Finset.sum_eq_single ![x 2, x 1, x 0]]
  · rw [swap13, Matrix.of_apply, ite_eq_left ((hrev _).2 rfl), one_mul]
  · intro y _ hy
    rw [swap13, Matrix.of_apply, ite_eq_right fun h => hy ((hrev y).1 h), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Listing the outputs of a three-wire gate cluster the other way round** (wires 1 and 3 exchanged)
multiplies the realized gate by `U_swap^{(1,2,3)}`. -/
theorem realizes_swap13Out {d : ℕ} {C : Finset (Site d)} {g g' : GateCluster C 3}
    (hi : ∀ i, g'.inp i = g.inp i) (ho : ∀ i, g'.out i = g.out (Equiv.swap 0 2 i))
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op 3}
    (h : CLUSTER2DUNIV.Realizes C g r s U) : CLUSTER2DUNIV.Realizes C g' r s (swap13 * U) := by
  have hinp : g'.inp = g.inp := Function.Embedding.ext hi
  have hCI : g'.CI = g.CI := by rw [GateCluster.CI, GateCluster.CI, hinp]
  have hCO : g'.CO = g.CO := by
    ext a
    simp only [GateCluster.CO, Finset.mem_map, Finset.mem_univ, true_and, ho]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Equiv.swap 0 2 i, by rw [Equiv.swap_apply_self]⟩
  have hCM : g'.CM = g.CM := by rw [GateCluster.CM, GateCluster.CM, hCI, hCO]
  have hco : ∀ a, a ∉ g'.CO ↔ a ∉ g.CO := fun a => by rw [hCO]
  obtain ⟨μ, hμ, hout⟩ := h
  refine ⟨fun y => μ fun a => y ⟨a.1, (hco a.1).2 a.2⟩, ?_, fun ψ x => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hμ
    exact Function.ne_iff.2 ⟨fun a => y₀ ⟨a.1, (hco a.1).1 a.2⟩, by simpa using hy₀⟩
  · have hg : gadgetOut C g' r s ψ = gadgetOut C g r s ψ := by
      rw [gadgetOut, gadgetOut, hCI, hCM]
      congr 1
      ext z
      simp only [readIn, PiLp.toLp_apply, hinp]
    have hx : (![x (g'.out 2), x (g'.out 1), x (g'.out 0)] : Qubits 3) = fun i => x (g.out i) := by
      funext i
      fin_cases i
      · show x (g'.out 2) = x (g.out 0)
        rw [ho]
        rfl
      · show x (g'.out 1) = x (g.out 1)
        rw [ho]
        rfl
      · show x (g'.out 0) = x (g.out 2)
        rw [ho]
        rfl
    rw [hg, hout, act_mul, mul_apply_eq_comp, act_swap13_apply]
    simp only [hx]

lemma swap13_mul_self : swap13 * swap13 = 1 := by
  have hs : swap13ᴴ = swap13 := by
    ext x y
    simp only [Matrix.conjTranspose_apply, swap13, Matrix.of_apply]
    have hrev : (y = ![x 2, x 1, x 0]) ↔ (x = ![y 2, y 1, y 0]) := by
      constructor <;> rintro rfl <;> funext i <;> fin_cases i <;> rfl
    by_cases h : x = ![y 2, y 1, y 0]
    · rw [ite_eq_left (hrev.2 h), ite_eq_left h, star_one]
    · rw [ite_eq_right fun h' => h (hrev.1 h'), ite_eq_right h, star_zero]
  have h : swap13ᴴ * swap13 = 1 := by
    rw [swap13_eq]
    exact permMat_conjTranspose_mul _
  rwa [hs] at h

lemma swap13_rzzz (θ : ℝ) : swap13 * rzzz θ = rzzz θ * swap13 := by
  have hu : swap13ᴴ * swap13 = 1 := by
    rw [swap13_eq]
    exact permMat_conjTranspose_mul _
  have e : ∀ A B C : Op 3, swap13 * (A * B * C) * swap13ᴴ =
      (swap13 * A * swap13ᴴ) * (swap13 * B * swap13ᴴ) * (swap13 * C * swap13ᴴ) := fun A B C => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc swap13ᴴ swap13, hu, Matrix.one_mul, ← Matrix.mul_assoc swap13ᴴ swap13, hu,
      Matrix.one_mul]
  have hc : swap13 * pauliString (str3 (0 : Fin 3) 1 2 3 3 3) * swap13ᴴ =
      pauliString (str3 (0 : Fin 3) 1 2 3 3 3) := by
    have c02 := (onSite_commute (show (2 : Fin 3) ≠ 0 by decide) pauliZMat pauliZMat).eq
    have c01 := (onSite_commute (show (1 : Fin 3) ≠ 0 by decide) pauliZMat pauliZMat).eq
    have c21 := (onSite_commute (show (2 : Fin 3) ≠ 1 by decide) pauliZMat pauliZMat).eq
    rw [pauliString_zzz, e, swap13_conj_onSite, swap13_conj_onSite, swap13_conj_onSite]
    have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
    have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
    have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
    rw [s0, s1, s2, c21, Matrix.mul_assoc, c02, ← Matrix.mul_assoc, c01]
  have hP : swap13 * pauliString (str3 (0 : Fin 3) 1 2 3 3 3) =
      pauliString (str3 (0 : Fin 3) 1 2 3 3 3) * swap13 := by
    calc swap13 * pauliString (str3 (0 : Fin 3) 1 2 3 3 3)
        = swap13 * pauliString (str3 (0 : Fin 3) 1 2 3 3 3) * (swap13ᴴ * swap13) := by
          rw [hu, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, hc]
  rw [rzzz, pauliRot_closedForm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_mul_assoc, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, hP]

lemma zzz_alg (s : sites₃ → Fin 2) (θ : ℝ) :
    swap13 * (byprodOut₃ s * rzzz θ * swap13) = byprod₃ s * rzzz θ := by
  have h1 : swap13 * byprodOut₃ s = byprod₃ s * swap13 := by
    calc swap13 * byprodOut₃ s = swap13 * (byprodOut₃ s * swap13) * swap13 := by
          rw [Matrix.mul_assoc swap13, Matrix.mul_assoc (byprodOut₃ s), swap13_mul_self, Matrix.mul_one]
      _ = swap13 * (swap13 * byprod₃ s) * swap13 := by rw [swap13_byprod₃]
      _ = byprod₃ s * swap13 := by rw [← Matrix.mul_assoc, swap13_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc (byprod₃ s), swap13_rzzz,
    Matrix.mul_assoc, Matrix.mul_assoc, swap13_mul_self, Matrix.mul_one]

/-! ## The `R_zzz` pattern on the plane -/

/-- The sites of item ZZPATTERN's `R_zzz` pattern (Fig. S1(b)) moved by `(dc, dr)`. -/
abbrev zzzSites (dc dr : ℤ) : Finset (Site 2) :=
  sites₃.map ⟨planeMap false dc dr, planeMap_injective _ _ _⟩

/-- Its gate cluster. -/
def zzzGate (dc dr : ℤ) : GateCluster (zzzSites dc dr) 3 :=
  mapGC (planeIso false dc dr sites₃).e g₃

/-- Its gate cluster with the outputs listed so that each qubit keeps its wire: the qubit entering on
row `1` leaves on row `5` and conversely. -/
def zzzGateS (dc dr : ℤ) : GateCluster (zzzSites dc dr) 3 :=
  ⟨(zzzGate dc dr).inp, (Equiv.swap (0 : Fin 3) 2).toEmbedding.trans (zzzGate dc dr).out,
    fun i j h => (zzzGate dc dr).disj i ((Equiv.swap (0 : Fin 3) 2) j) h⟩

/-- The sites of the moved `R_zzz` pattern measured along `x̂`: all but the centre and the outputs. -/
def zzzX (dc dr : ℤ) : Finset (Site 2) :=
  (sites₃.filter fun p => p ≠ sq 3 3 ∧ p 0 ≠ 7).map ⟨planeMap false dc dr, planeMap_injective _ _ _⟩

lemma planeMap_sq' (dc dr c r : ℤ) : planeMap false dc dr (sq c r) = sq (c + dc) (r + dr) := by
  funext i
  fin_cases i <;> simp [planeMap, pos, ZZPATTERN.sq]

lemma CM₃_x (a : sites₃) (ha : a ∈ g₃.CM) (hc : a ≠ center₃) :
    (a : Site 2) ∈ sites₃.filter fun p => p ≠ sq 3 3 ∧ p 0 ≠ 7 := by
  revert a
  decide +kernel

/-- **The moved `R_zzz` pattern** (item ZZPATTERN's `RzzzGate`): with the centre at `angle₃ θ`, the other
body qubits along `x̂`, it realizes `U'_Σ R_zzz(θ) U_swap^{(1,2,3)}`. -/
theorem zzz_realizes (dc dr : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (θ : ℝ)
    (hc : R (planeMap false dc dr center₃) = xyDir (angle₃ θ fun a => S (planeMap false dc dr a)))
    (hx : ∀ p ∈ zzzX dc dr, R p = xDir) :
    CLUSTER2DUNIV.Realizes (zzzSites dc dr) (zzzGate dc dr) (fun a => R a) (fun a => S a)
      (byprodOut₃ (fun a => S (planeMap false dc dr a)) * rzzz θ * swap13) := by
  have hG := (ZZPATTERN.rzzzGate) θ (fun a => S (planeMap false dc dr a))
  have hG' : CLUSTER2DUNIV.Realizes sites₃ g₃ (fun a => R (planeMap false dc dr a))
      (fun a => S (planeMap false dc dr a))
      (byprodOut₃ (fun a => S (planeMap false dc dr a)) * rzzz θ * swap13) := by
    refine realizes_congr_r (fun a ha => ?_) hG.2
    by_cases h : a = center₃
    · subst h
      rw [dir₃, ite_eq_left rfl]
      exact hc.symm
    · rw [dir₃, ite_eq_right h]
      exact (hx _ (Finset.mem_map_of_mem _ (CM₃_x a ha h))).symm
  exact realizes_transport (planeIso false dc dr sites₃) (planeMap false dc dr) (fun _ => rfl) R S hG'

lemma zzzGateS_io (dc dr : ℤ) :
    (fun i => ((zzzGateS dc dr).inp i : Site 2)) =
        ![sq (1 + dc) (1 + dr), sq (1 + dc) (3 + dr), sq (1 + dc) (5 + dr)] ∧
      (fun i => ((zzzGateS dc dr).out i : Site 2)) =
        ![sq (7 + dc) (5 + dr), sq (7 + dc) (3 + dr), sq (7 + dc) (1 + dr)] := by
  constructor <;> funext i <;> fin_cases i
  · exact planeMap_sq' dc dr 1 1
  · exact planeMap_sq' dc dr 1 3
  · exact planeMap_sq' dc dr 1 5
  · exact planeMap_sq' dc dr 7 5
  · exact planeMap_sq' dc dr 7 3
  · exact planeMap_sq' dc dr 7 1

/-- **The `R_zzz` pattern in frame form** (moved by `(dc, dr)`, outputs on their wires): entered with
`Z^a X^b` on its three wires, its centre at `−(−1)^{f + b_1 + b_2 + b_3} φ`, `f` the outcome sum of (S24), it
realizes `Z^{e+a} X^{f'+b} R_zzz(φ) (Z^a X^b)†` with `(e, f')` the exponents of (S23). -/
theorem zzzF (dc dr : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (φ : ℝ)
    (a b : Fin 3 → Fin 2)
    (hc : R (sq (3 + dc) (3 + dr)) = xyDir (-(psign (S (sq (2 + dc) (1 + dr)) + S (sq (2 + dc) (3 + dr)) +
      S (sq (2 + dc) (5 + dr)) + S (sq (4 + dc) (1 + dr)) + S (sq (4 + dc) (5 + dr)) +
      S (sq (5 + dc) (2 + dr)) + S (sq (5 + dc) (4 + dr)) + (b 0 + b 1 + b 2)) * φ)))
    (hx : ∀ p ∈ zzzX dc dr, R p = xDir) :
    ∃ P : OPat (Site 2) 3, OSpec P (zzzSites dc dr) (latEdges (zzzSites dc dr))
        ![sq (1 + dc) (1 + dr), sq (1 + dc) (3 + dr), sq (1 + dc) (5 + dr)]
        ![sq (7 + dc) (5 + dr), sq (7 + dc) (3 + dr), sq (7 + dc) (1 + dr)] ∧
      P.Realizes R S (zxProd
        (fun i => ![e31 fun x => S (planeMap false dc dr x), e32 fun x => S (planeMap false dc dr x),
          e33 fun x => S (planeMap false dc dr x)] i + a i)
        (fun i => ![f31 fun x => S (planeMap false dc dr x), f32 fun x => S (planeMap false dc dr x),
          f33 fun x => S (planeMap false dc dr x)] i + b i) * rzzz φ * (zxProd a b)ᴴ) := by
  set s' : sites₃ → Fin 2 := fun x => S (planeMap false dc dr x)
  have hs : ∀ (c r : ℤ) (h : sq c r ∈ sites₃), s' (q3 c r h) = S (sq (c + dc) (r + dr)) := fun c r h => by
    show S (planeMap false dc dr (sq c r)) = _
    rw [planeMap_sq']
  have hθ : angle₃ ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * φ) s' = -(psign (S (sq (2 + dc) (1 + dr)) +
      S (sq (2 + dc) (3 + dr)) + S (sq (2 + dc) (5 + dr)) + S (sq (4 + dc) (1 + dr)) +
      S (sq (4 + dc) (5 + dr)) + S (sq (5 + dc) (2 + dr)) + S (sq (5 + dc) (4 + dr)) +
      (b 0 + b 1 + b 2)) * φ) := by
    rw [angle₃, hs, hs, hs, hs, hs, hs, hs, Fin.prod_univ_three, psign_add _ (b 0 + b 1 + b 2),
      psign_add (b 0 + b 1) (b 2), psign_add (b 0) (b 1)]
    simp only [psign]
    ring
  have hcen : planeMap false dc dr center₃ = sq (3 + dc) (3 + dr) := planeMap_sq' dc dr 3 3
  have hR := zzz_realizes dc dr R S _ (by rw [hcen, hc]; exact congrArg xyDir hθ.symm) hx
  have hRS := realizes_swap13Out (g := zzzGate dc dr) (g' := zzzGateS dc dr) (fun _ => rfl) (fun _ => rfl) hR
  rw [zzz_alg] at hRS
  have hI : ∀ x ∈ (zzzGateS dc dr).CI, R (x : Site 2) = xDir := by
    intro x hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx'
    fin_cases i
    · exact hx _ (Finset.mem_map_of_mem _ (by decide : sq 1 1 ∈ sites₃.filter fun p => p ≠ sq 3 3 ∧ p 0 ≠ 7))
    · exact hx _ (Finset.mem_map_of_mem _ (by decide : sq 1 3 ∈ sites₃.filter fun p => p ≠ sq 3 3 ∧ p 0 ≠ 7))
    · exact hx _ (Finset.mem_map_of_mem _ (by decide : sq 1 5 ∈ sites₃.filter fun p => p ≠ sq 3 3 ∧ p 0 ≠ 7))
  obtain ⟨P, ⟨hC, hE, hi, ho⟩, hRP⟩ := piece (zzzGateS dc dr) R S _ hI hRS
  obtain ⟨c, hc0, hfr⟩ := zrot_frame (str3 (0 : Fin 3) 1 2 3 3 3) str3_012
    ![e31 s', e32 s', e33 s'] ![f31 s', f32 s', f33 s'] a b φ
  obtain ⟨hio, hoo⟩ := zzzGateS_io dc dr
  refine ⟨P, ⟨hC, hE, fun i => by rw [hi]; exact congrFun hio i,
    fun i => by rw [ho]; exact congrFun hoo i⟩, realizes_of_smul hc0 ?_⟩
  have hb : byprod₃ s' = zxProd ![e31 s', e32 s', e33 s'] ![f31 s', f32 s', f33 s'] := rfl
  rw [hb, rzzz, hfr] at hRP
  exact hRP

/-! ## The `R_zz` pattern on the plane -/

/-- The sites of item ZZPATTERN's `R_zz` pattern (Fig. S1(a)) moved by `(dc, dr)`. -/
abbrev zzSites (dc dr : ℤ) : Finset (Site 2) :=
  sites₂.map ⟨planeMap false dc dr, planeMap_injective _ _ _⟩

/-- Its gate cluster. -/
def zzGate (dc dr : ℤ) : GateCluster (zzSites dc dr) 2 :=
  mapGC (planeIso false dc dr sites₂).e g₂

/-- Its gate cluster with the outputs listed so that each qubit keeps its wire. -/
def zzGateS (dc dr : ℤ) : GateCluster (zzSites dc dr) 2 :=
  ⟨(zzGate dc dr).inp, (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (zzGate dc dr).out,
    fun i j h => (zzGate dc dr).disj i ((Equiv.swap (0 : Fin 2) 1) j) h⟩

/-- The sites of the moved `R_zz` pattern measured along `x̂`: all but the centre and the outputs. -/
def zzX (dc dr : ℤ) : Finset (Site 2) :=
  (sites₂.filter fun p => p ≠ sq 2 2 ∧ p 0 ≠ 5).map ⟨planeMap false dc dr, planeMap_injective _ _ _⟩

lemma CM₂_x (a : sites₂) (ha : a ∈ g₂.CM) (hc : a ≠ center₂) :
    (a : Site 2) ∈ sites₂.filter fun p => p ≠ sq 2 2 ∧ p 0 ≠ 5 := by
  revert a
  decide +kernel

/-- **The moved `R_zz` pattern** (item ZZPATTERN's `RzzGate`). -/
theorem zz_realizes (dc dr : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (θ : ℝ)
    (hc : R (planeMap false dc dr center₂) = xyDir (angle₂ θ fun a => S (planeMap false dc dr a)))
    (hx : ∀ p ∈ zzX dc dr, R p = xDir) :
    CLUSTER2DUNIV.Realizes (zzSites dc dr) (zzGate dc dr) (fun a => R a) (fun a => S a)
      (byprodOut₂ (fun a => S (planeMap false dc dr a)) * rzz θ * swapMat) := by
  have hG := (ZZPATTERN.rzzGate) θ (fun a => S (planeMap false dc dr a))
  have hG' : CLUSTER2DUNIV.Realizes sites₂ g₂ (fun a => R (planeMap false dc dr a))
      (fun a => S (planeMap false dc dr a))
      (byprodOut₂ (fun a => S (planeMap false dc dr a)) * rzz θ * swapMat) := by
    refine realizes_congr_r (fun a ha => ?_) hG.2
    by_cases h : a = center₂
    · subst h
      rw [dir₂, ite_eq_left rfl]
      exact hc.symm
    · rw [dir₂, ite_eq_right h]
      exact (hx _ (Finset.mem_map_of_mem _ (CM₂_x a ha h))).symm
  exact realizes_transport (planeIso false dc dr sites₂) (planeMap false dc dr) (fun _ => rfl) R S hG'

lemma zzGateS_io (dc dr : ℤ) :
    (fun i => ((zzGateS dc dr).inp i : Site 2)) = ![sq (1 + dc) (1 + dr), sq (1 + dc) (3 + dr)] ∧
      (fun i => ((zzGateS dc dr).out i : Site 2)) = ![sq (5 + dc) (3 + dr), sq (5 + dc) (1 + dr)] := by
  constructor <;> funext i <;> fin_cases i
  · exact planeMap_sq' dc dr 1 1
  · exact planeMap_sq' dc dr 1 3
  · exact planeMap_sq' dc dr 5 3
  · exact planeMap_sq' dc dr 5 1

lemma byprodOut₂_swap (s : sites₂ → Fin 2) (θ : ℝ) :
    swapMat * (byprodOut₂ s * rzz θ * swapMat) = byprod₂ s * rzz θ := by
  rw [byprodOut₂_eq, swap_gad]
  rfl

/-- **The `R_zz` pattern in frame form** (moved by `(dc, dr)`, outputs on their wires): entered with
`Z^a X^b` on its two wires, its centre at `−(−1)^{g + b_1 + b_2} θ`, `g` the outcome sum of (S15), it realizes
`Z^{e+a} X^{f+b} R_zz(θ) (Z^a X^b)†` with `(e, f)` the exponents of (S14). -/
theorem zzF (dc dr : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (θ : ℝ)
    (a b : Fin 2 → Fin 2)
    (hc : R (sq (2 + dc) (2 + dr)) = xyDir (-(psign (S (sq (2 + dc) (1 + dr)) + S (sq (2 + dc) (3 + dr)) +
      S (sq (3 + dc) (2 + dr)) + (b 0 + b 1)) * θ)))
    (hx : ∀ p ∈ zzX dc dr, R p = xDir) :
    ∃ P : OPat (Site 2) 2, OSpec P (zzSites dc dr) (latEdges (zzSites dc dr))
        ![sq (1 + dc) (1 + dr), sq (1 + dc) (3 + dr)] ![sq (5 + dc) (3 + dr), sq (5 + dc) (1 + dr)] ∧
      P.Realizes R S (zxProd
        (fun i => ![S (sq (1 + dc) (1 + dr)) + S (sq (2 + dc) (2 + dr)) + S (sq (3 + dc) (3 + dr)),
          S (sq (1 + dc) (3 + dr)) + S (sq (2 + dc) (2 + dr)) + S (sq (3 + dc) (1 + dr))] i + a i)
        (fun i => ![S (sq (2 + dc) (1 + dr)) + S (sq (3 + dc) (2 + dr)) + S (sq (4 + dc) (3 + dr)),
          S (sq (2 + dc) (3 + dr)) + S (sq (3 + dc) (2 + dr)) + S (sq (4 + dc) (1 + dr))] i + b i) *
        rzz θ * (zxProd a b)ᴴ) := by
  set s' : sites₂ → Fin 2 := fun x => S (planeMap false dc dr x)
  have hs : ∀ (c r : ℤ) (h : sq c r ∈ sites₂), s' (q2 c r h) = S (sq (c + dc) (r + dr)) := fun c r h => by
    show S (planeMap false dc dr (sq c r)) = _
    rw [planeMap_sq']
  have hθ : angle₂ ((∏ i, (-1 : ℝ) ^ (b i : ℕ)) * θ) s' = -(psign (S (sq (2 + dc) (1 + dr)) +
      S (sq (2 + dc) (3 + dr)) + S (sq (3 + dc) (2 + dr)) + (b 0 + b 1)) * θ) := by
    rw [angle₂, hs, hs, hs, Fin.prod_univ_two, psign_add _ (b 0 + b 1), psign_add (b 0) (b 1)]
    simp only [psign]
    ring
  have hcen : planeMap false dc dr center₂ = sq (2 + dc) (2 + dr) := planeMap_sq' dc dr 2 2
  have hR := zz_realizes dc dr R S _ (by rw [hcen, hc]; exact congrArg xyDir hθ.symm) hx
  have hRS := realizes_swapOut (g := zzGate dc dr) (g' := zzGateS dc dr) (fun _ => rfl) rfl rfl hR
  rw [byprodOut₂_swap] at hRS
  have hI : ∀ x ∈ (zzGateS dc dr).CI, R (x : Site 2) = xDir := by
    intro x hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx'
    fin_cases i
    · exact hx _ (Finset.mem_map_of_mem _ (by decide : sq 1 1 ∈ sites₂.filter fun p => p ≠ sq 2 2 ∧ p 0 ≠ 5))
    · exact hx _ (Finset.mem_map_of_mem _ (by decide : sq 1 3 ∈ sites₂.filter fun p => p ≠ sq 2 2 ∧ p 0 ≠ 5))
  obtain ⟨P, ⟨hC, hE, hi, ho⟩, hRP⟩ := piece (zzGateS dc dr) R S _ hI hRS
  obtain ⟨c, hc0, hfr⟩ := zrot_frame (str2 (0 : Fin 2) 1 3 3) (by decide)
    ![s' (q2 1 1) + s' (q2 2 2) + s' (q2 3 3), s' (q2 1 3) + s' (q2 2 2) + s' (q2 3 1)]
    ![s' (q2 2 1) + s' (q2 3 2) + s' (q2 4 3), s' (q2 2 3) + s' (q2 3 2) + s' (q2 4 1)] a b θ
  obtain ⟨hio, hoo⟩ := zzGateS_io dc dr
  refine ⟨P, ⟨hC, hE, fun i => by rw [hi]; exact congrFun hio i,
    fun i => by rw [ho]; exact congrFun hoo i⟩, realizes_of_smul hc0 ?_⟩
  have hb : byprod₂ s' = zxProd ![s' (q2 1 1) + s' (q2 2 2) + s' (q2 3 3), s' (q2 1 3) + s' (q2 2 2) +
      s' (q2 3 1)] ![s' (q2 2 1) + s' (q2 3 2) + s' (q2 4 3), s' (q2 2 3) + s' (q2 3 2) + s' (q2 4 1)] := rfl
  rw [hb, rzz, hfr] at hRP
  simp only [hs] at hRP
  exact hRP

end

end QCertBench.HUBBARDMBQC
