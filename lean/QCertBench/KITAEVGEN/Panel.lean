import QCertBench.KITAEVGEN.Frames

/-!
# KITAEVGEN: the panels of Figs. S3(a) and S4 on `ℤ²`

Each panel is a pattern on two logical qubits (the paper's qubits `j`, `j + 1`), glued (item
KITAEVCHAIN's `Gluing`, through `glue_spec`) from the gate simulations it is made of, each a lattice
piece (item KITAEVCHAIN's `LatticePiece`):
* RBB03's Euler legs (item KITAEVMBQC's `leg_realizes`, item ZZPATTERN's `EulerLeg`);
* item ZZPATTERN's `R_zz` pattern on columns 5–9 (item KITAEVMBQC's `gad_realizes`), its outputs listed
  so that each qubit keeps its wire (`gadGateS`).
`core_realizes` is Fig. S4(b): the first leg of qubit `j + 1`, the `R_zz` pattern, the second leg of qubit
`j`. Fig. S4(a) adds qubit 1's first leg before it (`head_realizes`), Fig. S4(c) qubit `N`'s second leg
after it (`tail_realizes`). Each leg uses the Euler angles adapted to the byproduct before it, and the
`R_zz` pattern the angle adapted to the `X` exponents before it; the operator is pushed into the form
`P_out G P_in†` with Pauli frames `P` (the computation behind (S37)–(S53)).
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir chain5 chainQ gChain)

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## One-wire and two-wire Pauli algebra -/

/-- **A leg after a byproduct**: with the angles adapted to `Z^a X^b`, the leg's byproduct joins it. -/
lemma leg_pz (p q a b : Fin 2) (ξ η ζ : ℝ) :
    pz p q * eulerMat (psign a * ξ) (psign b * η) (psign a * ζ) * pz a b =
      ((-1 : ℂ) ^ ((q : ℕ) * (a : ℕ))) • (pz (p + a) (q + b) * eulerMat ξ η ζ) := by
  rw [Matrix.mul_assoc, euler_pz, ← Matrix.mul_assoc, pz_mul, smul_mul_assoc]

lemma pp_one_left (X Y Z : M2) : pp X 1 * pp Y Z = pp (X * Y) Z := by
  rw [pp_mul, Matrix.one_mul]

lemma pp_one_right (X Y Z : M2) : pp 1 X * pp Y Z = pp Y (X * Z) := by
  rw [pp_mul, Matrix.one_mul]

lemma pp_split (X Y Z : M2) : pp X (Y * Z) = pp X Y * pp 1 Z := by
  rw [pp_mul, Matrix.mul_one]

lemma pp_split_left (X Y Z : M2) : pp (X * Y) Z = pp X Z * pp Y 1 := by
  rw [pp_mul, Matrix.mul_one]

lemma eulerMat_l (φ g : ℝ) : eulerMat αE βE (2 * g * φ + γE) = lMat φ g :=
  rfl

lemma eulerMat_s : eulerMat (-γE) (-βE) (-αE) = sMat :=
  sMat_eq

/-- The `R_zz` pattern's operator with its outputs relabelled (the X of Fig. S4). -/
lemma swap_gad (X Y : M2) (θ : ℝ) : swapMat * (pp X Y * rzz θ * swapMat) = pp Y X * rzz θ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, swap_pp, Matrix.mul_assoc (pp Y X), swap_rzz,
    ← Matrix.mul_assoc, Matrix.mul_assoc, swapMat_mul_self, Matrix.mul_one]

/-! ## The pieces as patterns -/

/-- **A lattice piece** (item KITAEVCHAIN's `LatticePiece`): a gate simulation of item CLUSTER2DUNIV,
its inputs measured along `x̂`, is a pattern with the lattice edges of its sites. -/
lemma piece {C : Finset (Site 2)} {n : ℕ} (g : GateCluster C n) (R : Site 2 → EuclideanSpace ℝ (Fin 3))
    (S : Site 2 → Fin 2) (U : Op n) (hI : ∀ a ∈ g.CI, R (a : Site 2) = xDir)
    (h : CLUSTER2DUNIV.Realizes C g (fun a => R a) (fun a => S a) U) :
    ∃ P : OPat (Site 2) n, OSpec P C (latEdges C) (fun i => g.inp i) (fun i => g.out i) ∧
      P.Realizes R S U :=
  ⟨OPat.ofCluster C g, ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
    (latticePiece 2 n C g _ _ U R S hI (fun _ _ => rfl) (fun _ => rfl)).1 h⟩

lemma legGate_inp (c r : ℤ) : ((legGate c r).inp 0 : Site 2) = sq c r := by
  show rowMap (c - 1) r (chainQ 0) = sq c r
  simpa using rowMap_chainQ c r 0

lemma legGate_out (c r : ℤ) : ((legGate c r).out 0 : Site 2) = sq (c + 4) r := by
  show rowMap (c - 1) r (chainQ 4) = sq (c + 4) r
  simpa using rowMap_chainQ c r 4

/-- **An Euler leg on row `r`, columns `c, …, c + 4`, as a pattern** (item KITAEVMBQC's `leg_realizes`). -/
lemma legPiece (c r : ℤ) (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ η ζ : ℝ)
    (h0 : R (sq c r) = xDir)
    (h1 : R (sq (c + 1) r) = xyDir (-ξ * psign (S (sq c r))))
    (h2 : R (sq (c + 2) r) = xyDir (-η * psign (S (sq (c + 1) r))))
    (h3 : R (sq (c + 3) r) = xyDir (-ζ * psign (S (sq c r) + S (sq (c + 2) r)))) :
    ∃ P : OPat (Site 2) 1, OSpec P (legSites c r) (latEdges (legSites c r)) (fun _ => sq c r)
        (fun _ => sq (c + 4) r) ∧
      P.Realizes R S (op1 (pz (S (sq c r) + S (sq (c + 2) r)) (S (sq (c + 1) r) + S (sq (c + 3) r)) *
        eulerMat ξ η ζ)) := by
  have hI : ∀ a ∈ (legGate c r).CI, R (a : Site 2) = xDir := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    rw [Subsingleton.elim i 0, legGate_inp]
    exact h0
  obtain ⟨P, ⟨hC, hE, hi, ho⟩, hR⟩ := piece (legGate c r) R S _ hI (leg_realizes c r R S ξ η ζ h1 h2 h3)
  exact ⟨P, ⟨hC, hE, fun i => by rw [hi, Subsingleton.elim i 0]; exact legGate_inp c r,
    fun i => by rw [ho, Subsingleton.elim i 0]; exact legGate_out c r⟩, hR⟩

/-- **The `R_zz` pattern with each qubit kept on its wire**: wire 0 enters at `(5,1)` and leaves at
`(9,3)`, wire 1 enters at `(5,3)` and leaves at `(9,1)` (the X of Fig. S4). -/
def gadGateS : GateCluster gadSites 2 :=
  ⟨gadGate.inp, (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans gadGate.out,
    fun i j h => gadGate.disj i ((Equiv.swap (0 : Fin 2) 1) j) h⟩

lemma gadGate_io : (gadGate.inp 0 : Site 2) = sq 5 1 ∧ (gadGate.inp 1 : Site 2) = sq 5 3 ∧
    (gadGate.out 0 : Site 2) = sq 9 1 ∧ (gadGate.out 1 : Site 2) = sq 9 3 := by
  decide

/-- The measured sites of the `R_zz` pattern other than its centre: its inputs and open boxes. -/
def gadX : Finset (Site 2) :=
  {sq 5 1, sq 5 3, sq 6 1, sq 7 1, sq 8 1, sq 6 3, sq 7 3, sq 8 3, sq 7 2}

lemma gadBodyX : ∀ a ∈ g₂.CM, a ≠ center₂ → planeMap false 4 0 a ∈ gadX := by
  decide

/-- **The `R_zz` pattern on columns 5–9 as a pattern** (item KITAEVMBQC's `gad_realizes`, item ZZPATTERN's
`RzzGate`): with the centre at `angle₂ θ`, it realizes `(Z^{g₁} X^{g₁'} ⊗ Z^{g₀} X^{g₀'}) R_zz(θ)` on the
wires kept, with the byproduct exponents of (S37). -/
lemma gadPiece (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (θ : ℝ)
    (hc : R (sq 6 2) = xyDir (angle₂ θ fun a => S (planeMap false 4 0 a)))
    (hx : ∀ p ∈ gadX, R p = xDir) :
    ∃ P : OPat (Site 2) 2, OSpec P gadSites (latEdges gadSites) ![sq 5 1, sq 5 3] ![sq 9 3, sq 9 1] ∧
      P.Realizes R S (pp (pz (S (sq 5 1) + S (sq 6 2) + S (sq 7 3)) (S (sq 6 1) + S (sq 7 2) + S (sq 8 3)))
        (pz (S (sq 5 3) + S (sq 6 2) + S (sq 7 1)) (S (sq 6 3) + S (sq 7 2) + S (sq 8 1))) * rzz θ) := by
  obtain ⟨hi0, hi1, ho0, ho1⟩ := gadGate_io
  have hG := gad_realizes R S θ (by rw [gadCenter]; exact hc)
    (fun a ha hne => hx _ (gadBodyX a ha hne))
  have hS := realizes_swapOut (g := gadGate) (g' := gadGateS) (fun _ => rfl) rfl rfl hG
  have hin : ∀ i, ((gadGate.inp i : gadSites) : Site 2) ∈ gadX := by
    decide
  have hI : ∀ a ∈ gadGateS.CI, R (a : Site 2) = xDir := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    exact hx _ (hin i)
  obtain ⟨P, ⟨hC, hE, hi, ho⟩, hR⟩ := piece gadGateS R S _ hI hS
  refine ⟨P, ⟨hC, hE, fun i => ?_, fun i => ?_⟩, realizes_congr ?_ hR⟩
  · rw [hi]
    fin_cases i
    · exact hi0
    · exact hi1
  · rw [ho]
    fin_cases i
    · exact ho1
    · exact ho0
  · have hs : ∀ (c r : ℤ) (h : sq c r ∈ sites₂), S (planeMap false 4 0 (q2 c r h)) = S (sq (c + 4) r) :=
      fun c r h => s_planeMap S c r h
    rw [byprodOut₂_eq, swap_gad]
    simp only [hs]
    norm_num

/-! ## Idle wires -/

/-- Two distinct sites as the qubits of two idle wires. -/
def w2 (p q : Site 2) (h : p ≠ q) : Fin 2 ↪ Site 2 :=
  ⟨![p, q], fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h |
    exact absurd hij.symm h⟩

lemma idleSpec (p q : Site 2) (h : p ≠ q) :
    OSpec (OPat.idle (w2 p q h)) {p, q} ∅ ![p, q] ![p, q] := by
  refine ⟨?_, rfl, fun i => ?_, fun i => ?_⟩
  · ext a
    simp only [OPat.idle, Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two, w2,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rfl
  · rfl

/-! ## Fig. S4(b) -/

/-- **Fig. S4(b)'s gate on its two wires**: `R_y(π/2)` on qubit `j` after `R_zz(−2φ)` after `L` on qubit `j + 1`. -/
def Gcore (φ g : ℝ) : Op 2 :=
  pp sMat 1 * rzz (-2 * φ) * pp 1 (lMat φ g)

/-- The measured sites of Fig. S4(b) along `x̂`: its inputs, the open boxes, and the inputs of the
`R_zz` pattern and of the second leg. -/
def coreX : Finset (Site 2) :=
  {sq 1 3, sq 5 1, sq 5 3, sq 6 1, sq 7 1, sq 8 1, sq 6 3, sq 7 3, sq 8 3, sq 7 2, sq 9 3}

lemma n15 : (1 : ℤ) + 4 = 5 := by norm_num
lemma n913 : (9 : ℤ) + 4 = 13 := by norm_num

lemma angle₂_S (S : Site 2 → Fin 2) (θ : ℝ) :
    angle₂ θ (fun a => S (planeMap false 4 0 a)) = -(psign (S (sq 6 1) + S (sq 6 3) + S (sq 7 2)) * θ) := by
  have hs : ∀ (c r : ℤ) (h : sq c r ∈ sites₂), S (planeMap false 4 0 (q2 c r h)) = S (sq (c + 4) r) :=
    fun c r h => s_planeMap S c r h
  simp only [angle₂, hs, psign]
  norm_num

lemma frame_inv {U V : Op 2} {c : ℂ} (A B a b : Fin 2) (h : U * pp (pz A B) (pz a b) = c • V) :
    U = c • (V * (pp (pz A B) (pz a b))ᴴ) := by
  have hu : pp (pz A B) (pz a b) * (pp (pz A B) (pz a b))ᴴ = 1 := by
    rw [pp_conjTranspose, pp_mul, pz_mul_conjTranspose, pz_mul_conjTranspose, pp_one]
  rw [← Matrix.mul_one U, ← hu, ← Matrix.mul_assoc, h, smul_mul_assoc]

/-- **The byproduct push through Fig. S4(b)**: the first leg of the lower wire adapted to `Z^a X^b`, the
`R_zz` pattern's angle adapted to the `X` exponents before it, the second leg of the upper wire adapted
to the byproduct after the `R_zz` pattern. -/
lemma core_alg (φ g : ℝ) (A B a b p q G1z G1x G0z G0x r t : Fin 2) :
    ∃ c : ℂ, c ≠ 0 ∧
      pp (pz r t * eulerMat (psign (G1z + A) * -γE) (psign (G1x + B) * -βE) (psign (G1z + A) * -αE)) 1 *
        (pp (pz G1z G1x) (pz G0z G0x) * rzz (psign (B + (q + b)) * (-2 * φ)) *
          (pp 1 (pz p q * eulerMat (psign a * αE) (psign b * βE) (psign a * (2 * g * φ + γE))) * 1)) =
      c • (pp (pz (r + (G1z + A)) (t + (G1x + B))) (pz (G0z + (p + a)) (G0x + (q + b))) * Gcore φ g *
        (pp (pz A B) (pz a b))ᴴ) := by
  set c1 : ℂ := (-1 : ℂ) ^ ((q : ℕ) * (a : ℕ))
  set c2 : ℂ := (-1 : ℂ) ^ ((G1x : ℕ) * (A : ℕ)) * (-1 : ℂ) ^ ((G0x : ℕ) * ((p + a : Fin 2) : ℕ))
  set c3 : ℂ := (-1 : ℂ) ^ ((t : ℕ) * ((G1z + A : Fin 2) : ℕ))
  have hc : c1 * c2 * c3 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) ?_ <;> exact pow_ne_zero _ (by norm_num)
  refine ⟨c1 * c2 * c3, hc, frame_inv A B a b ?_⟩
  have h1 : pp 1 (pz p q * eulerMat (psign a * αE) (psign b * βE) (psign a * (2 * g * φ + γE))) *
      pp (pz A B) (pz a b) = c1 • (pp (pz A B) (pz (p + a) (q + b)) * pp 1 (lMat φ g)) := by
    rw [pp_one_right, leg_pz, pp_smul_right, eulerMat_l, pp_split]
  have h2 : rzz (psign (B + (q + b)) * (-2 * φ)) * pp (pz A B) (pz (p + a) (q + b)) =
      pp (pz A B) (pz (p + a) (q + b)) * rzz (-2 * φ) := by
    rw [rzz_pp, ← mul_assoc, psign_mul_self, one_mul]
  have h3 : ∀ T : Op 2, pp (pz G1z G1x) (pz G0z G0x) * (pp (pz A B) (pz (p + a) (q + b)) * T) =
      c2 • (pp (pz (G1z + A) (G1x + B)) (pz (G0z + (p + a)) (G0x + (q + b))) * T) := fun T => by
    rw [← Matrix.mul_assoc, pp_mul, pz_mul, pz_mul, pp_smul_left, pp_smul_right, smul_smul,
      smul_mul_assoc]
  have h4 : ∀ T : Op 2, pp (pz r t * eulerMat (psign (G1z + A) * -γE) (psign (G1x + B) * -βE)
      (psign (G1z + A) * -αE)) 1 * (pp (pz (G1z + A) (G1x + B)) (pz (G0z + (p + a)) (G0x + (q + b))) * T) =
      c3 • (pp (pz (r + (G1z + A)) (t + (G1x + B))) (pz (G0z + (p + a)) (G0x + (q + b))) *
        (pp sMat 1 * T)) := fun T => by
    rw [← Matrix.mul_assoc, pp_one_left, leg_pz, pp_smul_left, eulerMat_s, pp_split_left, smul_mul_assoc,
      Matrix.mul_assoc]
  rw [Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (rzz _), h2,
    Matrix.mul_assoc, h3, Matrix.mul_smul, h4, smul_smul, smul_smul, Gcore]
  simp only [Matrix.mul_assoc]

lemma coreC : (({sq 5 1, sq 1 3} ∪ legSites 1 3) ∪ gadSites) ∪ legSites 9 3 = coreSites := by
  decide

set_option maxRecDepth 20000 in
lemma coreE : ((∅ ∪ latEdges (legSites 1 3)) ∪ latEdges gadSites) ∪ latEdges (legSites 9 3) =
    latEdges coreSites := by
  decide

/-! ## Finite facts of the gluings -/

section Facts

lemma c1_io : ∀ i : Fin 1, (![sq 5 1, sq 1 3] : Fin 2 → Site 2) (PAULI.wire 1 i) = sq 1 3 := by decide
lemma c1_ov : ∀ a ∈ ({sq 5 1, sq 1 3} : Finset (Site 2)), a ∈ legSites 1 3 →
    ∃ i : Fin 1, (fun _ => sq 1 3) i = a := by decide
lemma c1_be : ∀ i i' : Fin 1, s((fun _ : Fin 1 => sq 1 3) i, (fun _ : Fin 1 => sq 1 3) i') ∉
    latEdges (legSites 1 3) := by decide
lemma c1_o1 : ∀ i : Fin 1, (![sq 5 1, sq 5 3] : Fin 2 → Site 2) (PAULI.wire 1 i) = sq 5 3 := by decide
lemma c1_o2 : ∀ j : Fin 2, (¬ ∃ i, PAULI.wire 1 i = j) →
    (![sq 5 1, sq 5 3] : Fin 2 → Site 2) j = ![sq 5 1, sq 1 3] j := by decide
lemma c2_ov : ∀ a ∈ ({sq 5 1, sq 1 3} : Finset (Site 2)) ∪ legSites 1 3, a ∈ gadSites →
    ∃ i, (![sq 5 1, sq 5 3] : Fin 2 → Site 2) i = a := by decide
lemma c2_be : ∀ i i' : Fin 2, s((![sq 5 1, sq 5 3] : Fin 2 → Site 2) i, ![sq 5 1, sq 5 3] i') ∉
    latEdges gadSites := by decide
lemma c3_io : ∀ i : Fin 1, (![sq 9 3, sq 9 1] : Fin 2 → Site 2) (PAULI.wire 0 i) = sq 9 3 := by decide
lemma c3_ov : ∀ a ∈ (({sq 5 1, sq 1 3} : Finset (Site 2)) ∪ legSites 1 3) ∪ gadSites, a ∈ legSites 9 3 →
    ∃ i : Fin 1, (fun _ => sq 9 3) i = a := by decide
lemma c3_be : ∀ i i' : Fin 1, s((fun _ : Fin 1 => sq 9 3) i, (fun _ : Fin 1 => sq 9 3) i') ∉
    latEdges (legSites 9 3) := by decide
lemma c3_o1 : ∀ i : Fin 1, (![sq 13 3, sq 9 1] : Fin 2 → Site 2) (PAULI.wire 0 i) = sq 13 3 := by decide
lemma c3_o2 : ∀ j : Fin 2, (¬ ∃ i, PAULI.wire 0 i = j) →
    (![sq 13 3, sq 9 1] : Fin 2 → Site 2) j = ![sq 9 3, sq 9 1] j := by decide

lemma h1_io : ∀ i : Fin 1, (![sq 1 1, sq 1 3] : Fin 2 → Site 2) (PAULI.wire 0 i) = sq 1 1 := by decide
lemma h1_ov : ∀ a ∈ ({sq 1 1, sq 1 3} : Finset (Site 2)), a ∈ legSites 1 1 →
    ∃ i : Fin 1, (fun _ => sq 1 1) i = a := by decide
lemma h1_be : ∀ i i' : Fin 1, s((fun _ : Fin 1 => sq 1 1) i, (fun _ : Fin 1 => sq 1 1) i') ∉
    latEdges (legSites 1 1) := by decide
lemma h1_o1 : ∀ i : Fin 1, (![sq 5 1, sq 1 3] : Fin 2 → Site 2) (PAULI.wire 0 i) = sq 5 1 := by decide
lemma h1_o2 : ∀ j : Fin 2, (¬ ∃ i, PAULI.wire 0 i = j) →
    (![sq 5 1, sq 1 3] : Fin 2 → Site 2) j = ![sq 1 1, sq 1 3] j := by decide
lemma h2_ov : ∀ a ∈ ({sq 1 1, sq 1 3} : Finset (Site 2)) ∪ legSites 1 1, a ∈ coreSites →
    ∃ i, (![sq 5 1, sq 1 3] : Fin 2 → Site 2) i = a := by decide
lemma h2_be : ∀ i i' : Fin 2, s((![sq 5 1, sq 1 3] : Fin 2 → Site 2) i, ![sq 5 1, sq 1 3] i') ∉
    latEdges coreSites := by decide
lemma headC : (({sq 1 1, sq 1 3} : Finset (Site 2)) ∪ legSites 1 1) ∪ coreSites = coreSites ∪ headSites := by
  decide

lemma t_be : ∀ i i' : Fin 1, s((fun _ : Fin 1 => sq 9 1) i, (fun _ : Fin 1 => sq 9 1) i') ∉
    latEdges (legSites 9 1) := by decide
lemma t_o1 : ∀ i : Fin 1, (![sq 13 3, sq 13 1] : Fin 2 → Site 2) (PAULI.wire 1 i) = sq 13 1 := by decide
lemma t_o2 : ∀ j : Fin 2, (¬ ∃ i, PAULI.wire 1 i = j) →
    (![sq 13 3, sq 13 1] : Fin 2 → Site 2) j = ![sq 13 3, sq 9 1] j := by decide

end Facts

/-- **Fig. S4(b) as a pattern**
 (`V_g^{(j)}`): qubit `j` (PAULI.wire 0) enters at `(5,1)`, qubit `j + 1` (PAULI.wire 1) at
`(1,3)`; with the incoming frame `Z^A X^B ⊗ Z^a X^b` and the angles adapted to it, the panel realizes
`P_out (R_y(π/2) ⊗ 1) R_zz(−2φ) (1 ⊗ L) P_in†`. -/
theorem core_realizes (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (φ g : ℝ)
    (A B a b : Fin 2) (hx : ∀ p ∈ coreX, R p = xDir)
    (h23 : R (sq 2 3) = xyDir (psign (S (sq 1 3) + a) * (-αE)))
    (h33 : R (sq 3 3) = xyDir (psign (S (sq 2 3) + b) * (-βE)))
    (h43 : R (sq 4 3) = xyDir (-(psign (S (sq 1 3) + a + S (sq 3 3)) * (2 * g * φ + γE))))
    (h62 : R (sq 6 2) = xyDir (2 * psign (B + (S (sq 2 3) + S (sq 4 3) + b) +
      (S (sq 6 1) + S (sq 6 3) + S (sq 7 2))) * φ))
    (h103 : R (sq 10 3) = xyDir (psign (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A + S (sq 9 3)) * γE))
    (h113 : R (sq 11 3) = xyDir (psign (S (sq 6 1) + S (sq 7 2) + S (sq 8 3) + B + S (sq 10 3)) * βE))
    (h123 : R (sq 12 3) = xyDir (psign (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A + S (sq 9 3) +
      S (sq 11 3)) * αE)) :
    ∃ P : OPat (Site 2) 2, OSpec P coreSites (latEdges coreSites) ![sq 5 1, sq 1 3] ![sq 13 3, sq 9 1] ∧
      P.Realizes R S (pp (pz (S (sq 9 3) + S (sq 11 3) + (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A))
            (S (sq 10 3) + S (sq 12 3) + (S (sq 6 1) + S (sq 7 2) + S (sq 8 3) + B)))
          (pz (S (sq 5 3) + S (sq 6 2) + S (sq 7 1) + (S (sq 1 3) + S (sq 3 3) + a))
            (S (sq 6 3) + S (sq 7 2) + S (sq 8 1) + (S (sq 2 3) + S (sq 4 3) + b))) *
        Gcore φ g * (pp (pz A B) (pz a b))ᴴ) := by
  -- the first leg of qubit `j + 1`
  obtain ⟨P1, hP1, hR1⟩ := legPiece 1 3 R S (psign a * αE) (psign b * βE) (psign a * (2 * g * φ + γE))
    (hx _ (by decide))
    (by rw [n12, h23, psign_add]; congr 1; ring)
    (by rw [n13, n12, h33, psign_add]; congr 1; ring)
    (by rw [n14, n13, h43, psign_add, psign_add, psign_add]; congr 1; ring)
  rw [n12, n13, n14] at hR1
  rw [n15] at hP1
  have hne : sq 5 1 ≠ sq 1 3 := by decide
  obtain ⟨Q1, hQ1, hRQ1⟩ := glue_spec (PAULI.wire 1) (idleSpec _ _ hne) hP1 c1_io c1_ov c1_be
    ![sq 5 1, sq 5 3] c1_o1 c1_o2 (idleWires (Site 2) 2 (w2 _ _ hne) R S) hR1
  -- the `R_zz` pattern
  have hsub : gadX ⊆ coreX := by decide
  obtain ⟨P2, hP2, hR2⟩ := gadPiece R S (psign (B + (S (sq 2 3) + S (sq 4 3) + b)) * (-2 * φ))
    (by rw [h62, angle₂_S, psign_add (B + (S (sq 2 3) + S (sq 4 3) + b))]; congr 1; ring)
    (fun p hp => hx p (hsub hp))
  obtain ⟨Q2, hQ2, hRQ2⟩ := glue_spec (Function.Embedding.refl (Fin 2)) hQ1 hP2 (fun _ => rfl) c2_ov
    c2_be ![sq 9 3, sq 9 1] (fun _ => rfl) (fun j hj => absurd ⟨j, rfl⟩ hj) hRQ1 hR2
  -- the second leg of qubit `j`
  obtain ⟨P3, hP3, hR3⟩ := legPiece 9 3 R S
    (psign (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A) * -γE)
    (psign (S (sq 6 1) + S (sq 7 2) + S (sq 8 3) + B) * -βE)
    (psign (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A) * -αE)
    (hx _ (by decide))
    (by rw [n910, h103, psign_add (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A)]; congr 1; ring)
    (by rw [n911, n910, h113, psign_add (S (sq 6 1) + S (sq 7 2) + S (sq 8 3) + B)]; congr 1; ring)
    (by rw [n912, n911, h123, psign_add _ (S (sq 11 3)),
          psign_add (S (sq 5 1) + S (sq 6 2) + S (sq 7 3) + A), psign_add (S (sq 9 3))]; congr 1; ring)
  rw [n910, n911, n912] at hR3
  rw [n913] at hP3
  obtain ⟨Q3, hQ3, hRQ3⟩ := glue_spec (PAULI.wire 0) hQ2 hP3 c3_io c3_ov c3_be
    ![sq 13 3, sq 9 1] c3_o1 c3_o2 hRQ2 hR3
  -- the operator
  obtain ⟨c, hc, halg⟩ := core_alg φ g A B a b (S (sq 1 3) + S (sq 3 3)) (S (sq 2 3) + S (sq 4 3))
    (S (sq 5 1) + S (sq 6 2) + S (sq 7 3)) (S (sq 6 1) + S (sq 7 2) + S (sq 8 3))
    (S (sq 5 3) + S (sq 6 2) + S (sq 7 1)) (S (sq 6 3) + S (sq 7 2) + S (sq 8 1))
    (S (sq 9 3) + S (sq 11 3)) (S (sq 10 3) + S (sq 12 3))
  obtain ⟨hC3, hE3, hi3, ho3⟩ := hQ3
  refine ⟨Q3, ⟨hC3.trans coreC, hE3.trans coreE, hi3, ho3⟩, realizes_of_smul hc (realizes_congr ?_ hRQ3)⟩
  show onWire 0 _ * (embed (Function.Embedding.refl (Fin 2)) _ * (onWire 1 _ * 1)) = _
  rw [embed_refl, onWire_zero, onWire_one]
  exact halg

/-! ## Figs. S4(a), S4(c), S3(a): the extra legs on row 1 -/

set_option maxRecDepth 20000 in
lemma headE : (∅ ∪ latEdges (legSites 1 1)) ∪ latEdges coreSites = latEdges (coreSites ∪ headSites) := by
  decide

/-- **Qubit 1's first leg before a core** (Fig. S4(a)): glued on wire 0, row 1, columns 1–5. -/
theorem head_glue (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ η ζ : ℝ)
    {out : Fin 2 → Site 2} {U : Op 2}
    (hcore : ∃ P : OPat (Site 2) 2, OSpec P coreSites (latEdges coreSites) ![sq 5 1, sq 1 3] out ∧
      P.Realizes R S U)
    (h0 : R (sq 1 1) = xDir)
    (h1 : R (sq 2 1) = xyDir (-ξ * psign (S (sq 1 1))))
    (h2 : R (sq 3 1) = xyDir (-η * psign (S (sq 2 1))))
    (h3 : R (sq 4 1) = xyDir (-ζ * psign (S (sq 1 1) + S (sq 3 1)))) :
    ∃ P : OPat (Site 2) 2, OSpec P (coreSites ∪ headSites) (latEdges (coreSites ∪ headSites))
        ![sq 1 1, sq 1 3] out ∧
      P.Realizes R S (U * pp (pz (S (sq 1 1) + S (sq 3 1)) (S (sq 2 1) + S (sq 4 1)) * eulerMat ξ η ζ) 1) := by
  obtain ⟨Pc, hPc, hRc⟩ := hcore
  obtain ⟨P1, hP1, hR1⟩ := legPiece 1 1 R S ξ η ζ h0 (by rw [n12]; exact h1)
    (by rw [n13, n12]; exact h2) (by rw [n14, n13]; exact h3)
  rw [n12, n13, n14] at hR1
  rw [n15] at hP1
  have hne : sq 1 1 ≠ sq 1 3 := by decide
  obtain ⟨Q1, hQ1, hRQ1⟩ := glue_spec (PAULI.wire 0) (idleSpec _ _ hne) hP1 h1_io h1_ov h1_be
    ![sq 5 1, sq 1 3] h1_o1 h1_o2 (idleWires (Site 2) 2 (w2 _ _ hne) R S) hR1
  obtain ⟨Q2, ⟨hC, hE, hi, ho⟩, hRQ2⟩ := glue_spec (Function.Embedding.refl (Fin 2)) hQ1 hPc
    (fun _ => rfl) h2_ov h2_be out (fun _ => rfl) (fun j hj => absurd ⟨j, rfl⟩ hj) hRQ1 hRc
  refine ⟨Q2, ⟨hC.trans headC, hE.trans headE, hi, ho⟩, realizes_congr ?_ hRQ2⟩
  show embed (Function.Embedding.refl (Fin 2)) U * (onWire 0 _ * 1) = _
  rw [embed_refl, onWire_zero, Matrix.mul_one]

/-- **Qubit `N`'s second leg after a panel** (Fig. S4(c)): glued on wire 1, row 1, columns 9–13. -/
theorem tail_glue (R : Site 2 → EuclideanSpace ℝ (Fin 3)) (S : Site 2 → Fin 2) (ξ η ζ : ℝ)
    {C : Finset (Site 2)} {inp : Fin 2 → Site 2} {U : Op 2}
    (hC : ∀ a ∈ C, a ∈ legSites 9 1 → a = sq 9 1)
    (hP : ∃ P : OPat (Site 2) 2, OSpec P C (latEdges C) inp ![sq 13 3, sq 9 1] ∧ P.Realizes R S U)
    (hE : latEdges C ∪ latEdges (legSites 9 1) = latEdges (C ∪ tailSites))
    (hCC : C ∪ legSites 9 1 = C ∪ tailSites)
    (h0 : R (sq 9 1) = xDir)
    (h1 : R (sq 10 1) = xyDir (-ξ * psign (S (sq 9 1))))
    (h2 : R (sq 11 1) = xyDir (-η * psign (S (sq 10 1))))
    (h3 : R (sq 12 1) = xyDir (-ζ * psign (S (sq 9 1) + S (sq 11 1)))) :
    ∃ P : OPat (Site 2) 2, OSpec P (C ∪ tailSites) (latEdges (C ∪ tailSites)) inp ![sq 13 3, sq 13 1] ∧
      P.Realizes R S (pp 1 (pz (S (sq 9 1) + S (sq 11 1)) (S (sq 10 1) + S (sq 12 1)) * eulerMat ξ η ζ) * U) := by
  obtain ⟨Pc, hPc, hRc⟩ := hP
  obtain ⟨P1, hP1, hR1⟩ := legPiece 9 1 R S ξ η ζ h0 (by rw [n910]; exact h1)
    (by rw [n911, n910]; exact h2) (by rw [n912, n911]; exact h3)
  rw [n910, n911, n912] at hR1
  rw [n913] at hP1
  obtain ⟨Q, ⟨hQC, hQE, hi, ho⟩, hRQ⟩ := glue_spec (PAULI.wire 1) hPc hP1 (fun _ => rfl)
    (fun a ha hb => ⟨0, (hC a ha hb).symm⟩) t_be ![sq 13 3, sq 13 1] t_o1 t_o2 hRc hR1
  refine ⟨Q, ⟨hQC.trans hCC, hQE.trans hE, hi, ho⟩, realizes_congr ?_ hRQ⟩
  show onWire 1 _ * U = _
  rw [onWire_one]

/-- **The extra first leg, algebra**: before a panel whose incoming upper frame is the leg's output. -/
lemma head_alg {U V : Op 2} {c : ℂ} (hc : c ≠ 0) (φ g : ℝ) (p q A0 B0 a b : Fin 2)
    (hU : U = c • (V * (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ)) :
    ∃ c' : ℂ, c' ≠ 0 ∧
      U * pp (pz p q * eulerMat (psign A0 * αE) (psign B0 * βE) (psign A0 * (2 * g * φ + γE))) 1 =
        c' • (V * pp (lMat φ g) 1 * (pp (pz A0 B0) (pz a b))ᴴ) := by
  refine ⟨(-1 : ℂ) ^ ((q : ℕ) * (A0 : ℕ)) * c, mul_ne_zero (pow_ne_zero _ (by norm_num)) hc,
    frame_inv A0 B0 a b ?_⟩
  have hu : (pp (pz (p + A0) (q + B0)) (pz a b))ᴴ * pp (pz (p + A0) (q + B0)) (pz a b) = 1 := by
    rw [pp_conjTranspose, pp_mul, pz_conjTranspose_mul, pz_conjTranspose_mul, pp_one]
  rw [hU, Matrix.mul_assoc, pp_mul, Matrix.one_mul, leg_pz, eulerMat_l, pp_smul_left, Matrix.mul_smul,
    smul_mul_assoc, pp_split_left, ← Matrix.mul_assoc (V * _), Matrix.mul_assoc V, hu, Matrix.mul_one,
    smul_smul]

/-- **The extra second leg, algebra**: after a panel whose outgoing lower frame is the leg's input. -/
lemma tail_alg {U V W : Op 2} {c : ℂ} (hc : c ≠ 0) (X : M2) (p q z x : Fin 2)
    (hU : U = c • (pp X (pz z x) * V * W)) :
    ∃ c' : ℂ, c' ≠ 0 ∧
      pp 1 (pz p q * eulerMat (psign z * -γE) (psign x * -βE) (psign z * -αE)) * U =
        c' • (pp X (pz (p + z) (q + x)) * (pp 1 sMat * V) * W) := by
  refine ⟨c * (-1 : ℂ) ^ ((q : ℕ) * (z : ℕ)), mul_ne_zero hc (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [hU, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pp_one_right, leg_pz, eulerMat_s,
    pp_smul_right, smul_mul_assoc, smul_mul_assoc, smul_smul, pp_split]
  simp only [Matrix.mul_assoc]

end

end QCertBench.KITAEVGEN
