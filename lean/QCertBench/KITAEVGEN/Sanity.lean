import QCertBench.KITAEVGEN.Statement

/-!
# KITAEVGEN: sanity checks

The hypotheses of the claims can hold together for every parameter range, the panels are the drawn
ones of Figs. S3(a) and S4, the shared sites are one qubit, the glued graph has the expected size on
small cases, the sums with no incoming byproduct are the printed (S47)–(S52), and for `N = 2` the
panel, its symbols and its sums are item KITAEVMBQC's Fig. S3(a) and (S39)–(S45).
-/

namespace QCertBench.KITAEVGEN

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

/-! ## The hypotheses hold together, for every parameter range of the source -/

example (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (w μ : ℝ) (hw : 0 < w) (hμ : 0 ≤ μ) :
    2 ≤ N ∧ 1 ≤ M ∧ 0 < w ∧ 0 ≤ μ ∧ (kPat N M hN hM).C = kVerts N M :=
  ⟨hN, hM, hw, hμ, rfl⟩

example : 2 ≤ 2 ∧ 1 ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 0 :=
  ⟨le_rfl, le_rfl, one_pos, le_rfl⟩

/-! ## The panels -/

/-- For `N = 2` the one panel is Fig. S3(a), with its 13 boxes with symbols (item KITAEVMBQC). -/
example : panelSites 2 1 = kSites ∧ panelSymbols 2 1 = kSymbols := by
  decide

/-- Figs. S4(a), (b), (c): 24, 20 and 24 sites, with 10, 7 and 10 boxes with symbols (here `N = 5`). -/
example : (panelSites 5 1).card = 24 ∧ (panelSites 5 2).card = 20 ∧ (panelSites 5 3).card = 20 ∧
    (panelSites 5 4).card = 24 ∧ (panelSymbols 5 1).card = 10 ∧ (panelSymbols 5 2).card = 7 ∧
    (panelSymbols 5 4).card = 10 := by
  decide

/-- Fig. S4(a): row 1, columns 1–9, `(6,2)`, `(7,2)`, row 3, columns 1–13. -/
example : panelSites 3 1 = {sq 1 1, sq 2 1, sq 3 1, sq 4 1, sq 5 1, sq 6 1, sq 7 1, sq 8 1, sq 9 1,
    sq 6 2, sq 7 2, sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3, sq 6 3, sq 7 3, sq 8 3, sq 9 3, sq 10 3,
    sq 11 3, sq 12 3, sq 13 3} := by
  decide

/-- Fig. S4(c): row 1, columns 5–13, `(6,2)`, `(7,2)`, row 3, columns 1–13. -/
example : panelSites 3 2 = {sq 5 1, sq 6 1, sq 7 1, sq 8 1, sq 9 1, sq 10 1, sq 11 1, sq 12 1,
    sq 13 1, sq 6 2, sq 7 2, sq 1 3, sq 2 3, sq 3 3, sq 4 3, sq 5 3, sq 6 3, sq 7 3, sq 8 3, sq 9 3,
    sq 10 3, sq 11 3, sq 12 3, sq 13 3} := by
  decide

/-! ## Shared sites are one qubit -/

/-- Panel `j`'s input `(5,1)` is panel `j − 1`'s output `(9,1)` (`2 ≤ j`). -/
example (N m j : ℕ) (hj : 2 ≤ j) : kPlace N m j (sq 5 1) = kPlace N m (j - 1) (sq 9 1) := by
  rw [kPlace_own N m (j - 1) (sq 9 1) (by decide) (by decide) (by decide)]
  simp [kPlace, hj]

/-- Step `m + 1`'s input of each wire is step `m`'s output of that wire. -/
example (N m k : ℕ) (hN : 2 ≤ N) (hk : k < N) : kInAt N (m + 1) k = kOutAt N m k := by
  rw [kOutAt_eq]
  unfold kInAt
  by_cases h0 : k = 0
  · subst h0
    have h : 0 + 1 < N := by omega
    simp [kPlace, h]
  · by_cases h1 : k + 1 < N
    · simp [kPlace, sq_eq_sq, h0, h1]
    · obtain rfl : N = k + 1 := by omega
      simp [kPlace, sq_eq_sq, h0]

/-! ## The glued graph on small cases -/

/-- `N = 2`, `M = 1`: the 28 sites of Fig. S3(a). -/
example : (kVerts 2 1).card = 28 := by
  decide

/-- `N = 3`, `M = 1`: Figs. S4(a) and S4(c) glued at one qubit, `24 + 24 − 1 = 47 = (18·3 − 10)·1 + 3`
qubits; `25 + 25 = 50` edges. -/
example : (kVerts 3 1).card = 47 := by
  decide

set_option maxRecDepth 20000 in
example : (kEdges 3 1).card = 50 := by
  decide

set_option maxRecDepth 20000 in
/-- `N = 3`, `M = 2`: `47 + 47 − 3 = 91 = (18·3 − 10)·2 + 3` qubits. -/
example : (kVerts 3 2).card = 91 := by
  decide

/-! ## The sums with no incoming byproduct are the printed ones -/

@[simp] lemma zero_z (k : ℕ) : (0 : ExpsN).z k = 0 := rfl

@[simp] lemma zero_x (k : ℕ) : (0 : ExpsN).x k = 0 := rfl

/-- (S48) for `j = 1` and (S50) for `j ≤ N − 2`, with no incoming byproduct. -/
example (N : ℕ) (t tp : Site 2 → Fin 2) (j : ℕ) (hj : j + 2 ≤ N) :
    sUp3 N 1 0 t tp = t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 9 3) ∧
      sLo1 N j 0 t = t (sq 1 3) + t (sq 3 3) + t (sq 5 3) + t (sq 6 2) + t (sq 7 1) := by
  have h : j ≠ N - 1 := by omega
  simp [sUp3, sUpPhi, sUpM1, sLo1, sLo3, sLoPhi, sLoM1, h]

/-- (S47) and (S53) for `2 ≤ j`, with no incoming byproduct: `S_{φ̄_{j,j+1}}^{(j)} = s_{(2,3)} + s_{(4,3)} + s_{(6,1)} +
s_{(6,3)} + s_{(7,2)} + S_{X_j}^{(j−1)}`. -/
example (N j : ℕ) (hj : 2 ≤ j) (t tp : Site 2 → Fin 2) :
    sPhiJ N j 0 t tp = t (sq 2 3) + t (sq 4 3) + t (sq 6 1) + t (sq 6 3) + t (sq 7 2) +
      sXLo N (j - 1) 0 tp := by
  have h : j ≠ 1 := by omega
  simp [sPhiJ, h, hj]

/-- (S53), the substitution of values: `S_{ψ̄_j^3}` and `S_{ψ̄_j^1}` each contain `S_{Z_j}^{(j−1)}` once. -/
example (N j : ℕ) (hj : 2 ≤ j) (e : ExpsN) (t tp : Site 2 → Fin 2) :
    sUp1 N j e t tp = t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 9 3) + sZLo N (j - 1) e tp +
      t (sq 11 3) := by
  have h : j ≠ 1 := by omega
  simp [sUp1, sUp3, sUpPhi, sUpM1, h, hj]

/-! ## `N = 2` is item KITAEVMBQC's step -/

/-- The exponents on the two wires. -/
def toExps (e : ExpsN) : Exps :=
  ⟨fun q => e.z q, fun q => e.x q⟩

/-- For `N = 2`, the sums of the one panel are item KITAEVMBQC's (S39)–(S45) with the incoming byproduct. -/
example (e : ExpsN) (t tp : Site 2 → Fin 2) :
    sUp1 2 1 e t tp = sPsi1 (toExps e) t 0 ∧ sUp2 2 1 e t tp = sPsi2 (toExps e) t 0 ∧
      sLo1 2 1 e t = sPsi1 (toExps e) t 1 ∧ sLo2 2 1 e t = sPsi2 (toExps e) t 1 ∧
      sPhiJ 2 1 e t tp = sPhi12 (toExps e) t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sUp1, sUp3, sUpPhi, sUpM1, sUp2, sUpM2, sLo1, sLo3, sLoPhi, sLoM1, sLo2, sLoM2, sPhiJ,
      sPsi1, sPsi3, sPhi, sPsiM1, sPsi2, sPsiM2, sPhi12, rowA, rowB, toExps]
  abel

/-- For `N = 2`, `(17N − 10)M = 24M` and `(7N − 1)M = 13M`, item KITAEVMBQC's counts. -/
example (M : ℕ) : (17 * 2 - 10) * M = 24 * M ∧ (7 * 2 - 1) * M = 13 * M ∧
    (18 * 2 - 10) * M + 2 = 26 * M + 2 :=
  ⟨rfl, rfl, rfl⟩

end

end QCertBench.KITAEVGEN
