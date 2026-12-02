import QCertBench.HUBBARDGEN.Statement

/-!
# HUBBARDGEN: sanity checks

The hypotheses of the claims can hold together for every parameter range, the panels of a step are
the drawn ones in the order of SM §V.B, the shared sites are one qubit (Fig. S6), the glued graph has the
expected size on small cases, the byproduct entering a panel gives (S91)–(S97) with MBS-18's correction,
MBS-18's counterexample branch, the rounds, the counts of SM §V.B, and the order of the exact Trotter step.
-/

namespace QCertBench.HUBBARDGEN

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN
  QCertBench.KITAEVGEN QCertBench.HUBBARDMBQC

noncomputable section

/-! ## The hypotheses hold together, for every parameter range of the source -/

example (N M : ℕ) (hN : 2 ≤ N) (hM : 1 ≤ M) (w : ℝ) (hw : 0 < w) :
    2 ≤ N ∧ 1 ≤ M ∧ 0 < w ∧ (hPat N M hN hM).C = hVerts N M ∧ (hPat N M hN hM).E = hEdges N M :=
  ⟨hN, hM, hw, rfl, rfl⟩

example : 2 ≤ 2 ∧ 1 ≤ 1 ∧ (0 : ℝ) < 1 :=
  ⟨le_rfl, le_rfl, one_pos⟩

/-! ## The panels of a step (SM §V.B: "`N − 2` copies of Fig. S5(a) … and we end up with Fig. S5(b) at the
rightmost side"; "For `N = 2`, we consider only Fig. S5(b)") -/

example : isW 2 1 = true ∧ isW 3 1 = false ∧ isW 3 2 = true ∧ isW 5 1 = false ∧ isW 5 3 = false ∧
    isW 5 4 = true := by
  decide

/-! ## Shared sites are one qubit -/

/-- **Panel `j + 1`'s inputs `(1,1)`, `(5,3)` are panel `j`'s outputs `(39,5)`, `(43,7)`** (Fig. S6: the
qubits `2j + 1`, `2j + 2` pass from panel `j` to panel `j + 1`; offset `(38, 4)`). -/
example (N m j : ℕ) :
    hPlace N m (j + 2) (sq 1 1) = hPlace N m (j + 1) (sq 39 5) ∧
      hPlace N m (j + 2) (sq 5 3) = hPlace N m (j + 1) (sq 43 7) := by
  obtain ⟨m11, m53, -, -, -, -, -, -, m395, m437⟩ := hMerge_fix
  simp only [hPlace, m11, m53, m395, m437]
  rw [hQubit_own N m (j + 1) (sq 39 5) (by decide) (by decide) (by decide) (by decide),
    hQubit_own N m (j + 1) (sq 43 7) (by decide) (by decide) (by decide) (by decide)]
  simp [hQubit, sq_eq_sq]

/-- **The red arrows inside a panel** (HUBBARDMBQC's `hMerge`): the drawn sites `(15,3)`, `(39,1)`, `(33,5)`
are the qubits `(11,3)`, `(23,1)`, `(29,5)` of the same panel. -/
example (N m j : ℕ) : hPlace N m j (sq 15 3) = hPlace N m j (sq 11 3) ∧
    hPlace N m j (sq 39 1) = hPlace N m j (sq 23 1) ∧ hPlace N m j (sq 33 5) = hPlace N m j (sq 29 5) := by
  simp only [hPlace]
  rw [show hMerge (sq 15 3) = sq 11 3 by decide, show hMerge (sq 11 3) = sq 11 3 by decide,
    show hMerge (sq 39 1) = sq 23 1 by decide, show hMerge (sq 23 1) = sq 23 1 by decide,
    show hMerge (sq 33 5) = sq 29 5 by decide, show hMerge (sq 29 5) = sq 29 5 by decide]
  exact ⟨rfl, rfl, rfl⟩

/-- **Step `m + 1`'s input of each wire is step `m`'s output of that wire** (the steps are "repeated `M`
times", the outputs at column 47 relabelled by the red X). -/
example (N m k : ℕ) (hN : 2 ≤ N) (hk : k < 2 * N) : hInAt N (m + 1) k = hOutAt N m k := by
  obtain ⟨m11, m53, m15, m217, -⟩ := hMerge_fix
  rw [hOutAt_eq]
  unfold hInAt hPlace
  rcases Nat.lt_or_ge k 2 with h2 | h2
  · interval_cases k
    · rw [m11]; simp [hQubit, show 0 + 2 < 2 * N by omega]
    · rw [m53]; simp [hQubit, sq_eq_sq]
      omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have q15 : ∀ j, hQubit N (m + 1) j (sq 1 5) =
        if j + 1 < N then (m, j + 1, sq 47 3) else (m, j, sq 47 7) := fun j => by
      simp [hQubit, sq_eq_sq]
    have q217 : ∀ j, hQubit N (m + 1) j (sq 21 7) =
        if j + 1 < N then (m, j + 1, sq 47 1) else (m, j, sq 47 5) := fun j => by
      simp [hQubit, sq_eq_sq]
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hi : 2 * i / 2 = i := by omega
      have hm : 2 * i % 2 = 0 := by omega
      simp only [hi, hm, ↓reduceIte, m15, q15]
      by_cases hl : i + 1 < N
      · simp only [hl, show 2 * i + 2 < 2 * N by omega, ↓reduceIte]
      · simp only [hl, show ¬ 2 * i + 2 < 2 * N by omega, ↓reduceIte]
        rw [show i = N - 1 by omega]
    · have hi : (2 * i + 1) / 2 = i := by omega
      have hm : (2 * i + 1) % 2 = 1 := by omega
      simp only [hi, hm, one_ne_zero, ↓reduceIte, m217, q217]
      by_cases hl : i + 1 < N
      · simp only [hl, show 2 * i + 1 + 2 < 2 * N by omega, ↓reduceIte]
      · simp only [hl, show ¬ 2 * i + 1 + 2 < 2 * N by omega, ↓reduceIte]
        rw [show i = N - 1 by omega]

/-- The inputs of step 0 (the paper's qubits `1, …, 2N`): `(1,1)`, `(5,3)` of panel 1, then `(1,5)`, `(21,7)` of
panels `1, …, N − 1`. The outputs of a step: `(47,3)`, `(47,1)` of panels `1, …, N − 1`, then `(47,7)`, `(47,5)` of
panel `N − 1` (here `N = 3`). -/
example : (List.range 6).map (hInAt 3 0) = [(0, 1, sq 1 1), (0, 1, sq 5 3), (0, 1, sq 1 5), (0, 1, sq 21 7),
      (0, 2, sq 1 5), (0, 2, sq 21 7)] ∧
    (List.range 6).map (hOutAt 3 4) = [(4, 1, sq 47 3), (4, 1, sq 47 1), (4, 2, sq 47 3), (4, 2, sq 47 1),
      (4, 2, sq 47 7), (4, 2, sq 47 5)] := by
  simp [hInAt_zero, hOutAt_eq, List.range_succ]

/-! ## The glued graph on small cases -/

/-- `N = 2`, `M = 1` (Fig. S5(b) alone): 176 qubits, `(158 · 2 − 144) + 4`. -/
example : (hVerts 2 1).card = 176 := by
  decide +kernel

/-- `N = 3`, `M = 1` (Figs. S5(a), (b)): `162 + 176 − 2 = 336 = (158 · 3 − 144) + 6` qubits. -/
example : (hVerts 3 1).card = 336 := by
  decide +kernel

/-! ## The byproduct entering a panel: (S91)–(S97) with MBS-18 -/

section Entering

variable (N j : ℕ) (sl : ℕ → Site 2 → Fin 2)

/-- **(S91)–(S97), and MBS-18**, for panel `j + 2` (`2 ≤ j + 2 ≤ N − 1`) of the first step (no byproduct
arrives at it). Write `f'` for the byproduct entering panel `j + 1`, `t'` for its outcomes and `t` for
those of panel `j + 2`. The sums of panel `j + 2` with its entering byproduct are the printed ones (no
entering byproduct) plus `S_{X_{2j−1}}^{(j−1)} = sXc f' t'` and `S_{X_{2j}}^{(j−1)} = sXd f' t'` in (S91)–(S93); plus
`S_{Z_{2j−1}}^{(j−1)} = sZc f' t'` for `θ_{2j−1} ∈ {ψ̄^{−1}, ψ̄^{−3}, ψ̄^3, χ̄^+, ψ̄^{−4}}` (S94); `S_{Z_{2j}}^{(j−1)} = sZd f' t'` for
`θ_{2j} ∈ {ψ̄^4, χ̄^−, ψ̄^{−3}, φ̄^+, ψ̄^1}` (S95); `S_{X_{2j−1}}^{(j−1)}` for `ϑ_{2j−1} ∈ {ψ̄^{−2}, ψ̄^2, φ̄^−}` (S96);
`S_{X_{2j}}^{(j−1)}` for `ϑ_{2j} ∈ {ψ̄^{−2}, ψ̄^2}` (S97). MBS-18: (S63), (S64) gain `S_{X_{2j}}^{(j−1)}` too. The sums of
the qubits `2j + 1`, `2j + 2` are unchanged. -/
example (hj : j + 2 ≤ N - 1) :
    let f := hEnter N 0 sl (j + 2)
    let f' := hEnter N 0 sl (j + 1)
    let t := sl (j + 2)
    let t' := sl (j + 1)
    -- (S91)–(S93)
    sPhiM012 f t = sPhiM012 0 t + sXc f' t' + sXd f' t' ∧
    sPhiP012 f t = sPhiP012 0 t + sXc f' t' + sXd f' t' ∧
    sPhi01 f t = sPhi01 0 t + sXc f' t' + sXd f' t' ∧
    -- (S94)
    sPsiM1a f t = sPsiM1a 0 t + sZc f' t' ∧ sPsiM3a f t = sPsiM3a 0 t + sZc f' t' ∧
    sPsi3a f t = sPsi3a 0 t + sZc f' t' ∧ sChiPa f t = sChiPa 0 t + sZc f' t' ∧
    sPsiM4a f t = sPsiM4a 0 t + sZc f' t' ∧
    -- (S95)
    sPsi4b f t = sPsi4b 0 t + sZd f' t' ∧ sChiMb f t = sChiMb 0 t + sZd f' t' ∧
    sPsiM3b f t = sPsiM3b 0 t + sZd f' t' ∧ sPhiPb f t = sPhiPb 0 t + sZd f' t' ∧
    sPsi1b f t = sPsi1b 0 t + sZd f' t' ∧
    -- (S96)
    sPsiM2a f t = sPsiM2a 0 t + sXc f' t' ∧ sPsi2a f t = sPsi2a 0 t + sXc f' t' ∧
    sPhiMa f t = sPhiMa 0 t + sXc f' t' ∧
    -- (S97)
    sPsiM2b f t = sPsiM2b 0 t + sXd f' t' ∧ sPsi2b f t = sPsi2b 0 t + sXd f' t' ∧
    -- MBS-18
    sPhiM123 f t = sPhiM123 0 t + sXd f' t' ∧ sPhiP123 f t = sPhiP123 0 t + sXd f' t' ∧
    -- the qubits `2j + 1`, `2j + 2` (fresh inputs of the first step)
    sPsiM4c f t = sPsiM4c 0 t ∧ sPsi2c f t = sPsi2c 0 t ∧ sPsi1d f t = sPsi1d 0 t ∧
    sPsi2d f t = sPsi2d 0 t := by
  have hW : isW N (j + 1) = false := by simp [isW]; omega
  intro f f' t t'
  have hz : ∀ w, f.z w = if w < 2 then (panelOut false f' t').z (w + 2) else 0 := by
    intro w
    show (if 1 ≤ j + 1 ∧ w < 2 then _ else _) = _
    rw [hW]
    by_cases hw : w < 2
    · rw [ite_eq_left ⟨by omega, hw⟩, ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw h.2), ite_eq_right hw]; rfl
  have hx : ∀ w, f.x w = if w < 2 then (panelOut false f' t').x (w + 2) else 0 := by
    intro w
    show (if 1 ≤ j + 1 ∧ w < 2 then _ else _) = _
    rw [hW]
    by_cases hw : w < 2
    · rw [ite_eq_left ⟨by omega, hw⟩, ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw h.2), ite_eq_right hw]; rfl
  have z0 : f.z 0 = sZc f' t' := by rw [hz]; rfl
  have z1 : f.z 1 = sZd f' t' := by rw [hz]; rfl
  have z2 : f.z 2 = 0 := by rw [hz]; rfl
  have z3 : f.z 3 = 0 := by rw [hz]; rfl
  have x0 : f.x 0 = sXc f' t' := by rw [hx]; rfl
  have x1 : f.x 1 = sXd f' t' := by rw [hx]; rfl
  have x2 : f.x 2 = 0 := by rw [hx]; rfl
  have x3 : f.x 3 = 0 := by rw [hx]; rfl
  have e0 : (0 : ExpsN).z = 0 := rfl
  have e1 : (0 : ExpsN).x = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sPhiM012, sPhiP012, sPhi01, sPsiM1a, sPsiM3a, sPsi3a, sChiPa, sPsiM4a, sPsi4b, sChiMb,
      sPsiM3b, sPhiPb, sPsi1b, sPsiM2a, sPsi2a, sPhiMa, sPsiM2b, sPsi2b, sPhiM123, sPhiP123, sPsiM4c,
      sChiPc, sPsi3c, sPsiM3c, sPsiM1c, sPsi2c, sPsiM2c, sPsi1d, sPsi3d, sPsiM3d, sChiMd, sPsi4d, sPsi2d,
      sPsiM2d, z0, z1, z2, z3, x0, x1, x2, x3, e0, e1, Pi.zero_apply, add_zero] <;>
    abel

end Entering

/-- **MBS-18's branch**: `N = 3`, `M = 1`, `s^{(1)}_{(42,7)} = 1`, all other outcomes `0`. Then `S_{X_4}^{(1)} = 1` ((S82)),
so the sums of panel 2's `R_zzz^{(4,5,6)}` angles (S63), (S64) are `1` with the entering byproduct, while
(S63), (S64) as printed, which (S91)–(S97) leave unchanged, give `0`. -/
example :
    let s : HQ → Fin 2 := fun a => if a = (0, 1, sq 42 7) then 1 else 0
    (hEnter 3 0 (hOutcomes 3 0 s) 2).x 1 = 1 ∧
      sPhiM123 (hEnter 3 0 (hOutcomes 3 0 s) 2) (hOutcomes 3 0 s 2) = 1 ∧
      sPhiP123 (hEnter 3 0 (hOutcomes 3 0 s) 2) (hOutcomes 3 0 s 2) = 1 ∧
      sPhiM123 0 (hOutcomes 3 0 s 2) = 0 ∧ sPhiP123 0 (hOutcomes 3 0 s 2) = 0 := by
  decide

/-! ## Rounds -/

/-- The round of a site within its panel is its column, three later at the six centres; the largest is 47,
so a panel's rounds fit in the 48 it is given. -/
example : hRank (sq 1 1) = 1 ∧ hRank (sq 7 3) = 10 ∧ hRank (sq 9 4) = 9 ∧ hRank (sq 17 3) = 20 ∧
    hRank (sq 25 5) = 28 ∧ hRank (sq 35 5) = 38 ∧ hRank (sq 44 2) = 47 ∧ hRank (sq 44 6) = 47 ∧
    hRank (sq 47 1) = 47 := by
  decide

/-- Panel `(m, j)`'s rounds come after those of the panels before it in the same step and of the earlier
steps. -/
example : hChainRank 3 (0, 1, sq 47 3) < hChainRank 3 (0, 2, sq 1 1) ∧
    hChainRank 3 (0, 2, sq 47 5) < hChainRank 3 (1, 1, sq 2 1) := by
  decide

/-! ## Counts (SM §V.B) -/

/-- SM §V.B's sums: `154 + 156(N − 3) + 170 = 156N − 144` and `34 + 36(N − 3) + 38 − 2(N − 2) = 34N − 32` for
`N ≥ 3`; 168 and 36 for `N = 2`; the qubits per step `158N − 144` are the measured count plus the `2N` step
inputs. -/
example (N : ℕ) (hN : 3 ≤ N) :
    154 + 156 * (N - 3) + 170 = 156 * N - 144 ∧ 34 + 36 * (N - 3) + 38 - 2 * (N - 2) = 34 * N - 32 ∧
      158 * N - 144 = (156 * N - 144) + 2 * N := by
  omega

example : 156 * 2 - 144 = 168 ∧ 34 * 2 - 32 = 36 ∧ 158 * 2 - 144 = 172 := by
  decide

/-! ## The exact Trotter step -/

/-- For `N = 2`: the on-site terms of sites 1, 2 after the hopping terms `k = 1`, then `k = 2` (the time order of
Eq. (6), `k = 1` first). -/
example (w U t : ℝ) (M : ℕ) :
    hubbardExact 2 w U t M = siteE 4 1 U t M * siteE 4 2 U t M * (hopE 4 1 w t M * hopE 4 0 w t M) := by
  simp [hubbardExact, List.range_succ, Matrix.mul_assoc]

end

end QCertBench.HUBBARDGEN
