import QCertBench.HUBBARDMBQC.Statement

/-!
# HUBBARDMBQC: sanity checks of the definitions

The panels are the drawn ones (sites, boxes with symbols, the red arrows), the sums with no entering
byproduct are the printed ones, the entering byproduct enters by Pauli propagation, and the two source
issues the reading fixes (MBS-13, MBS-18) change the sums on concrete branches.
-/

namespace QCertBench.HUBBARDMBQC

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.KITAEVGEN

/-! ## The drawn panels -/

/-- Fig. S5(a) has 34 boxes with symbols and Fig. S5(b) 36 (SM §V.B: the compactified counts 34 and 36). -/
example : vSymbols.card = 34 ∧ wSymbols.card = 36 := by
  decide

/-- **The drawn sites and the qubits** (SM §V.B). Fig. S5(a) has 165 drawn sites and, joined at the three
red arrows, 162 qubits; 4 are outputs, so 158 are measured: 154 without the four inputs of the first
panel, 156 without the two fresh inputs `(1,5)`, `(21,7)` of a later one. Fig. S5(b) has 179 drawn sites,
176 qubits and 172 measured: 168 without its four inputs (`N = 2`), 170 without two (`N ≥ 3`). -/
example : vSites.card = 165 ∧ wSites.card = 179 ∧ (panelPat false).C.card = 162 ∧
    (panelPat true).C.card = 176 := by
  decide +kernel

/-- Every box with a symbol is a drawn site. -/
example : vSymbols ⊆ vSites ∧ wSymbols ⊆ wSites := by
  constructor
  · intro p hp
    simp only [vSymbols, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> simp [vSites, mem_seg]
  · intro p hp
    simp only [wSymbols, vSymbols, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [wSites, vSites, mem_seg]

/-- The red arrows: the inputs `(15,3)`, `(39,1)`, `(33,5)` are the qubits `(11,3)`, `(23,1)`, `(29,5)`, which
are drawn outputs of the earlier pieces and not boxes with symbols. -/
example : hMerge (sq 15 3) = sq 11 3 ∧ hMerge (sq 39 1) = sq 23 1 ∧ hMerge (sq 33 5) = sq 29 5 ∧
    sq 11 3 ∉ wSymbols ∧ sq 23 1 ∉ wSymbols ∧ sq 29 5 ∉ wSymbols := by
  decide

/-- The panel's inputs and outputs. -/
example : (fun i => ((panelPat false).inp i : Site 2)) = ![sq 1 1, sq 5 3, sq 1 5, sq 21 7] ∧
    (fun i => ((panelPat false).out i : Site 2)) = ![sq 47 3, sq 47 1, sq 39 5, sq 43 7] ∧
    (fun i => ((panelPat true).out i : Site 2)) = ![sq 47 3, sq 47 1, sq 47 7, sq 47 5] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-! ## The sums -/

section Sums

variable (f : ExpsN) (t : Site 2 → Fin 2)

/-- With no entering byproduct, the sums are the printed ones, e.g. (S63) and (S66). -/
example : sPhiM123 0 t = t (sq 2 5) + t (sq 4 5) + t (sq 6 3) + t (sq 6 5) + t (sq 7 2) + t (sq 8 1) +
    t (sq 8 5) + t (sq 9 4) + t (sq 10 1) + t (sq 10 3) + t (sq 12 1) + t (sq 14 1) + t (sq 16 1) +
    t (sq 16 3) + t (sq 17 4) + t (sq 18 1) + t (sq 18 5) + t (sq 19 2) + t (sq 20 3) + t (sq 20 5) +
    t (sq 22 3) + t (sq 22 5) + t (sq 22 7) + t (sq 24 3) + t (sq 24 5) + t (sq 24 7) + t (sq 26 3) +
    t (sq 26 7) + t (sq 27 4) + t (sq 27 6) ∧
    sPsiM4a 0 t = t (sq 1 1) + t (sq 3 1) + t (sq 5 1) + t (sq 6 2) + t (sq 7 3) + t (sq 8 4) + t (sq 9 5) +
      t (sq 11 5) + t (sq 13 5) + t (sq 15 5) + t (sq 16 4) + t (sq 17 3) + t (sq 18 2) + t (sq 19 1) +
      t (sq 21 1) := by
  have hz : (0 : ExpsN).z = 0 := rfl
  have hx : (0 : ExpsN).x = 0 := rfl
  constructor
  · simp [sPhiM123, hx]
  · simp [sPsiM4a, sChiPa, sPsi3a, sPsiM3a, sPsiM1a, hz]

/-- **The entering byproduct, by Pauli propagation**: each sum gains the parity of the anticommutation of
its rotation with `f`. Every `R_x`-type sum on a wire gains its `Z` exponent once, every `R_z`-type sum
its `X` exponent, the `R_zzz` and `R_zz` sums the `X` exponents of their wires, and the byproduct after
the panel is the entering one times (S74)–(S82). -/
example : sPsi1b f t = sPsi1b 0 t + f.z 1 ∧ sPsi2b f t = sPsi2b 0 t + f.x 1 ∧
    sChiPa f t = sChiPa 0 t + f.z 0 ∧ sPhiMa f t = sPhiMa 0 t + f.x 0 ∧
    sPhiM012 f t = sPhiM012 0 t + (f.x 0 + f.x 1 + f.x 2) ∧
    sPhiP123 f t = sPhiP123 0 t + (f.x 1 + f.x 2 + f.x 3) ∧
    sPhi01 f t = sPhi01 0 t + (f.x 0 + f.x 1) ∧
    sZc f t = sZc 0 t + f.z 2 ∧ sXd f t = sXd 0 t + f.x 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sPsi1b, sPhiPb, sPsiM3b, sChiMb, sPsi4b, sPsi2b, sPsiM2b, sChiPa, sPsi3a, sPsiM3a,
      sPsiM1a, sPhiMa, sPsi2a, sPsiM2a, sPhiM012, sPhiP123, sPhi01, sZc, sPsiM4c, sChiPc, sPsi3c,
      sPsiM3c, sPsiM1c, sXd, sPsi2d, sPsiM2d] <;>
    simp only [show (0 : ExpsN).z = 0 from rfl, show (0 : ExpsN).x = 0 from rfl, Pi.zero_apply,
      add_zero] <;> abel

end Sums

/-- **MBS-13** (the prefix of (S89)): on the branch with `s_{(21,7)} = 1` and all other outcomes `0`, no
entering byproduct, the sum for `φ̄^+_{2N}` with the prefix of (S72), `S_{ψ̄^{−3}_{2N}}`, is `1`, while the
printed prefix `S_{ψ̄^{−3}_{2N−2}}` gives `0`. -/
example :
    let t : Site 2 → Fin 2 := fun p => if p = sq 21 7 then 1 else 0
    sPhiPd 0 t = 1 ∧
      sPsiM3b 0 t + t (sq 33 3) + t (sq 34 4) + t (sq 35 5) + t (sq 36 6) + t (sq 37 7) + t (sq 39 7) = 0 := by
  decide

/-- **MBS-18** (the gap in (S91)–(S97)): an `X` byproduct entering on wire 1 (the paper's qubit `2j`) changes
the sums of both `R_zzz^{(2j,2j+1,2j+2)}` angles (S63), (S64), which (S91)–(S97) leave unchanged. -/
example (t : Site 2 → Fin 2) :
    let f : ExpsN := ⟨0, fun w => if w = 1 then 1 else 0⟩
    sPhiM123 f t = sPhiM123 0 t + 1 ∧ sPhiP123 f t = sPhiP123 0 t + 1 := by
  constructor <;> simp [sPhiM123, sPhiP123] <;> abel

end QCertBench.HUBBARDMBQC
