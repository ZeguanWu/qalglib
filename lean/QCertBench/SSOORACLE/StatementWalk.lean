import QCertBench.SSOORACLE.Statement

/-!
# SSOORACLE part 1: the walk operators and the start program (statement)

Item `SSOORACLE` was split (coordinator's decision of 2026-11-23, size above the 3000-line threshold).
Part 1 states what its proof covers; part 2 is the original frozen `Statement.lean` (the controlled select,
its inverse and the counts), not claimed here. This file defines and states; it proves nothing.

## Source

SSO19 (arXiv:1805.10549v2): Supp. Eqs. (37)–(39), (41)–(47) (p. 8); p. 3 for the start state.

## What is stated

* **`WalkOperators`** (Eqs. (37)–(38), (43)–(47); issues SSO-15–SSO-18, SSO-21): for the public data and
  arithmetic circuits `M_x`, `M_y` (`IsArith`, as in the frozen `Statement.lean`) there are programs `Y`,
  `C_x`, `C_y` over the oracles (AA's query model with the access `access`: no controlled call, no inverse
  call of the value oracle), chosen before `A` and the oracles, such that for every Hermitian `A` and all
  oracles as hypothesized (`IsValXor`, `IsPositionOracle` with `s = d`, `U_b` unitary) they are clean
  implementations of operators `U_Y`, `U_{C_x}`, `U_{C_y}` on `R₁R₂q₃q₄`, and
  `U_x = U_{C_x} U_Y` and `U_y = (S⊗T) U_{C_y} U_Y (S⊗T)` are unitary and satisfy SSOLCU's `IsPad`, `IsUx`
  (with `gX`) and `IsUy` for the padding `padF d pos`. `S⊗T` (`stMat`) swaps `R₁ ↔ R₂` and `q₃ ↔ q₄`.
* **`StartProgram`**: exactly the claim of the frozen `Statement.lean`.

No oracle-call or gate count of `Y`, `C_x`, `C_y` is stated here; those, and the controlled select, are
part 2. Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-- The swap of `q₃` and `q₄` in `R₁R₂q₃q₄`, as a label map. -/
def swapQW {n : ℕ} (y : Qubits ((1 + n) + SSOLCU.L n)) : Qubits ((1 + n) + SSOLCU.L n) :=
  Fin.append (fun i : Fin (1 + n) => y (Fin.castAdd (SSOLCU.L n) i))
    (Fin.append (fun i : Fin (1 + n) => y (Fin.natAdd (1 + n) (Fin.castAdd (1 + 1) i)))
      ![y (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) 1)), y (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) 0))])

/-- **`S ⊗ T`** (SSO19 p. 8): `R₁ ↔ R₂` (SSOLCU's `swapLab`) and `q₃ ↔ q₄`, a permutation matrix. -/
def stMat (n : ℕ) : Op ((1 + n) + SSOLCU.L n) :=
  Matrix.of fun x y => if x = SSOLCU.swapLab (swapQW y) then 1 else 0

/-- **The walk operators from the oracles** (part 1 of item `SSOORACLE`). -/
def WalkOperators : Prop :=
  ∀ (n d p w CM : ℕ) (code : Sparse.ValueCode p) (s : ℝ) (Mx My : Circuit Gate (((1 + 1 + p) + 1) + w)),
    1 ≤ d → d ≤ 2 ^ n → IsArith code s SSOLCU.gX CM Mx → IsArith code s gY CM My →
    ∃ (wy wc : ℕ) (Y : Program Box (size n p) access (((1 + n) + SSOLCU.L n) + wy))
      (Cx Cy : Program Box (size n p) access (((1 + n) + SSOLCU.L n) + wc)),
      ∀ (A : Op n) (pos : Qubits n → Qubits n → Qubits n) (O : ∀ i, Op (size n p i)),
        A.IsHermitian → IsValXor code A (O .val) → Sparse.IsPositionOracle (s := d) A pos (O .pos) →
        SSOLCU.IsU (O .ub) →
        ∃ UY UCx UCy : Op ((1 + n) + SSOLCU.L n),
          MCGATE.CleanImpl (interp O) Y UY ∧ MCGATE.CleanImpl (interp O) Cx UCx ∧
          MCGATE.CleanImpl (interp O) Cy UCy ∧
          SSOLCU.IsU (UCx * UY) ∧ SSOLCU.IsU (stMat n * UCy * UY * stMat n) ∧
          SSOLCU.IsPad d A s (padF d pos) ∧
          SSOLCU.IsUx d A s (padF d pos) SSOLCU.gX (UCx * UY) ∧
          SSOLCU.IsUy d A s (padF d pos) (stMat n * UCy * UY * stMat n)

/-- The statement of part 1 of item `SSOORACLE`. -/
def StatementWalk : Prop :=
  WalkOperators ∧ StartProgram

end

end QCertBench.SSOORACLE
