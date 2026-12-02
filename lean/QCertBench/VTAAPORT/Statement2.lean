import QCertBench.VTAAPORT.Statement

/-!
# Variable-time amplitude amplification — frozen statement, version 2

This file is the Lean and Mathlib v4.35.0 port of item VTAA's frozen
`items/VTAA/lean/VTAA/Statement2.lean` (Lean v4.31.0, Mathlib `fabf563a`,
SHA-256 `89dbd27f42fcd0c471ed39e637694bc56c0bc2751e75da58579236919c9f5a8a`),
made by the owner's decision of 2026-11-14 (item `VTAAPORT`).  Its claim is
that file's, character for character.  Only the import, the namespace (`VTAA`
becomes `QCertBench.VTAAPORT`), the module name in this docstring and this
paragraph differ; `items/VTAAPORT/ITEM.md` lists every difference.

Same model, hypotheses and bound as `QCertBench.VTAAPORT.Statement` (CKS17 Definition 20 and
Theorem 21; see that file's header for the model). Version 2 closes the gap
found in the 2026-10-24 review: it also requires that the algorithm **halts with
probability 1** (so it always "outputs a bit indicating whether it was
successful") and that its **expected query cost** is within the bound.

Conclusions, for every oracle `U` satisfying the hypotheses:
1. with probability at least `2/3` the algorithm returns `true`, its output
   state is `|succ⟩` up to a global phase, and the accumulated query cost is
   at most `bound`;
2. it never returns `true` with any other output state;
3. it halts with probability `1`: for every `ε > 0` there is a fuel `n` such
   that runs finishing within `n` steps have total probability `≥ 1 - ε`;
4. its expected query cost is at most `bound` (over all runs finishing within
   any fuel `n`; with conclusion 3 this is the full expectation).

Not formalized: the closing remark of Theorem 21 on gate efficiency. It needs
a gate-cost model in which zero-query stages still cost gates.
-/

namespace QCertBench.VTAAPORT

noncomputable section

open Classical in
/-- **Variable-time amplitude amplification, version 2** (CKS17 Theorem 21 with
termination and expected cost). -/
def Statement2 : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W] (m : ℕ) (t : Fin m → ℕ) (τ : ℝ),
    Monotone t →
    ∃ alg : Prog m W Bool,
    ∀ U : Fin m → Matrix.unitaryGroup (LocalIdx W) ℂ,
      let U' : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ := fun j => U j
      (∑ j, haltProb U' j = 1) →
      tAvg U' t ≤ τ →
      0 < pSucc U' →
      let bound : ℝ :=
        C * ((tMax t : ℝ) + τ / √(pSucc U')) * Real.log ((tMax t : ℝ) + 2) ^ κ
      (∃ n, (2 / 3 : ℝ) ≤ wp U' t n alg
          (fun flag last cost =>
            if flag = true ∧ (cost : ℝ) ≤ bound ∧ IsSucc U' last then 1 else 0)
          none 0) ∧
      (∀ n, wp U' t n alg
          (fun flag last _ => if flag = true ∧ ¬ IsSucc U' last then 1 else 0)
          none 0 = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n, 1 - ε ≤ wp U' t n alg (fun _ _ _ => 1) none 0) ∧
      (∀ n, wp U' t n alg (fun _ _ cost => (cost : ℝ)) none 0 ≤ bound)

end

end QCertBench.VTAAPORT
