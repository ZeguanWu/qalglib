import QCertBench.VTAAPORT.Statement

/-!
# Variable-time amplitude amplification — frozen statement, version 3 (`t_avg` not known in advance)

Item `VTAAPORT` (2026-11-14), new with the port to Lean and Mathlib v4.35.0. Same model as
`QCertBench.VTAAPORT.Statement` (CKS17 Definition 20 and Theorem 21; see that file's header), and
the same hypotheses, bound and four conclusions as `QCertBench.VTAAPORT.Statement2`. The only
change is the **order of choice**: the algorithm is chosen after the public data `(W, m, t)` and
**before** `τ`, so it cannot use `τ`, nor `t_avg`. The upper bound `τ ≥ t_avg` (for instance
`t_avg` itself) appears only in the bound.

## The order of choice: Ambainis 2012, Theorem 1 (reading choice R3 in `items/VTAAPORT/ITEM.md`)

* A. Ambainis, arXiv:1010.4458v2, §2.1, **Theorem 1** (p. 2): from `A` one can construct an
  algorithm `A′` that invokes `A` several times, runs in total time
  `O(T_max √(log T_max) + T_av log^{1.5} T_max / √p_succ)`, and outputs a state
  `α|1⟩ ⊗ |ψ_good⟩ + β|0⟩ ⊗ |ψ′⟩` with `|α|² ≥ 1/2`. The theorem assumes nothing known about
  `T_av`, the `p_i` or `p_succ`. Its construction (§3.3, Algorithms 1–3, p. 6) uses the
  stopping times (taken to be `t_i = 2^i`), `m`, a constant `c` and the promise parameter `1/κ` of
  its calls to Estimate (a parameter carried over from Ambainis's §4 application; a library issue
  of the VTAA family), but not `T_av`, the `p_i` or `p_succ`.
* CKS17 Theorem 21 (arXiv:1511.02306v2, pp. 23–24), which restates Ambainis's theorem, adds in
  parentheses that `t_avg`, or a known upper bound on it, is assumed known. `Statement2` reads
  this as: the algorithm may depend on `τ`. This file takes Ambainis's order.
* CKS's own application of Theorem 21 (§5.4, (117)–(122), pp. 28–29) has `t_avg` depending on the
  unknown input state `|b⟩`, and so does Chakraborty–Gilyén–Jeffery's Theorem 30
  (arXiv:1804.01973v2, (15), p. 36): issue VTAAPORT-1.

## The bound: CKS17 Theorem 21, (95) (reading choice R4)

The bound has CKS's form `C (t_m + τ/√p_succ) log(t_m + 2)^κ` (CKS (95), p. 24, with
`poly(log t_m)` as explicit constants), not Ambainis's printed form. Ambainis's form implies CKS's
form, by a local derivation written out in `items/VTAAPORT/ITEM.md` (R4).

## Conclusions

For every `τ` and every oracle `U` satisfying the hypotheses, exactly as in `Statement2`:
1. with probability at least `2/3` the algorithm returns `true`, its output state is `|succ⟩` up
   to a global phase, and the accumulated query cost is at most `bound`;
2. it never returns `true` with any other output state;
3. it halts with probability `1`: for every `ε > 0` there is a fuel `n` such that runs finishing
   within `n` steps have total probability `≥ 1 - ε`;
4. its expected query cost is at most `bound`.

Not formalized: the closing remark of Theorem 21 on gate efficiency (no proof in the source).
-/

namespace QCertBench.VTAAPORT

noncomputable section

open Classical in
/-- **Variable-time amplitude amplification, version 3** (CKS17 Theorem 21 with termination and
expected cost; the algorithm is chosen before the upper bound `τ` on `t_avg`, as in Ambainis 2012,
Theorem 1). -/
def Statement3 : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W] (m : ℕ) (t : Fin m → ℕ),
    Monotone t →
    ∃ alg : Prog m W Bool,
    ∀ (τ : ℝ) (U : Fin m → Matrix.unitaryGroup (LocalIdx W) ℂ),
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
