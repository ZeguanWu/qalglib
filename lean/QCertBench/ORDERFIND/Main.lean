import QCertBench.ORDERFIND.Success
import QCertBench.ORDERFIND.Cost

/-!
# ORDERFIND: the main theorem

`QCertBench.ORDERFIND.statement : Statement`: Shor (arXiv:quant-ph/9508027v2) §5, quantum order
finding, on the circuit of Hadamards, MODEXP's `modExpZero` and QFT's circuit. The threshold of
`LargeN` is `N₀ = 32` (`Bound.lean`).
-/

namespace QCertBench.ORDERFIND

/-- **The claim `FinalState`**, (5.4). -/
theorem finalState_claim : FinalState := by
  intro ℓ L N x b hS
  exact finalState_eq N x b hS.1 hS.2.1

/-- **The claim `ExactProb`**, (5.5)–(5.7). -/
theorem exactProb : ExactProb := by
  intro ℓ L N x b hS c k hk
  obtain ⟨hN, hxb, hq1, -⟩ := hS
  obtain ⟨hr, hrn, -, -⟩ := ord_facts _ x b hN hxb
  have hrq : ord (CIRCUIT.toNat N) x ≤ 2 ^ L :=
    (lt_of_lt_of_le hrn (le_trans (Nat.le_self_pow (by norm_num) _) hq1)).le
  exact ⟨prob_55 N x b hN hxb c k, prob_56 N x b hN hxb hr hrq c k hk,
    prob_57 N x b hN hxb hr hrq c k hk⟩

/-- **The claim `LargeN`**, with `N₀ = 32`. -/
theorem largeN : LargeN :=
  ⟨32, fun ℓ L N x b hS h32 =>
    ⟨fun c k hk hs => perState_bound ℓ L N x b hS h32 c k hk hs,
      successProb_ge N x b hS h32, fun K => runsProb_ge N x b hS h32 K⟩⟩

/-- **Shor §5, quantum order finding.** -/
theorem statement : Statement :=
  ⟨finalState_claim, exactProb, closeness, unique, convergent, candidate, checked_claim, largeN,
    cost⟩

end QCertBench.ORDERFIND
