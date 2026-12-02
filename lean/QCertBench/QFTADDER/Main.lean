import QCertBench.QFTADDER.Claims

/-!
# QFTADDER: main theorem

`statement : Statement`, the item's main theorem: Draper's QFT adder (arXiv:quant-ph/0008033v1
§§1, 3–6) maps `|b⟩|a⟩` to `|b⟩|a + b mod 2^n⟩` on `2n` qubits, with §3's and §5's traces, the
commuting rotations, the gates and the exact gate counts of the drawn circuits.
-/

namespace QCertBench.QFTADDER

theorem statement : Statement :=
  ⟨qftConvention, transformAddition, adder, commuting, gates, counts⟩

end QCertBench.QFTADDER
