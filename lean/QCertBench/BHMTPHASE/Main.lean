import QCertBench.BHMTPHASE.Claims

/-!
# BHMTPHASE: main theorem

`statement : Statement`, the item's main theorem: estimating a phase from an `M`-point Fourier
state as Brassard, Høyer, Mosca and Tapp state and prove it (arXiv:quant-ph/0005055v1 §4,
Definitions 8–9, Lemma 10 and Theorem 11), for every `M` with DFT's `F_M` and CIRCUIT's Born rule,
and for `M = 2^m` on CIRCUIT's registers with QFT's `F_{2^m}`. The `8/π²` bound is proved by a
local derivation in place of the proof's unproved minimum fact (issue BHMTPHASE-1).
-/

namespace QCertBench.BHMTPHASE

theorem statement : Statement :=
  ⟨basisMeasurement, definition8, definition9, lemma10, theorem11, registerForm⟩

end QCertBench.BHMTPHASE
