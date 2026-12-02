import QCertBench.LCU2.Basic

/-!
# LCU2: main theorem

`statement` is the theorem of item `LCU2`: the conjunction of the claims of
`QCertBench.LCU2.Statement`, proved in `Basic.lean` (the expansion `act_sandwich`, the entries of
`V_κ`, the gates of Fig. 1, and the success branch from item LCUEXACT's `lcuLemma`).
-/

namespace QCertBench.LCU2

theorem statement : Statement :=
  ⟨gates, transform, lemma2, subtract, subtractAlt⟩

end QCertBench.LCU2
