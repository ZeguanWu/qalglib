import QCertBench.LOCC.Major
import QCertBench.LOCC.Thm13
import QCertBench.LOCC.Forward
import QCertBench.LOCC.Converse
import QCertBench.LOCC.Bridge

/-!
# LOCC: the main theorem

`QCertBench.LOCC.statement : Statement`, from `Major` (Proposition 12.11, NC's induction), `Thm13` (Theorem 12.13,
with Mathlib's Birkhoff theorem), `Forward` (Theorem 12.15 "only if", for every protocol, by NC's step (12.160)–(12.163)
at every measurement of Alice's), `Converse` (Theorem 12.15 "if" for invertible `ρ_ψ`, NC's construction, and
Proposition 12.14 for invertible `ρ_ψ`). `Polar` holds the polar decomposition (12.161) and Exercise 2.81; `Bridge`
connects the states to DENSITY's registers.
-/

namespace QCertBench.LOCC

universe u v

/-- **The main theorem.** -/
theorem statement : Statement.{u, v} :=
  ⟨proposition11, theorem13, theorem15, theorem15Converse, proposition14⟩

end QCertBench.LOCC
