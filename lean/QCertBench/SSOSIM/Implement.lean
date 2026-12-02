import QCertBench.SSOSIM.Statement
import QCertBench.SSOORACLE.Main

/-!
# SSOSIM: the programs of block `ssooracle` exist (proof of `Implementable`)

Item SSOORACLE's `startProgram` and `controlledSelect`, at each schedule point `s^j`, give an implementation;
outside `j = 1, …, q` any programs do.
-/

namespace QCertBench.SSOSIM

/-- **Claim `Implementable`.** -/
theorem implementable : Implementable := by
  intro n d p w CM code κ ε Mx My hD
  obtain ⟨hd1, hd2, -, -, -, hM⟩ := hD
  obtain ⟨SP, hSP⟩ := SSOORACLE.startProgram n p
  have h : ∀ j : ℕ, ∃ (wk : ℕ) (CS CSi : OProg n p ((1 + (5 + SSOORACLE.sys n)) + wk)),
      j ∈ Finset.Icc 1 (steps κ ε) → IsSelect n d p CM code (sPt κ ε j) CS CSi := by
    intro j
    by_cases hj : j ∈ Finset.Icc 1 (steps κ ε)
    · obtain ⟨wk, CS, CSi, hS⟩ :=
        SSOORACLE.controlledSelect n d p w CM code (sPt κ ε j) (Mx j) (My j) hd1 hd2 (hM j hj).1 (hM j hj).2
      exact ⟨wk, CS, CSi, fun _ => hS⟩
    · exact ⟨0, [], [], fun h => absurd h hj⟩
  choose wk CS CSi hS using h
  exact ⟨⟨SP, wk, CS, CSi⟩, hSP, fun j hj => hS j hj⟩

end QCertBench.SSOSIM
