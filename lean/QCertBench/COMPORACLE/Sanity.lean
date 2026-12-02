import QCertBench.COMPORACLE.Statement
import QCertBench.ADVPOS.Basic

/-!
# COMPORACLE: sanity checks for the statement

AGENTS.md §3 step 2.3. The hypotheses of the claims are few: a finite domain and range, an algorithm,
injective points and a unit vector (Lemma 4.1), and `k ≥ 1` (Theorem 5.29). These checks, on
`𝒳 = Unit` (`|𝒳| = 1`) and `𝒴 = ZMod 2` (`M = 2`), show that they hold together and that the
conclusions are not empty:

* **`q = 0`: the database is empty.** The algorithm `guess` makes no query and outputs
  `x = (𝒳's point)`, `y = 0`. Its compressed run is `|0⟩ ⊗ |⊥⟩` (`compRun_guess`), so the database is
  empty (`dbSize_emptyDB`).
* **`q = 0`: `p ≤ ℓ/M` is attained.** For `guess`, with `ℓ = 1` and `R` everything, the
  compressed-oracle probability `p'` of Corollary 4.2 is `0` (`probComp_guess`), so the corollary says
  `p ≤ ℓ/M = 1/2`, and `p = Pr[H(x) = 0] = 1/2` (`probStd_guess`): the bound is attained, and the
  success condition is not trivial.
* **Lemma 4.1's hypotheses** hold for `ℓ = 1` with a basis state `|H⟩` (`lemma41_hyps`).
* **Theorem 5.29's hypotheses** hold with `k = 1` and one query (`oneQuery_queries`), so
  `Theorem529BigO`'s `q ≥ 1` is met too.
* **The Fourier basis**: `|0̂⟩ = (1/√M) ∑_y |y⟩` (`fourierVec_zero_some`), the uniform vector the
  purified oracle starts from.
-/

namespace QCertBench.COMPORACLE

open Matrix Finset QCertBench.ADVPOS
open scoped Kronecker

noncomputable section

/-- `opAct 1` is the identity. -/
lemma opAct_one' {W : Type*} [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ W) :
    opAct (1 : Matrix W W ℂ) ψ = ψ := by
  rw [opAct_eq, Matrix.one_mulVec]

/-- The start label of the sanity algorithms: input `()`, response `0`. -/
def z0 : Work Unit (ZMod 2) 1 Unit :=
  (fun _ => (), fun _ => 0, ())

/-- An algorithm with no query (`q = 0`): `U₀ = I`, and it outputs its registers. -/
def guess : Algorithm (Work Unit (ZMod 2) 1 Unit) :=
  ⟨z0, 1, []⟩

/-- An algorithm with one `1`-parallel query (`k = 1`, `q = 1`). -/
def oneQuery : Algorithm (Work Unit (ZMod 2) 1 Unit) :=
  ⟨z0, 1, [1]⟩

/-- The output of the sanity algorithms: the input and response registers. -/
def outRegs (v : Work Unit (ZMod 2) 1 Unit) : (Fin 1 → Unit) × (Fin 1 → ZMod 2) :=
  (v.1, v.2.1)

lemma guess_queries : guess.queries = 0 := rfl

lemma oneQuery_queries : oneQuery.queries = 1 := rfl

/-- With no query, the compressed run is `|0⟩ ⊗ |⊥⟩`. -/
lemma compRun_guess (t : ℕ) : compRun guess t = EuclideanSpace.single (z0, emptyDB) 1 := by
  unfold compRun jointRun
  simp only [guess, List.take_nil, List.foldl_nil]
  have h1 : ((1 : Matrix.unitaryGroup (Work Unit (ZMod 2) 1 Unit) ℂ) :
      Matrix (Work Unit (ZMod 2) 1 Unit) (Work Unit (ZMod 2) 1 Unit) ℂ) = 1 := rfl
  rw [h1, Matrix.one_kronecker_one, opAct_one']

/-- The empty database has size `0`. -/
lemma dbSize_emptyDB : dbSize (emptyDB : Unit → Option (ZMod 2)) = 0 := by
  simp [dbSize, emptyDB]

/-- **`p' = 0` at `q = 0`**: the compressed database is empty, so `y = D(x)` fails. -/
lemma probComp_guess :
    probComp guess (fun D v => (∀ i, D ((outRegs v).1 i) = some ((outRegs v).2 i)) ∧ True) = 0 := by
  unfold probComp
  rw [guess_queries, compRun_guess]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with h
  · have hne : p ≠ (z0, emptyDB) := by
      rintro rfl
      have := h.1 0
      simp [emptyDB] at this
    simp [hne]
  · rfl

/-- **`p = 1/2 = ℓ/M` at `q = 0`**: the guess `y = 0` is right with probability `1/2`. -/
lemma probStd_guess :
    probStd guess (fun H v => (∀ i, (outRegs v).2 i = H ((outRegs v).1 i)) ∧ True) = 1 / 2 := by
  unfold probStd
  have hfin : ∀ H : Unit → ZMod 2, guess.finalState (stdQuery 1 Unit H) =
      EuclideanSpace.single z0 1 := by
    intro H
    rw [Algorithm.finalState, guess_queries, Algorithm.stateAfter_zero]
    exact opAct_one' _
  simp only [hfin]
  have hcard : Fintype.card (Unit → ZMod 2) = 2 := by simp
  rw [hcard]
  have hin : ∀ H : Unit → ZMod 2,
      (∑ v : Work Unit (ZMod 2) 1 Unit,
        if (∀ i, (outRegs v).2 i = H ((outRegs v).1 i)) ∧ True then
          ‖(EuclideanSpace.single z0 (1 : ℂ) : EuclideanSpace ℂ _) v‖ ^ 2 else 0) =
        if H () = 0 then 1 else 0 := by
    intro H
    rw [Finset.sum_eq_single z0]
    · simp [z0, outRegs, eq_comm]
    · intro v _ hv
      simp [hv]
    · simp
  simp only [hin]
  rw [Fintype.sum_equiv (Equiv.funUnique Unit (ZMod 2)) _ (fun a => if a = 0 then (1 : ℝ) else 0)
    (fun H => by simp)]
  simp

/-- Lemma 4.1's hypotheses hold together: one point, and a basis state of `ℂ[𝔥]`. -/
lemma lemma41_hyps :
    Function.Injective (fun _ : Fin 1 => ()) ∧
      ‖(EuclideanSpace.single (fun _ : Unit => (0 : ZMod 2)) (1 : ℂ) :
        EuclideanSpace ℂ (Unit → ZMod 2))‖ = 1 :=
  ⟨fun i j _ => Subsingleton.elim i j, by simp⟩

/-- `|0̂⟩ = (1/√M) ∑_y |y⟩`: the trivial character gives the uniform vector. -/
lemma fourierVec_zero_some {Y : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (y : Y) :
    fourierVec (0 : AddChar Y ℂ) (some y) = 1 / (Real.sqrt (Fintype.card Y) : ℂ) := by
  simp [fourierVec]

end

end QCertBench.COMPORACLE
