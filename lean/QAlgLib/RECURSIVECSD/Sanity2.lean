import QAlgLib.RECURSIVECSD.Statement2
import QAlgLib.RECURSIVECSD.Sanity
import QAlgLib.RECURSIVECSD.Tpos
import QAlgLib.RECURSIVECSD.Blocks

/-!
# RECURSIVECSD: sanity checks for the second reading

AGENTS.md §3 step 2.3 and §4 ("Well-formedness"), for `Statement2.lean`. `TposRange`,
`TanTheorem35` and `Converse` are unchanged from `Statement.lean` and are checked in
`Sanity.lean`. For the new claim `GroupingAll`:

* `hyps_groupingAll`: its hypotheses hold together for every `c, k ≥ 1` (`U = 1` with every
  factor `1`; this uses Definition 3.3's range, `tposRange`), so the claim is not vacuous on any
  part of Tan's range `k ∈ [n − 1]`;
* `not_isMCLast_xx`: `X ⊗ X` on two qubits is not a `1`-fold controlled `1`-qubit unitary on the
  last qubit, so "each `W_j` is a `c`-fold controlled `k`-qubit unitary on the last `k` qubits"
  is a real restriction and the conclusion of Eq. (3) is not trivial.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT

/-- The ordered product of identities is the identity. -/
theorem oprod_const_one {M : Type*} [Monoid M] (a len : ℕ) :
    oprod (fun _ => (1 : M)) a len = 1 := by
  simp [oprod]

/-- The hypotheses of `GroupingAll` can hold, for every `c, k ≥ 1`. -/
theorem hyps_groupingAll (c k : ℕ) (_hc : 1 ≤ c) (_hk : 1 ≤ k) :
    ∃ (U : Op (c + k)) (F : ℕ → Op (c + k)), U ∈ unitaryGroup (Qubits (c + k)) ℂ ∧
      (∀ i, 1 ≤ i → i < 2 ^ (c + k) →
        F i ∈ unitaryGroup (Qubits (c + k)) ℂ ∧ IsMCSingle (tpos (c + k) i) (F i)) ∧
      U = oprod F 1 (2 ^ (c + k) - 1) := by
  refine ⟨1, fun _ => 1, one_mem _, fun i hi hin => ⟨one_mem _, ?_⟩, (oprod_const_one _ _).symm⟩
  obtain ⟨h1, h2⟩ := tposRange (c + k) i hi hin
  exact isMCSingle_one _ _ h1 h2

/-- `X ⊗ X` is not a `1`-fold controlled `1`-qubit unitary on the last qubit: it changes the
control wire `0`. -/
theorem not_isMCLast_xx : ¬ IsMCLast 1 1 xx := by
  rintro ⟨V, -, hV⟩
  have h := supp_ucOp V ![0, 0] ![1, 1] 0 (by simp) (by decide)
  rw [← hV] at h
  simp [xx] at h

end QAlgLib.RECURSIVECSD
