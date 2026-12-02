import QCertBench.CKSCHEB.Approx

/-!
# CKSCHEB: Lemma 14

CKS p. 16, from Lemmas 17 and 19 (item APPROXINV): on `D_κ ⊆ [−1, 1]`,
`|g(x) − 1/x| ≤ |f(x) − g(x)| + |f(x) − 1/x| ≤ ε + ε`, with `b = ⌈κ² log(κ/ε)⌉ ≥ κ² log(κ/ε)`.
-/

namespace QCertBench.CKSCHEB

noncomputable section

/-- **CKS Lemma 14.** -/
theorem lemma14 : Lemma14 := by
  intro κ ε hκ hε x hx
  set b := APPROXINV.bOf κ ε
  have hb : (κ * 1) ^ 2 * Real.log (κ * 1 / ε) ≤ b := by
    rw [mul_one]
    exact Nat.le_ceil _
  have h17 := APPROXINV.lemma17 κ 1 ε hκ one_pos hε b hb x (by rwa [mul_one])
  have h19 := (APPROXINV.lemma19.1 b ε hε).2 x (domainD_subset hκ hx)
  have htri := abs_sub_le ((APPROXINV.chebSum b (⌊APPROXINV.j0 b ε⌋₊ + 1)).eval x) (APPROXINV.fCKS b x) (1 / x)
  rw [abs_sub_comm ((APPROXINV.chebSum b (⌊APPROXINV.j0 b ε⌋₊ + 1)).eval x) (APPROXINV.fCKS b x)] at htri
  linarith

end

end QCertBench.CKSCHEB
