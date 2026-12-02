import QCertBench.HUBBARDGEN.Chain

/-!
# HUBBARDGEN: the global phase (the claims `GlobalPhase` and `ChainExact`)

Item JORDANWIGNER's `TrotterFactors` gives each factor `e^{−iτh}` of the exact Trotter step: the hopping terms
are the factors `R_xzx`, `R_yzy` of Eq. (6) (`hopE_eq`), and the on-site terms of a site are its factors of
Eq. (6) times `e^{−iτU/4}` from `(U/4) I` (`siteE_eq`). The `N` sites give `e^{−iτNU/4}` (`globalPhase`). Since
`Realizes` holds up to a nonzero factor independent of the input, the pattern realizes the exact product
too (`chainExact_of`).
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JORDANWIGNER QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.HUBBARDMBQC
open QCertBench.KITAEVGEN (realizes_of_smul uSigmaN)

noncomputable section

/-- The phase `e^{−iτU/4}` of one site's identity term, `τ = t/M`. -/
abbrev sitePhase (U t : ℝ) (M : ℕ) : ℂ :=
  Complex.exp (-(Complex.I * ((t / M : ℝ) : ℂ) * U / 4))

/-- **The hopping terms give the hopping factors of Eq. (6).** -/
lemma hopE_eq (n k : ℕ) (w U t : ℝ) (M : ℕ) (hw : w ≠ 0) (hM : 1 ≤ M) :
    hopE n k w t M = hopW n k (phiM w t M) := by
  have h := trotterFactors n w 0 U t M hw hM
  dsimp only at h
  obtain ⟨-, -, h3, -, -, -⟩ := h
  unfold hopE hopW
  split_ifs with hk
  · rw [tExp, tExp, h3, h3]
    rfl
  · rfl

/-- **The on-site terms of a site give its factors of Eq. (6), times `e^{−iτU/4}`** from `(U/4) I`. -/
lemma siteE_eq (n j : ℕ) (w U t : ℝ) (M : ℕ) (hw : w ≠ 0) (hM : 1 ≤ M) (hj : 2 * j - 1 < n ∧ 1 ≤ j) :
    siteE n j U t M = sitePhase U t M • siteW n j (gU w U * phiM w t M) := by
  have h := trotterFactors n w 0 U t M hw hM
  dsimp only at h
  obtain ⟨-, -, -, h4, h5, h6⟩ := h
  rw [siteE, siteW, dite_eq_left hj, dite_eq_left hj, tExp, tExp, tExp, tExp, h6, h4, h5, h5]
  simp only [smul_mul_assoc, Matrix.one_mul]
  rfl

lemma list_prod_smul {n : ℕ} (c : ℂ) (l : List ℕ) (f : ℕ → Op n) :
    (l.map fun j => c • f j).prod = c ^ l.length • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, smul_mul_smul_comm, List.length_cons,
      pow_succ']

/-- **The claim `GlobalPhase`**: the exact Trotter step is `e^{−iτNU/4}` times Eq. (6). -/
theorem globalPhase : GlobalPhase := by
  intro N w U t M hw hM
  have hs : (List.range N).map (fun j => siteE (2 * N) (j + 1) U t M) =
      (List.range N).map (fun j => sitePhase U t M • siteW (2 * N) (j + 1) (gU w U * phiM w t M)) :=
    List.map_congr_left fun j hj => siteE_eq _ _ w U t M hw hM
      ⟨by have := List.mem_range.1 hj; omega, by omega⟩
  have hh : (List.range (2 * N - 2)).reverse.map (fun k => hopE (2 * N) k w t M) =
      (List.range (2 * N - 2)).reverse.map (fun k => hopW (2 * N) k (phiM w t M)) :=
    List.map_congr_left fun k _ => hopE_eq _ k w U t M hw hM
  rw [hubbardExact, hs, hh, list_prod_smul, List.length_range, smul_mul_assoc]
  congr 1
  rw [sitePhase, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- **The claim `ChainExact`**, from `Chain`: the global phase goes into the factor of `Realizes`. -/
theorem chainExact_of (hC : Chain) : ChainExact := by
  intro N M hN hM w U t hw s
  have hP := globalPhase N w U t M hw.ne' hM
  have hR := (hC N M hN hM w U t hw s).1
  set c : ℂ := Complex.exp (-(Complex.I * ((t / M : ℝ) : ℂ) * (N : ℂ) * (U : ℂ) / 4)) with hc
  have hc0 : c ^ M ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hE : uSigmaN (2 * N) (hExps N s M) * hubbardExact N w U t M ^ M =
      c ^ M • (uSigmaN (2 * N) (hExps N s M) * hubbardStep N w U t M ^ M) := by
    rw [hP, smul_pow, mul_smul_comm]
  rw [hE]
  refine realizes_of_smul (c := (c ^ M)⁻¹) (inv_ne_zero hc0) ?_
  rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  exact hR

end

end QCertBench.HUBBARDGEN
