import QCertBench.EWRANKWIDTH.Statement
import QCertBench.ENTWIDTH.Width
import QCertBench.RANKWIDTH.Main
import QCertBench.SCHMIDTGRAPH.Main

/-!
# EWRANKWIDTH: the proof

* `cutRank_graphState`, `logb_cutRank` (Eq. (7), first equality): `χ_{A,B}(|G⟩) = rank ρ_A = 2^{rank_{𝔽₂} Γ(A, B)}`, item
  SCHMIDTGRAPH's `SchmidtRank` (for `|G⟩`, ENTWIDTH's `cutState A` is SCHMIDTGRAPH's `rhoA G A` by definition).
* `eq45` (VDVB07 Eqs. (44)–(45)): SCHMIDTGRAPH's `FlatSpectrum` says every eigenvalue of `ρ_A` is `0` or
  `|𝒮_A|/2^{|A|}`, and its `StabilizerRank` says `|𝒮_A| · rank ρ_A = 2^{|A|}`, so the nonzero value is
  `(rank ρ_A)⁻¹`.
* `cutEntropy_graphState` (Eq. (7), second equality): the eigenvalues of `ρ_A` are `0` or `1/r`, and `r = rank ρ_A` of
  them are nonzero, so `E_{A,B} = −r · (1/r) log₂(1/r) = log₂ r`.
* `widths` (p. 3): Eq. (7) at every edge cut turns `E_wd(|G⟩)` and `χ_wd(|G⟩)` into
  `⨅_T max_{e∈T} rank_{𝔽₂} Γ(A^e_T, B^e_T)`, which is `rwd(G)` (item RANKWIDTH's `RankWidthReal`).
-/

namespace QCertBench.EWRANKWIDTH

open Matrix QCertBench.VREG QCertBench.GRAPHSTATE QCertBench.SCHMIDTGRAPH

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For the graph state, ENTWIDTH's `ρ_A` is SCHMIDTGRAPH's `rhoA G A`, by definition. -/
lemma cutState_graphState (A : Finset V) : ENTWIDTH.cutState A (graphState G) = rhoA G A :=
  rfl

/-- `χ_{A,B}(|G⟩) = 2^{rank_{𝔽₂} Γ(A, B)}` (item SCHMIDTGRAPH's `SchmidtRank`). -/
lemma cutRank_graphState (A : Finset V) :
    ENTWIDTH.cutRank A (graphState G) = 2 ^ RANKWIDTH.cutRank G A :=
  (schmidtRank_apply G A).2.2.1

/-- **Eq. (7), first equality**: `log₂ χ_{A,B}(|G⟩) = rank_{𝔽₂} Γ(A, B)`. -/
lemma logb_cutRank (A : Finset V) :
    Real.logb 2 (ENTWIDTH.cutRank A (graphState G)) = RANKWIDTH.cutRank G A := by
  rw [cutRank_graphState, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **VDVB07 Eqs. (44)–(45)**: every eigenvalue of `ρ_A` is `0` or `(rank ρ_A)⁻¹`. -/
lemma eq45_apply (A : Finset V) (μ : ℂ) (v : VState {a // a ∈ A}) (hv : v ≠ 0)
    (h : vact (ENTWIDTH.cutState A (graphState G)) v = μ • v) :
    μ = 0 ∨ μ = ((ENTWIDTH.cutState A (graphState G)).rank : ℂ)⁻¹ := by
  let e := Fintype.equivFin V
  rcases flatSpectrum_apply G A e μ v hv h with h0 | hc
  · exact Or.inl h0
  · right
    have hs : ((stabA G A e).ncard : ℂ) * ((rhoA G A).rank : ℂ) = (2 : ℂ) ^ A.card := by
      exact_mod_cast (stabilizerRank_apply G A e).1
    have hn : ((stabA G A e).ncard : ℂ) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hs
      exact pow_ne_zero _ two_ne_zero hs.symm
    rw [hc, cutState_graphState, ← hs, div_mul_cancel_left₀ hn]

/-- **Eq. (7), second equality**: `E_{A,B}(|G⟩) = log₂ χ_{A,B}(|G⟩)`, from the flat spectrum. -/
lemma cutEntropy_graphState (A : Finset V) :
    ENTWIDTH.cutEntropy A (graphState G) = Real.logb 2 (ENTWIDTH.cutRank A (graphState G)) := by
  set ρ := ENTWIDTH.cutState A (graphState G) with hρ
  have h : ρ.IsHermitian := ENTWIDTH.cutState_isHermitian A _
  set r := ρ.rank with hr
  have hrpos : (0 : ℝ) < r := by
    have : ENTWIDTH.cutRank A (graphState G) = r := rfl
    rw [← this, cutRank_graphState]
    positivity
  -- every eigenvalue is `0` or `1/r`
  have hev : ∀ i, h.eigenvalues i = 0 ∨ h.eigenvalues i = (r : ℝ)⁻¹ := by
    intro i
    have hv : h.eigenvectorBasis i ≠ 0 := h.eigenvectorBasis.orthonormal.ne_zero i
    have hmul : vact ρ (h.eigenvectorBasis i) = ((h.eigenvalues i : ℝ) : ℂ) • h.eigenvectorBasis i := by
      rw [vact_eq, h.mulVec_eigenvectorBasis i]
      ext x
      simp [Complex.real_smul]
    rcases eq45_apply G A _ _ hv hmul with h0 | h1
    · left
      exact_mod_cast h0
    · right
      have h2 := congrArg Complex.re h1
      simpa using h2
  -- `r` eigenvalues are nonzero
  set S := Finset.univ.filter fun i => h.eigenvalues i ≠ 0
  have hcard : (S.card : ℝ) = r := by
    rw [hr, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hterm : ∀ i, h.eigenvalues i * Real.logb 2 (h.eigenvalues i) =
      if h.eigenvalues i ≠ 0 then (r : ℝ)⁻¹ * Real.logb 2 (r : ℝ)⁻¹ else 0 := fun i => by
    rcases hev i with h0 | h1
    · simp [h0]
    · rw [h1, ite_eq_left (inv_ne_zero hrpos.ne')]
  unfold ENTWIDTH.cutEntropy
  rw [← hρ]
  simp only [ENTWIDTH.entropy, h, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hcard, Real.logb_inv, ← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul, neg_neg]
  rfl

/-! ## The claims -/

/-- **VDVB07 Eq. (7).** -/
theorem eq7 : Eq7 := fun _ _ _ G _ A =>
  ⟨(logb_cutRank G A).symm, (cutEntropy_graphState G A).symm⟩

/-- **VDVB07 Eqs. (44)–(45).** -/
theorem eq45 : Eq45 := fun _ _ _ G _ A μ v hv h =>
  eq45_apply G A μ v hv h

/-- **VDVB07 p. 3**: `E_wd(|G⟩) = χ_wd(|G⟩) = rwd(G)`. -/
theorem widths : Widths := by
  intro V _ _ G _
  rw [RANKWIDTH.rankWidthReal V G]
  constructor
  · unfold ENTWIDTH.entWidth
    congr 1
    funext T
    congr 1
    funext A
    rw [cutEntropy_graphState, logb_cutRank]
  · unfold ENTWIDTH.chiWidth
    congr 1
    funext T
    congr 1
    funext A
    rw [logb_cutRank]

end

end QCertBench.EWRANKWIDTH
