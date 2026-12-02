import QCertBench.SZEGEDYSPEC.PhaseGap

/-!
# SZEGEDYSPEC: main theorem

`statement` is the theorem of item `SZEGEDYSPEC`: the frozen `Statement` (`Statement.lean`, SHA-256
in `items/SZEGEDYSPEC/FROZEN.sha256`). The proof follows Sze04 §12 and §13, with the completeness of
the table by a direct local derivation instead of the count on p. 24 (reading choice R11 in
`items/SZEGEDYSPEC/ITEM.md`), and MNRS07 p. 11 for the phase gap.
* `Section5`: `Singular.lean`, `section5` (Lemma 4, Definition 3, Definition 4, Lemmas 5 and 7).
* `Table`: `Table.lean` (rows 1–4, from `Rows.lean`: Sze04 (36)–(41) and their converse) and
  `Dims.lean`, `finrank_inf` (`d₁`).
* `Dimensions`: `Dims.lean`, `dimensions` (Lemma 9).
* `NoOther`: `Table.lean`, `noOther`.
* `Norms`: `Dims.lean`, `norms` (§13, Theorem 5).
* `SingularForm`: `Singular.lean`, `singularForm`.
* `MarkovWalk`: `Markov.lean`.
* `PhaseGapBound`: `Markov.lean`, `halfDiscr_eq`, and `PhaseGap.lean`, `phaseGap_bound`.
-/

namespace QCertBench.SZEGEDYSPEC

universe u

/-- Sze04 Theorem 1 with §12, §13 and Theorem 5, and the block's singular-value form. -/
theorem spectralTheorem : SpectralTheorem.{u} := by
  intro H _ _ ι κ _ _ _ _ v w hv hw
  refine ⟨section5 hv hw, ⟨eigOn_one hv hw, finrank_inf hv hw, fun l hl0 hl1 =>
    ⟨eigOn_row2 hv hw hl0 hl1, eigOn_row3 hv hw hl0 hl1⟩, eigOn_neg_one hv hw,
    fun c hc => parts_mem hv hw hc⟩, dimensions hv hw, noOther hv hw, norms hv hw,
    singularForm hv hw⟩

/-- The walk of a Markov chain and MNRS's remark on its phase gap. -/
theorem markovWalk : MarkovWalk := by
  intro X _ _ P hP
  exact ⟨orthonormal_walkA hP, orthonormal_walkB hP, discrBlock_walk hP,
    fun σ h => singular_le_one hP h, fun z hz hz1 => angular hP hz hz1⟩

/-- MNRS p. 7 and p. 11: `D(P) = Π^{1/2} P Π^{−1/2}` and `Δ(P) ≥ 2√δ`. -/
theorem phaseGapBound : PhaseGapBound := by
  intro X _ _ P π hP herg hs hrev hcard
  exact ⟨halfDiscr_eq hP (MARKOV.pi_pos hP herg.1 hs) hrev,
    phaseGap_bound hP herg hs hrev hcard⟩

/-- **The theorem of item SZEGEDYSPEC.** -/
theorem statement : Statement.{u} :=
  ⟨spectralTheorem, markovWalk, phaseGapBound⟩

end QCertBench.SZEGEDYSPEC
