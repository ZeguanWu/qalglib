import QAlgLib.LIUUSYN.Level

/-!
# LIUUSYN, part 2: one correction (`CorrectionStep`)

Proof of `CorrectionStep cA cc2` (p. 22, (E6)–(E7); Algorithm 4, lines 21–28, p. 23; App. E2
"Corrections and stopping", p. 24), along the printed argument: Lemma 5's signs at failure parameter
`1/4` give `P` and `G′ = PG₀Pᵀ` with every block of norm at most `C_A‖G₀‖log(4N)/√D`; Lemma 9 applied
to the full matrix `G′` with `m = 2D` (so `m₀ = D`, every block column has at most `D` nonzero blocks)
gives the rounded `G̃`, its exact `(2Dg, β + 2, 0)`-block encoding and `ρ = ‖G̃ − G′‖ ≤ 16παb2^{−B}`;
`α = 2Dg ≤ 2C_A√D‖G₀‖log(8N)`; (E11) and Duhamel's bound give `‖U − W′‖ = ‖e^{iG′} − e^{iG̃}‖ ≤ ρ`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **One correction** (p. 22, (E6)–(E7); Algorithm 4, lines 21–28, p. 23; App. E2 "Corrections and
stopping", p. 24). -/
theorem correctionStep : CorrectionStep cA cc2 := by
  intro β τ B U W G hU hW hG hP hexp hz hB
  obtain ⟨-, hdata⟩ := residualData (β + τ) (U * Wᴴ) (unitary_residual hU hW)
  obtain ⟨-, -, hG0, hG0tr, hRdec, -, -⟩ := hdata G hG hP hexp
  have hL8 : 0 < Real.log (8 * 2 ^ (β + τ)) := log_eight_pos _
  -- Lemma 5 at failure parameter `1/4`: the signs, `P` and `G′ = PG₀Pᵀ`
  obtain ⟨σv, τv, hσv, hτv, hblk⟩ :=
    exists_flat_signs (r := β) (m := τ) hG0 hG0tr (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨⟨Q, hQ, hQmap⟩, hconj⟩ :=
    LIUQDRIFT.lemma5Algebra (β + τ) (traceless G) hG0 hG0tr σv τv hσv hτv
  have hPQ : realOp Q = LIUQDRIFT.flatP σv τv := by
    rw [hQmap]
    rfl
  have hQc : BasisCircuits cc2 Q := basisCircuits_flatP hσv hτv hPQ
  obtain ⟨G', hG'def⟩ : ∃ G' : Op (β + τ), G' = realOp Q * traceless G * (realOp Q)ᵀ :=
    ⟨_, rfl⟩
  have hG' : G'.IsHermitian := by
    rw [hG'def]
    exact isHermitian_conj Q hG0
  have hexpG' : QDRIFT.expI G' 1 = realOp Q * QDRIFT.expI (traceless G) 1 * (realOp Q)ᵀ := by
    rw [hG'def, hPQ]
    exact hconj
  have hG'ne : G' ≠ 0 := by
    intro h0
    apply hz
    have h := conj_conj hQ (traceless G)
    rw [← hG'def, h0, mul_zero, zero_mul] at h
    exact h.symm
  -- the block bound `g ≤ C_A‖G₀‖log(4N)/√D ≤ C_A‖G₀‖log(8N)/√D`
  have hL4 : Real.log (4 * 2 ^ (β + τ)) ≤ Real.log (8 * 2 ^ (β + τ)) := by
    have hp : (0 : ℝ) < 2 ^ (β + τ) := by positivity
    exact Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) hp.le)
  have hblk' : ∀ I J, ‖LIUQDRIFT.blk G' I J‖ ≤
      CA0 * ‖traceless G‖ / Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    intro I J
    have h := hblk I J
    rw [pow_div_inv _ 4 (by norm_num), ← hPQ, ← hG'def] at h
    refine h.trans (mul_le_mul_of_nonneg_left hL4 ?_)
    have := CA0_pos
    positivity
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = gMax (β := β) (τ := τ) G' := ⟨_, rfl⟩
  have hgblk : ∀ I J, ‖LIUSELECT.blk G' I J‖ ≤ g := by
    intro I J
    rw [hgdef]
    exact le_gMax G' I J
  have hgle : g ≤ CA0 * ‖traceless G‖ / Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    rw [hgdef]
    exact gMax_le hblk'
  have hgpos : 0 < g := by
    rw [hgdef]
    exact gMax_pos hG'ne
  -- Lemma 9 with `m₀ = D` and `m = 2D` (`σ = β + 1`)
  have hcol : ∀ J, (LIUSELECT.colCount G' J : ℝ) ≤ 2 ^ β := by
    intro J
    have h : LIUSELECT.colCount G' J ≤ 2 ^ β := by
      unfold LIUSELECT.colCount
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, card_qubits])
    exact_mod_cast h
  have hm1 : (2 : ℝ) ^ β + 1 ≤ 2 ^ (β + 1) := by
    have h1 : (1 : ℝ) ≤ 2 ^ β := one_le_pow₀ (by norm_num)
    calc (2 : ℝ) ^ β + 1 ≤ 2 ^ β + 2 ^ β := add_le_add le_rfl h1
      _ = 2 ^ (β + 1) := by ring
  have hmin : ∀ σ' < β + 1, (2 : ℝ) ^ σ' < 2 ^ β + 1 := by
    intro σ' h
    have : (2 : ℝ) ^ σ' ≤ 2 ^ β := pow_le_pow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt this (lt_add_one _)
  obtain ⟨Kt, hKt⟩ := c9_spec β τ
  have hB9 : τ + 3 ≤ B := by omega
  obtain ⟨hGtH, hGterr, Ub, hUenc, hUcost⟩ :=
    hKt G' g (2 ^ β) (β + 1) B hG'.eq hgpos hgblk hcol hm1 hmin hB9
  have hGtH' : (Kt G' g B).IsHermitian := hGtH
  -- `α = 2Dg ≤ 2C_A√D‖G₀‖log(8N)`
  have hα : (2 : ℝ) ^ (β + 1) * g ≤
      2 * cA * Real.sqrt (2 ^ β) * ‖traceless G‖ * Real.log (8 * 2 ^ (β + τ)) := by
    have h := pow_mul_g_le hL8.le (norm_nonneg _) le_rfl hgle
    calc (2 : ℝ) ^ (β + 1) * g = 2 * (2 ^ β * g) := by ring
      _ ≤ 2 * (cA * ‖traceless G‖ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ))) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 2 * cA * Real.sqrt (2 ^ β) * ‖traceless G‖ * Real.log (8 * 2 ^ (β + τ)) := by ring
  -- `ρ = ‖G̃ − G′‖ ≤ 16παb2^{−B}`
  have herr : ‖Kt G' g B - realOp Q * traceless G * (realOp Q)ᵀ‖ ≤
      16 * Real.pi * (2 ^ (β + 1) * g) * 2 ^ τ / 2 ^ B := by
    rw [← hG'def]
    calc ‖Kt G' g B - G'‖ ≤ 16 * Real.pi * 2 ^ (β + 1) * g * 2 ^ τ / 2 ^ B := hGterr
      _ = 16 * Real.pi * (2 ^ (β + 1) * g) * 2 ^ τ / 2 ^ B := by ring
  -- the cost of a query: `c₉ · bound14 ≤ c(N√B + b²B)` (pp. 21 and 25)
  have hX : 0 ≤ (2 : ℝ) ^ (β + τ) * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B := by positivity
  have hcost : c9 * LIUSELECT.bound14 (β + 1) β τ B ≤
      cc2 * ((2 : ℝ) ^ (β + τ) * Real.sqrt B + ((2 : ℝ) ^ τ) ^ 2 * B) :=
    c9_mul_le (bound14_nonneg (β + 1) β τ B) hX (bound14_corr hB) (by norm_num)
  -- (E11): `‖U − W′‖ = ‖e^{iG′} − e^{iG̃}‖ ≤ ‖G̃ − G′‖`
  have hres : U * Wᴴ = eI (scalarPhase G) • ((realOp Q)ᵀ * QDRIFT.expI G' 1 * realOp Q) := by
    rw [hexpG', conj_conj hQ]
    exact hRdec
  obtain ⟨hmem, -, hn1, hn2⟩ := residualUpdate (β + τ) U W (QDRIFT.expI G' 1)
    (QDRIFT.expI (Kt G' g B) 1) Q (scalarPhase G) hU hW (expI_mem hG' 1) (expI_mem hGtH' 1) hQ
    hres
  have hnorm : ‖U - nextProd (scalarPhase G) Q (QDRIFT.expI (Kt G' g B) 1) W‖ ≤
      ‖Kt G' g B - realOp Q * traceless G * (realOp Q)ᵀ‖ := by
    rw [hn1, hn2, ← hG'def, norm_sub_rev (Kt G' g B)]
    exact expLipschitz (β + τ) G' (Kt G' g B) hG' hGtH'
  exact ⟨Q, 2 ^ (β + 1) * g, Kt G' g B, Ub, hQ, hQc, mul_pos (pow_pos (by norm_num) _) hgpos, hα,
    hGtH', hUenc, queryCost_le hUcost hcost, herr, hmem, hnorm⟩

end

end QAlgLib.LIUUSYN
