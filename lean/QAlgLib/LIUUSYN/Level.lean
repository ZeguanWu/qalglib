import QAlgLib.LIUUSYN.Common2

/-!
# LIUUSYN, part 2: one refinement level (`LevelStep`)

Proof of `LevelStep cA cc2` (App. E1, pp. 21–22; Algorithm 4, lines 3–17, p. 23; App. E2 "Level
contraction", pp. 22–24), along the printed argument:

* `H₀ = 0` (Algorithm 4, line 3): `P = V = I`, so `W′ = e^{iφ}W` and `‖U − W′‖ = ‖e^{iH₀} − I‖ = 0`.
* Otherwise Lemma 5's signs at failure parameter `1/8` give `P` and `H′ = PH₀Pᵀ` with every block of
  norm at most `C_A‖H₀‖log(8N)/√D`; Lemma 6 at failure parameter `1/8` gives the pieces; `ℓ ≤ ζ`,
  `sℓ ≤ D` and the block bound give `g ≤ ‖H′‖/√(sℓ)`, so `λ ≤ 4‖H′‖√(sℓ) ≤ 4a√(sζ)`.
* `λ < e/4` (Algorithm 4, line 13): `V = I` and `‖e^{iH′} − I‖ ≤ ‖H′‖ ≤ λ < e/4`.
* `λ ≥ e/4`: `m = 2^σ` the least power of two at least `m₀ + 1`, so `ms ≤ 9D`; Lemma 7 encodes the
  pieces with `α = mg`, Lemma 9 rounds them, with exact encodings of the rounded pieces; Lemma 4 gives
  `N_q`, Lemma 8 (`ε = e/2`, `p = 1/2`) a sample that passes both tests (E5); (E9) with the rounding
  error and (E1), (E8) gives `‖V − e^{iH′}‖ ≤ e`; (E10) gives `‖U − W′‖ ≤ e`.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The conclusion of `LevelStep` for given data: the good data of one level. -/
def LevelGood (CA c : ℝ) (β τ B s : ℕ) (U W H : Op (β + τ)) (a e : ℝ) : Prop :=
  ∃ (Q : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ) (σ Nq : ℕ) (α : ℝ)
    (K : Fin Nq → Op (β + τ)) (t : Fin Nq → ℝ) (Ub : Fin Nq → Op ((σ + 1) + (β + τ))),
    Qᵀ * Q = 1 ∧ BasisCircuits c Q ∧
    0 < α ∧ (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β ∧
    (Nq : ℝ) ≤ c * s * (((β + τ : ℕ) : ℝ) + 1) ^ 2 ∧
    (∀ u, (K u).IsHermitian ∧ 0 ≤ t u ∧ BLOCKENC.IsBlockEncoding α (σ + 1) 0 (K u) (Ub u) ∧
      QueryCost c (2 ^ (β + τ) * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) B (Ub u)) ∧
    ∑ u, α * t u ≤ 36 * CA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) ∧
    nextProd (scalarPhase H) Q (segProd K t) W ∈ unitaryGroup (Qubits (β + τ)) ℂ ∧
    ‖U - nextProd (scalarPhase H) Q (segProd K t) W‖ ≤ e

lemma expI_zero_one (n : ℕ) : QDRIFT.expI (0 : Op n) 1 = 1 := by
  have h := expI_eq_expI_smul_one (0 : Op n) 0
  rw [zero_smul, QDRIFT.expI_zero] at h
  exact h.symm

/-- `‖e^{iX} − I‖ ≤ ‖X‖` for Hermitian `X` (Duhamel's bound with `Y = 0`). -/
lemma norm_expI_sub_one_le {n : ℕ} {X : Op n} (hX : X.IsHermitian) :
    ‖QDRIFT.expI X 1 - 1‖ ≤ ‖X‖ := by
  have h := expLipschitz n X 0 hX isHermitian_zero
  rwa [expI_zero_one, sub_zero] at h

lemma one_le_zeta' (n : ℕ) : 1 ≤ zeta n := by
  rw [zeta_eq]
  have h := Real.log_two_gt_d9
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The residual `UW†` of unitaries is unitary. -/
lemma unitary_residual {n : ℕ} {U W : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hW : W ∈ unitaryGroup (Qubits n) ℂ) : U * Wᴴ ∈ unitaryGroup (Qubits n) ℂ := by
  have h := Unitary.star_mem hW
  rw [star_eq_conjTranspose] at h
  exact Submonoid.mul_mem _ hU h

/-- **A level without segments** (Algorithm 4, lines 3 and 13: `V = I`): if `‖H₀‖ ≤ e`, any real
orthogonal `Q` with circuits gives the data, with `σ = 0` and no segment;
`‖U − W′‖ = ‖e^{iH₀} − I‖ ≤ ‖H₀‖ ≤ e`. -/
lemma levelStep_noSegment {β τ B s : ℕ} {U W H : Op (β + τ)} {a e : ℝ}
    (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (hW : W ∈ unitaryGroup (Qubits (β + τ)) ℂ)
    (hH : H.IsHermitian) (hP : PrincipalRange H) (hexp : QDRIFT.expI H 1 = U * Wᴴ)
    (ha : ‖traceless H‖ ≤ a) (hsz : (s : ℝ) * zeta (β + τ) ≤ 2 ^ β)
    (hH0e : ‖traceless H‖ ≤ e) {Q : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ}
    (hQ : Qᵀ * Q = 1) (hQc : BasisCircuits cc2 Q) :
    LevelGood cA cc2 β τ B s U W H a e := by
  obtain ⟨-, hdata⟩ := residualData (β + τ) (U * Wᴴ) (unitary_residual hU hW)
  obtain ⟨-, -, hH0, -, hRdec, -, -⟩ := hdata H hH hP hexp
  have hE0 : QDRIFT.expI (traceless H) 1 ∈ unitaryGroup (Qubits (β + τ)) ℂ := expI_mem hH0 1
  have hEu : realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ ∈
      unitaryGroup (Qubits (β + τ)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (realOp_mem_unitaryGroup hQ) hE0)
      (realOp_transpose_mem_unitaryGroup hQ)
  have hres : U * Wᴴ = eI (scalarPhase H) •
      ((realOp Q)ᵀ * (realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ) * realOp Q) := by
    rw [conj_conj hQ]
    exact hRdec
  obtain ⟨hmem, -, hn1, hn2⟩ := residualUpdate (β + τ) U W
    (realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ) 1 Q (scalarPhase H) hU hW hEu
    (one_mem _) hQ hres
  have hE1 : realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ - 1 =
      realOp Q * (QDRIFT.expI (traceless H) 1 - 1) * (realOp Q)ᵀ := by
    rw [mul_sub, sub_mul, mul_one, realOp_mul_transpose hQ]
  have hnorm : ‖U - nextProd (scalarPhase H) Q 1 W‖ ≤ ‖traceless H‖ := by
    rw [hn1, hn2, hE1, norm_conj hQ]
    exact norm_expI_sub_one_le hH0
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  refine ⟨Q, 0, 0, 1, Fin.elim0, Fin.elim0, Fin.elim0, hQ, hQc, one_pos, ?_, ?_,
    fun u => u.elim0, ?_, hmem, hnorm.trans hH0e⟩
  · rw [pow_zero, one_mul]
    have hz := one_le_zeta' (β + τ)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hD : (0 : ℝ) ≤ 2 ^ β := by positivity
    nlinarith
  · rw [Nat.cast_zero]
    have := cc2_nonneg
    positivity
  · rw [Fin.sum_univ_zero]
    have := cA_pos
    have := log_eight_pos (β + τ)
    positivity

/-- `4s(mg) ≤ 36Dg` from `ms ≤ 9D` and `g ≥ 0`. -/
lemma four_mul_le {s m g D : ℝ} (hg : 0 ≤ g) (h : m * s ≤ 9 * D) :
    4 * (s * (m * g)) ≤ 36 * (D * g) :=
  calc 4 * (s * (m * g)) = 4 * ((m * s) * g) := by ring
    _ ≤ 4 * ((9 * D) * g) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hg) (by norm_num)
    _ = 36 * (D * g) := by ring

/-- `Dg ≤ C_A a√D L` from `g ≤ C_A‖H₀‖L/√D` (Lemma 5's `C_A`), `‖H₀‖ ≤ a` and part 2's `C_A ≥` Lemma 5's. -/
lemma pow_mul_g_le {β : ℕ} {g h a L : ℝ} (hL : 0 ≤ L) (hh0 : 0 ≤ h) (hh : h ≤ a)
    (hg : g ≤ CA0 * h / Real.sqrt (2 ^ β) * L) :
    (2 : ℝ) ^ β * g ≤ cA * a * Real.sqrt (2 ^ β) * L := by
  have hD : (0 : ℝ) < 2 ^ β := by positivity
  have hsq : (2 : ℝ) ^ β / Real.sqrt (2 ^ β) = Real.sqrt (2 ^ β) := Real.div_sqrt
  have hsD : 0 ≤ Real.sqrt (2 ^ β) := Real.sqrt_nonneg _
  calc (2 : ℝ) ^ β * g ≤ 2 ^ β * (CA0 * h / Real.sqrt (2 ^ β) * L) :=
        mul_le_mul_of_nonneg_left hg hD.le
    _ = CA0 * h * (2 ^ β / Real.sqrt (2 ^ β)) * L := by ring
    _ = CA0 * h * Real.sqrt (2 ^ β) * L := by rw [hsq]
    _ ≤ cA * a * Real.sqrt (2 ^ β) * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        refine mul_le_mul_of_nonneg_right ?_ hsD
        exact mul_le_mul CA0_le_cA hh hh0 cA_pos.le

/-- **A sampled level** (Algorithm 4, lines 9–17, when `λ ≥ e/4`; App. E2, (E8)–(E10)). From the
pieces `A_k` of `H′ = PH₀Pᵀ` (`k ∈ ι`, at most `s` of them, Hermitian and nonzero), the least power
of two `m = 2^σ ≥ m₀ + 1` with `ms ≤ 9D`, and the block and column bounds of Lemmas 7 and 9:
Lemma 9 rounds the pieces with exact encodings, Lemma 7 encodes the unrounded pieces with the same
factor `α = mg`, Lemma 4 gives `N_q`, Lemma 8 (`ε = e/2`, `p = 1/2`) a sample that passes both tests,
and (E9)–(E10) give `‖U − W′‖ ≤ e`. -/
lemma levelStep_sampled {β τ B s σ : ℕ} {U W H H' : Op (β + τ)} {a e g m₀ : ℝ}
    {Q : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ} {ι : Type} [Fintype ι] (A : ι → Op (β + τ))
    (hU : U ∈ unitaryGroup (Qubits (β + τ)) ℂ) (hW : W ∈ unitaryGroup (Qubits (β + τ)) ℂ)
    (hRdec : U * Wᴴ = eI (scalarPhase H) • QDRIFT.expI (traceless H) 1)
    (hQ : Qᵀ * Q = 1) (hQc : BasisCircuits cc2 Q) (hH' : H'.IsHermitian)
    (hexpH' : QDRIFT.expI H' 1 = realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ)
    (hAherm : ∀ k, (A k).IsHermitian) (hA0 : ∀ k, A k ≠ 0) (hAsum : ∑ k, A k = H')
    (hcard : (Fintype.card ι : ℝ) ≤ s)
    (hgpos : 0 < g) (hblkK : ∀ k I J, ‖LIUSELECT.blk (A k) I J‖ ≤ g)
    (hgD : (2 : ℝ) ^ β * g ≤ cA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)))
    (hcolK : ∀ k J, (LIUSELECT.colCount (A k) J : ℝ) ≤ m₀) (hσ : m₀ + 1 ≤ (2 : ℝ) ^ σ)
    (hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) (h9D : (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β)
    (hlamle : LIUQDRIFT.lam A ≤ 4 * a * Real.sqrt (s * zeta (β + τ)))
    (hbig : e / 4 ≤ LIUQDRIFT.lam A)
    (ha0 : 0 ≤ a) (he0 : 0 < e) (he4 : e ≤ 1 / 4) (hae : a ≤ 8 * Real.pi * e) (hs1 : 1 ≤ s)
    (hB : 3 * (β + τ) + 3 ≤ B)
    (hE1 : 9216 * Real.pi ^ 2 * cA * 2 ^ τ * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) /
      2 ^ B ≤ 1 / ((2 : ℝ) ^ (β + τ)) ^ 2) :
    LevelGood cA cc2 β τ B s U W H a e := by
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hg0 : 0 ≤ g := hgpos.le
  have hlam0 : 0 ≤ LIUQDRIFT.lam A := Finset.sum_nonneg fun k _ => norm_nonneg _
  -- Lemma 9: the rounded pieces and the exact encodings of the rounded pieces
  obtain ⟨Kt, hKt⟩ := c9_spec β τ
  have hB9 : τ + 3 ≤ B := by omega
  have h9 := fun k : ι => hKt (A k) g m₀ σ B (hAherm k).eq hgpos (hblkK k) (hcolK k) hσ hmin hB9
  have h9U : ∀ k : ι, ∃ V : Op ((σ + 1) + (β + τ)),
      BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (Kt (A k) g B) V ∧
        QueryCost c9 (LIUSELECT.bound14 σ β τ B) B V := fun k => (h9 k).2.2
  choose Uk hUk using h9U
  have hKtherm : ∀ k, (Kt (A k) g B).IsHermitian := fun k => (h9 k).1
  -- Lemma 7: exact encodings of the unrounded pieces with the same factor (for Lemma 8)
  have h7 : ∀ k : ι, ∃ V : Op ((σ + 1) + (β + τ)),
      BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (A k) V := by
    intro k
    have hc : ∀ J, LIUSELECT.colCount (A k) J ≤ 2 ^ σ := by
      intro J
      have h2 : (LIUSELECT.colCount (A k) J : ℝ) ≤ (2 : ℝ) ^ σ :=
        ((hcolK k J).trans (le_add_of_nonneg_right zero_le_one)).trans hσ
      exact_mod_cast h2
    obtain ⟨⟨row, hrow⟩, hall⟩ :=
      LIUSELECT.lemma7C σ β τ (A k) g (hA0 k) (hAherm k).eq hgpos (hblkK k) hc
    exact ⟨_, (hall row hrow).2.2⟩
  choose Ue hUe using h7
  -- Lemma 4: the number of segments `N_q = O(sn²)`
  have he2 : 0 < e / 2 := half_pos he0
  have he2lam : e / 2 ≤ 4 * LIUQDRIFT.lam A :=
    calc e / 2 ≤ e := div_le_self he0.le (by norm_num)
      _ = 4 * (e / 4) := by ring
      _ ≤ 4 * LIUQDRIFT.lam A := mul_le_mul_of_nonneg_left hbig (by norm_num)
  obtain ⟨hA1, hNqle⟩ :=
    C4_spec A hAherm hA0 (e / 2) (1 / 4) he2 he2lam (by norm_num) (by norm_num)
  obtain ⟨Nq, hNqdef⟩ : ∃ Nq : ℕ, Nq = LIUQDRIFT.leastNq (LIUQDRIFT.lam A)
      (Fintype.card (Qubits (β + τ))) (e / 2) (1 / 4) := ⟨_, rfl⟩
  rw [← hNqdef] at hA1 hNqle
  have hNqpos : 0 < Nq := by
    rw [hNqdef]
    unfold LIUQDRIFT.leastNq
    exact Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hlogeq : Real.log (2 * ((Fintype.card (Qubits (β + τ)) : ℕ) : ℝ) / (1 / 4)) =
      Real.log (8 * 2 ^ (β + τ)) := by
    rw [card_qubits]
    congr 1
    push_cast
    ring
  rw [hlogeq] at hNqle
  have hNqc : (Nq : ℝ) ≤ cc2 * s * (((β + τ : ℕ) : ℝ) + 1) ^ 2 := by
    have h := nq_bound (β + τ) hlam0 hlamle ha0 hae he0 he4 hs0 hNqle
    calc (Nq : ℝ) ≤ 1000000 * |C4| * s * (((β + τ : ℕ) : ℝ) + 1) ^ 2 := h
      _ ≤ cc2 * s * (((β + τ : ℕ) : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C4_le (Nat.cast_nonneg s))
          (by positivity)
  -- Lemma 8 (`ε = e/2`, `p = 1/2`): a sample that passes both tests (E5)
  rw [card_qubits] at hA1
  have hA1' : LIUQDRIFT.MeetsA1 (LIUQDRIFT.lam A) (2 ^ (β + τ)) (e / 2) (1 / 2 / 2) Nq := by
    rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num]
    exact hA1
  have h8 := LIUQDRIFT.lemma8Sampling (β + τ) ι A hAherm hA0 (fun _ => 2 ^ σ * g)
    (fun _ => σ + 1) Ue hUe (e / 2) (1 / 2) he2 he2lam (by norm_num) (by norm_num) Nq hNqpos hA1'
  obtain ⟨Ks, hKacc, hKwt⟩ := nonempty_of_le_sampleProb (by norm_num : (1 / 2 : ℝ) < 1) h8
  have hacc : ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) Ks - QDRIFT.expI H' 1‖ ≤ e / 2 := by
    have h : ‖LIUQDRIFT.orderedProd (LIUQDRIFT.segment A Nq) Ks -
        QDRIFT.expI (∑ k, A k) 1‖ ≤ e / 2 := hKacc
    rw [hAsum] at h
    exact h
  have hwt : LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks ≤
      2 / (1 / 2) * ∑ _k : ι, (2 : ℝ) ^ σ * g := hKwt
  -- the weighted time: `∑_u ατ_u ≤ 4∑_k α_k ≤ 36C_Aa√D log(8N)` ((E5), (E8))
  have hcg : 0 ≤ (2 : ℝ) ^ σ * g := by positivity
  have hwt3 : LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks ≤
      36 * cA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    have h1 : LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks ≤
        4 * (s * (2 ^ σ * g)) := by
      refine hwt.trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show (2 : ℝ) / (1 / 2) = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hcg) (by norm_num)
    calc LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks
        ≤ 4 * (s * (2 ^ σ * g)) := h1
      _ ≤ 36 * (2 ^ β * g) := four_mul_le hg0 h9D
      _ ≤ 36 * (cA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ))) :=
          mul_le_mul_of_nonneg_left hgD (by norm_num)
      _ = 36 * cA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by ring
  -- (E9): the rounded product is within `e/2 + 16πb2^{−B}∑_u ατ_u ≤ e` of `e^{iH′}`
  have hround : ∀ k, ‖Kt (A k) g B - A k‖ ≤
      16 * Real.pi * 2 ^ τ / 2 ^ B * (2 ^ σ * g) := by
    intro k
    calc ‖Kt (A k) g B - A k‖ ≤ 16 * Real.pi * 2 ^ σ * g * 2 ^ τ / 2 ^ B := (h9 k).2.1
      _ = 16 * Real.pi * 2 ^ τ / 2 ^ B * (2 ^ σ * g) := by ring
  have hE9 : ‖LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt (A k) g B)
        (LIUQDRIFT.time A Nq k)) Ks - QDRIFT.expI H' 1‖ ≤
      e / 2 + 16 * Real.pi * 2 ^ τ / 2 ^ B *
        LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks :=
    eq9 (β + τ) ι A (fun k => Kt (A k) g B) (fun _ => 2 ^ σ * g)
      (16 * Real.pi * 2 ^ τ / 2 ^ B) Nq Ks (QDRIFT.expI H' 1) (e / 2) hAherm hKtherm hround hacc
  have hr0 : 0 ≤ 16 * Real.pi * 2 ^ τ / 2 ^ B := by positivity
  have hVE : ‖LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt (A k) g B)
      (LIUQDRIFT.time A Nq k)) Ks - QDRIFT.expI H' 1‖ ≤ e := by
    have h1 : 16 * Real.pi * 2 ^ τ / 2 ^ B *
        LIUQDRIFT.weightedTime (fun _ => (2 : ℝ) ^ σ * g) A Nq Ks ≤ e / 2 :=
      (mul_le_mul_of_nonneg_left hwt3 hr0).trans (e9_last cA_pos.le ha0 hae hE1)
    calc _ ≤ _ := hE9
      _ ≤ e / 2 + e / 2 := add_le_add le_rfl h1
      _ = e := add_halves e
  -- the product `V` as a list of segments, and (E10)
  have hsegeq : segProd (fun u => Kt (A (Ks u)) g B) (fun u => LIUQDRIFT.time A Nq (Ks u)) =
      LIUQDRIFT.orderedProd (fun k => QDRIFT.expI (Kt (A k) g B) (LIUQDRIFT.time A Nq k)) Ks :=
    (orderedProd_comp (fun k => QDRIFT.expI (Kt (A k) g B) (LIUQDRIFT.time A Nq k)) Ks id).symm
  have hVmem : segProd (fun u => Kt (A (Ks u)) g B) (fun u => LIUQDRIFT.time A Nq (Ks u)) ∈
      unitaryGroup (Qubits (β + τ)) ℂ :=
    orderedProd_mem (fun u => expI_mem (hKtherm (Ks u)) _) id
  have hres : U * Wᴴ = eI (scalarPhase H) • ((realOp Q)ᵀ * QDRIFT.expI H' 1 * realOp Q) := by
    rw [hexpH', conj_conj hQ]
    exact hRdec
  obtain ⟨hmem, -, hn1, hn2⟩ := residualUpdate (β + τ) U W (QDRIFT.expI H' 1)
    (segProd (fun u => Kt (A (Ks u)) g B) (fun u => LIUQDRIFT.time A Nq (Ks u))) Q
    (scalarPhase H) hU hW (expI_mem hH' 1) hVmem hQ hres
  -- the cost of a query: `c₉ · bound14 ≤ c(N√(B/s) + b²B)` (App. E1, first paragraph)
  have hX : 0 ≤ (2 : ℝ) ^ (β + τ) * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B := by positivity
  have hcost : c9 * LIUSELECT.bound14 σ β τ B ≤
      cc2 * ((2 : ℝ) ^ (β + τ) * Real.sqrt (B / s) + ((2 : ℝ) ^ τ) ^ 2 * B) :=
    c9_mul_le (bound14_nonneg σ β τ B) hX (bound14_level hs1 h9D hB) (by norm_num)
  refine ⟨Q, σ, Nq, 2 ^ σ * g, fun u => Kt (A (Ks u)) g B, fun u => LIUQDRIFT.time A Nq (Ks u),
    fun u => Uk (Ks u), hQ, hQc, mul_pos (pow_pos (by norm_num) σ) hgpos, h9D, hNqc,
    fun u => ⟨hKtherm (Ks u), time_nonneg A Nq (Ks u), (hUk (Ks u)).1,
      queryCost_le (hUk (Ks u)).2 hcost⟩, hwt3, hmem, ?_⟩
  rw [hn1, hn2, norm_sub_rev, hsegeq]
  exact hVE

/-- **One refinement level** (App. E1, pp. 21–22; Algorithm 4, lines 3–17, p. 23; App. E2 "Level
contraction", pp. 22–24). -/
theorem levelStep : LevelStep cA cc2 := by
  intro β τ B s U W H a e hU hW hH hP hexp ha he0 he4 hae hs1 hsN hsk hsz hB hE1
  show LevelGood cA cc2 β τ B s U W H a e
  obtain ⟨-, hdata⟩ := residualData (β + τ) (U * Wᴴ) (unitary_residual hU hW)
  obtain ⟨-, -, hH0, hH0tr, hRdec, -, -⟩ := hdata H hH hP hexp
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hD : (0 : ℝ) < 2 ^ β := by positivity
  have hL8 : 0 < Real.log (8 * 2 ^ (β + τ)) := log_eight_pos _
  -- Algorithm 4, line 3: `H₀ = 0`
  by_cases hz : traceless H = 0
  · have hQ1 : (1 : Matrix (Qubits (β + τ)) (Qubits (β + τ)) ℝ)ᵀ * 1 = 1 := by
      rw [transpose_one, one_mul]
    exact levelStep_noSegment hU hW hH hP hexp ha hsz (by rw [hz, norm_zero]; exact he0.le) hQ1
      (basisCircuits_one _)
  -- Lemma 5 at failure parameter `1/8`: the signs, `P` and `H′ = PH₀Pᵀ`
  obtain ⟨σv, τv, hσv, hτv, hblk⟩ :=
    exists_flat_signs (r := β) (m := τ) hH0 hH0tr (δ := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨⟨Q, hQ, hQmap⟩, hconj⟩ :=
    LIUQDRIFT.lemma5Algebra (β + τ) (traceless H) hH0 hH0tr σv τv hσv hτv
  have hPQ : realOp Q = LIUQDRIFT.flatP σv τv := by
    rw [hQmap]
    rfl
  have hQc : BasisCircuits cc2 Q := basisCircuits_flatP hσv hτv hPQ
  obtain ⟨H', hH'def⟩ : ∃ H' : Op (β + τ), H' = realOp Q * traceless H * (realOp Q)ᵀ :=
    ⟨_, rfl⟩
  have hH' : H'.IsHermitian := by
    rw [hH'def]
    exact isHermitian_conj Q hH0
  have hnH' : ‖H'‖ = ‖traceless H‖ := by
    rw [hH'def]
    exact norm_conj hQ _
  have hexpH' : QDRIFT.expI H' 1 = realOp Q * QDRIFT.expI (traceless H) 1 * (realOp Q)ᵀ := by
    rw [hH'def, hPQ]
    exact hconj
  have hblk' : ∀ I J, ‖LIUQDRIFT.blk H' I J‖ ≤
      CA0 * ‖traceless H‖ / Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    intro I J
    have h := hblk I J
    rw [pow_div_inv _ 8 (by norm_num), ← hPQ, ← hH'def] at h
    exact h
  -- `g = max_{I,J} ‖H′_{IJ}‖`
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = gMax (β := β) (τ := τ) H' := ⟨_, rfl⟩
  have hgblk : ∀ I J, ‖LIUQDRIFT.blk H' I J‖ ≤ g := by
    intro I J
    rw [hgdef]
    exact le_gMax H' I J
  have hgle : g ≤ CA0 * ‖traceless H‖ / Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) := by
    rw [hgdef]
    exact gMax_le hblk'
  -- Lemma 6 at failure parameter `1/8`: a good split
  have h6 := LIUQDRIFT.lemma6 β τ H' hH' g hgblk s hs1 (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Ω, mΩ, Pm, asg, hPm, hunif⟩ := LIUQDRIFT.Sanity.exists_uniformAssignment β s hs1
  have hgood := h6.2 Ω Pm asg hunif
  obtain ⟨ω, hω⟩ := nonempty_of_le_measureReal Pm (by norm_num : (1 / 8 : ℝ) < 1) hgood
  obtain ⟨a', ha'def⟩ : ∃ a' : Sym2 (Qubits β) → Fin s, a' = fun p => asg p ω := ⟨_, rfl⟩
  have hsplit : LIUQDRIFT.GoodSplit H' g s (1 / 8) a' := by
    rw [ha'def]
    exact hω
  obtain ⟨hpiece, hsum⟩ := h6.1 a'
  obtain ⟨-, -, hcol, hnorm4⟩ := hsplit
  -- `ℓ ≤ ζ`, `sℓ ≤ D`, and the condition `g ≤ ‖H′‖/√(sℓ)` of Lemma 6's last clause
  have hℓ4 : 4 ≤ LIUQDRIFT.ell β τ s (1 / 8) := four_le_ell hs1
  have hℓζ : LIUQDRIFT.ell β τ s (1 / 8) ≤ zeta (β + τ) := ell_le_zeta hs1 hsN
  have hsℓ : (s : ℝ) * LIUQDRIFT.ell β τ s (1 / 8) ≤ 2 ^ β :=
    (mul_le_mul_of_nonneg_left hℓζ (Nat.cast_nonneg s)).trans hsz
  have hCA2 : (2 : ℝ) ^ β / cA ^ 2 ≤ 2 ^ β / CA0 ^ 2 :=
    div_le_div_of_nonneg_left hD.le (pow_pos CA0_pos 2) (pow_le_pow_left₀ CA0_pos.le CA0_le_cA 2)
  have hgcond : g ≤ ‖H'‖ / Real.sqrt (s * LIUQDRIFT.ell β τ s (1 / 8)) := by
    rw [hnH']
    exact hgle.trans (blockBound_le CA0_pos (norm_nonneg _) hL8 hD hs0 (ell_pos hs1) hℓζ
      (hsk.trans hCA2))
  have hpiece_norm := hnorm4 hgcond
  -- the nonzero pieces `𝓘_l` (Algorithm 4, line 9)
  obtain ⟨A, hAdef⟩ : ∃ A : Nz H' a' → Op (β + τ), A = fun k => LIUQDRIFT.piece H' a' k.1 :=
    ⟨_, rfl⟩
  have hAk : ∀ k, A k = LIUQDRIFT.piece H' a' k.1 := fun k => by rw [hAdef]
  have hAherm : ∀ k, (A k).IsHermitian := fun k => by
    rw [hAk]
    exact hpiece k.1
  have hA0 : ∀ k, A k ≠ 0 := fun k => by
    rw [hAk]
    exact k.2
  have hAsum : ∑ k, A k = H' := by
    simp only [hAk]
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => LIUQDRIFT.piece H' a' k ≠ 0)
      (fun k => by simp) (LIUQDRIFT.piece H' a'), Finset.sum_filter_ne_zero, hsum]
  have hcardι : (Fintype.card (Nz H' a') : ℝ) ≤ s := by
    have h := Fintype.card_subtype_le (fun k : Fin s => LIUQDRIFT.piece H' a' k ≠ 0)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  -- `λ ≤ 4a√(sζ)` and `‖H′‖ ≤ λ` (App. E2, (E8))
  have hpn : ∀ k, ‖A k‖ ≤ 4 * ‖H'‖ * Real.sqrt (LIUQDRIFT.ell β τ s (1 / 8) / s) := fun k => by
    rw [hAk]
    exact hpiece_norm k.1
  have hlamle1 : LIUQDRIFT.lam A ≤
      s * (4 * ‖H'‖ * Real.sqrt (LIUQDRIFT.ell β τ s (1 / 8) / s)) := by
    unfold LIUQDRIFT.lam
    calc ∑ k, ‖A k‖
        ≤ ∑ _k : Nz H' a', 4 * ‖H'‖ * Real.sqrt (LIUQDRIFT.ell β τ s (1 / 8) / s) :=
          Finset.sum_le_sum fun k _ => hpn k
      _ = Fintype.card (Nz H' a') *
            (4 * ‖H'‖ * Real.sqrt (LIUQDRIFT.ell β τ s (1 / 8) / s)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ s * (4 * ‖H'‖ * Real.sqrt (LIUQDRIFT.ell β τ s (1 / 8) / s)) :=
          mul_le_mul_of_nonneg_right hcardι (by positivity)
  have hlamle : LIUQDRIFT.lam A ≤ 4 * a * Real.sqrt (s * zeta (β + τ)) := by
    refine hlamle1.trans ?_
    rw [s_mul_sqrt_div (lt_of_lt_of_le one_pos hs0), hnH']
    have h1 : Real.sqrt (s * LIUQDRIFT.ell β τ s (1 / 8)) ≤ Real.sqrt (s * zeta (β + τ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hℓζ (Nat.cast_nonneg s))
    have h2 : 0 ≤ Real.sqrt (s * LIUQDRIFT.ell β τ s (1 / 8)) := Real.sqrt_nonneg _
    calc 4 * ‖traceless H‖ * Real.sqrt (s * LIUQDRIFT.ell β τ s (1 / 8))
        ≤ 4 * a * Real.sqrt (s * LIUQDRIFT.ell β τ s (1 / 8)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) h2
      _ ≤ 4 * a * Real.sqrt (s * zeta (β + τ)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) ha0)
  have hH'lam : ‖H'‖ ≤ LIUQDRIFT.lam A := by
    have h : ‖H'‖ = ‖∑ k, A k‖ := by rw [hAsum]
    rw [h]
    exact norm_sum_le _ _
  -- Algorithm 4, line 13: `λ < e/4` gives `V = I`
  by_cases hsmall : LIUQDRIFT.lam A < e / 4
  · refine levelStep_noSegment hU hW hH hP hexp ha hsz ?_ hQ hQc
    rw [← hnH']
    exact (hH'lam.trans hsmall.le).trans (div_le_self he0.le (by norm_num))
  have hbig : e / 4 ≤ LIUQDRIFT.lam A := not_lt.1 hsmall
  have hlampos : 0 < LIUQDRIFT.lam A := lt_of_lt_of_le (div_pos he0 (by norm_num)) hbig
  obtain ⟨k₀⟩ : Nonempty (Nz H' a') := by
    by_contra hne
    have hemp : IsEmpty (Nz H' a') := not_nonempty_iff.1 hne
    have h0 : LIUQDRIFT.lam A = 0 := by
      unfold LIUQDRIFT.lam
      exact Finset.sum_of_isEmpty _
    exact hlampos.ne' h0
  have hgpos : 0 < g := by
    rw [hgdef]
    exact gMax_pos (ne_zero_of_piece_ne_zero k₀.2)
  -- `m = 2^σ`, the least power of two with `m ≥ m₀ + 1`; `ms ≤ 9D` (App. E1)
  have hex : ∃ σ : ℕ, LIUQDRIFT.m0 β τ s (1 / 8) + 1 ≤ (2 : ℝ) ^ σ := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (LIUQDRIFT.m0 β τ s (1 / 8) + 1)
      (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ, σ = Nat.find hex := ⟨_, rfl⟩
  have hσ : LIUQDRIFT.m0 β τ s (1 / 8) + 1 ≤ (2 : ℝ) ^ σ := by
    rw [hσdef]
    exact Nat.find_spec hex
  have hmin : ∀ σ' < σ, (2 : ℝ) ^ σ' < LIUQDRIFT.m0 β τ s (1 / 8) + 1 := by
    intro σ' h
    rw [hσdef] at h
    exact not_le.1 (Nat.find_min hex h)
  have hm0eq : LIUQDRIFT.m0 β τ s (1 / 8) = 2 ^ β / s +
      Real.sqrt (2 * 2 ^ β * LIUQDRIFT.ell β τ s (1 / 8) / s) + LIUQDRIFT.ell β τ s (1 / 8) :=
    rfl
  have h9D : (2 : ℝ) ^ σ * s ≤ 9 * 2 ^ β :=
    pow_mul_s_le hD.le hℓ4 hs0 hsℓ (fun σ' h => by rw [← hm0eq]; exact hmin σ' h)
  have hcolK : ∀ k J, (LIUSELECT.colCount (A k) J : ℝ) ≤ LIUQDRIFT.m0 β τ s (1 / 8) := by
    intro k J
    rw [hAk]
    exact hcol k.1 J
  have hblkK : ∀ k I J, ‖LIUSELECT.blk (A k) I J‖ ≤ g := by
    intro k I J
    rw [hAk]
    exact (norm_blk_piece_le H' a' k.1 I J).trans (hgblk I J)
  have hgD : (2 : ℝ) ^ β * g ≤ cA * a * Real.sqrt (2 ^ β) * Real.log (8 * 2 ^ (β + τ)) :=
    pow_mul_g_le hL8.le (norm_nonneg _) ha hgle
  exact levelStep_sampled A hU hW hRdec hQ hQc hH' hexpH' hAherm hA0 hAsum hcardι hgpos hblkK hgD
    hcolK hσ hmin h9D hlamle hbig ha0 he0 he4 hae hs1 hB hE1

end

end QAlgLib.LIUUSYN
