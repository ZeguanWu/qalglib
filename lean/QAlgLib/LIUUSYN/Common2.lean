import QAlgLib.LIUUSYN.Arith2
import QAlgLib.LIUUSYN.MainPart1
import QAlgLib.LIUQDRIFT.Main
import QAlgLib.LIUQDRIFT.Sanity
import QAlgLib.LIUQDRIFT.Sanity2
import QAlgLib.LIUSELECT.Lemma9
import QAlgLib.CTMODEL.Sanity

/-!
# LIUUSYN, part 2: the constants and the steps a level and a correction share

The constants of part 2 are taken from the input items before any data: `C_A` of Lemma 5's Eq. (12)
and the constant of Lemma 5's circuits (item `LIUQDRIFT`), the constant of Lemma 9 (item `LIUSELECT`)
and the constant of Lemma 4 (item `LIUQDRIFT`). Part 2's `C_A` is `max C_A 1` and its `c` is
`2|c₅| + 6|c₉| + 10⁶|C₄|`.

The shared steps: a test passed with positive probability has a passing outcome (the reading of
Algorithm 4's trials as existence, Q2); Lemma 5's signs; the change of basis and its circuits (Q4);
the largest block norm `g = max_{I,J}‖H′_{IJ}‖`; the blocks of a piece of Lemma 6; ordered products of
unitaries; the per-query cost with the larger constant.
-/

namespace QAlgLib.LIUUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The constants -/

/-- `C_A` of Lemma 5's Eq. (12) (item `LIUQDRIFT`, `lemma5BlockBound`). -/
def CA0 : ℝ := Classical.choose LIUQDRIFT.lemma5BlockBound

/-- The constant of Lemma 5's circuits: `2c₅√N` T gates and `c₅√N` ancillas (item `LIUQDRIFT`,
`hasExactImpl_flatP`). -/
def c5 : ℝ := Classical.choose LIUQDRIFT.hasExactImpl_flatP

/-- Lemma 9's constant (item `LIUSELECT`). -/
def c9 : ℝ := Classical.choose LIUSELECT.lemma9

/-- Lemma 4's constant (item `LIUQDRIFT`). -/
def C4 : ℝ := Classical.choose LIUQDRIFT.lemma4

/-- Part 2's `C_A`. -/
def cA : ℝ := max CA0 1

/-- Part 2's `c`. -/
def cc2 : ℝ := 2 * |c5| + 6 * |c9| + 1000000 * |C4|

lemma CA0_pos : 0 < CA0 := (Classical.choose_spec LIUQDRIFT.lemma5BlockBound).1

lemma one_le_cA : 1 ≤ cA := le_max_right _ _

lemma CA0_le_cA : CA0 ≤ cA := le_max_left _ _

lemma cA_pos : 0 < cA := lt_of_lt_of_le one_pos one_le_cA

lemma cc2_nonneg : 0 ≤ cc2 := by
  unfold cc2
  positivity

lemma two_c5_le : 2 * |c5| ≤ cc2 := by
  unfold cc2
  have := abs_nonneg c9
  have := abs_nonneg C4
  linarith

lemma six_c9_le : 6 * |c9| ≤ cc2 := by
  unfold cc2
  have := abs_nonneg c5
  have := abs_nonneg C4
  linarith

lemma C4_le : 1000000 * |C4| ≤ cc2 := by
  unfold cc2
  have := abs_nonneg c5
  have := abs_nonneg c9
  linarith

/-- Lemma 5's circuits with the constant `c₅`. -/
lemma c5_spec (n : ℕ) (σ τ : Qubits n → ℝ) (hσ : LIUQDRIFT.IsSignVector σ)
    (hτ : LIUQDRIFT.IsSignVector τ) :
    ∃ ℓ a : ℕ, (ℓ : ℝ) ≤ 2 * c5 * Real.sqrt (2 ^ n) ∧ (a : ℝ) ≤ c5 * Real.sqrt (2 ^ n) ∧
      HasExactImpl (LIUQDRIFT.flatP σ τ) ℓ a :=
  Classical.choose_spec LIUQDRIFT.hasExactImpl_flatP n σ τ hσ hτ

/-- Lemma 9 with the constant `c₉`; the four exact queries are `QueryCost`. -/
lemma c9_spec (β τ : ℕ) : ∃ Kt : Op (β + τ) → ℝ → ℕ → Op (β + τ),
    ∀ (K : Op (β + τ)) (g m₀ : ℝ) (σ B : ℕ), Kᴴ = K → 0 < g →
      (∀ I J, ‖LIUSELECT.blk K I J‖ ≤ g) → (∀ J, (LIUSELECT.colCount K J : ℝ) ≤ m₀) →
      m₀ + 1 ≤ (2 : ℝ) ^ σ → (∀ σ' < σ, (2 : ℝ) ^ σ' < m₀ + 1) → τ + 3 ≤ B →
      (Kt K g B)ᴴ = Kt K g B ∧
      ‖Kt K g B - K‖ ≤ 16 * Real.pi * 2 ^ σ * g * 2 ^ τ / 2 ^ B ∧
      ∃ U : Op ((σ + 1) + (β + τ)),
        BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (Kt K g B) U ∧
        QueryCost c9 (LIUSELECT.bound14 σ β τ B) B U :=
  Classical.choose_spec LIUSELECT.lemma9 β τ

/-- Lemma 4's first clause with the constant `C₄`. -/
lemma C4_spec {X : Type} [Fintype X] [DecidableEq X] {ι : Type} [Fintype ι]
    (A : ι → Matrix X X ℂ) (hA : ∀ k, (A k).IsHermitian) (hA0 : ∀ k, A k ≠ 0) (ε δ : ℝ)
    (hε : 0 < ε) (hε4 : ε ≤ 4 * LIUQDRIFT.lam A) (hδ0 : 0 < δ) (hδ : δ < 1) :
    LIUQDRIFT.MeetsA1 (LIUQDRIFT.lam A) (Fintype.card X) ε δ
        (LIUQDRIFT.leastNq (LIUQDRIFT.lam A) (Fintype.card X) ε δ) ∧
      (LIUQDRIFT.leastNq (LIUQDRIFT.lam A) (Fintype.card X) ε δ : ℝ) ≤
        C4 * (LIUQDRIFT.lam A ^ 2 / ε ^ 2 * Real.log (2 * Fintype.card X / δ) +
          LIUQDRIFT.lam A ^ 2 / ε) :=
  (Classical.choose_spec LIUQDRIFT.lemma4 X ι A hA hA0 ε δ hε hε4 hδ0 hδ).1

/-! ## Passing outcomes exist -/

/-- An event of probability at least `1 − δ > 0` is nonempty. -/
lemma nonempty_of_le_measureReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {δ : ℝ}
    (hδ : δ < 1) {S : Set Ω} (h : 1 - δ ≤ μ.real S) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, measureReal_empty] at h
    linarith
  · exact hne

/-- A set of samples of probability at least `1 − p > 0` is nonempty. -/
lemma nonempty_of_le_sampleProb {A : Type*} [Fintype A] {q : A → ℝ} {N : ℕ} {E : Set (Fin N → A)}
    {p : ℝ} (hp : p < 1) (h : 1 - p ≤ KPTOMO.sampleProb q N E) : E.Nonempty := by
  rcases E.eq_empty_or_nonempty with h0 | hne
  · rw [h0] at h
    have h1 : KPTOMO.sampleProb q N ∅ = 0 := by
      simp [KPTOMO.sampleProb]
    linarith
  · exact hne

/-- **Lemma 5's signs at failure parameter `δ`**: sign vectors `σ, τ` exist such that every block of
`PHPᵀ` has norm at most `C_A‖H‖ log(N/δ)/√D`. -/
lemma exists_flat_signs {r m : ℕ} {H : Op (r + m)} (hH : H.IsHermitian) (htr : H.trace = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ σ τ : Qubits (r + m) → ℝ, LIUQDRIFT.IsSignVector σ ∧ LIUQDRIFT.IsSignVector τ ∧
      ∀ I J : Qubits r,
        ‖LIUQDRIFT.blk (LIUQDRIFT.flatP σ τ * H * (LIUQDRIFT.flatP σ τ)ᵀ) I J‖ ≤
          CA0 * ‖H‖ / Real.sqrt (2 ^ r) * Real.log (2 ^ (r + m) / δ) := by
  obtain ⟨Ω, _, μ, _, σv, τv, hrad, hsign⟩ := LIUQDRIFT.Sanity2.exists_signPair (r + m)
  have h := (Classical.choose_spec LIUQDRIFT.lemma5BlockBound).2 r m H hH htr δ hδ0 hδ Ω μ σv τv
    hrad
  obtain ⟨ω, hω⟩ := nonempty_of_le_measureReal μ (by linarith : δ < 1) h
  exact ⟨fun x => σv x ω, fun x => τv x ω, (hsign ω).1, (hsign ω).2, hω⟩

/-! ## The change of basis -/

/-- `Pᵀ(PXPᵀ)P = X` for `P = realOp Q`, `QᵀQ = 1`. -/
lemma conj_conj {n : ℕ} {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) (X : Op n) :
    (realOp Q)ᵀ * (realOp Q * X * (realOp Q)ᵀ) * realOp Q = X := by
  have h := realOp_transpose_mul hQ
  calc (realOp Q)ᵀ * (realOp Q * X * (realOp Q)ᵀ) * realOp Q
      = ((realOp Q)ᵀ * realOp Q) * X * ((realOp Q)ᵀ * realOp Q) := by simp only [mul_assoc]
    _ = X := by rw [h, one_mul, mul_one]

lemma isHermitian_conj {n : ℕ} (Q : Matrix (Qubits n) (Qubits n) ℝ) {X : Op n}
    (hX : X.IsHermitian) : (realOp Q * X * (realOp Q)ᵀ).IsHermitian := by
  show (realOp Q * X * (realOp Q)ᵀ)ᴴ = realOp Q * X * (realOp Q)ᵀ
  rw [conjTranspose_mul, conjTranspose_mul, realOp_transpose_conjTranspose, hX.eq,
    realOp_conjTranspose, mul_assoc]

lemma norm_conj {n : ℕ} {Q : Matrix (Qubits n) (Qubits n) ℝ} (hQ : Qᵀ * Q = 1) (X : Op n) :
    ‖realOp Q * X * (realOp Q)ᵀ‖ = ‖X‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (realOp_transpose_mem_unitaryGroup hQ),
    CStarRing.norm_mem_unitary_mul _ (realOp_mem_unitaryGroup hQ)]

/-- **Q4**: Lemma 5's `P` and `Pᵀ` have circuits with at most `c√N` T gates and ancillas. -/
lemma basisCircuits_flatP {n : ℕ} {σ τ : Qubits n → ℝ} (hσ : LIUQDRIFT.IsSignVector σ)
    (hτ : LIUQDRIFT.IsSignVector τ) {Q : Matrix (Qubits n) (Qubits n) ℝ}
    (hQ : realOp Q = LIUQDRIFT.flatP σ τ) : BasisCircuits cc2 Q := by
  have hs : (0 : ℝ) ≤ Real.sqrt (2 ^ n) := Real.sqrt_nonneg _
  have h2 := two_c5_le
  have habs := le_abs_self c5
  have habs0 := abs_nonneg c5
  have key : ∀ σ' τ' : Qubits n → ℝ, LIUQDRIFT.IsSignVector σ' → LIUQDRIFT.IsSignVector τ' →
      ∃ ℓ m : ℕ, (ℓ : ℝ) ≤ cc2 * Real.sqrt (2 ^ n) ∧ (m : ℝ) ≤ cc2 * Real.sqrt (2 ^ n) ∧
        HasExactImpl (LIUQDRIFT.flatP σ' τ') ℓ m := by
    intro σ' τ' h1 h1'
    obtain ⟨ℓ, a, hℓ, ha, himpl⟩ := c5_spec n σ' τ' h1 h1'
    refine ⟨ℓ, a, hℓ.trans ?_, ha.trans ?_, himpl⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hs
    · exact mul_le_mul_of_nonneg_right (by linarith) hs
  unfold BasisCircuits
  rw [hQ, LIUQDRIFT.flatP_transpose]
  exact ⟨key σ τ hσ hτ, key τ σ hτ hσ⟩

/-- Algorithm 4's `P = I` (lines 3 and 21) has the empty circuit. -/
lemma basisCircuits_one (n : ℕ) : BasisCircuits cc2 (1 : Matrix (Qubits n) (Qubits n) ℝ) := by
  have h0 : (0 : ℝ) ≤ cc2 * Real.sqrt (2 ^ n) := mul_nonneg cc2_nonneg (Real.sqrt_nonneg _)
  unfold BasisCircuits
  rw [realOp_one_eq, transpose_one]
  exact ⟨⟨0, 0, by simpa using h0, by simpa using h0, hasExactImpl_one n 0⟩,
    ⟨0, 0, by simpa using h0, by simpa using h0, hasExactImpl_one n 0⟩⟩

/-! ## The largest block norm -/

/-- `g = max_{I,J} ‖H_{IJ}‖`. -/
def gMax {β τ : ℕ} (H : Op (β + τ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Qubits β × Qubits β => ‖LIUQDRIFT.blk H p.1 p.2‖

lemma le_gMax {β τ : ℕ} (H : Op (β + τ)) (I J : Qubits β) : ‖LIUQDRIFT.blk H I J‖ ≤ gMax H :=
  Finset.le_sup' (fun p : Qubits β × Qubits β => ‖LIUQDRIFT.blk H p.1 p.2‖) (Finset.mem_univ (I, J))

lemma gMax_le {β τ : ℕ} {H : Op (β + τ)} {x : ℝ} (h : ∀ I J, ‖LIUQDRIFT.blk H I J‖ ≤ x) :
    gMax H ≤ x :=
  Finset.sup'_le _ _ fun p _ => h p.1 p.2

/-- A nonzero `H` has a nonzero block, so `g > 0` (Lemma 9's hypothesis). -/
lemma gMax_pos {β τ : ℕ} {H : Op (β + τ)} (hH : H ≠ 0) : 0 < gMax H := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, H x y ≠ 0 := by
    by_contra h
    apply hH
    ext x y
    by_contra hne
    exact h ⟨x, y, hne⟩
  have hb : LIUQDRIFT.blk H (fun i => x (Fin.castAdd τ i)) (fun i => y (Fin.castAdd τ i)) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 (fun i => x (Fin.natAdd β i))) (fun i => y (Fin.natAdd β i))
    simp only [LIUQDRIFT.blk, Matrix.of_apply, Fin.append_castAdd_natAdd, Matrix.zero_apply] at h1
    exact hxy h1
  exact lt_of_lt_of_le (norm_pos_iff.2 hb) (le_gMax H _ _)

/-! ## The pieces of Lemma 6 -/

lemma blk_piece {r m s : ℕ} (H : Op (r + m)) (a : Sym2 (Qubits r) → Fin s) (k : Fin s)
    (I J : Qubits r) :
    LIUQDRIFT.blk (LIUQDRIFT.piece H a k) I J =
      if a s(I, J) = k then LIUQDRIFT.blk H I J else 0 := by
  ext y y'
  by_cases h : a s(I, J) = k <;> simp [LIUQDRIFT.blk, LIUQDRIFT.piece, LIUQDRIFT.label_append, h]

lemma norm_blk_piece_le {r m s : ℕ} (H : Op (r + m)) (a : Sym2 (Qubits r) → Fin s) (k : Fin s)
    (I J : Qubits r) : ‖LIUQDRIFT.blk (LIUQDRIFT.piece H a k) I J‖ ≤ ‖LIUQDRIFT.blk H I J‖ := by
  rw [blk_piece]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

lemma ne_zero_of_piece_ne_zero {r m s : ℕ} {H : Op (r + m)} {a : Sym2 (Qubits r) → Fin s}
    {k : Fin s} (h : LIUQDRIFT.piece H a k ≠ 0) : H ≠ 0 := by
  rintro rfl
  apply h
  ext x y
  simp [LIUQDRIFT.piece]

/-- The nonzero pieces `𝓘_l` of a split (Algorithm 4, line 9). -/
abbrev Nz {r m s : ℕ} (H : Op (r + m)) (a : Sym2 (Qubits r) → Fin s) : Type :=
  {k : Fin s // LIUQDRIFT.piece H a k ≠ 0}

/-! ## Ordered products -/

/-- Reindexing an ordered product. -/
lemma orderedProd_comp {X : Type*} [Fintype X] [DecidableEq X] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (V : ι → Matrix X X ℂ) (f : κ → ι) :
    ∀ {N : ℕ} (g : Fin N → κ),
      LIUQDRIFT.orderedProd V (fun u => f (g u)) = LIUQDRIFT.orderedProd (fun k => V (f k)) g
  | 0, _ => rfl
  | N + 1, g => by
    have ih := orderedProd_comp V f (Fin.init g)
    show V (f (g (Fin.last N))) * LIUQDRIFT.orderedProd V (Fin.init fun u => f (g u)) =
      V (f (g (Fin.last N))) * LIUQDRIFT.orderedProd (fun k => V (f k)) (Fin.init g)
    rw [← ih]
    rfl

/-- An ordered product of unitaries is unitary. -/
lemma orderedProd_mem {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]
    {V : ι → Matrix X X ℂ} (hV : ∀ k, V k ∈ unitaryGroup X ℂ) :
    ∀ {N : ℕ} (g : Fin N → ι), LIUQDRIFT.orderedProd V g ∈ unitaryGroup X ℂ
  | 0, _ => one_mem _
  | _ + 1, g => Submonoid.mul_mem _ (hV _) (orderedProd_mem hV (Fin.init g))

lemma expI_mem {n : ℕ} {K : Op n} (hK : K.IsHermitian) (t : ℝ) :
    QDRIFT.expI K t ∈ unitaryGroup (Qubits n) ℂ :=
  Matrix.mem_unitaryGroup_iff'.2 (by rw [star_eq_conjTranspose]; exact QDRIFT.expI_unitary hK t)

/-! ## Costs -/

lemma costExactOp_le {c c' bnd bnd' : ℝ} {n B : ℕ} {U : Op n}
    (h : LIUSELECT.CostExactOp c bnd B U) (hle : c * bnd ≤ c' * bnd') :
    LIUSELECT.CostExactOp c' bnd' B U := by
  obtain ⟨w, C, h1, h2, h3⟩ := h
  exact ⟨w, C, h1.trans hle, h2.trans hle, h3⟩

lemma queryCost_le {c c' bnd bnd' : ℝ} {n B : ℕ} {U : Op n} (h : QueryCost c bnd B U)
    (hle : c * bnd ≤ c' * bnd') : QueryCost c' bnd' B U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨costExactOp_le h1 hle, costExactOp_le h2 hle, costExactOp_le h3 hle,
    costExactOp_le h4 hle⟩

lemma c9_mul_le {bnd X k : ℝ} (hbnd0 : 0 ≤ bnd) (hX : 0 ≤ X) (hbnd : bnd ≤ k * X) (hk : k ≤ 6) :
    c9 * bnd ≤ cc2 * X := by
  have h6 := six_c9_le
  have ha := abs_nonneg c9
  calc c9 * bnd ≤ |c9| * bnd := mul_le_mul_of_nonneg_right (le_abs_self _) hbnd0
    _ ≤ |c9| * (k * X) := mul_le_mul_of_nonneg_left hbnd ha
    _ ≤ |c9| * (6 * X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hX) ha
    _ = (6 * |c9|) * X := by ring
    _ ≤ cc2 * X := mul_le_mul_of_nonneg_right h6 hX

lemma bound14_nonneg (σ β τ B : ℕ) : 0 ≤ LIUSELECT.bound14 σ β τ B := by
  unfold LIUSELECT.bound14
  positivity

end

end QAlgLib.LIUUSYN
