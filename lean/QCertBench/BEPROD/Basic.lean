import QCertBench.BEPROD.Statement
import QCertBench.BLOCKENC.Basic
import QCertBench.LCUEXACT.Basic

/-!
# BEPROD: the block of a product and the three error bounds

The proofs are GSLW's (arXiv:1806.01838v1, §4.4, pp. 47–48).

* **Lemma 53.** `block_prodOp` is the first equality of the display. `norm_mul_sub_le` is
  `AB − ÃB̃ = (A − Ã)B + Ã(B − B̃)` with the triangle inequality. `lemma53` uses it with
  `‖B‖ ≤ β + ε` (`BLOCKENC.normBound`), `lemma53Printed` with `‖B‖ ≤ β`.
* **Lemma 54.** `block_mul_eq` is the "Observe that" display: inserting `I = P + Q` between `U` and
  `V` splits the block of `UV` into the product of the blocks and the leak, written
  `(QU†J)† (QVJ)`, for `J = |0⟩^{⊗a} ⊗ I` and `Q = I − JJ†`. This is the operator form of the
  source's Cauchy–Schwarz line, and `‖X†Y‖ ≤ ‖X‖‖Y‖` replaces it. `leak_conjTranspose_mul_self` and
  `norm_one_sub_block_le` are the source's `1 − ‖…‖²` and its bound, in operator form:
  `‖QVJ‖² = ‖I − B̃†B̃‖ ≤ 2ε`, for all `ε ≥ 0` (issue BE-7).
* **Corollary 55.** `tree` is the binary tree for `2^k` factors, and `corollary55` pads with
  identities up to `2^k` factors for `2^{k−1} ≤ K < 2^k`.

Lemmas that later items can reuse: `isBlockEncoding_mono`, `isBlockEncoding_conjTranspose`,
`prodOp_mem_unitaryGroup`, `embed_wiresU_apply`, `embed_wiresV_apply`, `block_prodOp`,
`norm_mul_sub_le`, `block_mul_eq`, `norm_leak_le`, `tree`.
-/

namespace QCertBench.BEPROD

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a b s : ℕ}

/-! ## Block-encodings -/

/-- A block-encoding stays one for every larger error. -/
lemma isBlockEncoding_mono {α ε ε' : ℝ} {A : Op s} {U : Op (a + s)}
    (h : IsBlockEncoding α a ε A U) (hε : ε ≤ ε') : IsBlockEncoding α a ε' A U :=
  ⟨h.1, h.2.1, h.2.2.1.trans hε, h.2.2.2.trans hε⟩

lemma block_conjTranspose (U : Op (a + s)) : block Uᴴ = (block U)ᴴ := by
  simp only [block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- `U†` is a block-encoding of `A†`, with the same parameters. -/
lemma isBlockEncoding_conjTranspose {α ε : ℝ} {A : Op s} {U : Op (a + s)}
    (h : IsBlockEncoding α a ε A U) : IsBlockEncoding α a ε Aᴴ Uᴴ := by
  obtain ⟨hU, hα, hε, hn⟩ := h
  refine ⟨?_, hα, hε, ?_⟩
  · rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  · have : Aᴴ - (α : ℂ) • block Uᴴ = (A - (α : ℂ) • block U)ᴴ := by
      rw [block_conjTranspose, conjTranspose_sub, conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal]
    rw [this, l2_opNorm_conjTranspose]
    exact hn

/-! ## The labels of the three registers of Lemma 53 -/

lemma wiresU_val (i : Fin (a + s)) :
    ((wiresU a b s i : Fin (a + b + s)) : ℕ) = if i.val < a then i.val else i.val + b := by
  change ((if i.val < a then _ else _ : Fin (a + b + s)) : ℕ) = _
  split_ifs <;> rfl

lemma wiresV_val (j : Fin (b + s)) : ((wiresV a b s j : Fin (a + b + s)) : ℕ) = a + j.val :=
  rfl

lemma wiresU_castAdd (i : Fin a) :
    wiresU a b s (Fin.castAdd s i) = Fin.castAdd s (Fin.castAdd b i) := by
  apply Fin.ext
  rw [wiresU_val, Fin.val_castAdd, ite_eq_left i.isLt, Fin.val_castAdd, Fin.val_castAdd]

lemma wiresU_natAdd (j : Fin s) : wiresU a b s (Fin.natAdd a j) = Fin.natAdd (a + b) j := by
  apply Fin.ext
  rw [wiresU_val, Fin.val_natAdd, ite_eq_right (by omega), Fin.val_natAdd]
  omega

lemma wiresV_castAdd (i : Fin b) :
    wiresV a b s (Fin.castAdd s i) = Fin.castAdd s (Fin.natAdd a i) :=
  Fin.ext rfl

lemma wiresV_natAdd (j : Fin s) : wiresV a b s (Fin.natAdd b j) = Fin.natAdd (a + b) j := by
  apply Fin.ext
  rw [wiresV_val, Fin.val_natAdd, Fin.val_natAdd]
  omega

lemma append_comp_wiresU (t : Qubits a) (r : Qubits b) (y : Qubits s) :
    Fin.append (Fin.append t r) y ∘ wiresU a b s = Fin.append t y := by
  refine (eq_append_iff _ t y).2 ⟨funext fun i => ?_, funext fun j => ?_⟩
  · simp only [Function.comp_apply, wiresU_castAdd, Fin.append_left]
  · simp only [Function.comp_apply, wiresU_natAdd, Fin.append_right]

lemma append_comp_wiresV (t : Qubits a) (r : Qubits b) (y : Qubits s) :
    Fin.append (Fin.append t r) y ∘ wiresV a b s = Fin.append r y := by
  refine (eq_append_iff _ r y).2 ⟨funext fun i => ?_, funext fun j => ?_⟩
  · simp only [Function.comp_apply, wiresV_castAdd, Fin.append_left, Fin.append_right]
  · simp only [Function.comp_apply, wiresV_natAdd, Fin.append_right]

/-- Off `U`'s wires are exactly `V`'s ancillas. -/
lemma agree_wiresU_iff (t t' : Qubits a) (r r' : Qubits b) (y y' : Qubits s) :
    Agree (wiresU a b s) (Fin.append (Fin.append t r) y) (Fin.append (Fin.append t' r') y') ↔
      r = r' := by
  constructor
  · intro h
    funext i
    have hne : ∀ k, wiresU a b s k ≠ Fin.castAdd s (Fin.natAdd a i) := by
      intro k hk
      have hv := congrArg Fin.val hk
      have hi := i.isLt
      rw [wiresU_val, Fin.val_castAdd, Fin.val_natAdd] at hv
      split_ifs at hv <;> omega
    have := h _ hne
    simpa only [Fin.append_left, Fin.append_right] using this
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left i => exact absurd (wiresU_castAdd i) (hj _)
      | right i => simp only [Fin.append_left, Fin.append_right]
    | right j => exact absurd (wiresU_natAdd j) (hj _)

/-- Off `V`'s wires are exactly `U`'s ancillas. -/
lemma agree_wiresV_iff (t t' : Qubits a) (r r' : Qubits b) (y y' : Qubits s) :
    Agree (wiresV a b s) (Fin.append (Fin.append t r) y) (Fin.append (Fin.append t' r') y') ↔
      t = t' := by
  constructor
  · intro h
    funext i
    have hne : ∀ k, wiresV a b s k ≠ Fin.castAdd s (Fin.castAdd b i) := by
      intro k hk
      have hv := congrArg Fin.val hk
      have hi := i.isLt
      rw [wiresV_val, Fin.val_castAdd, Fin.val_castAdd] at hv
      omega
    have := h _ hne
    simpa only [Fin.append_left] using this
  · rintro rfl j hj
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left i => simp only [Fin.append_left]
      | right i => exact absurd (wiresV_castAdd i) (hj _)
    | right j => exact absurd (wiresV_natAdd j) (hj _)

/-- `U` on its wires: the entry on the labels `(t, r, y)`, `(t', r', y')` is `δ_{rr'} U_{ty, t'y'}`. -/
lemma embed_wiresU_apply (U : Op (a + s)) (t t' : Qubits a) (r r' : Qubits b) (y y' : Qubits s) :
    embed (wiresU a b s) U (Fin.append (Fin.append t r) y) (Fin.append (Fin.append t' r') y') =
      (1 : Op b) r r' * U (Fin.append t y) (Fin.append t' y') := by
  rw [embed_apply, append_comp_wiresU, append_comp_wiresU]
  by_cases h : r = r'
  · rw [ite_eq_left ((agree_wiresU_iff ..).2 h), h, Matrix.one_apply_eq, one_mul]
  · rw [ite_eq_right fun h' => h ((agree_wiresU_iff ..).1 h'), Matrix.one_apply_ne h, zero_mul]

/-- `V` on its wires: the entry on the labels `(t, r, y)`, `(t', r', y')` is `δ_{tt'} V_{ry, r'y'}`. -/
lemma embed_wiresV_apply (V : Op (b + s)) (t t' : Qubits a) (r r' : Qubits b) (y y' : Qubits s) :
    embed (wiresV a b s) V (Fin.append (Fin.append t r) y) (Fin.append (Fin.append t' r') y') =
      (1 : Op a) t t' * V (Fin.append r y) (Fin.append r' y') := by
  rw [embed_apply, append_comp_wiresV, append_comp_wiresV]
  by_cases h : t = t'
  · rw [ite_eq_left ((agree_wiresV_iff ..).2 h), h, Matrix.one_apply_eq, one_mul]
  · rw [ite_eq_right fun h' => h ((agree_wiresV_iff ..).1 h'), Matrix.one_apply_ne h, zero_mul]

lemma zero_eq_append' : (0 : Qubits (a + b)) = Fin.append (0 : Qubits a) (0 : Qubits b) :=
  (eq_append_iff _ _ _).2 ⟨rfl, rfl⟩

/-- **The first equality of the display in the proof of GSLW Lemma 53**, without its scalars: only
the label `0` of both ancilla registers survives in the middle of the product. -/
theorem block_prodOp (U : Op (a + s)) (V : Op (b + s)) :
    block (prodOp U V) = block U * block V := by
  ext y y'
  rw [block_apply, zero_eq_append', prodOp, Matrix.mul_apply, Matrix.mul_apply,
    sum_append (b := a + b), sum_append (b := a) (s := b)]
  simp only [embed_wiresU_apply, embed_wiresV_apply, block_apply]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [Matrix.one_apply_ne (Ne.symm hr)]
    simp
  · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun w _ => ?_
    rw [Matrix.one_apply_ne ht]
    simp
  · simp

theorem blockProduct : BlockProduct :=
  fun _ _ _ U V => block_prodOp U V

lemma prodOp_mem_unitaryGroup {U : Op (a + s)} {V : Op (b + s)}
    (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) (hV : V ∈ unitaryGroup (Qubits (b + s)) ℂ) :
    prodOp U V ∈ unitaryGroup (Qubits (a + b + s)) ℂ :=
  mul_mem (embed_mem_unitaryGroup _ hU) (embed_mem_unitaryGroup _ hV)

/-! ## The triangle inequality of Lemma 53 -/

/-- `AB − ÃB̃ = (A − Ã)B + Ã(B − B̃)`, with the triangle inequality. -/
lemma norm_mul_sub_le (A A' B B' : Op s) :
    ‖A * B - A' * B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
  have h : A * B - A' * B' = (A - A') * B + A' * (B - B') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))

/-- The proof of GSLW Lemma 53 up to its use of a bound `c` on `‖B‖`: the error is `δc + αε`. -/
lemma norm_sub_prodOp_le {α β δ ε c : ℝ} {A B : Op s} {U : Op (a + s)} {V : Op (b + s)}
    (hA : IsBlockEncoding α a δ A U) (hB : IsBlockEncoding β b ε B V) (hc : ‖B‖ ≤ c) :
    ‖A * B - ((α * β : ℝ) : ℂ) • block (prodOp U V)‖ ≤ δ * c + α * ε := by
  obtain ⟨hU, hα, hδ, hnA⟩ := hA
  obtain ⟨_, _, _, hnB⟩ := hB
  have hsplit : ((α * β : ℝ) : ℂ) • block (prodOp U V) =
      ((α : ℂ) • block U) * ((β : ℂ) • block V) := by
    rw [block_prodOp, smul_mul_smul_comm, Complex.ofReal_mul]
  have hAt : ‖(α : ℂ) • block U‖ ≤ α := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    calc α * ‖block U‖ ≤ α * 1 := mul_le_mul_of_nonneg_left (norm_block_le_one hU) hα.le
      _ = α := mul_one α
  rw [hsplit]
  calc _ ≤ ‖A - (α : ℂ) • block U‖ * ‖B‖ + ‖(α : ℂ) • block U‖ * ‖B - (β : ℂ) • block V‖ :=
        norm_mul_sub_le _ _ _ _
    _ ≤ δ * c + α * ε := by
        gcongr

/-- **GSLW Lemma 53, with the error the proof's triangle inequality gives** (issue BE-1). -/
theorem lemma53 : Lemma53 := by
  intro s a b α β δ ε A B U V hA hB
  have hb := normBound _ _ _ _ _ _ hB
  have h := norm_sub_prodOp_le hA hB hb
  refine ⟨prodOp_mem_unitaryGroup hA.1 hB.1, mul_pos hA.2.1 hB.2.1, ?_, ?_⟩
  · have := mul_nonneg hA.2.1.le hB.2.2.1
    have := mul_nonneg hB.2.1.le hA.2.2.1
    have := mul_nonneg hA.2.2.1 hB.2.2.1
    linarith
  · linarith

/-- **GSLW Lemma 53, with the printed error,** under `‖B‖ ≤ β` (issue BE-1). -/
theorem lemma53Printed : Lemma53Printed := by
  intro s a b α β δ ε A B U V hA hB hb
  have h := norm_sub_prodOp_le hA hB hb
  refine ⟨prodOp_mem_unitaryGroup hA.1 hB.1, mul_pos hA.2.1 hB.2.1, ?_, ?_⟩
  · have := mul_nonneg hA.2.1.le hB.2.2.1
    have := mul_nonneg hB.2.1.le hA.2.2.1
    linarith
  · linarith

/-! ## The leak of Lemma 54 -/

/-- `Q = (I − |0⟩⟨0|^{⊗a}) ⊗ I`. -/
def leakProj (a s : ℕ) : Op (a + s) :=
  1 - zeroProj a s

lemma leakProj_conjTranspose : (leakProj a s)ᴴ = leakProj a s := by
  rw [leakProj, zeroProj, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose]

lemma leakProj_mul_self : leakProj a s * leakProj a s = leakProj a s := by
  have h : zeroProj a s * zeroProj a s = zeroProj a s := by
    rw [zeroProj, Matrix.mul_assoc, ← Matrix.mul_assoc (zeroIn a s)ᴴ, zeroIn_conjTranspose_mul_self,
      Matrix.one_mul]
  rw [leakProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, h]
  abel

/-- `(⟨0|^{⊗a} ⊗ I)UV(|0⟩^{⊗a} ⊗ I) = (…U…)(…V…) + (⟨0|^{⊗a} ⊗ I)U Q V(|0⟩^{⊗a} ⊗ I)`: inserting
`I = |0⟩⟨0|^{⊗a} ⊗ I + Q` between `U` and `V`. -/
lemma block_mul_sub (U V : Op (a + s)) :
    block (U * V) =
      block U * block V + (zeroIn a s)ᴴ * U * (leakProj a s * V * zeroIn a s) := by
  simp only [block, leakProj, zeroProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_assoc]
  abel

/-- **The "Observe that" display in the proof of GSLW Lemma 54**, with the leak written
`(QU†J)† (QVJ)`: this is what the source's Cauchy–Schwarz line needs. -/
lemma block_mul_eq (U V : Op (a + s)) :
    block (U * V) =
      block U * block V +
        (leakProj a s * Uᴴ * zeroIn a s)ᴴ * (leakProj a s * V * zeroIn a s) := by
  have h : (leakProj a s * Uᴴ * zeroIn a s)ᴴ * (leakProj a s * V * zeroIn a s) =
      (zeroIn a s)ᴴ * U * (leakProj a s * V * zeroIn a s) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, leakProj_conjTranspose]
    calc (zeroIn a s)ᴴ * (U * leakProj a s) * (leakProj a s * V * zeroIn a s)
        = (zeroIn a s)ᴴ * U * ((leakProj a s * leakProj a s) * V * zeroIn a s) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [leakProj_mul_self]
  rw [h, block_mul_sub]

/-- The source's `1 − ‖(|0⟩⟨0|^{⊗a} ⊗ I)V(|0⟩^{⊗a} ⊗ I)|ψ⟩‖²`, in operator form:
`(QVJ)†(QVJ) = I − B̃†B̃` for a unitary `V` with block `B̃`. -/
lemma leak_conjTranspose_mul_self {V : Op (a + s)} (hV : V ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    (leakProj a s * V * zeroIn a s)ᴴ * (leakProj a s * V * zeroIn a s) =
      1 - (block V)ᴴ * block V := by
  have hVV : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hV
  have h1 : (leakProj a s * V * zeroIn a s)ᴴ * (leakProj a s * V * zeroIn a s) =
      (zeroIn a s)ᴴ * Vᴴ * ((leakProj a s * leakProj a s) * V * zeroIn a s) := by
    simp only [conjTranspose_mul, leakProj_conjTranspose, Matrix.mul_assoc]
  have h2 : (zeroIn a s)ᴴ * (Vᴴ * V) * zeroIn a s = 1 := by
    rw [hVV, Matrix.mul_one, zeroIn_conjTranspose_mul_self]
  rw [h1, leakProj_mul_self, block_conjTranspose (U := V) |>.symm, ← h2]
  simp only [block, leakProj, zeroProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_assoc]

/-- The source's `≤ 1 − (1 − ε)² ≤ 2ε`, directly and for all `ε ≥ 0`: with `B†B = I`,
`I − B̃†B̃ = B†(B − B̃) + (B − B̃)†B̃`, so its norm is at most `2ε` (issue BE-7). -/
lemma norm_one_sub_block_le {ε : ℝ} {B : Op s} {V : Op (a + s)}
    (hB : B ∈ unitaryGroup (Qubits s) ℂ) (h : IsBlockEncoding 1 a ε B V) :
    ‖1 - (block V)ᴴ * block V‖ ≤ 2 * ε := by
  obtain ⟨hV, _, hε, hn⟩ := h
  rw [Complex.ofReal_one, one_smul] at hn
  have hBB : Bᴴ * B = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.1 hB
  have hsplit : 1 - (block V)ᴴ * block V = Bᴴ * (B - block V) + (B - block V)ᴴ * block V := by
    rw [← hBB, Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul]
    abel
  have hBh : ‖Bᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact HYBRID.norm_le_one_of_mem_unitaryGroup hB
  have hb := norm_block_le_one hV
  rw [hsplit]
  calc _ ≤ ‖Bᴴ‖ * ‖B - block V‖ + ‖(B - block V)ᴴ‖ * ‖block V‖ :=
        (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
    _ = ‖Bᴴ‖ * ‖B - block V‖ + ‖B - block V‖ * ‖block V‖ := by
        rw [l2_opNorm_conjTranspose (B - block V)]
    _ ≤ 1 * ε + ε * 1 := by
        gcongr
    _ = 2 * ε := by ring

/-- `‖QVJ‖ ≤ √(2ε)`. -/
lemma norm_leak_le {ε : ℝ} {B : Op s} {V : Op (a + s)}
    (hB : B ∈ unitaryGroup (Qubits s) ℂ) (h : IsBlockEncoding 1 a ε B V) :
    ‖leakProj a s * V * zeroIn a s‖ ≤ Real.sqrt (2 * ε) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, leak_conjTranspose_mul_self h.1]
  exact norm_one_sub_block_le hB h

/-- `√(2δ)√(2ε) = 2√(δε)`. -/
lemma sqrt_two_mul_sqrt_two_mul {δ ε : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt (2 * δ) * Real.sqrt (2 * ε) = 2 * Real.sqrt (δ * ε) := by
  rw [← Real.sqrt_mul (by positivity), show 2 * δ * (2 * ε) = 2 ^ 2 * (δ * ε) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **GSLW Lemma 54.** -/
theorem lemma54 : Lemma54 := by
  intro s a δ ε A B U V hA hB hUe hVe
  have hδ := hUe.2.2.1
  have hε := hVe.2.2.1
  refine ⟨mul_mem hUe.1 hVe.1, one_pos, by positivity, ?_⟩
  have hAh : Aᴴ ∈ unitaryGroup (Qubits s) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hA
  have hL1 := norm_leak_le hAh (isBlockEncoding_conjTranspose hUe)
  have hL2 := norm_leak_le hB hVe
  have hleak : ‖(leakProj a s * Uᴴ * zeroIn a s)ᴴ * (leakProj a s * V * zeroIn a s)‖ ≤
      2 * Real.sqrt (δ * ε) := by
    rw [← sqrt_two_mul_sqrt_two_mul hδ]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    gcongr
  have hmain : ‖A * B - block U * block V‖ ≤ δ + ε := by
    have hU := hUe.2.2.2
    have hV := hVe.2.2.2
    rw [Complex.ofReal_one, one_smul] at hU hV
    refine (norm_mul_sub_le _ _ _ _).trans ?_
    calc _ ≤ δ * 1 + 1 * ε := by
          gcongr
          · exact HYBRID.norm_le_one_of_mem_unitaryGroup hB
          · exact norm_block_le_one hUe.1
      _ = δ + ε := by ring
  rw [Complex.ofReal_one, one_smul, block_mul_eq, ← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add hmain hleak)

/-! ## Corollary 55 -/

/-- `δ = ε` in Lemma 54: "for the product of two matrices we get the precision bound `4ε`". -/
lemma two_factors {ε : ℝ} {A B : Op s} {U V : Op (a + s)} (hA : A ∈ unitaryGroup (Qubits s) ℂ)
    (hB : B ∈ unitaryGroup (Qubits s) ℂ) (hU : IsBlockEncoding 1 a ε A U)
    (hV : IsBlockEncoding 1 a ε B V) : IsBlockEncoding 1 a (4 * ε) (A * B) (U * V) := by
  have h := lemma54 s a ε ε A B U V hA hB hU hV
  rwa [← sq, Real.sqrt_sq hU.2.2.1, show ε + ε + 2 * ε = 4 * ε by ring] at h

lemma prod_fst_mem {l : List (Op s × Op (a + s))}
    (h : ∀ p ∈ l, p.1 ∈ unitaryGroup (Qubits s) ℂ) :
    (l.map Prod.fst).prod ∈ unitaryGroup (Qubits s) ℂ := by
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h p hp

/-- **The binary tree of the proof of GSLW Corollary 55**, for `2^k` factors: the upper bound
`4^kε`. The list holds the pairs `(W_j, U_j)`. -/
theorem tree {ε : ℝ} : ∀ (k : ℕ) (l : List (Op s × Op (a + s))), l.length = 2 ^ k →
    (∀ p ∈ l, p.1 ∈ unitaryGroup (Qubits s) ℂ ∧ IsBlockEncoding 1 a ε p.1 p.2) →
    IsBlockEncoding 1 a (4 ^ k * ε) (l.map Prod.fst).prod (l.map Prod.snd).prod := by
  intro k
  induction k with
  | zero =>
    intro l hl h
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl)
    simpa using (h p (by simp)).2
  | succ k ih =>
    intro l hl h
    have hsum : l.length = 2 ^ k + 2 ^ k := by rw [hl, pow_succ]; ring
    have hL : (l.take (2 ^ k)).length = 2 ^ k := by
      rw [List.length_take]
      omega
    have hR : (l.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop]
      omega
    have hmL : ∀ p ∈ l.take (2 ^ k), _ := fun p hp => h p (List.mem_of_mem_take hp)
    have hmR : ∀ p ∈ l.drop (2 ^ k), _ := fun p hp => h p (List.mem_of_mem_drop hp)
    have hsplit : l = l.take (2 ^ k) ++ l.drop (2 ^ k) := (List.take_append_drop _ _).symm
    have := two_factors (prod_fst_mem fun p hp => (hmL p hp).1)
      (prod_fst_mem fun p hp => (hmR p hp).1) (ih _ hL hmL) (ih _ hR hmR)
    rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append, pow_succ,
      mul_comm (4 ^ k) 4, mul_assoc]
    exact this

/-- The pairs `(W_j, U_j)`, then `n` pairs `(I, I)`. Padding does not change the products. -/
lemma pad_prods {K : ℕ} (W : Fin K → Op s) (U : Fin K → Op (a + s)) (n : ℕ) :
    (((List.ofFn fun j => (W j, U j)) ++
        List.replicate n ((1 : Op s), (1 : Op (a + s)))).map Prod.fst).prod = (List.ofFn W).prod ∧
      (((List.ofFn fun j => (W j, U j)) ++
        List.replicate n ((1 : Op s), (1 : Op (a + s)))).map Prod.snd).prod = (List.ofFn U).prod := by
  simp [List.map_ofFn, Function.comp_def]

/-- `2^{k−1} ≤ K < 2^k` gives `4^k ≤ 4K²`. -/
lemma exists_pow_bound {K : ℕ} (hK : K ≠ 0) :
    ∃ k : ℕ, K ≤ 2 ^ k ∧ (4 : ℝ) ^ k ≤ 4 * (K : ℝ) ^ 2 := by
  refine ⟨Nat.log 2 K + 1, (Nat.lt_pow_succ_log_self (by norm_num) K).le, ?_⟩
  have h : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 hK
  have h' : (2 : ℝ) ^ Nat.log 2 K ≤ K := by exact_mod_cast h
  have h4 : (4 : ℝ) ^ (Nat.log 2 K + 1) = 4 * ((2 : ℝ) ^ Nat.log 2 K) ^ 2 := by
    rw [pow_succ, ← pow_mul, mul_comm (Nat.log 2 K) 2, pow_mul]
    norm_num
    ring
  rw [h4]
  gcongr

/-- **GSLW Corollary 55.** -/
theorem corollary55 : Corollary55 := by
  intro s a K ε W U hW hU
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨by simp, one_pos, by simp, ?_⟩
    simp [block_one]
  · have hε : 0 ≤ ε := (hU ⟨0, hK⟩).2.2.1
    obtain ⟨k, hk, hk4⟩ := exists_pow_bound hK.ne'
    have hone : IsBlockEncoding 1 a ε (1 : Op s) (1 : Op (a + s)) := by
      refine ⟨one_mem _, one_pos, hε, ?_⟩
      rw [block_one, Complex.ofReal_one, one_smul, sub_self, norm_zero]
      exact hε
    have hlen : ((List.ofFn fun j => (W j, U j)) ++
        List.replicate (2 ^ k - K) ((1 : Op s), (1 : Op (a + s)))).length = 2 ^ k := by
      simp only [List.length_append, List.length_ofFn, List.length_replicate]
      omega
    have hmem : ∀ p ∈ (List.ofFn fun j => (W j, U j)) ++
        List.replicate (2 ^ k - K) ((1 : Op s), (1 : Op (a + s))),
        p.1 ∈ unitaryGroup (Qubits s) ℂ ∧ IsBlockEncoding 1 a ε p.1 p.2 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
        exact ⟨hW j, hU j⟩
      · rw [List.eq_of_mem_replicate hp]
        exact ⟨one_mem _, hone⟩
    have ht := tree k _ hlen hmem
    rw [(pad_prods W U _).1, (pad_prods W U _).2] at ht
    exact isBlockEncoding_mono ht (mul_le_mul_of_nonneg_right hk4 hε)

end

end QCertBench.BEPROD
