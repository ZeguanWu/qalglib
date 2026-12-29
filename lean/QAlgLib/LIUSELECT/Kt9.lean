import QAlgLib.LIUSELECT.Lemma7
import QAlgLib.LIUSELECT.BlockNorm
import QAlgLib.LIUSELECT.Main

/-!
# LIUSELECT, part 2: Lemma 9, the rounded matrix `K̃` and its block encoding (proof)

Liu26 p. 18, proof of Lemma 9: "For each off-diagonal pair, round the dilation of `K_IJ/g` using
Lemma 11 and place its exact adjoint at the adjoint block's address. Hence `K̃_JI = K̃_IJ†`. For a
nonzero diagonal block, use two fixed slots carrying a rounded dilation `Ṽ` of `K_JJ/(2g)` and its
exact adjoint ... `K̃_JJ = g(Ã + Ã†)` ... At every unused slot, select `X_F ⊗ I_T` and let `Π` fix
its address."

* The rounding is `Decomp.rounded` at `κ = 1 + τ` (`d = 2b`), chosen once for each `τ` and `B`
  (`rnd`), so `K̃ = Kt K g B` depends only on `K`, `g` and `B`. Of each off-diagonal pair the block
  whose row label has the smaller integer (`toNat`) is rounded; the other gets its exact adjoint.
* `ktBlk_sub_le`: every block of `K̃ − K` has norm at most `2g · 8πb2^{−B}`; `kt_err` is Eq. (15),
  with `BlockNorm.norm_le_of_blocks` for the last step.
* `SlotList2`: the slot listing of Lemma 7 with every nonzero diagonal block listed twice (item
  `(J, 0)` and `(J, 1)`); `addrMap2` is `q` for it; `vt9` the slot unitaries: the rounded dilation or
  its exact adjoint, and `X_F ⊗ I_T` (`halOp 0`) at unused slots.
* `blockEnc9`: `F_S Π SELECT F_S` with these slots is an exact `(mg, log₂ m + 1, 0)`-block encoding
  of `K̃`.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Blocks of the encoding ancillas -/

lemma block_sub9 {a s : ℕ} (M M' : Op (a + s)) :
    BLOCKENC.block (M - M') = BLOCKENC.block M - BLOCKENC.block M' := by
  simp only [BLOCKENC.block, Matrix.mul_sub, Matrix.sub_mul]

lemma block_conjTranspose9 {a s : ℕ} (M : Op (a + s)) :
    BLOCKENC.block Mᴴ = (BLOCKENC.block M)ᴴ := by
  simp only [BLOCKENC.block, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma halOp_mem9 {k : ℕ} {C : Op k} (hC : ‖C‖ ≤ 1) :
    HALMOSDIL.halOp C ∈ unitaryGroup (Qubits (1 + k)) ℂ :=
  (HALMOSDIL.qubitBlockEncoding_claim k C hC).1

lemma halOp_block9 {k : ℕ} {C : Op k} (hC : ‖C‖ ≤ 1) : BLOCKENC.block (HALMOSDIL.halOp C) = C :=
  (HALMOSDIL.qubitBlockEncoding_claim k C hC).2.1

lemma star_ofReal9 (g : ℝ) : star (g : ℂ) = g :=
  Complex.conj_ofReal g

lemma norm_real_smul9 {k : ℕ} {g : ℝ} (hg : 0 ≤ g) (M : Op k) : ‖(g : ℂ) • M‖ = g * ‖M‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg]

/-! ## The rounding, chosen once -/

/-- The number of steps of the rounding of `Decomp.rounded`. -/
def rL (κ B : ℕ) : ℕ := Classical.choose (rounded κ B)

/-- The step sequence of the rounding. -/
def rSq (κ B : ℕ) : Fin (rL κ B) → Option (Fin κ) :=
  Classical.choose (Classical.choose_spec (rounded κ B))

/-- The integer table of the rounding of each unitary. -/
def rTab (κ B : ℕ) : Op κ → Fin (rL κ B) → Qubits κ → ℤ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (rounded κ B)))

lemma rSpec (κ B : ℕ) : 1 ≤ rL κ B ∧ rL κ B ≤ 3 * 2 ^ κ ∧
    ∀ V : Op κ, V ∈ unitaryGroup (Qubits κ) ℂ →
      ‖realize B (rSq κ B) (rTab κ B V) - V‖ ≤ 4 * Real.pi * 2 ^ κ / 2 ^ B :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rounded κ B)))

/-- **The rounded unitary** `Ṽ` of `V` (Lemma 11 at precision `B`). -/
def rnd (κ B : ℕ) (V : Op κ) : Op κ :=
  realize B (rSq κ B) (rTab κ B V)

lemma rnd_mem (κ B : ℕ) (V : Op κ) : rnd κ B V ∈ unitaryGroup (Qubits κ) ℂ :=
  realize_mem B _ _

lemma rnd_adj_mem (κ B : ℕ) (V : Op κ) : (rnd κ B V)ᴴ ∈ unitaryGroup (Qubits κ) ℂ := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem (rnd_mem κ B V)

lemma toNat_injective9 {n : ℕ} : Function.Injective (toNat (n := n)) :=
  fun a b h => toNat_bijOn.injOn (Set.mem_univ a) (Set.mem_univ b) h

/-! ## The rounded matrix `K̃` -/

variable {β τ : ℕ}

/-- The dilation of a diagonal block, `K_JJ/(2g)`. -/
def dilD (K : Op (β + τ)) (g : ℝ) (J : Qubits β) : Op (1 + τ) :=
  HALMOSDIL.halOp (((2 : ℂ) * g)⁻¹ • blk K J J)

/-- The dilation of an off-diagonal block, `K_IJ/g`. -/
def dilO (K : Op (β + τ)) (g : ℝ) (I J : Qubits β) : Op (1 + τ) :=
  HALMOSDIL.halOp ((g : ℂ)⁻¹ • blk K I J)

/-- The encoded block `Ã` of the rounded dilation. -/
def rb (B : ℕ) (V : Op (1 + τ)) : Op τ :=
  BLOCKENC.block (rnd (1 + τ) B V)

/-- **The blocks of `K̃`** (Liu26 p. 18). -/
def ktBlk (K : Op (β + τ)) (g : ℝ) (B : ℕ) (I J : Qubits β) : Op τ :=
  if blk K I J = 0 then 0
  else if I = J then (g : ℂ) • (rb B (dilD K g J) + (rb B (dilD K g J))ᴴ)
  else if toNat I < toNat J then (g : ℂ) • rb B (dilO K g I J)
  else (g : ℂ) • (rb B (dilO K g J I))ᴴ

/-- The matrix with given blocks. -/
def ofBlk (F : Qubits β → Qubits β → Op τ) : Op (β + τ) :=
  Matrix.of fun X Y => F (hiB X) (hiB Y) (loT X) (loT Y)

lemma blk_ofBlk (F : Qubits β → Qubits β → Op τ) (I J : Qubits β) : blk (ofBlk F) I J = F I J := by
  ext x y
  simp [blk, ofBlk]

/-- **The rounded matrix `K̃`** of Lemma 9, determined by `K`, `g` and `B`. -/
def Kt (K : Op (β + τ)) (g : ℝ) (B : ℕ) : Op (β + τ) :=
  ofBlk (ktBlk K g B)

lemma blk_Kt (K : Op (β + τ)) (g : ℝ) (B : ℕ) (I J : Qubits β) :
    blk (Kt K g B) I J = ktBlk K g B I J :=
  blk_ofBlk _ I J

lemma blk_herm {K : Op (β + τ)} (hK : Kᴴ = K) (I J : Qubits β) : blk K J I = (blk K I J)ᴴ := by
  have h := blk_conjTranspose K J I
  rwa [hK] at h

lemma blk_zero_symm {K : Op (β + τ)} (hK : Kᴴ = K) (I J : Qubits β) :
    blk K J I = 0 ↔ blk K I J = 0 := by
  rw [blk_herm hK I J, conjTranspose_eq_zero]

lemma ktBlk_conjTranspose {K : Op (β + τ)} (hK : Kᴴ = K) (g : ℝ) (B : ℕ) (I J : Qubits β) :
    (ktBlk K g B J I)ᴴ = ktBlk K g B I J := by
  unfold ktBlk
  by_cases h0 : blk K I J = 0
  · rw [ite_eq_left ((blk_zero_symm hK I J).2 h0), ite_eq_left h0, conjTranspose_zero]
  have h0' : ¬ blk K J I = 0 := fun h => h0 ((blk_zero_symm hK I J).1 h)
  rw [ite_eq_right h0', ite_eq_right h0]
  by_cases hIJ : I = J
  · subst hIJ
    rw [ite_eq_left rfl, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm, star_ofReal9]
  rw [ite_eq_right (Ne.symm hIJ), ite_eq_right hIJ]
  by_cases hlt : toNat I < toNat J
  · rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left hlt, conjTranspose_smul,
      conjTranspose_conjTranspose, star_ofReal9]
  · have hgt : toNat J < toNat I :=
      lt_of_le_of_ne (not_lt.1 hlt) fun h => hIJ (toNat_injective9 h.symm)
    rw [ite_eq_left hgt, ite_eq_right hlt, conjTranspose_smul, star_ofReal9]

/-- **`K̃` is Hermitian.** -/
theorem kt_herm {K : Op (β + τ)} (hK : Kᴴ = K) (g : ℝ) (B : ℕ) : (Kt K g B)ᴴ = Kt K g B := by
  refine op_ext_blk fun I J => ?_
  rw [blk_conjTranspose, blk_Kt, blk_Kt, ktBlk_conjTranspose hK]

/-- **Rounding changes the encoded block by at most `8πb2^{−B}`** (Liu26 p. 18: "rounding changes
each dilation by at most `8πb2^{−B}` in operator norm. Taking its block with flag `F = 0` on input
and output cannot increase this error"). -/
lemma rb_sub_le (B : ℕ) {C : Op τ} (hC : ‖C‖ ≤ 1) :
    ‖rb B (HALMOSDIL.halOp C) - C‖ ≤ 4 * Real.pi * 2 ^ (1 + τ) / 2 ^ B := by
  have h1 := (rSpec (1 + τ) B).2.2 _ (halOp_mem9 hC)
  have e : rb B (HALMOSDIL.halOp C) - C =
      BLOCKENC.block (rnd (1 + τ) B (HALMOSDIL.halOp C) - HALMOSDIL.halOp C) := by
    rw [block_sub9, halOp_block9 hC]
    rfl
  rw [e]
  exact (BLOCKENC.norm_block_le_norm _).trans h1

lemma norm_inv_smul_le9 {k : ℕ} {g c : ℝ} (hc : 0 < c) {A : Op k} (hA : ‖A‖ ≤ g)
    (hcg : g ≤ c) : ‖(c : ℂ)⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc,
    mul_one]
  exact hA.trans hcg

/-- **Each block of `K̃ − K`** has norm at most `2g · 8πb2^{−B}` (Liu26 p. 18). -/
theorem ktBlk_sub_le {K : Op (β + τ)} (hK : Kᴴ = K) {g : ℝ} (hg : 0 < g)
    (hblk : ∀ I J, ‖blk K I J‖ ≤ g) (B : ℕ) (I J : Qubits β) :
    ‖ktBlk K g B I J - blk K I J‖ ≤ 2 * g * (4 * Real.pi * 2 ^ (1 + τ) / 2 ^ B) := by
  set ε : ℝ := 4 * Real.pi * 2 ^ (1 + τ) / 2 ^ B with hε
  have hε0 : 0 ≤ ε := by positivity
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  unfold ktBlk
  by_cases h0 : blk K I J = 0
  · rw [ite_eq_left h0, h0, sub_zero, norm_zero]
    positivity
  rw [ite_eq_right h0]
  by_cases hIJ : I = J
  · subst hIJ
    rw [ite_eq_left rfl]
    set C : Op τ := ((2 : ℂ) * g)⁻¹ • blk K I I with hC
    have hCn : ‖C‖ ≤ 1 := by
      have h2 : ((2 : ℂ) * g) = ((2 * g : ℝ) : ℂ) := by push_cast; ring
      rw [hC, h2]
      exact norm_inv_smul_le9 (by positivity) (hblk I I) (by linarith)
    have hA := rb_sub_le B hCn
    have hH : (blk K I I)ᴴ = blk K I I := (blk_herm hK I I).symm
    have hCH : Cᴴ = C := by
      rw [hC, conjTranspose_smul, hH, star_inv₀, star_mul', star_ofReal9]
      norm_num
    have hKC : blk K I I = (g : ℂ) • (C + Cᴴ) := by
      rw [hCH, ← two_smul ℂ C, smul_smul, hC, smul_smul]
      have : (g : ℂ) * 2 * ((2 : ℂ) * g)⁻¹ = 1 := by
        field_simp
      rw [this, one_smul]
    have e : (g : ℂ) • (rb B (dilD K g I) + (rb B (dilD K g I))ᴴ) - blk K I I =
        (g : ℂ) • ((rb B (HALMOSDIL.halOp C) - C) + (rb B (HALMOSDIL.halOp C) - C)ᴴ) := by
      rw [hKC, conjTranspose_sub, ← smul_sub]
      unfold dilD
      congr 1
      abel
    rw [e, norm_real_smul9 hg.le]
    calc g * ‖(rb B (HALMOSDIL.halOp C) - C) + (rb B (HALMOSDIL.halOp C) - C)ᴴ‖
        ≤ g * (‖rb B (HALMOSDIL.halOp C) - C‖ + ‖(rb B (HALMOSDIL.halOp C) - C)ᴴ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hg.le
      _ = g * (2 * ‖rb B (HALMOSDIL.halOp C) - C‖) := by
          rw [Matrix.l2_opNorm_conjTranspose]
          ring
      _ ≤ 2 * g * ε := by nlinarith
  rw [ite_eq_right hIJ]
  by_cases hlt : toNat I < toNat J
  · rw [ite_eq_left hlt]
    set C : Op τ := (g : ℂ)⁻¹ • blk K I J with hC
    have hCn : ‖C‖ ≤ 1 := norm_inv_smul_le9 hg (hblk I J) le_rfl
    have hA := rb_sub_le B hCn
    have hKC : blk K I J = (g : ℂ) • C := by
      rw [hC, smul_smul, mul_inv_cancel₀ hg0, one_smul]
    have e : (g : ℂ) • rb B (dilO K g I J) - blk K I J =
        (g : ℂ) • (rb B (HALMOSDIL.halOp C) - C) := by
      rw [hKC, ← smul_sub]
      rfl
    rw [e, norm_real_smul9 hg.le]
    nlinarith
  · rw [ite_eq_right hlt]
    set C : Op τ := (g : ℂ)⁻¹ • blk K J I with hC
    have hCn : ‖C‖ ≤ 1 := norm_inv_smul_le9 hg (hblk J I) le_rfl
    have hA := rb_sub_le B hCn
    have hKC : blk K I J = ((g : ℂ) • C)ᴴ := by
      rw [hC, smul_smul, mul_inv_cancel₀ hg0, one_smul, ← blk_herm hK J I]
    have e : (g : ℂ) • (rb B (dilO K g J I))ᴴ - blk K I J =
        ((g : ℂ) • (rb B (HALMOSDIL.halOp C) - C))ᴴ := by
      rw [hKC]
      conv_rhs => rw [conjTranspose_smul, conjTranspose_sub, star_ofReal9, smul_sub]
      conv_lhs => rw [conjTranspose_smul, star_ofReal9]
      rfl
    rw [e, Matrix.l2_opNorm_conjTranspose, norm_real_smul9 hg.le]
    nlinarith

/-- **Eq. (15)**: `‖K̃ − K‖ ≤ 16π m g b 2^{−B}` (Liu26 Lemma 9, proof p. 18). -/
theorem kt_err {K : Op (β + τ)} (hK : Kᴴ = K) {g m₀ : ℝ} (hg : 0 < g)
    (hblk : ∀ I J, ‖blk K I J‖ ≤ g) (hcol : ∀ J, (colCount K J : ℝ) ≤ m₀) {σ : ℕ}
    (hm : m₀ + 1 ≤ (2 : ℝ) ^ σ) (B : ℕ) :
    ‖Kt K g B - K‖ ≤ 16 * Real.pi * 2 ^ σ * g * 2 ^ τ / 2 ^ B := by
  have hb : ∀ I J, ‖blk (Kt K g B - K) I J‖ ≤ 2 * g * (4 * Real.pi * 2 ^ (1 + τ) / 2 ^ B) := by
    intro I J
    rw [blk_sub, blk_Kt]
    exact ktBlk_sub_le hK hg hblk B I J
  have hz : ∀ I J, blk (Kt K g B - K) I J ≠ 0 → blk K I J ≠ 0 := by
    intro I J h h0
    apply h
    rw [blk_sub, blk_Kt, h0, sub_zero]
    unfold ktBlk
    rw [ite_eq_left h0]
  have hcolE : ∀ J, ((Finset.univ.filter fun I => blk (Kt K g B - K) I J ≠ 0).card : ℝ) ≤
      2 ^ σ := by
    intro J
    have h1 : (Finset.univ.filter fun I => blk (Kt K g B - K) I J ≠ 0) ⊆
        Finset.univ.filter fun I => blk K I J ≠ 0 := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      exact hz I J hI
    have h2 : ((Finset.univ.filter fun I => blk (Kt K g B - K) I J ≠ 0).card : ℝ) ≤
        colCount K J := by
      exact_mod_cast Finset.card_le_card h1
    linarith [hcol J]
  have hrowE : ∀ I, ((Finset.univ.filter fun J => blk (Kt K g B - K) I J ≠ 0).card : ℝ) ≤
      2 ^ σ := by
    intro I
    have h1 : (Finset.univ.filter fun J => blk (Kt K g B - K) I J ≠ 0) ⊆
        Finset.univ.filter fun J => blk K J I ≠ 0 := by
      intro J hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
      exact fun h => hz I J hJ ((blk_zero_symm hK I J).1 h)
    have h2 : ((Finset.univ.filter fun J => blk (Kt K g B - K) I J ≠ 0).card : ℝ) ≤
        colCount K I := by
      exact_mod_cast Finset.card_le_card h1
    linarith [hcol I]
  have h := norm_le_of_blocks (Kt K g B - K) (by positivity) (by positivity) hb hrowE hcolE
  calc ‖Kt K g B - K‖ ≤ 2 ^ σ * (2 * g * (4 * Real.pi * 2 ^ (1 + τ) / 2 ^ B)) := h
    _ = 16 * Real.pi * 2 ^ σ * g * 2 ^ τ / 2 ^ B := by
        rw [pow_add]
        ring

/-! ## The doubled slot listing -/

variable {σ : ℕ}

/-- **The slot listing of Lemma 9** (p. 18): slot `u` of block column `J` records the item `(I, 0)`
of a nonzero block `K_IJ`, or the second item `(J, 1)` of a nonzero diagonal block, or is unused
(`none`); every item is recorded in exactly one slot. -/
def SlotList2 (K : Op (β + τ)) (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) : Prop :=
  (∀ u J I k, row u J = some (I, k) → blk K I J ≠ 0 ∧ (k = 0 ∨ I = J)) ∧
  (∀ I J k, blk K I J ≠ 0 → (k = 0 ∨ I = J) → ∃! u, row u J = some (I, k))

/-- The items of block column `J`. -/
def items (K : Op (β + τ)) (J : Qubits β) : Finset (Qubits β × Fin 2) :=
  Finset.univ.filter fun p => blk K p.1 J ≠ 0 ∧ (p.2 = 0 ∨ p.1 = J)

/-- "Each block column contains at most one diagonal block, so replacing its single slot by two
slots uses at most `m₀ + 1` slots in that column." -/
lemma card_items_le (K : Op (β + τ)) (J : Qubits β) : (items K J).card ≤ colCount K J + 1 := by
  have hsub : items K J ⊆ ((Finset.univ.filter fun I => blk K I J ≠ 0) ×ˢ {(0 : Fin 2)}) ∪
      {(J, 1)} := by
    intro p hp
    obtain ⟨I, k⟩ := p
    simp only [items, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨h1, h2 | h2⟩
    · simp [h1, h2]
    · subst h2
      fin_cases k
      · simp [h1]
      · simp
  calc (items K J).card ≤ (((Finset.univ.filter fun I => blk K I J ≠ 0) ×ˢ {(0 : Fin 2)}) ∪
        {(J, 1)}).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter fun I => blk K I J ≠ 0) ×ˢ {(0 : Fin 2)}).card +
        ({(J, 1)} : Finset (Qubits β × Fin 2)).card := Finset.card_union_le _ _
    _ = colCount K J + 1 := by
        rw [Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one]
        rfl

/-- **A slot listing exists** when `m ≥ m₀ + 1`. -/
theorem exists_slotList2 (K : Op (β + τ)) (h : ∀ J, colCount K J + 1 ≤ 2 ^ σ) :
    ∃ row : Qubits σ → Qubits β → Option (Qubits β × Fin 2), SlotList2 K row := by
  classical
  have hemb : ∀ J, Nonempty ((items K J) ↪ Qubits σ) := fun J => by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, card_qubits]
    exact (card_items_le K J).trans (h J)
  let e : ∀ J, (items K J) ↪ Qubits σ := fun J => (hemb J).some
  refine ⟨fun u J => if hu : ∃ p : items K J, e J p = u then some (Classical.choose hu).1
    else none, ?_, ?_⟩
  · intro u J I k hI
    dsimp only at hI
    by_cases hu : ∃ p : items K J, e J p = u
    · rw [dite_eq_left hu, Option.some_inj] at hI
      have hmem := (Classical.choose hu).2
      rw [hI] at hmem
      simpa only [items, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
    · rw [dite_eq_right hu] at hI
      exact absurd hI (by simp)
  · intro I J k hIJ hk
    have hmem : (I, k) ∈ items K J := by
      simp only [items, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hIJ, hk⟩
    refine ⟨e J ⟨(I, k), hmem⟩, ?_, ?_⟩
    · have hex : ∃ p : items K J, e J p = e J ⟨(I, k), hmem⟩ := ⟨⟨(I, k), hmem⟩, rfl⟩
      show (if hu : ∃ p : items K J, e J p = e J ⟨(I, k), hmem⟩ then
        some (Classical.choose hu).1 else none) = some (I, k)
      rw [dite_eq_left hex, (e J).injective (Classical.choose_spec hex)]
    · intro u hu
      by_cases hx : ∃ p : items K J, e J p = u
      · have hu' : (if hu : ∃ p : items K J, e J p = u then
            some (Classical.choose hu).1 else none) = some (I, k) := hu
        rw [dite_eq_left hx, Option.some_inj] at hu'
        have hc : Classical.choose hx = ⟨(I, k), hmem⟩ := Subtype.ext hu'
        rw [← Classical.choose_spec hx, hc]
      · have hu' : (if hu : ∃ p : items K J, e J p = u then
            some (Classical.choose hu).1 else none) = some (I, k) := hu
        rw [dite_eq_right hx] at hu'
        exact absurd hu' (by simp)

/-- The slot of column `I` that records the item `(J, 0)`. -/
def partner2 (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) (I J : Qubits β) :
    Qubits σ :=
  haveI := Classical.propDecidable (∃ u, row u I = some (J, 0))
  if h : ∃ u, row u I = some (J, 0) then Classical.choose h else 0

/-- **The address map `q`** of Lemma 9: an off-diagonal item moves to its partner's address;
unused and diagonal slots are fixed. -/
def addrMap2 (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2))
    (p : Qubits σ × Qubits β) : Qubits σ × Qubits β :=
  match row p.1 p.2 with
  | none => p
  | some (I, _) => if I = p.2 then p else (partner2 row I p.2, I)

section Slots

variable {K : Op (β + τ)} {row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)}

lemma addrMap2_none {u : Qubits σ} {J : Qubits β} (h : row u J = none) :
    addrMap2 row (u, J) = (u, J) := by
  simp [addrMap2, h]

lemma addrMap2_some {u : Qubits σ} {I J : Qubits β} {k : Fin 2} (h : row u J = some (I, k)) :
    addrMap2 row (u, J) = if I = J then (u, J) else (partner2 row I J, I) := by
  simp [addrMap2, h]

lemma partner2_eq (hrow : SlotList2 K row) {I J : Qubits β} {u : Qubits σ}
    (hu : row u I = some (J, 0)) : partner2 row I J = u := by
  have hne : blk K J I ≠ 0 := (hrow.1 u I J 0 hu).1
  obtain ⟨u₀, -, huniq⟩ := hrow.2 J I 0 hne (Or.inl rfl)
  have hex : ∃ v, row v I = some (J, 0) := ⟨u, hu⟩
  unfold partner2
  rw [dite_eq_left hex]
  exact (huniq _ (Classical.choose_spec hex)).trans (huniq _ hu).symm

/-- **`q` is an involution** (Hermiticity). -/
theorem addrMap2_involutive (hK : Kᴴ = K) (hrow : SlotList2 K row) (p : Qubits σ × Qubits β) :
    addrMap2 row (addrMap2 row p) = p := by
  obtain ⟨u, J⟩ := p
  rcases hr : row u J with _ | ⟨I, k⟩
  · rw [addrMap2_none hr, addrMap2_none hr]
  · by_cases hIJ : I = J
    · rw [addrMap2_some hr, ite_eq_left hIJ, addrMap2_some hr, ite_eq_left hIJ]
    · have hk : k = 0 := (hrow.1 u J I k hr).2.resolve_right hIJ
      subst hk
      have h1 : blk K I J ≠ 0 := (hrow.1 u J I 0 hr).1
      obtain ⟨u', hu', -⟩ := hrow.2 J I 0 (blk_ne_zero_symm hK h1) (Or.inl rfl)
      rw [addrMap2_some hr, ite_eq_right hIJ, partner2_eq hrow hu', addrMap2_some hu',
        ite_eq_right (Ne.symm hIJ), partner2_eq hrow hr]

end Slots

/-- **The slot unitaries of Lemma 9**: at an unused slot `X_F ⊗ I_T` (`halOp 0`); at the items of a
diagonal block the rounded dilation of `K_JJ/(2g)` and its exact adjoint; at an off-diagonal item
the rounded dilation of `K_IJ/g` (smaller row integer) or the exact adjoint of its partner's. -/
def vt9 (K : Op (β + τ)) (g : ℝ) (B : ℕ) (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2))
    (u : Qubits σ) (J : Qubits β) : Op (1 + τ) :=
  match row u J with
  | none => HALMOSDIL.halOp 0
  | some (I, k) =>
    if I = J then (if k = 0 then rnd (1 + τ) B (dilD K g J) else (rnd (1 + τ) B (dilD K g J))ᴴ)
    else if toNat I < toNat J then rnd (1 + τ) B (dilO K g I J)
    else (rnd (1 + τ) B (dilO K g J I))ᴴ

lemma vt9_mem (K : Op (β + τ)) (g : ℝ) (B : ℕ)
    (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) (u : Qubits σ) (J : Qubits β) :
    vt9 K g B row u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ := by
  unfold vt9
  rcases row u J with _ | ⟨I, k⟩
  · exact halOp_mem9 (by simp)
  · dsimp only
    split_ifs
    · exact rnd_mem _ _ _
    · exact rnd_adj_mem _ _ _
    · exact rnd_mem _ _ _
    · exact rnd_adj_mem _ _ _

/-- The integer tables of the rounded multiplexer: zero at unused slots, `(θ, 0)` for a rounded
dilation, `(0, −θ reversed)` for its adjoint (Lemma 11). -/
def t9 (K : Op (β + τ)) (g : ℝ) (B : ℕ) (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2))
    (u : Qubits σ) (J : Qubits β) : Fin (rL (1 + τ) B + rL (1 + τ) B) → Qubits (1 + τ) → ℤ :=
  match row u J with
  | none => 0
  | some (I, k) =>
    if I = J then
      (if k = 0 then plT (rTab (1 + τ) B (dilD K g J)) else adT (rTab (1 + τ) B (dilD K g J)))
    else if toNat I < toNat J then plT (rTab (1 + τ) B (dilO K g I J))
    else adT (rTab (1 + τ) B (dilO K g J I))

/-- The flag flip at unused slots. -/
def flipV (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) (u : Qubits σ) (J : Qubits β) :
    Op (1 + τ) :=
  if row u J = none then HALMOSDIL.halOp 0 else 1

/-- **`SELECT` = the flag flip after the rounded multiplexer** (Liu26 p. 18: "use zero angle words
at unused addresses in the rounded multiplexer ... apply `X_F` conditioned on this bit"). -/
lemma vt9_eq (K : Op (β + τ)) (g : ℝ) (B : ℕ)
    (row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)) (u : Qubits σ) (J : Qubits β) :
    vt9 K g B row u J = flipV row u J * realize B (dbl (rSq (1 + τ) B)) (t9 K g B row u J) := by
  unfold vt9 t9 flipV
  rcases row u J with _ | ⟨I, k⟩
  · simp [realize_zero]
  · simp only [reduceCtorEq, ite_false, one_mul]
    split_ifs <;> simp [rnd, realize_dbl_plT, realize_dbl_adT]

/-! ## The block encoding of `K̃` -/

section Encoding

variable {K : Op (β + τ)} {row : Qubits σ → Qubits β → Option (Qubits β × Fin 2)}

lemma sum_slot (hrow : SlotList2 K row) (I J : Qubits β) (k : Fin 2) (Y : Op τ) :
    ∑ u, (if row u J = some (I, k) then Y else 0) =
      if blk K I J ≠ 0 ∧ (k = 0 ∨ I = J) then Y else 0 := by
  by_cases hp : blk K I J ≠ 0 ∧ (k = 0 ∨ I = J)
  · obtain ⟨u₀, hu₀, huniq⟩ := hrow.2 I J k hp.1 hp.2
    rw [ite_eq_left hp, Finset.sum_eq_single u₀]
    · rw [ite_eq_left hu₀]
    · intro u _ hu
      rw [ite_eq_right fun h => hu (huniq u h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hp]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [ite_eq_right fun h => hp (hrow.1 u J I k h)]

/-- The encoded block of the first item of `(I, J)`. -/
def x0 (K : Op (β + τ)) (g : ℝ) (B : ℕ) (I J : Qubits β) : Op τ :=
  if I = J then rb B (dilD K g J)
  else if toNat I < toNat J then rb B (dilO K g I J) else (rb B (dilO K g J I))ᴴ

lemma block_vt9_term (B : ℕ) {g : ℝ} (hrow : SlotList2 K row) (I J : Qubits β) (u : Qubits σ) :
    (if (addrMap2 row (u, J)).2 = I then BLOCKENC.block (vt9 K g B row u J) else 0) =
      (if row u J = some (I, 0) then x0 K g B I J else 0) +
        (if row u J = some (I, 1) then (rb B (dilD K g J))ᴴ else 0) := by
  rcases hr : row u J with _ | ⟨I', k⟩
  · rw [addrMap2_none hr]
    have hv : vt9 K g B row u J = HALMOSDIL.halOp 0 := by simp [vt9, hr]
    rw [hv, halOp_block9 (by simp)]
    simp
  · by_cases hI' : I' = J
    · subst hI'
      rw [addrMap2_some hr, ite_eq_left rfl]
      have hv : vt9 K g B row u I' =
          if k = 0 then rnd (1 + τ) B (dilD K g I') else (rnd (1 + τ) B (dilD K g I'))ᴴ := by
        simp [vt9, hr]
      rw [hv]
      by_cases hJI : I' = I
      · subst hJI
        rw [ite_eq_left rfl]
        fin_cases k
        · simp [x0, rb]
        · simp [x0, rb, block_conjTranspose9]
      · rw [ite_eq_right hJI]
        simp [hJI]
    · have hk : k = 0 := (hrow.1 u J I' k hr).2.resolve_right hI'
      subst hk
      rw [addrMap2_some hr, ite_eq_right hI']
      have hv : vt9 K g B row u J = if toNat I' < toNat J then rnd (1 + τ) B (dilO K g I' J)
          else (rnd (1 + τ) B (dilO K g J I'))ᴴ := by
        simp [vt9, hr, hI']
      rw [hv]
      by_cases hII : I' = I
      · subst hII
        rw [ite_eq_left rfl]
        simp only [x0, hI', ite_false, ite_true, Option.some.injEq, Prod.mk.injEq,
          and_true, zero_ne_one, and_false, add_zero]
        split_ifs <;> simp [rb, block_conjTranspose9]
      · rw [ite_eq_right hII]
        simp [hII]

/-- **The blocks of `m g · block(U_K̃)` are those of `K̃`** (Liu26 p. 18). -/
theorem blk_uK9 (hK : Kᴴ = K) {g : ℝ} (hg : 0 < g) (B : ℕ) (hrow : SlotList2 K row)
    (I J : Qubits β) :
    blk ((((2 : ℝ) ^ σ * g : ℝ) : ℂ) • BLOCKENC.block (uK (vt9 K g B row) (addrMap2 row))) I J =
      ktBlk K g B I J := by
  have hq := addrMap2_involutive hK hrow
  rw [blk_smul, blk_block_uK _ hq]
  simp only [block_vt9_term B hrow I J, Finset.sum_add_distrib, sum_slot hrow]
  rw [smul_smul]
  have hc : (((2 : ℝ) ^ σ * g : ℝ) : ℂ) * ((2 : ℂ) ^ σ)⁻¹ = (g : ℂ) := by
    push_cast
    field_simp
  rw [hc]
  unfold ktBlk
  by_cases h0 : blk K I J = 0
  · simp [h0]
  rw [ite_eq_right h0]
  by_cases hIJ : I = J
  · subst hIJ
    simp [h0, x0]
  · simp [h0, hIJ, x0]

/-- **`U_K̃ = F_S Π SELECT F_S` is an exact `(mg, log₂ m + 1, 0)`-block encoding of `K̃`.** -/
theorem blockEnc9 (hK : Kᴴ = K) {g : ℝ} (hg : 0 < g) (B : ℕ) (hrow : SlotList2 K row) :
    BLOCKENC.IsBlockEncoding (2 ^ σ * g) (σ + 1) 0 (Kt K g B)
      (uK (vt9 K g B row) (addrMap2 row)) := by
  refine ⟨uK_mem (vt9_mem K g B row) (addrMap2_involutive hK hrow), by positivity, le_refl 0, ?_⟩
  have h : Kt K g B = (((2 : ℝ) ^ σ * g : ℝ) : ℂ) •
      BLOCKENC.block (uK (vt9 K g B row) (addrMap2 row)) :=
    (op_ext_blk fun I J => (blk_uK9 hK hg B hrow I J).trans (blk_Kt K g B I J).symm).symm
  rw [← h, sub_self, norm_zero]

end Encoding

end

end QAlgLib.LIUSELECT
