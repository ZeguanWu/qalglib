import QAlgLib.LIUSELECT.Encode
import QAlgLib.HALMOSDIL.Qubit

/-!
# LIUSELECT, part 2: Lemma 7's construction (proof)

Liu26 Lemma 7 (p. 8) and its proof (p. 16): a slot listing exists when every block column has at
most `m` nonzero blocks (`exists_slotList`); Hermiticity makes `q` an involution
(`addrMap_involutive`); the Halmos dilations of `K_IJ/g` are unitary (`dilTab_mem`); and
`F_S Π SELECT F_S` is an exact `(mg, log₂ m + 1, 0)`-block encoding of `K` (`lemma7C`).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {σ β τ : ℕ}

lemma card_qubits (n : ℕ) : Fintype.card (Qubits n) = 2 ^ n := by
  simp [Qubits]

/-- **A slot listing exists** when every block column has at most `m = 2^σ` nonzero blocks. -/
theorem exists_slotList (K : Op (β + τ)) (h : ∀ J, colCount K J ≤ 2 ^ σ) :
    ∃ row : Qubits σ → Qubits β → Option (Qubits β), SlotList K row := by
  classical
  have hemb : ∀ J : Qubits β, Nonempty ({I // blk K I J ≠ 0} ↪ Qubits σ) := fun J => by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, card_qubits]
    exact h J
  let e : ∀ J, {I // blk K I J ≠ 0} ↪ Qubits σ := fun J => (hemb J).some
  refine ⟨fun u J => if hu : ∃ I : {I // blk K I J ≠ 0}, e J I = u then
    some (Classical.choose hu).1 else none, ?_, ?_⟩
  · intro u J I hI
    dsimp only at hI
    by_cases hu : ∃ I : {I // blk K I J ≠ 0}, e J I = u
    · rw [dite_eq_left hu, Option.some_inj] at hI
      rw [← hI]
      exact (Classical.choose hu).2
    · rw [dite_eq_right hu] at hI
      exact absurd hI (by simp)
  · intro I J hIJ
    refine ⟨e J ⟨I, hIJ⟩, ?_, ?_⟩
    · have hex : ∃ I' : {I // blk K I J ≠ 0}, e J I' = e J ⟨I, hIJ⟩ := ⟨⟨I, hIJ⟩, rfl⟩
      show (if hu : ∃ I' : {I // blk K I J ≠ 0}, e J I' = e J ⟨I, hIJ⟩ then
        some (Classical.choose hu).1 else none) = some I
      rw [dite_eq_left hex, (e J).injective (Classical.choose_spec hex)]
    · intro u hu
      by_cases hx : ∃ I : {I // blk K I J ≠ 0}, e J I = u
      · have hu' : (if hu : ∃ I : {I // blk K I J ≠ 0}, e J I = u then
            some (Classical.choose hu).1 else none) = some I := hu
        rw [dite_eq_left hx, Option.some_inj] at hu'
        have hc : Classical.choose hx = ⟨I, hIJ⟩ := Subtype.ext hu'
        rw [← Classical.choose_spec hx, hc]
      · have hu' : (if hu : ∃ I : {I // blk K I J ≠ 0}, e J I = u then
            some (Classical.choose hu).1 else none) = some I := hu
        rw [dite_eq_right hx] at hu'
        exact absurd hu' (by simp)

lemma blk_ne_zero_symm {K : Op (β + τ)} (hK : Kᴴ = K) {I J : Qubits β} (h : blk K I J ≠ 0) :
    blk K J I ≠ 0 := by
  intro h'
  apply h
  rw [← hK, blk_conjTranspose, h', conjTranspose_zero]

lemma partner_eq {K : Op (β + τ)} {row : Qubits σ → Qubits β → Option (Qubits β)}
    (hrow : SlotList K row) {I J : Qubits β} {u : Qubits σ} (hu : row u I = some J) :
    partner row I J = u := by
  have hne : blk K J I ≠ 0 := hrow.1 u I J hu
  obtain ⟨u₀, -, huniq⟩ := hrow.2 J I hne
  have hex : ∃ v, row v I = some J := ⟨u, hu⟩
  unfold partner
  rw [dite_eq_left hex]
  exact (huniq _ (Classical.choose_spec hex)).trans (huniq _ hu).symm

lemma addrMap_of_none {row : Qubits σ → Qubits β → Option (Qubits β)} {u : Qubits σ}
    {J : Qubits β} (h : row u J = none) : addrMap row (u, J) = (u, J) := by
  simp [addrMap, h]

lemma addrMap_of_some {row : Qubits σ → Qubits β → Option (Qubits β)} {u : Qubits σ}
    {I J : Qubits β} (h : row u J = some I) :
    addrMap row (u, J) = if I = J then (u, J) else (partner row I J, I) := by
  simp [addrMap, h]

lemma addrMap_snd_of_some {row : Qubits σ → Qubits β → Option (Qubits β)} {u : Qubits σ}
    {I J : Qubits β} (h : row u J = some I) : (addrMap row (u, J)).2 = I := by
  rw [addrMap_of_some h]
  split_ifs with hIJ
  · exact hIJ.symm
  · rfl

/-- **`q` is an involution** (Liu26 p. 8: "Hermiticity ensures that `K_JI ≠ 0` whenever
`K_IJ ≠ 0`, so `q(q(J, u)) = (J, u)`"). -/
theorem addrMap_involutive {K : Op (β + τ)} (hK : Kᴴ = K)
    {row : Qubits σ → Qubits β → Option (Qubits β)} (hrow : SlotList K row)
    (p : Qubits σ × Qubits β) : addrMap row (addrMap row p) = p := by
  obtain ⟨u, J⟩ := p
  rcases hr : row u J with _ | I
  · rw [addrMap_of_none hr, addrMap_of_none hr]
  · by_cases hIJ : I = J
    · rw [addrMap_of_some hr, ite_eq_left hIJ, addrMap_of_some hr, ite_eq_left hIJ]
    · have h1 : blk K I J ≠ 0 := hrow.1 u J I hr
      obtain ⟨u', hu', -⟩ := hrow.2 J I (blk_ne_zero_symm hK h1)
      have hp : partner row I J = u' := partner_eq hrow hu'
      rw [addrMap_of_some hr, ite_eq_right hIJ, hp, addrMap_of_some hu', ite_eq_right (Ne.symm hIJ),
        partner_eq hrow hr]

lemma norm_inv_smul_le {k : ℕ} {g : ℝ} (hg : 0 < g) {A : Op k} (hA : ‖A‖ ≤ g) :
    ‖(g : ℂ)⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hg.le]
  rw [inv_mul_le_iff₀ hg, mul_one]
  exact hA

/-- The contraction whose dilation sits at the address `(u, J)`. -/
def slotMat {σ β τ : ℕ} (K : Op (β + τ)) (g : ℝ) (row : Qubits σ → Qubits β → Option (Qubits β))
    (u : Qubits σ) (J : Qubits β) : Op τ :=
  (g : ℂ)⁻¹ • match row u J with
    | none => (0 : Op τ)
    | some I => blk K I J

lemma dilTab_eq (K : Op (β + τ)) (g : ℝ) (row : Qubits σ → Qubits β → Option (Qubits β))
    (u : Qubits σ) (J : Qubits β) : dilTab K g row u J = HALMOSDIL.halOp (slotMat K g row u J) :=
  rfl

lemma norm_slotMat_le {K : Op (β + τ)} {g : ℝ} (hg : 0 < g) (hblk : ∀ I J, ‖blk K I J‖ ≤ g)
    (row : Qubits σ → Qubits β → Option (Qubits β)) (u : Qubits σ) (J : Qubits β) :
    ‖slotMat K g row u J‖ ≤ 1 := by
  unfold slotMat
  apply norm_inv_smul_le hg
  rcases row u J with _ | I
  · simp only [norm_zero]
    exact hg.le
  · exact hblk I J

/-- **The unitaries of `SELECT` are unitary** (Liu26 p. 16). -/
theorem dilTab_mem {K : Op (β + τ)} {g : ℝ} (hg : 0 < g) (hblk : ∀ I J, ‖blk K I J‖ ≤ g)
    (row : Qubits σ → Qubits β → Option (Qubits β)) (u : Qubits σ) (J : Qubits β) :
    dilTab K g row u J ∈ unitaryGroup (Qubits (1 + τ)) ℂ :=
  (HALMOSDIL.qubitBlockEncoding_claim τ _ (norm_slotMat_le hg hblk row u J)).1

lemma block_dilTab {K : Op (β + τ)} {g : ℝ} (hg : 0 < g) (hblk : ∀ I J, ‖blk K I J‖ ≤ g)
    (row : Qubits σ → Qubits β → Option (Qubits β)) (u : Qubits σ) (J : Qubits β) :
    BLOCKENC.block (dilTab K g row u J) = slotMat K g row u J :=
  (HALMOSDIL.qubitBlockEncoding_claim τ _ (norm_slotMat_le hg hblk row u J)).2.1

/-- **Eq. (C2)**: the blocks of `m g · block(U_K)` are those of `K`. -/
theorem blk_uK_eq {K : Op (β + τ)} (hK : Kᴴ = K) {g : ℝ} (hg : 0 < g)
    (hblk : ∀ I J, ‖blk K I J‖ ≤ g) {row : Qubits σ → Qubits β → Option (Qubits β)}
    (hrow : SlotList K row) (I J : Qubits β) :
    blk ((((2 : ℝ) ^ σ * g : ℝ) : ℂ) • BLOCKENC.block (uK (dilTab K g row) (addrMap row))) I J =
      blk K I J := by
  have hq := addrMap_involutive hK hrow
  rw [blk_smul, blk_block_uK _ hq]
  have hterm : ∀ u, (if (addrMap row (u, J)).2 = I then BLOCKENC.block (dilTab K g row u J)
      else 0) = if row u J = some I then (g : ℂ)⁻¹ • blk K I J else 0 := fun u => by
    rw [block_dilTab hg hblk]
    rcases hr : row u J with _ | I'
    · have h1 : ¬((none : Option (Qubits β)) = some I) := by simp
      rw [ite_eq_right h1, addrMap_of_none hr]
      split_ifs <;> simp [slotMat, hr]
    · rw [addrMap_snd_of_some hr]
      by_cases hI : I' = I
      · subst hI
        rw [ite_eq_left rfl, ite_eq_left rfl]
        simp [slotMat, hr]
      · have h1 : ¬(some I' = some I) := fun e => hI (Option.some_injective _ e)
        rw [ite_eq_right hI, ite_eq_right h1]
  simp only [hterm]
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : ((2 : ℂ) ^ σ) ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hb : blk K I J = 0
  · simp [hb]
  · obtain ⟨u₀, hu₀, huniq⟩ := hrow.2 I J hb
    rw [Finset.sum_eq_single u₀]
    · rw [ite_eq_left hu₀, smul_smul, smul_smul]
      have : (((2 : ℝ) ^ σ * g : ℝ) : ℂ) * ((2 : ℂ) ^ σ)⁻¹ * (g : ℂ)⁻¹ = 1 := by
        push_cast
        field_simp
      rw [this, one_smul]
    · intro u _ hu
      rw [ite_eq_right fun e => hu (huniq u e)]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **Liu26 Lemma 7's construction and Eq. (C2).** -/
theorem lemma7C : Lemma7C := by
  intro σ β τ K g _ hK hg hblk hcol
  refine ⟨exists_slotList K hcol, fun row hrow => ⟨addrMap_involutive hK hrow,
    dilTab_mem hg hblk row, ?_⟩⟩
  have hq := addrMap_involutive hK hrow
  refine ⟨uK_mem (dilTab_mem hg hblk row) hq, by positivity, le_refl 0, ?_⟩
  have hK' : K = (((2 : ℝ) ^ σ * g : ℝ) : ℂ) •
      BLOCKENC.block (uK (dilTab K g row) (addrMap row)) :=
    (op_ext_blk fun I J => blk_uK_eq hK hg hblk hrow I J).symm
  rw [← hK', sub_self, norm_zero]

end

end QAlgLib.LIUSELECT
