import QCertBench.BLOCKENC.Main
import QCertBench.CIRCUIT.Gates

/-!
# BLOCKENC: sanity checks

1. **The hypotheses can hold together.** For every `s`, `a`, `α > 0` and `ε ≥ 0`, the identity
   is an `(α, a, ε)`-block-encoding of `(α + ε) I`, whose norm is `α + ε`: `NormBound`'s
   hypothesis holds and its bound is attained. `Trivial`'s hypothesis holds for the identity and
   every elementary gate. The Hadamard gate is a `(√2, 1, 0)`-block-encoding of the `0`-qubit
   operator `1`: an encoding whose ancilla is not trivial.
2. **The definitions match the sources' descriptions.** `trivialEnc U` is `U` on the same wires
   (Definition 44's "itself"). The other checks below are not claims of the target: GSLW
   and the block assert them without proof (issue BE-5 in `ITEM.md`), so they stay out of
   `Statement` (AGENTS.md rule 5). They are proved here only as checks of the definitions.
   * `block U` is "literally the top-left block of the unitary `U`" (GSLW p. 5): its entry
     `(x, y)` is `U` at the labels `0^a x`, `0^a y`, which encode the integers `toNat x`,
     `toNat y` below `2^s`.
   * A block-encoding is the projected unitary encoding `Π̃UΠ` with `Π̃ = Π = |0⟩⟨0|^{⊗a} ⊗ I`
     (GSLW pp. 5, 41): `zeroProj` is an orthogonal projector, `Π̃UΠ` is the block put back in the
     top-left corner, and the defining inequality reads the same there.
   * LC16's standard form is the same notion with the prepared ancilla state `|G⟩ = Ĝ|0^a⟩`
     (the block's sentence): `Û, Ĝ` encode `Ĥ` in standard form iff `(Ĝ† ⊗ I)Û(Ĝ ⊗ I)` is a
     `(1, a, 0)`-block-encoding of `Ĥ`; LC16's `‖Ĥ‖ ≤ 1` then follows. With `Ĝ = I` it is a
     `(1, a, 0)`-block-encoding of `Ĥ` by `Û` itself.
   * `A_e` (GSLW p. 41) is faithful for `n, m ≤ 2^s` and satisfies `A_e + B_e = (A + B)_e` and,
     for `m ≤ 2^s`, `A_e C_e = (AC)_e`.
-/

namespace QCertBench.BLOCKENC

open Matrix QCertBench.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {a s : ℕ}

/-! ## 1. The hypotheses can hold together -/

/-- The identity is an `(α, a, ε)`-block-encoding of `(α + ε) I`, for every `s`, `a`, `α > 0`
and `ε ≥ 0`. -/
theorem isBlockEncoding_one (s a : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    IsBlockEncoding α a ε (((α + ε : ℝ) : ℂ) • (1 : Op s)) 1 := by
  refine ⟨one_mem _, hα, hε, ?_⟩
  rw [block_one, Complex.ofReal_add, add_smul, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hε, CStarRing.norm_one, mul_one]

/-- `NormBound` is attained: `‖(α + ε) I‖ = α + ε`. -/
theorem norm_bound_attained (s : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 ≤ ε) :
    ‖(((α + ε : ℝ) : ℂ) • (1 : Op s))‖ = α + ε := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), CStarRing.norm_one, mul_one]

/-- The hypothesis of `Trivial` holds for the identity and for every elementary gate. -/
theorem trivial_hyp (s : ℕ) :
    (1 : Op s) ∈ unitaryGroup (Qubits s) ℂ ∧
      ∀ (k : ℕ) (g : Gate k), g.mat ∈ unitaryGroup (Qubits k) ℂ :=
  ⟨one_mem _, fun k g => (gates_unitary k g).1⟩

/-- A genuine ancilla: the Hadamard gate is a `(√2, 1, 0)`-block-encoding of the `0`-qubit
operator `1`, since its top-left entry is `1/√2`. -/
theorem hadamard_isBlockEncoding :
    IsBlockEncoding (s := 0) (Real.sqrt 2) 1 0 1 Gate.H.mat := by
  refine ⟨(gates_unitary 1 Gate.H).1, by positivity, le_rfl, ?_⟩
  have h0 : ∀ x : Qubits 0, Fin.append (0 : Qubits 1) x 0 = 0 := fun x => by
    have : (0 : Fin (1 + 0)) = Fin.castAdd 0 0 := rfl
    rw [this, Fin.append_left]
    rfl
  have hB : block (a := 1) (s := 0) Gate.H.mat = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • 1 := by
    ext x y
    rw [block_apply, Subsingleton.elim x y]
    simp [Gate.mat, op1, hadamardMat, h0]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  rw [hB, smul_smul, mul_inv_cancel₀ h2, one_smul, sub_self, norm_zero]

/-! ## 2. The definitions match the sources' descriptions -/

/-- GSLW Definition 44's "itself": `trivialEnc U` is `U` on the same wires (wire `i` of the
`0 + s` qubits is wire `i` of the `s` qubits). -/
theorem trivialEnc_apply (U : Op s) (z w : Qubits (0 + s)) :
    trivialEnc U z w = U (z ∘ Fin.natAdd 0) (w ∘ Fin.natAdd 0) := by
  rw [trivialEnc, embed_apply, ite_eq_left (agree_natAddEmb_zero z w)]
  rfl

/-- The labels `0^a x` encode the integers `toNat x < 2^s`: the block's rows and columns are the
first `2^s` (GSLW p. 5, "the top-left block"). -/
lemma toNat_zero : toNat (0 : Qubits a) = 0 := by
  rw [CIRCUIT.toNat]
  simp

theorem toNat_append_zero (x : Qubits s) : toNat (Fin.append (0 : Qubits a) x) = toNat x := by
  rw [toNat_append, toNat_zero, zero_mul, zero_add]

/-- GSLW p. 5: `A` is the top-left block of `U`. -/
theorem block_is_top_left (U : Op (a + s)) (x y : Qubits s) :
    block U x y = U (Fin.append 0 x) (Fin.append 0 y) ∧
      toNat (Fin.append (0 : Qubits a) x) = toNat x ∧ toNat (Fin.append (0 : Qubits a) y) = toNat y :=
  ⟨block_apply U x y, toNat_append_zero x, toNat_append_zero y⟩

/-- `|0⟩⟨0|^{⊗a} ⊗ I` is an orthogonal projector. -/
theorem zeroProj_isProjector :
    zeroProj a s * zeroProj a s = zeroProj a s ∧ (zeroProj a s)ᴴ = zeroProj a s := by
  refine ⟨?_, ?_⟩
  · rw [zeroProj, Matrix.mul_assoc, ← Matrix.mul_assoc (zeroIn a s)ᴴ,
      zeroIn_conjTranspose_mul_self, Matrix.one_mul]
  · rw [zeroProj, conjTranspose_mul, conjTranspose_conjTranspose]

/-- `Π̃UΠ` with `Π̃ = Π = |0⟩⟨0|^{⊗a} ⊗ I` is the block of `U`, put back in the top-left corner. -/
theorem zeroProj_mul_mul_zeroProj (U : Op (a + s)) :
    zeroProj a s * U * zeroProj a s = zeroIn a s * block U * (zeroIn a s)ᴴ := by
  simp only [zeroProj, block, Matrix.mul_assoc]

/-- Putting an operator in the top-left corner keeps its norm. -/
lemma norm_zeroIn_mul_mul (M : Op s) : ‖zeroIn a s * M * (zeroIn a s)ᴴ‖ = ‖M‖ := by
  apply le_antisymm
  · calc ‖zeroIn a s * M * (zeroIn a s)ᴴ‖ ≤ ‖zeroIn a s * M‖ * ‖(zeroIn a s)ᴴ‖ :=
          l2_opNorm_mul _ _
      _ ≤ (‖zeroIn a s‖ * ‖M‖) * 1 :=
          mul_le_mul (l2_opNorm_mul _ _) norm_zeroIn_conjTranspose_le (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * ‖M‖) * 1 := by
          gcongr
          exact norm_zeroIn_le
      _ = ‖M‖ := by ring
  · have hM : block (zeroIn a s * M * (zeroIn a s)ᴴ) = M := by
      rw [block]
      simp only [← Matrix.mul_assoc]
      rw [zeroIn_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_assoc,
        zeroIn_conjTranspose_mul_self, Matrix.mul_one]
    calc ‖M‖ = ‖block (zeroIn a s * M * (zeroIn a s)ᴴ)‖ := by rw [hM]
      _ ≤ ‖zeroIn a s * M * (zeroIn a s)ᴴ‖ := norm_block_le_norm _

/-- GSLW pp. 5, 41: a block-encoding is the projected unitary encoding with
`Π̃ = Π = |0⟩⟨0|^{⊗a} ⊗ I`. The defining inequality reads the same with `A` in the top-left
corner and `Π̃UΠ` in place of the block. -/
theorem isBlockEncoding_iff_projected (α ε : ℝ) (A : Op s) (U : Op (a + s)) :
    IsBlockEncoding α a ε A U ↔
      U ∈ unitaryGroup (Qubits (a + s)) ℂ ∧ 0 < α ∧ 0 ≤ ε ∧
        ‖zeroIn a s * A * (zeroIn a s)ᴴ - (α : ℂ) • (zeroProj a s * U * zeroProj a s)‖ ≤ ε := by
  have h : zeroIn a s * A * (zeroIn a s)ᴴ - (α : ℂ) • (zeroProj a s * U * zeroProj a s) =
      zeroIn a s * (A - (α : ℂ) • block U) * (zeroIn a s)ᴴ := by
    rw [zeroProj_mul_mul_zeroProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [h, norm_zeroIn_mul_mul]
  rfl

/-- `|G⟩ ⊗ I = (Ĝ ⊗ I)(|0⟩^{⊗a} ⊗ I)` for `|G⟩ = Ĝ|0^a⟩`. -/
lemma ancIn_act_ket_zero (G : Op a) :
    ancIn s (act G (ket 0)) = embed (Fin.castAddEmb s) G * zeroIn a s := by
  ext z y
  rw [mul_zeroIn_apply, ancIn_apply, tensor_apply, act_ket, ket_apply, embed_castAddEmb,
    reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.appendEquiv_symm_apply,
    Fin.appendEquiv_symm_apply, one_apply]
  have hl : (fun i => Fin.append (0 : Qubits a) y (Fin.castAdd s i)) = 0 :=
    funext fun i => Fin.append_left _ _ i
  have hr : (fun j => Fin.append (0 : Qubits a) y (Fin.natAdd a j)) = y :=
    funext fun j => Fin.append_right _ _ j
  rw [hl, hr]

/-- The standard-form compression `(⟨G| ⊗ I)Û(|G⟩ ⊗ I)` is the block of `(Ĝ† ⊗ I)Û(Ĝ ⊗ I)`. -/
lemma standardForm_eq_block (G : Op a) (U : Op (a + s)) :
    (ancIn s (act G (ket 0)))ᴴ * U * ancIn s (act G (ket 0)) =
      block ((embed (Fin.castAddEmb s) G)ᴴ * U * embed (Fin.castAddEmb s) G) := by
  rw [ancIn_act_ket_zero, conjTranspose_mul, block]
  simp only [Matrix.mul_assoc]

/-- LC16's standard form is the same notion as a block-encoding, with the prepared ancilla state
`|G⟩ = Ĝ|0^a⟩`: for unitaries `Û, Ĝ`, they encode `Ĥ` in standard form iff `(Ĝ† ⊗ I)Û(Ĝ ⊗ I)`
is a `(1, a, 0)`-block-encoding of `Ĥ`. LC16's `‖Ĥ‖ ≤ 1` follows from `NormBound`. -/
theorem isStandardForm_iff (H : Op s) (G : Op a) (U : Op (a + s)) :
    IsStandardForm H G U ↔
      G ∈ unitaryGroup (Qubits a) ℂ ∧ U ∈ unitaryGroup (Qubits (a + s)) ℂ ∧
        IsBlockEncoding 1 a 0 H ((embed (Fin.castAddEmb s) G)ᴴ * U * embed (Fin.castAddEmb s) G) := by
  have hmem : G ∈ unitaryGroup (Qubits a) ℂ → U ∈ unitaryGroup (Qubits (a + s)) ℂ →
      (embed (Fin.castAddEmb s) G)ᴴ * U * embed (Fin.castAddEmb s) G ∈
        unitaryGroup (Qubits (a + s)) ℂ := fun hG hU => by
    have hE := embed_mem_unitaryGroup (Fin.castAddEmb s) hG
    refine mul_mem (mul_mem ?_ hU) hE
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hE
  constructor
  · rintro ⟨hG, hU, -, h⟩
    refine ⟨hG, hU, hmem hG hU, one_pos, le_rfl, ?_⟩
    rw [← standardForm_eq_block, h, Complex.ofReal_one, one_smul, sub_self, norm_zero]
  · rintro ⟨hG, hU, hV⟩
    have hH : H = block ((embed (Fin.castAddEmb s) G)ᴴ * U * embed (Fin.castAddEmb s) G) := by
      have h := hV.2.2.2
      rw [Complex.ofReal_one, one_smul] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    refine ⟨hG, hU, ?_, ?_⟩
    · have := normBound s a 1 0 H _ hV
      linarith
    · rw [standardForm_eq_block, ← hH]

/-- With `Ĝ = I`, so `|G⟩ = |0^a⟩`, the standard form is a `(1, a, 0)`-block-encoding by `Û`. -/
theorem isStandardForm_one_iff (H : Op s) (U : Op (a + s)) :
    IsStandardForm H 1 U ↔ IsBlockEncoding 1 a 0 H U := by
  rw [isStandardForm_iff, embed_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨fun h => h.2.2, fun h => ⟨one_mem _, h.1, h⟩⟩

/-! ### The embedding `A_e` (GSLW p. 41) -/

section Pad

variable {n m k : ℕ}

lemma pad_apply_of_lt (A : Matrix (Fin n) (Fin m) ℂ) {x y : Qubits s} (hx : toNat x < n)
    (hy : toNat y < m) : pad s A x y = A ⟨toNat x, hx⟩ ⟨toNat y, hy⟩ := by
  simp [pad, hx, hy]

lemma pad_apply_of_not_lt (A : Matrix (Fin n) (Fin m) ℂ) {x y : Qubits s}
    (h : ¬ (toNat x < n ∧ toNat y < m)) : pad s A x y = 0 := by
  simp only [pad, of_apply]
  exact dite_eq_right_iff.2 fun h' => absurd h' h

/-- `A_e + B_e = (A + B)_e`. -/
theorem pad_add (A B : Matrix (Fin n) (Fin m) ℂ) : pad s (A + B) = pad s A + pad s B := by
  ext x y
  by_cases h : toNat x < n ∧ toNat y < m
  · rw [Matrix.add_apply, pad_apply_of_lt _ h.1 h.2, pad_apply_of_lt _ h.1 h.2,
      pad_apply_of_lt _ h.1 h.2, Matrix.add_apply]
  · rw [Matrix.add_apply, pad_apply_of_not_lt _ h, pad_apply_of_not_lt _ h,
      pad_apply_of_not_lt _ h, add_zero]

/-- The embedding is faithful: for `n, m ≤ 2^s`, `A_e = B_e` only if `A = B`. -/
theorem pad_injective (hn : n ≤ 2 ^ s) (hm : m ≤ 2 ^ s) :
    Function.Injective (pad s : Matrix (Fin n) (Fin m) ℂ → Op s) := by
  intro A B h
  ext i j
  obtain ⟨x, -, hx⟩ := (toNat_bijOn (n := s)).surjOn
    (show (i : ℕ) ∈ Set.Iio (2 ^ s) from lt_of_lt_of_le i.isLt hn)
  obtain ⟨y, -, hy⟩ := (toNat_bijOn (n := s)).surjOn
    (show (j : ℕ) ∈ Set.Iio (2 ^ s) from lt_of_lt_of_le j.isLt hm)
  have hx' : toNat x < n := hx ▸ i.isLt
  have hy' : toNat y < m := hy ▸ j.isLt
  have e := congrFun (congrFun h x) y
  rw [pad_apply_of_lt A hx' hy', pad_apply_of_lt B hx' hy'] at e
  have ei : (⟨toNat x, hx'⟩ : Fin n) = i := Fin.ext hx
  have ej : (⟨toNat y, hy'⟩ : Fin m) = j := Fin.ext hy
  rwa [ei, ej] at e

/-- A sum over the labels of `s` qubits of a function of `toNat` is a sum over `0, …, 2^s − 1`. -/
lemma sum_toNat (F : ℕ → ℂ) : ∑ z : Qubits s, F (toNat z) = ∑ i ∈ Finset.range (2 ^ s), F i := by
  refine Finset.sum_nbij toNat (fun z _ => Finset.mem_range.2 (toNat_lt z)) ?_ ?_ fun _ _ => rfl
  · simpa [Finset.coe_univ] using (toNat_bijOn (n := s)).injOn
  · simpa [Finset.coe_univ, Finset.coe_range] using (toNat_bijOn (n := s)).surjOn

/-- `A_e C_e = (AC)_e` for `A ∈ ℂ^{n×m}`, `C ∈ ℂ^{m×k}` with `m ≤ 2^s`. -/
theorem pad_mul (hm : m ≤ 2 ^ s) (A : Matrix (Fin n) (Fin m) ℂ) (C : Matrix (Fin m) (Fin k) ℂ) :
    pad s (A * C) = pad s A * pad s C := by
  ext x y
  rw [mul_apply]
  by_cases h : toNat x < n ∧ toNat y < k
  · rw [pad_apply_of_lt _ h.1 h.2, mul_apply]
    let F : ℕ → ℂ := fun i =>
      if hi : i < m then A ⟨toNat x, h.1⟩ ⟨i, hi⟩ * C ⟨i, hi⟩ ⟨toNat y, h.2⟩ else 0
    have hF : ∀ z : Qubits s, pad s A x z * pad s C z y = F (toNat z) := fun z => by
      by_cases hz : toNat z < m
      · rw [pad_apply_of_lt _ h.1 hz, pad_apply_of_lt _ hz h.2]
        simp [F, hz]
      · rw [pad_apply_of_not_lt _ fun h' => hz h'.2]
        simp [F, hz]
    rw [Finset.sum_congr rfl fun z _ => hF z, sum_toNat,
      ← Finset.sum_subset (Finset.range_subset_range.2 hm) fun i _ hi => by
        simp [F, Finset.mem_range.not.1 hi],
      Finset.sum_range fun i => F i]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [F, j.isLt]
  · rw [pad_apply_of_not_lt _ h]
    refine (Finset.sum_eq_zero fun z _ => ?_).symm
    by_cases hx : toNat x < n
    · have hy : ¬ toNat y < k := fun hy => h ⟨hx, hy⟩
      rw [pad_apply_of_not_lt C fun h' => hy h'.2, mul_zero]
    · rw [pad_apply_of_not_lt A fun h' => hx h'.1, zero_mul]

end Pad

end

end QCertBench.BLOCKENC
