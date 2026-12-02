import QCertBench.AGGWTOMO.Lemma5
import QCertBench.JORDANGRAD.Main

/-!
# AGGWTOMO: two steps of the proof of Corollary 9

* `gradBits_bounds`: `24/ε ≤ B < 48/ε` for `B = 2^{⌈log₂(24/ε)⌉}`.
* `cor9Closeness`: the display on p. 10, `‖|ψ'⟩ − |φ⟩‖² ≤ 8β²` (with the set `S` of the statement's
  `εβ/(6π)`, issue AGGWTOMO-4).
* `cor9GradBound`: `‖g‖_∞ ≤ 8/3`. The proof on p. 9 pairs points by negating the other coordinates;
  here the points are paired by negating coordinate `j` (complementing its register), which needs
  only that at least `1/16` of the points have `x_j ≥ 7/16` (a covering by 16 bijections). A local
  derivation of the same intermediate claim.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.JORDANGRAD Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## The number of bits -/

lemma gradBits_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 6) :
    24 / ε ≤ (2 : ℝ) ^ gradBits ε ∧ (2 : ℝ) ^ gradBits ε < 48 / ε := by
  have hx : (1 : ℝ) ≤ 24 / ε := by rw [le_div_iff₀ hε]; linarith
  have hl : 0 ≤ Real.logb 2 (24 / ε) := Real.logb_nonneg (by norm_num) hx
  obtain ⟨h1, h2⟩ := two_zpow_ceil (show 0 < 24 / ε by positivity)
  have hc : ((gradBits ε : ℕ) : ℤ) = ⌈Real.logb 2 (24 / ε)⌉ := by
    rw [gradBits]
    exact Int.natCast_ceil_eq_ceil hl
  have hp : (2 : ℝ) ^ gradBits ε = (2 : ℝ) ^ ⌈Real.logb 2 (24 / ε)⌉ := by
    rw [← hc, zpow_natCast]
  rw [hp]
  refine ⟨h1, ?_⟩
  have : 2 * (24 / ε) = 48 / ε := by ring
  linarith

lemma gradBits_ge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 6) : 5 ≤ gradBits ε := by
  by_contra h
  have h4 : gradBits ε ≤ 4 := by omega
  have hp : (2 : ℝ) ^ gradBits ε ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) h4
  have h144 : (144 : ℝ) ≤ 24 / ε := by rw [le_div_iff₀ hε]; linarith
  linarith [(gradBits_bounds hε hε1).1]

/-! ## The display on p. 10 -/

theorem cor9Closeness_aux {d b : ℕ} {ε : ℝ} (hε : 0 < ε) (hB2 : (2 : ℝ) ^ b < 48 / ε)
    (f : Qubits (d * b) → ℝ) (g : Fin d → ℝ) (hnl : NearLinear ε f g) :
    ‖uniformPhase (fun x : Qubits (d * b) => (2 : ℝ) ^ b / 8 * f x) -
        uniformPhase (fun x : Qubits (d * b) =>
          (2 : ℝ) ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x)‖ ^ 2 ≤ 8 * cor9Beta ^ 2 := by
  classical
  have hN : (0 : ℝ) < 2 ^ (d * b) := by positivity
  have hπ := Real.pi_pos
  have hβ : (0 : ℝ) < cor9Beta := by norm_num [cor9Beta]
  set p : Qubits (d * b) → Prop := fun x =>
    |f x - g ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) with hp
  have hterm : ∀ x : Qubits (d * b),
      ‖(uniformPhase (fun x : Qubits (d * b) => (2 : ℝ) ^ b / 8 * f x) -
        uniformPhase (fun x : Qubits (d * b) =>
          (2 : ℝ) ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x)) x‖ ^ 2 ≤
      (2 ^ (d * b))⁻¹ * (4 * cor9Beta ^ 2 + if ¬ p x then 4 else 0) := by
    intro x
    rw [PiLp.sub_apply, uniformPhase_apply, uniformPhase_apply, ← mul_sub, norm_mul, mul_pow,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hN.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set E := ‖Complex.exp (2 * Real.pi * Complex.I * (((2 : ℝ) ^ b / 8 * f x : ℝ) : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I *
        (((2 : ℝ) ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x : ℝ) : ℂ))‖ with hE
    by_cases hpx : p x
    · rw [if_neg (not_not.2 hpx), add_zero]
      have h1 := norm_exp_sub_exp_le ((2 : ℝ) ^ b / 8 * f x)
        ((2 : ℝ) ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x)
      have h2 : 2 * Real.pi * |(2 : ℝ) ^ b / 8 * f x - 2 ^ b * ((8 : ℝ)⁻¹ • g) ⬝ᵥ gridVec x| ≤
          2 * cor9Beta := by
        rw [smul_dotProduct, smul_eq_mul,
          show (2 : ℝ) ^ b / 8 * f x - 2 ^ b * (8⁻¹ * g ⬝ᵥ gridVec x) =
            (2 : ℝ) ^ b / 8 * (f x - g ⬝ᵥ gridVec x) by ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b / 8)]
        have h3 : |f x - g ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) := hpx
        calc 2 * Real.pi * ((2 : ℝ) ^ b / 8 * |f x - g ⬝ᵥ gridVec x|)
            ≤ 2 * Real.pi * ((2 : ℝ) ^ b / 8 * (ε * cor9Beta / (6 * Real.pi))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (2 : ℝ) ^ b * ε * cor9Beta / 24 := by
              field_simp
              ring
          _ ≤ (48 / ε) * ε * cor9Beta / 24 := by
              gcongr
          _ = 2 * cor9Beta := by
              field_simp
              ring
      have h4 : E ≤ 2 * cor9Beta := h1.trans h2
      calc E ^ 2 ≤ (2 * cor9Beta) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
        _ = 4 * cor9Beta ^ 2 := by ring
    · rw [if_pos hpx]
      have h1 : E ≤ 2 := norm_exp_sub_exp_le_two _ _
      have : E ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg cor9Beta]
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hb : ((Finset.univ.filter fun x => ¬ p x).card : ℝ) ≤ cor9Beta ^ 2 * 2 ^ (d * b) := by
    unfold NearLinear at hnl
    convert hnl
  have hcast : ((2 ^ (d * b) : ℕ) : ℝ) = 2 ^ (d * b) := by norm_cast
  rw [hcast, inv_mul_le_iff₀ hN]
  nlinarith

theorem cor9Closeness : Cor9Closeness := fun _ _ f g hε hε1 hnl =>
  cor9Closeness_aux hε (gradBits_bounds hε hε1).2 f g hnl

/-! ## `‖g‖_∞ ≤ 8/3` -/

section GradBound

variable {d b : ℕ}

/-- The complement of a label: every bit flipped. -/
def cmpl (u : Qubits b) : Qubits b :=
  fun ℓ => u ℓ + 1

lemma cmpl_cmpl (u : Qubits b) : cmpl (cmpl u) = u := by
  funext ℓ
  simp only [cmpl]
  generalize u ℓ = c
  fin_cases c <;> rfl

lemma sum_pow_two_sub (n : ℕ) : ∑ ℓ : Fin n, 2 ^ (n - 1 - (ℓ : ℕ)) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have h : ∀ ℓ : Fin n, n + 1 - 1 - ((ℓ : ℕ) + 1) = n - 1 - (ℓ : ℕ) := fun ℓ => by omega
    simp only [h]
    rw [add_assoc, ih, show n + 1 - 1 - 0 = n by omega, pow_succ]
    ring

lemma toNat_add_toNat_cmpl (u : Qubits b) : toNat u + toNat (cmpl u) + 1 = 2 ^ b := by
  rw [← sum_pow_two_sub b, CIRCUIT.toNat, CIRCUIT.toNat, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← add_mul]
  have : ((u ℓ : ℕ) + ((cmpl u ℓ : Fin 2) : ℕ)) = 1 := by
    simp only [cmpl]
    generalize u ℓ = c
    fin_cases c <;> rfl
  rw [this, one_mul]

lemma gridPt_cmpl (u : Qubits b) : gridPt (cmpl u) = -gridPt u := by
  have h := toNat_add_toNat_cmpl u
  have h' : (toNat u : ℝ) + (toNat (cmpl u) : ℝ) + 1 = 2 ^ b := by exact_mod_cast h
  rw [gridPt, gridPt, pow_succ]
  field_simp
  linarith

/-- Register `j` complemented. -/
def flipReg (j : Fin d) (x : Qubits (d * b)) : Qubits (d * b) :=
  (regEquiv d b).symm (Function.update (regOf x) j (cmpl (regOf x j)))

lemma regOf_regEquiv_symm (F : Fin d → Qubits b) : regOf ((regEquiv d b).symm F) = F := by
  rw [← regEquiv_apply, Equiv.apply_symm_apply]

lemma regOf_flipReg (j : Fin d) (x : Qubits (d * b)) (i : Fin d) :
    regOf (flipReg j x) i = if i = j then cmpl (regOf x j) else regOf x i := by
  rw [flipReg, regOf_regEquiv_symm, Function.update_apply]

lemma flipReg_flipReg (j : Fin d) (x : Qubits (d * b)) : flipReg j (flipReg j x) = x := by
  apply (regEquiv d b).injective
  rw [regEquiv_apply, regEquiv_apply]
  funext i
  rw [regOf_flipReg, regOf_flipReg, regOf_flipReg]
  by_cases hij : i = j
  · subst hij
    simp [cmpl_cmpl]
  · simp [hij]

lemma gridVec_flipReg (j : Fin d) (x : Qubits (d * b)) (i : Fin d) :
    gridVec (flipReg j x) i = if i = j then -gridVec x j else gridVec x i := by
  simp only [gridVec, regOf_flipReg]
  split_ifs <;> simp [gridPt_cmpl]

lemma dot_sub_flipReg (g : Fin d → ℝ) (j : Fin d) (x : Qubits (d * b)) :
    g ⬝ᵥ gridVec x - g ⬝ᵥ gridVec (flipReg j x) = 2 * g j * gridVec x j := by
  rw [← dotProduct_sub, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.sub_apply, gridVec_flipReg, if_pos rfl]
    ring
  · intro i _ hij
    rw [Pi.sub_apply, gridVec_flipReg, if_neg hij, sub_self, mul_zero]
  · simp

/-- The first four bits of a label XORed with `k`. -/
def xorTop (k : Fin 4 → Fin 2) (u : Qubits b) : Qubits b :=
  fun ℓ => if h : (ℓ : ℕ) < 4 then u ℓ + k ⟨ℓ, h⟩ else u ℓ

lemma xorTop_xorTop (k : Fin 4 → Fin 2) (u : Qubits b) : xorTop k (xorTop k u) = u := by
  funext ℓ
  simp only [xorTop]
  split_ifs
  · generalize u ℓ = c
    generalize k ⟨ℓ, _⟩ = c'
    fin_cases c <;> fin_cases c' <;> rfl
  · rfl

/-- The first four bits of register `j` XORed with `k`. -/
def flipTop (j : Fin d) (k : Fin 4 → Fin 2) (x : Qubits (d * b)) : Qubits (d * b) :=
  (regEquiv d b).symm (Function.update (regOf x) j (xorTop k (regOf x j)))

lemma flipTop_flipTop (j : Fin d) (k : Fin 4 → Fin 2) (x : Qubits (d * b)) :
    flipTop j k (flipTop j k x) = x := by
  apply (regEquiv d b).injective
  rw [regEquiv_apply, regEquiv_apply]
  funext i
  simp only [flipTop, regOf_regEquiv_symm, Function.update_apply]
  by_cases hij : i = j
  · subst hij
    simp [xorTop_xorTop]
  · simp [hij]

lemma top_ones (hb : 4 ≤ b) (u : Qubits b) (h : ∀ ℓ : Fin b, (ℓ : ℕ) < 4 → u ℓ = 1) :
    (7 : ℝ) / 16 ≤ gridPt u := by
  have hsub : (15 : ℝ) * 2 ^ (b - 4) ≤ toNat u := by
    have h0 : ∑ ℓ ∈ (univ.filter fun ℓ : Fin b => (ℓ : ℕ) < 4), 2 ^ (b - 1 - (ℓ : ℕ)) ≤ toNat u := by
      rw [CIRCUIT.toNat]
      calc ∑ ℓ ∈ (univ.filter fun ℓ : Fin b => (ℓ : ℕ) < 4), 2 ^ (b - 1 - (ℓ : ℕ))
          = ∑ ℓ ∈ (univ.filter fun ℓ : Fin b => (ℓ : ℕ) < 4), (u ℓ : ℕ) * 2 ^ (b - 1 - (ℓ : ℕ)) := by
            refine Finset.sum_congr rfl fun ℓ hℓ => ?_
            rw [h ℓ (Finset.mem_filter.1 hℓ).2]
            simp
        _ ≤ ∑ ℓ, (u ℓ : ℕ) * 2 ^ (b - 1 - (ℓ : ℕ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    have hset : (univ.filter fun ℓ : Fin b => (ℓ : ℕ) < 4) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset] at h0
    rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton] at h0
    simp only at h0
    have e1 : 2 ^ (b - 1 - 0) = 8 * 2 ^ (b - 4) := by
      rw [show b - 1 - 0 = (b - 4) + 3 by omega, pow_add]
      ring
    have e2 : 2 ^ (b - 1 - 1) = 4 * 2 ^ (b - 4) := by
      rw [show b - 1 - 1 = (b - 4) + 2 by omega, pow_add]
      ring
    have e3 : 2 ^ (b - 1 - 2) = 2 * 2 ^ (b - 4) := by
      rw [show b - 1 - 2 = (b - 4) + 1 by omega, pow_add]
      ring
    have e4 : 2 ^ (b - 1 - 3) = 2 ^ (b - 4) := by
      rw [show b - 1 - 3 = b - 4 by omega]
    rw [e1, e2, e3, e4] at h0
    exact_mod_cast (show 15 * 2 ^ (b - 4) ≤ toNat u by omega)
  have hpow : (2 : ℝ) ^ b = 16 * 2 ^ (b - 4) := by
    rw [show b = (b - 4) + 4 by omega, pow_add]
    norm_num
    ring
  rw [gridPt]
  have hp : (0 : ℝ) < 2 ^ (b - 4) := by positivity
  have h1 : (15 : ℝ) / 16 ≤ (toNat u : ℝ) / 2 ^ b := by
    rw [hpow, le_div_iff₀ (by positivity)]
    linarith
  have h2 : (0 : ℝ) ≤ 1 / 2 ^ (b + 1) := by positivity
  linarith

lemma exists_flipTop (hb : 4 ≤ b) (j : Fin d) (x : Qubits (d * b)) :
    ∃ k, (7 : ℝ) / 16 ≤ gridVec (flipTop j k x) j := by
  refine ⟨fun ℓ => regOf x j ⟨ℓ, by omega⟩ + 1, ?_⟩
  rw [gridVec, flipTop, regOf_regEquiv_symm, Function.update_self]
  refine top_ones hb _ fun ℓ hℓ => ?_
  simp only [xorTop, dif_pos hℓ]
  generalize regOf x j ℓ = c
  fin_cases c <;> rfl

lemma card_cover (hb : 4 ≤ b) (j : Fin d) :
    (2 : ℝ) ^ (d * b) ≤ 16 * ((univ.filter fun x : Qubits (d * b) =>
      (7 : ℝ) / 16 ≤ gridVec x j).card : ℝ) := by
  classical
  set T := univ.filter fun x : Qubits (d * b) => (7 : ℝ) / 16 ≤ gridVec x j with hT
  have hsub : (univ : Finset (Qubits (d * b))) ⊆
      (univ : Finset (Fin 4 → Fin 2)).biUnion fun k => T.image (flipTop j k) := by
    intro x _
    obtain ⟨k, hk⟩ := exists_flipTop hb j x
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨flipTop j k x, ?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    · exact flipTop_flipTop j k x
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ k : Fin 4 → Fin 2, (T.image (flipTop j k)).card ≤ ∑ _k : Fin 4 → Fin 2, T.card :=
    Finset.sum_le_sum fun k _ => Finset.card_image_le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul] at h2
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  have h3 : 2 ^ (d * b) ≤ 2 ^ 4 * T.card := h1.trans h2
  have h4 : ((2 ^ (d * b) : ℕ) : ℝ) ≤ ((2 ^ 4 * T.card : ℕ) : ℝ) := Nat.cast_le.2 h3
  push_cast at h4
  linarith

end GradBound

lemma norm_apply_le_norm {n : ℕ} (v : State n) (x : Qubits n) : ‖v x‖ ≤ ‖v‖ := by
  have h := EuclideanSpace.norm_sq_eq v
  have hle : ‖v x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [h]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 hle

lemma norm_entry_le {n : ℕ} (M : Op n) (x y : Qubits n) : ‖M x y‖ ≤ ‖M‖ := by
  have h1 : M x y = act M (ket y) x := by rw [act_ket]
  rw [h1]
  refine (norm_apply_le_norm _ _).trans ?_
  have := norm_act_le' M (ket y)
  rwa [norm_ket, mul_one] at this

/-- `|f(x)| ≤ 1` for the diagonal of a block-encoded matrix. -/
lemma abs_le_one_of_block {a s : ℕ} {W : Op (a + s)} {f : Qubits s → ℝ}
    (hW : IsBlockEncoding 1 a 0 (Matrix.diagonal fun x => (f x : ℂ)) W) (x : Qubits s) :
    |f x| ≤ 1 := by
  have hb := block_eq_of_isBlockEncoding hW
  have h1 := norm_entry_le (block W) x x
  have h2 : block W x x = (f x : ℂ) := by rw [hb, diagonal_apply_eq]
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1.trans (norm_block_le_one hW.1)

theorem cor9GradBound_aux {d a b : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 6) (hb4 : 4 ≤ b)
    (W : Op (a + d * b)) (f : Qubits (d * b) → ℝ) (g : Fin d → ℝ)
    (hW : IsBlockEncoding 1 a 0 (Matrix.diagonal fun x => (f x : ℂ)) W)
    (hnl : NearLinear ε f g) : ‖g‖ ≤ 8 / 3 := by
  classical
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  by_contra hj
  push Not at hj
  set p : Qubits (d * b) → Prop := fun x =>
    |f x - g ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) with hp
  set B0 := univ.filter fun x => ¬ p x with hB0
  set T := univ.filter fun x : Qubits (d * b) => (7 : ℝ) / 16 ≤ gridVec x j with hT
  have hsmall : ε * cor9Beta / (6 * Real.pi) < 1 / 6 := by
    have hπ : 3 < Real.pi := Real.pi_gt_three
    rw [div_lt_iff₀ (by positivity)]
    have : ε * cor9Beta ≤ 1 / 6 * (1 / 48) := by
      rw [cor9Beta]
      exact mul_le_mul_of_nonneg_right hε1 (by norm_num)
    nlinarith
  have hgood : ∀ x, p x → |g ⬝ᵥ gridVec x| < 7 / 6 := by
    intro x hx
    have h1 := abs_le_one_of_block hW x
    have h2 : |g ⬝ᵥ gridVec x| ≤ |f x| + |f x - g ⬝ᵥ gridVec x| := by
      have := abs_sub_abs_le_abs_sub (g ⬝ᵥ gridVec x) (f x)
      rw [abs_sub_comm (g ⬝ᵥ gridVec x)] at this
      linarith
    have h3 : |f x - g ⬝ᵥ gridVec x| ≤ ε * cor9Beta / (6 * Real.pi) := hx
    linarith
  have hcov : T ⊆ B0 ∪ B0.image (flipReg j) := by
    intro x hx
    have hxj : (7 : ℝ) / 16 ≤ gridVec x j := (Finset.mem_filter.1 hx).2
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    have hp1 : p x := by
      by_contra h
      exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hp2 : p (flipReg j x) := by
      by_contra h
      exact h2 (Finset.mem_image.2 ⟨flipReg j x, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        flipReg_flipReg j x⟩)
    have e := dot_sub_flipReg g j x
    have hA := hgood x hp1
    have hB := hgood _ hp2
    have hbig : 7 / 3 < |2 * g j * gridVec x j| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : (0 : ℝ) < gridVec x j)]
      nlinarith
    have hsum : |2 * g j * gridVec x j| ≤ |g ⬝ᵥ gridVec x| + |g ⬝ᵥ gridVec (flipReg j x)| := by
      rw [← e]
      exact abs_sub _ _
    linarith
  have hc1 : (T.card : ℝ) ≤ 2 * B0.card := by
    have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := B0) (f := flipReg j)
    exact_mod_cast (show T.card ≤ 2 * B0.card by omega)
  have hc2 : (B0.card : ℝ) ≤ cor9Beta ^ 2 * 2 ^ (d * b) := by
    unfold NearLinear at hnl
    convert hnl
  have hc3 := card_cover hb4 j
  have hN : (0 : ℝ) < 2 ^ (d * b) := by positivity
  rw [cor9Beta] at hc2
  nlinarith

theorem cor9GradBound : Cor9GradBound := fun _ _ _ W f g hε hε1 hW hnl =>
  cor9GradBound_aux hε hε1 ((gradBits_ge hε hε1).trans' (by norm_num)) W f g hW hnl

end

end QCertBench.AGGWTOMO
