import QCertBench.CLIFFORDROUND.Frame
import QCertBench.PAULI.Main

/-!
# CLIFFORDROUND: DKP07 Theorem 4, the "if" direction, for standard patterns

DKP07's proof (pp. 25–26): take the standard pattern with independent `M^x`, `M^y` measurements
(Lemma 14), let `i` be an input and `C_i` be `X_i` or `Z_i`; the pattern `𝒫 C_i` implements `U C_i`,
and pushing `C_i` through the pattern gives "`𝒫 C_i` also implements `C'_O C_O U`, and therefore
`U C_i = C'_O C_O U`", a non-dependent Pauli correction. So `U` sends `X_i` and `Z_i` to Pauli
operators, and "`U` belongs to the normalizer of the Pauli group, and hence by definition to the
Clifford group".

* `realize_frame` (module `Frame`) gives `[[𝒫]](F ρ F†) = F' [[𝒫]](ρ) F'†` for the frame `F` of
  `C_i` on the inputs and a frame `F'` on the outputs.
* With `[[𝒫]](ρ) = A ρ A†` this is `(A F) ρ (A F)† = (F' A) ρ (F' A)†` for every `ρ`, so `A F` is a
  phase times `F' A` (`eq_smul_of_conj_eq`): DKP07's equality of maps, up to the global phase that
  a channel does not see.
* Read along the orderings of the inputs and outputs, `F` is `X_k` or `Z_k` and `F'` is a Pauli
  operator (`frame_reindex`, `isPauliOp_prodOp_xz`), so `U C U†` is a unit phase `μ` times a Pauli
  operator `i^k W_s`; it is Hermitian, so the total coefficient `μ i^k` of the Pauli string `W_s` is
  `±1` (`isPauliOp_of_herm`). The unit phase `μ` itself need not be `±1`.
* A unitary that sends every `X_k` and `Z_k` to a Pauli operator normalizes the Pauli group
  (`clifford_of_conj`), with item PAULI's characterization of the Clifford group.
-/

namespace QCertBench.CLIFFORDROUND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.PATTERN
  QCertBench.PATTERNSEM QCertBench.STANDARD QCertBench.SIGNALSHIFT QCertBench.CPTP
open Fin.CommRing

noncomputable section

/-! ## Equal conjugation channels -/

lemma conj_single_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) (a b : n) (c d : m) :
    (X * Matrix.single a b (1 : ℂ) * Xᴴ) c d = X c a * star (X d b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [conjTranspose_apply]
    · intro a' _ ha'
      simp [Ne.symm ha']
    · simp
  · intro b' _ hb'
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    · simp
    · intro a' _
      simp [Ne.symm hb']
  · simp

lemma mul_star_eq_norm_sq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Two operators with the same conjugation channel differ by a phase.** -/
lemma eq_smul_of_conj_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (X Y : Matrix m n ℂ) (h : ∀ ρ : Matrix n n ℂ, X * ρ * Xᴴ = Y * ρ * Yᴴ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ X = μ • Y := by
  have key : ∀ c a d b, X c a * star (X d b) = Y c a * star (Y d b) := fun c a d b => by
    rw [← conj_single_apply, ← conj_single_apply, h]
  by_cases hY : ∀ c a, Y c a = 0
  · refine ⟨1, norm_one, ?_⟩
    ext c a
    have h2 := key c a c a
    rw [hY c a, zero_mul, mul_star_eq_norm_sq] at h2
    have h3 : ‖X c a‖ = 0 := by
      have : ‖X c a‖ ^ 2 = 0 := by exact_mod_cast h2
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this
    rw [one_smul, hY c a, norm_eq_zero.1 h3]
  · push Not at hY
    obtain ⟨c₀, a₀, h0⟩ := hY
    have hn := key c₀ a₀ c₀ a₀
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq] at hn
    have hn' : ‖X c₀ a₀‖ = ‖Y c₀ a₀‖ := by
      have : ‖X c₀ a₀‖ ^ 2 = ‖Y c₀ a₀‖ ^ 2 := by exact_mod_cast hn
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have hX0 : X c₀ a₀ ≠ 0 := fun hx => h0 (norm_eq_zero.1 (by rw [← hn', hx, norm_zero]))
    have hsX : star (X c₀ a₀) ≠ 0 := star_ne_zero.2 hX0
    refine ⟨star (Y c₀ a₀) / star (X c₀ a₀), ?_, ?_⟩
    · rw [norm_div, norm_star, norm_star, hn', div_self (norm_ne_zero_iff.2 h0)]
    · ext c a
      rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hsX]
      rw [key c a c₀ a₀]
      ring

/-! ## Reading the frames along the orderings -/

lemma reindex_mul_reindex {l m n l' m' n' : Type*} [Fintype m] [Fintype m'] (e₁ : l ≃ l')
    (e₂ : m ≃ m') (e₃ : n ≃ n') (M : Matrix l m ℂ) (N : Matrix m n ℂ) :
    reindex e₁ e₂ M * reindex e₂ e₃ N = reindex e₁ e₃ (M * N) := by
  simp only [Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv M N _ _ _

lemma reindex_smul' {l m l' m' : Type*} (e₁ : l ≃ l') (e₂ : m ≃ m') (μ : ℂ) (M : Matrix l m ℂ) :
    reindex e₁ e₂ (μ • M) = μ • reindex e₁ e₂ M := by
  ext i j
  rfl

lemma reindex_opAlong {Q : Type*} [DecidableEq Q] (P : Pattern Q) {n : ℕ}
    (eI : Fin n ≃ {a // a ∈ P.I}) (eO : Fin n ≃ {a // a ∈ P.O}) (U : Op n) :
    reindex (labelsAlong eO) (labelsAlong eI) (opAlong P eI eO U) = U := by
  ext i j
  simp [opAlong, Matrix.reindex_apply]

lemma xz_apply (a b u v : Fin 2) :
    (pauliXMat ^ (a : ℕ) * pauliZMat ^ (b : ℕ)) u v = if v = u + a then sgn (b * (u + a)) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    simp [pauliXMat, pauliZMat, Matrix.mul_apply, Fin.sum_univ_two, sgn]

/-- **The frame along an ordering** is the tensor product of the one-qubit `X^{x_k} Z^{z_k}`. -/
lemma frame_reindex {Q : Type*} [DecidableEq Q] (S : Finset Q) {n : ℕ} (e : Fin n ≃ {a // a ∈ S})
    (x z : Q → Fin 2) :
    reindex (labelsAlong e) (labelsAlong e) (linMat (frame S x z)) =
      prodOp fun j => pauliXMat ^ ((x (e j).1 : Fin 2) : ℕ) * pauliZMat ^ ((z (e j).1 : Fin 2) : ℕ) := by
  ext Y W
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, prodOp_apply]
  simp only [xz_apply]
  have hy : ∀ a : {a // a ∈ S}, (labelsAlong e).symm Y a = Y (e.symm a) := fun _ => rfl
  have hw : ∀ a : {a // a ∈ S}, (labelsAlong e).symm W a = W (e.symm a) := fun _ => rfl
  rw [linMat, Matrix.of_apply, frame_apply, vket_apply]
  have hsum : ∑ b ∈ S, z b * (glob ((labelsAlong e).symm Y) b + x b) =
      ∑ j, z (e j).1 * (Y j + x (e j).1) := by
    rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [glob_mem _ (e j).2, hy, Equiv.symm_apply_apply]
  by_cases hW : ∀ j, W j = Y j + x (e j).1
  · have hsh : shiftLab x ((labelsAlong e).symm Y) = (labelsAlong e).symm W := by
      funext a
      rw [hw, shiftLab, hy, hW (e.symm a), Equiv.apply_symm_apply]
    rw [ite_eq_left hsh, mul_one, frameSign, hsum, sgn_sum]
    exact Finset.prod_congr rfl fun j _ => (ite_eq_left (hW j)).symm
  · push Not at hW
    obtain ⟨j, hj⟩ := hW
    have hsh : shiftLab x ((labelsAlong e).symm Y) ≠ (labelsAlong e).symm W := by
      intro h
      have := congrFun h (e j)
      rw [shiftLab, hy, hw, Equiv.symm_apply_apply] at this
      exact hj this.symm
    rw [ite_eq_right hsh, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- `X^a` as a Pauli label. -/
def xcode (a : Fin 2) : Fin 4 :=
  if a = 0 then 0 else 1

/-- `Z^b` as a Pauli label. -/
def zcode (b : Fin 2) : Fin 4 :=
  if b = 0 then 0 else 3

lemma xz_pauli (a b : Fin 2) :
    pauliXMat ^ (a : ℕ) * pauliZMat ^ (b : ℕ) = pauliMat (xcode a) * pauliMat (zcode b) := by
  fin_cases a <;> fin_cases b <;> simp [xcode, zcode, pauliMat_zero, pauliMat_one, pauliMat_three]

/-- **A frame is a Pauli operator**: `⊗_k X^{a_k} Z^{b_k} = W_{x(a)} W_{z(b)}`. -/
lemma isPauliOp_prodOp_xz {n : ℕ} (a b : Fin n → Fin 2) :
    IsPauliOp (prodOp fun j => pauliXMat ^ (a j : ℕ) * pauliZMat ^ (b j : ℕ)) := by
  have h : (prodOp fun j => pauliXMat ^ (a j : ℕ) * pauliZMat ^ (b j : ℕ)) =
      pauliString (fun j => xcode (a j)) * pauliString (fun j => zcode (b j)) := by
    rw [pauliString_eq, pauliString_eq, prodOp_mul]
    congr 1
    funext j
    exact xz_pauli _ _
  rw [h]
  exact (isPauliOp_pauliString _).mul (isPauliOp_pauliString _)

lemma prodOp_xAt {Q : Type*} [DecidableEq Q] {S : Finset Q} {n : ℕ} (e : Fin n ≃ {a // a ∈ S})
    (k : Fin n) :
    (prodOp fun j => pauliXMat ^ (((if (e j).1 = (e k).1 then 1 else 0 : Fin 2)) : ℕ) *
      pauliZMat ^ (((0 : Fin 2)) : ℕ)) = pauliString (xAt k) := by
  rw [pauliString_eq]
  congr 1
  funext j
  by_cases hj : j = k
  · subst hj
    simp [xAt, pauliMat_one]
  · have hne : (e j).1 ≠ (e k).1 := fun h => hj (e.injective (Subtype.ext h))
    simp [xAt, hne, hj, pauliMat_zero]

lemma prodOp_zAt {Q : Type*} [DecidableEq Q] {S : Finset Q} {n : ℕ} (e : Fin n ≃ {a // a ∈ S})
    (k : Fin n) :
    (prodOp fun j => pauliXMat ^ (((0 : Fin 2)) : ℕ) *
      pauliZMat ^ (((if (e j).1 = (e k).1 then 1 else 0 : Fin 2)) : ℕ)) = pauliString (zAt k) := by
  rw [pauliString_eq]
  congr 1
  funext j
  by_cases hj : j = k
  · subst hj
    simp [zAt, pauliMat_three]
  · have hne : (e j).1 ≠ (e k).1 := fun h => hj (e.injective (Subtype.ext h))
    simp [zAt, hne, hj, pauliMat_zero]

/-- A unit phase `μ` times a Pauli operator `i^k W_s` that is Hermitian is a Pauli operator: the
total coefficient `μ i^k` of the Pauli string `W_s` is `±1` (`μ` itself need not be). -/
lemma isPauliOp_of_herm {n : ℕ} {B : Op n} (hB : IsPauliOp B) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hH : (μ • B)ᴴ = μ • B) : IsPauliOp (μ • B) := by
  obtain ⟨k, s, rfl⟩ := hB
  rw [smul_smul] at hH ⊢
  have hc : ‖μ * Complex.I ^ (k : ℕ)‖ = 1 := by rw [norm_mul, hμ, norm_I_pow, one_mul]
  have hstar : star (μ * Complex.I ^ (k : ℕ)) = μ * Complex.I ^ (k : ℕ) := by
    rw [conjTranspose_smul, pauliString_conjTranspose] at hH
    exact smul_left_injective ℂ (pauliString_ne_zero s) hH
  have hcc : (μ * Complex.I ^ (k : ℕ)) * (μ * Complex.I ^ (k : ℕ)) = 1 := by
    have h1 := mul_star_eq_norm_sq (μ * Complex.I ^ (k : ℕ))
    rw [hstar, hc] at h1
    simpa using h1
  rcases mul_self_eq_one_iff.1 hcc with h | h
  · rw [h]
    have := isPauliOp_of_nat 0 s
    rwa [pow_zero] at this
  · rw [h]
    have := isPauliOp_of_nat 2 s
    rwa [Complex.I_sq] at this

/-! ## Normalizing the Pauli group -/

/-- **A unitary that sends every `X_k` and `Z_k` to a Pauli operator is in the Clifford group.** -/
theorem clifford_of_conj {n : ℕ} (U : UOp n)
    (hx : ∀ k, IsPauliOp ((U : Op n) * pauliString (xAt k) * (U : Op n)ᴴ))
    (hz : ∀ k, IsPauliOp ((U : Op n) * pauliString (zAt k) * (U : Op n)ᴴ)) :
    U ∈ cliffordGroup n := by
  have hsingle : ∀ (a : Fin n) (p : Fin 4),
      IsPauliOp ((U : Op n) * pauliString (Function.update (fun _ => 0) a p) * (U : Op n)ᴴ) := by
    intro a p
    have hp4 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by
      revert p
      decide
    rcases hp4 with rfl | rfl | rfl | rfl
    · rw [Function.update_eq_self_iff.2 rfl, pauliString_zero', Matrix.mul_one,
        uOp_mul_conjTranspose]
      exact isPauliOp_one
    · exact hx a
    · have hm := pauliString_mul (xAt a) (zAt a)
      have hxor : (fun j => pauliXor (xAt a j) (zAt a j)) = Function.update (fun _ => 0) a 2 := by
        funext j
        by_cases hj : j = a
        · subst hj
          simp [xAt, zAt]
          rfl
        · simp [xAt, zAt, hj]
          rfl
      rw [hxor] at hm
      have hprod := (hx a).mul (hz a)
      rw [conj_mul_conj, hm, Matrix.mul_smul, Matrix.smul_mul] at hprod
      have h3 := hprod.smul_I_pow (3 * ∑ j, (pauliPhase (xAt a j) (zAt a j) : ℕ))
      rwa [smul_smul, ← pow_add, show ∀ m : ℕ, 3 * m + m = 4 * m from fun m => by ring, pow_mul,
        Complex.I_pow_four, one_pow, one_smul] at h3
    · exact hz a
  rw [mem_cliffordGroup_iff]
  intro A hA
  rw [mem_pauliGroup_iff] at hA ⊢
  obtain ⟨k, s, hs⟩ := hA
  have hT : ∀ T : Finset (Fin n), IsPauliOp ((U : Op n) *
      pauliString (fun j => if j ∈ T then s j else 0) * (U : Op n)ᴴ) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      rw [pauliString_zero', Matrix.mul_one, uOp_mul_conjTranspose]
      exact isPauliOp_one
    | insert a T ha ih =>
      have hsplit : pauliString (fun j => if j ∈ insert a T then s j else 0) =
          pauliString (Function.update (fun _ => 0) a (s a)) *
            pauliString (fun j => if j ∈ T then s j else 0) := by
        rw [pauliString_mul_of_disjoint]
        · congr 1
          funext j
          by_cases hj : j = a
          · subst hj
            by_cases h0 : s j = 0 <;> simp [ha, h0]
          · simp [hj]
        · intro j
          by_cases hj : j = a
          · subst hj
            exact Or.inr (by simp [ha])
          · exact Or.inl (Function.update_of_ne hj _ _)
      rw [hsplit, ← conj_mul_conj]
      exact (hsingle a _).mul ih
  have hall : IsPauliOp ((U : Op n) * pauliString s * (U : Op n)ᴴ) := by
    simpa using hT Finset.univ
  show IsPauliOp ((U : Op n) * (A : Op n) * (U : Op n)ᴴ)
  rw [hs, Matrix.mul_smul, Matrix.smul_mul]
  exact hall.smul_I_pow k

/-! ## Theorem 4, the "if" direction -/

/-- **`U` sends the frame of the inputs to a Pauli operator.** -/
theorem conj_pauli {Q : Type*} [DecidableEq Q] (P : Pattern Q) {n : ℕ}
    (eI : Fin n ≃ {a // a ∈ P.I}) (eO : Fin n ≃ {a // a ∈ P.O}) (U : UOp n) (hP : P.Valid)
    (hN : NEMC P.cmds) (hX : OnlyMxMy P) (hU : Implements P eI eO (U : Op n)) (x z : Q → Fin 2)
    (A : Op n)
    (hA : (prodOp fun j => pauliXMat ^ ((x (eI j).1 : Fin 2) : ℕ) *
      pauliZMat ^ ((z (eI j).1 : Fin 2) : ℕ)) = A)
    (hH : Aᴴ = A) : IsPauliOp ((U : Op n) * A * (U : Op n)ᴴ) := by
  obtain ⟨l, hV', -, hX', hInd', -, hR', -⟩ := lemma14Standard Q P hP hN hX
  have hIL : IndepL (withCmds P l).cmds := fun c hc i p α s t he =>
    ⟨(hX' c hc i p α s t he).1, (hX' c hc i p α s t he).2, hInd' c hc i p α s t he⟩
  obtain ⟨x', z', hfr⟩ := realize_frame (withCmds P l) hV' hIL x z
  have hconj : ∀ ρ : Matrix (VQubits {a // a ∈ P.I}) (VQubits {a // a ∈ P.I}) ℂ, (opAlong P eI eO (U : Op n) * linMat (frame P.I x z)) * ρ *
      (opAlong P eI eO (U : Op n) * linMat (frame P.I x z))ᴴ =
      (linMat (frame P.O x' z') * opAlong P eI eO (U : Op n)) * ρ *
        (linMat (frame P.O x' z') * opAlong P eI eO (U : Op n))ᴴ := by
    intro ρ
    have h1 : realize P (linMat (frame P.I x z) * ρ * (linMat (frame P.I x z))ᴴ) =
        linMat (frame P.O x' z') * realize P ρ * (linMat (frame P.O x' z'))ᴴ := by
      have h0 := hfr ρ
      rw [hR'] at h0
      exact h0
    rw [hU, hU] at h1
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc] at h1 ⊢
    exact h1
  obtain ⟨μ, hμ, hXY⟩ := eq_smul_of_conj_eq _ _ hconj
  have h2 := congrArg (Matrix.reindex (labelsAlong eO) (labelsAlong eI)) hXY
  rw [← reindex_mul_reindex (labelsAlong eO) (labelsAlong eI) (labelsAlong eI), reindex_opAlong,
    frame_reindex, hA, reindex_smul',
    ← reindex_mul_reindex (labelsAlong eO) (labelsAlong eO) (labelsAlong eI),
    reindex_opAlong] at h2
  have hB := isPauliOp_prodOp_xz (fun j => x' (eO j).1) (fun j => z' (eO j).1)
  rw [← frame_reindex] at hB
  have h3 : (U : Op n) * A * (U : Op n)ᴴ =
      μ • reindex (labelsAlong eO) (labelsAlong eO) (linMat (frame P.O x' z')) := by
    rw [h2, Matrix.smul_mul, Matrix.mul_assoc, uOp_mul_conjTranspose, Matrix.mul_one]
  rw [h3]
  refine isPauliOp_of_herm hB hμ ?_
  rw [← h3, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH,
    Matrix.mul_assoc]

/-- **DKP07 Theorem 4, the "if" direction, for standard patterns.** -/
theorem theorem4If : Theorem4If.{u} := by
  intro Q _ P n eI eO U hP hN hX hU
  apply clifford_of_conj
  · intro k
    exact conj_pauli P eI eO U hP hN hX hU (fun a => if a = (eI k).1 then 1 else 0) 0 _
      (prodOp_xAt eI k) (pauliString_conjTranspose _)
  · intro k
    exact conj_pauli P eI eO U hP hN hX hU 0 (fun a => if a = (eI k).1 then 1 else 0) _
      (prodOp_zAt eI k) (pauliString_conjTranspose _)

end

end QCertBench.CLIFFORDROUND
