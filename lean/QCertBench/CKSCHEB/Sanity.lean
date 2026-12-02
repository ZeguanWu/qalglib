import QCertBench.CKSCHEB.Statement
import QCertBench.WALKCHEB.Main
import QCertBench.WALKCHEB.Sanity
import QCertBench.ELECWALK.Basic
import QCertBench.LCUNONUNIT.Sanity
import QCertBench.QLSP.Sanity

/-!
# CKSCHEB: sanity checks

Not part of the statement. They show that the hypotheses of the claims can hold together:

* **`Lemma14`** (`lemma14_hyps`): `1 ∈ D_1`, so `D_κ` is not empty for `κ = 1`.
* **`Eq73` and `Theorem4`** (`thm4_hyps`): for every `s`, `κ ≥ 1`, `0 < ε < 1/2` and `c > 1`: `A = I` (the QLSP
  promise, item QLSP's `isQLSPMatrix_one`) with `d = 1` and item WALKCHEB's walk input (`hypotheses_hold`), the
  register `t = s + 2` with a bijection `walkEquiv` of labels, a unitary `U_T` implementing `T` (`exists_TImpl`, from
  `exists_unitary_mul_eq`: two isometries into a register differ by a unitary), `m = numTerms`, `V` preparing the
  coefficients (item LCUEXACT's `exists_prepare`, the coefficients being positive, `coeffs_pos`), `U` item LCUEXACT's
  SELECT over the walk blocks (unitary: `walkBlock_mem_unitaryGroup`), `P_B = I`, `|b⟩ = |0⟩`, and a run of QSearch
  (item LCUNONUNIT's `Sanity.exists_run`).

The lemmas `walkOp_mem_unitaryGroup`, `walkBlock_mem_unitaryGroup`, `walkBlocks_mem_unitaryGroup`, `coeffs_pos` and
`bPar_pos` are also used by the proof.
-/

namespace QCertBench.CKSCHEB.Sanity

open QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCUNONUNIT QCertBench.CKSCHEB Matrix
open QCertBench.QUBITIZATION (mv mv_ext mv_mul inner_mv mv_smul mv_apply)
open scoped InnerProductSpace

noncomputable section

/-- **`D_1` is not empty**: `1 ∈ D_1`. -/
theorem lemma14_hyps : (1 : ℝ) ∈ APPROXINV.domainD 1 := by
  unfold APPROXINV.domainD
  right
  constructor <;> norm_num

/-! ## The walk space on qubits -/

lemma card_walk (s : ℕ) :
    Fintype.card (Qubits (s + 2 + s)) = Fintype.card (WALKCHEB.WalkIdx (Qubits s)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_sum]
  ring

/-- A bijection of the walk space's labels with a register of `s + 2 + s` qubits. -/
def walkEquiv (s : ℕ) : Qubits (s + 2 + s) ≃ WALKCHEB.WalkIdx (Qubits s) :=
  Fintype.equivOfCardEq (card_walk s)

lemma mv_one {n : Type*} [Fintype n] [DecidableEq n] (x : EuclideanSpace ℂ n) : mv 1 x = x := by
  ext i
  simp [mv_apply, Matrix.one_apply]

lemma mv_add {m n : Type*} [Fintype n] (B : Matrix m n ℂ) (x y : EuclideanSpace ℂ n) :
    mv B (x + y) = mv B x + mv B y := by
  ext i
  simp [mv_apply, mul_add, Finset.sum_add_distrib]

lemma norm_mv_of_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {B : Matrix m n ℂ}
    (hB : Bᴴ * B = 1) (x : EuclideanSpace ℂ n) : ‖mv B x‖ = ‖x‖ := by
  have h : ⟪mv B x, mv B x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_mv, ← mv_mul, hB, mv_one]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- A matrix with `B†B = 1`, as a linear isometry. -/
def isoOf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) (hB : Bᴴ * B = 1) :
    EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toFun := mv B
  map_add' := mv_add B
  map_smul' c x := mv_smul B c x
  norm_map' := norm_mv_of_isometry hB

/-- **Two isometries into a register differ by a unitary**: `J†J = K†K = 1` give a unitary `U` with
`UJ = K`. -/
theorem exists_unitary_mul_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (J K : Matrix (Qubits n) ι ℂ)
    (hJ : Jᴴ * J = 1) (hK : Kᴴ * K = 1) : ∃ U ∈ unitaryGroup (Qubits n) ℂ, U * J = K := by
  let Jl := isoOf J hJ
  let Kl := isoOf K hK
  let L0 : ↥(LinearMap.range Jl.toLinearMap) →ₗᵢ[ℂ] State n :=
    Kl.comp Jl.equivRange.symm.toLinearIsometry
  obtain ⟨U, hU, hUE⟩ := ELECWALK.exists_unitary_of_isometry L0.extend
  refine ⟨U, hU, mv_ext fun x => ?_⟩
  have hx : (⟨Jl x, LinearMap.mem_range_self _ x⟩ : ↥(LinearMap.range Jl.toLinearMap)) = Jl.equivRange x :=
    rfl
  rw [mv_mul, ← QUBITIZATION.act_eq_mv, hUE]
  change L0.extend ↑(⟨Jl x, LinearMap.mem_range_self _ x⟩ : ↥(LinearMap.range Jl.toLinearMap)) = mv K x
  rw [LinearIsometry.extend_apply, hx]
  change Kl (Jl.equivRange.symm (Jl.equivRange x)) = mv K x
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **A unitary implementing `T` exists**, for every walk input and every bijection of labels. -/
theorem exists_TImpl {s t : ℕ} (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) {d : ℕ} {A : Op s}
    {ν : Qubits s → Fin d → Qubits s} {r : Qubits s → Qubits s → ℂ} (h : WALKCHEB.IsInput d A ν r) :
    ∃ UT ∈ unitaryGroup (Qubits (t + s)) ℂ, IsTImpl e (WALKCHEB.isoT d A ν r) UT := by
  have hT := (WALKCHEB.statement.2.1 (Qubits s) d A ν r h).1
  have hK : ((WALKCHEB.isoT d A ν r).submatrix e id)ᴴ * (WALKCHEB.isoT d A ν r).submatrix e id = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, hT, submatrix_id_id]
  obtain ⟨U, hU, hUJ⟩ := exists_unitary_mul_eq (BLOCKENC.ancIn s (ket 0 : State t)) _
    (QUBITIZATION.conjTranspose_ancIn_mul_self (norm_ket _)) hK
  refine ⟨U, hU, fun ψ => ?_⟩
  rw [QUBITIZATION.act_eq_mv, ← QUBITIZATION.mv_ancIn, ← mv_mul, hUJ]
  ext z
  simp [embedState, mv_apply]

/-! ## The walk is unitary -/

lemma swapOp_conjTranspose (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (WALKCHEB.swapOp ι)ᴴ = WALKCHEB.swapOp ι := by
  ext x y
  have hiff : (y = x.swap) ↔ (x = y.swap) :=
    ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
  simp only [conjTranspose_apply, WALKCHEB.swapOp, of_apply, hiff]
  split_ifs <;> simp

lemma swapOp_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    WALKCHEB.swapOp ι * WALKCHEB.swapOp ι = 1 := by
  ext x y
  rw [WALKCHEB.mul_swapOp_apply]
  simp only [WALKCHEB.swapOp, of_apply, one_apply, Prod.swap_swap]

/-- **`W = S(2TT† − 𝟙)` is unitary**: `S` is a self-inverse permutation and `2TT† − 𝟙` a reflection, since
`T†T = 𝟙`. -/
theorem walkOp_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {A : Matrix ι ι ℂ}
    {ν : ι → Fin d → ι} {r : ι → ι → ℂ} (h : WALKCHEB.IsInput d A ν r) :
    WALKCHEB.walkOp d A ν r ∈ unitaryGroup (WALKCHEB.WalkIdx ι) ℂ := by
  have hT := (WALKCHEB.statement.2.1 ι d A ν r h).1
  set T := WALKCHEB.isoT d A ν r
  have hP : T * Tᴴ * (T * Tᴴ) = T * Tᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hT, Matrix.one_mul]
  have hR : ((2 : ℂ) • (T * Tᴴ) - 1)ᴴ = (2 : ℂ) • (T * Tᴴ) - 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
    simp
  have hRR : ((2 : ℂ) • (T * Tᴴ) - 1) * ((2 : ℂ) • (T * Tᴴ) - 1) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, hP, mul_one, one_mul, one_mul,
      show (2 : ℂ) * 2 = 2 + 2 by norm_num, add_smul]
    abel
  have hRu : (2 : ℂ) • (T * Tᴴ) - 1 ∈ unitaryGroup (WALKCHEB.WalkIdx ι) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hR, hRR]
  have hSu : WALKCHEB.swapOp ι ∈ unitaryGroup (WALKCHEB.WalkIdx ι) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, swapOp_conjTranspose, swapOp_mul_self]
  exact mul_mem hSu hRu

/-- An operator on the walk space, read on the register through `e`, keeps unitarity. -/
lemma embedOp_mem_unitaryGroup {s t : ℕ} (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s))
    {M : Matrix (WALKCHEB.WalkIdx (Qubits s)) (WALKCHEB.WalkIdx (Qubits s)) ℂ}
    (hM : M ∈ unitaryGroup (WALKCHEB.WalkIdx (Qubits s)) ℂ) : embedOp e M ∈ unitaryGroup (Qubits (t + s)) ℂ := by
  rw [mem_unitaryGroup_iff'] at hM ⊢
  rw [embedOp, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, hM, submatrix_one_equiv]

/-- **`U_T† Wⁿ U_T` is unitary.** -/
theorem walkBlock_mem_unitaryGroup {s t : ℕ} (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) {d : ℕ}
    {A : Op s} {ν : Qubits s → Fin d → Qubits s} {r : Qubits s → Qubits s → ℂ} (h : WALKCHEB.IsInput d A ν r)
    {UT : Op (t + s)} (hUT : UT ∈ unitaryGroup (Qubits (t + s)) ℂ) (n : ℕ) :
    walkBlock e UT d A ν r n ∈ unitaryGroup (Qubits (t + s)) ℂ := by
  have hUs : UTᴴ ∈ unitaryGroup (Qubits (t + s)) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hUT
  exact mul_mem (mul_mem hUs (embedOp_mem_unitaryGroup e (pow_mem (walkOp_mem_unitaryGroup h) n))) hUT

/-- **The SELECT unitaries `(−1)^j U_T† W^{2j+1} U_T` are unitary.** -/
theorem walkBlocks_mem_unitaryGroup {s t : ℕ} (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) {d : ℕ}
    {A : Op s} {ν : Qubits s → Fin d → Qubits s} {r : Qubits s → Qubits s → ℂ} (h : WALKCHEB.IsInput d A ν r)
    {UT : Op (t + s)} (hUT : UT ∈ unitaryGroup (Qubits (t + s)) ℂ) (κ ε : ℝ) (j : Fin (numTerms κ d ε)) :
    walkBlocks e UT d A ν r κ ε j ∈ unitaryGroup (Qubits (t + s)) ℂ := by
  have hW := walkBlock_mem_unitaryGroup e h hUT (2 * j + 1)
  change ((-1 : ℂ) ^ (j : ℕ)) • walkBlock e UT d A ν r (2 * j + 1) ∈ _
  rcases neg_one_pow_eq_or ℂ (j : ℕ) with hs | hs <;> rw [hs]
  · rwa [one_smul]
  · rw [mem_unitaryGroup_iff'] at hW ⊢
    rw [neg_one_smul, star_neg, neg_mul_neg, hW]

/-! ## The parameters -/

/-- `b ≥ 1` for `κ, d ≥ 1` and `0 < ε < 1/2`. -/
theorem bPar_pos {κ ε : ℝ} {d : ℕ} (hκ : 1 ≤ κ) (hd : 0 < d) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    0 < bPar κ d ε := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : 1 < 2 * κ * d / (ε / 8) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hlog : 0 < Real.log (2 * κ * d / (ε / 8)) := Real.log_pos hk
  unfold bPar APPROXINV.bOf
  exact Nat.ceil_pos.2 (by positivity)

/-- **The coefficients are positive**: `j < b` for every term, so the bracket contains `binom(2b, 2b)/2^{2b}`. -/
theorem coeffs_pos {κ ε : ℝ} {d : ℕ} (hd : 0 < d) (j : Fin (numTerms κ d ε)) : 0 < coeffs κ d ε j := by
  have hj : (j : ℕ) < bPar κ d ε := lt_of_lt_of_le j.2 (min_le_right _ _)
  have hmem : bPar κ d ε ∈ Finset.Icc ((j : ℕ) + 1) (bPar κ d ε) := Finset.mem_Icc.2 ⟨hj, le_rfl⟩
  have hsum : (0 : ℝ) < ∑ i ∈ Finset.Icc ((j : ℕ) + 1) (bPar κ d ε),
      ((2 * bPar κ d ε).choose (bPar κ d ε + i) : ℝ) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => by positivity) hmem)
    rw [show bPar κ d ε + bPar κ d ε = 2 * bPar κ d ε by ring, Nat.choose_self]
    norm_num
  unfold coeffs APPROXINV.coeffCKS
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-! ## All hypotheses at once -/

/-- **The hypotheses of `Eq73` and `Theorem4` hold together**, for every `s`, `κ ≥ 1`, `0 < ε < 1/2` and `c > 1`. -/
theorem thm4_hyps (s : ℕ) {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hε2 : ε < 1 / 2) {c : ℝ} (hc : 1 < c) :
    ∃ (A : Op s) (_ : A.IsHermitian) (d : ℕ) (ν : Qubits s → Fin d → Qubits s) (r : Qubits s → Qubits s → ℂ)
      (m t : ℕ) (e : Qubits (t + s) ≃ WALKCHEB.WalkIdx (Qubits s)) (UT : Op (t + s))
      (PB : Op s) (U : Op (m + (t + s))) (V : Op m) (b : State s),
      QLSP.IsQLSPMatrix κ A ∧ WALKCHEB.IsInput d A ν r ∧
      UT ∈ unitaryGroup (Qubits (t + s)) ℂ ∧ IsTImpl e (WALKCHEB.isoT d A ν r) UT ∧ numTerms κ d ε ≤ 2 ^ m ∧
      PB ∈ unitaryGroup (Qubits s) ℂ ∧ U ∈ unitaryGroup (Qubits (m + (t + s))) ℂ ∧
      V ∈ unitaryGroup (Qubits m) ℂ ∧ act V (ket 0) = prepState m (coeffs κ d ε) ∧
      IsSelectOn U (walkBlocks e UT d A ν r κ ε) ∧ act PB (ket 0) = b ∧
      ∃ (P : MeasureTheory.Measure (ℕ → AAUNK.Round (m + (t + s))))
        (_ : MeasureTheory.IsProbabilityMeasure P),
        AAUNK.IsRun c ((progA m t s).eval (oracles PB U V)) (flagsZero m t s) P (fun l ω => ω l) := by
  have hsp : Sparse.IsRowSparse 1 (1 : Op s) := by
    intro j
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at ha hb
    exact ha.symm.trans hb
  have hmax : ∀ j k, ‖(1 : Op s) j k‖ ≤ 1 := by
    intro j k
    rw [one_apply]
    split_ifs <;> simp
  obtain ⟨ν, r, hin⟩ := WALKCHEB.hypotheses_hold (Qubits s) 1 one_pos Fintype.card_pos 1 isHermitian_one
    hmax hsp (fun j => by simp)
  obtain ⟨UT, hUT, hTI⟩ := exists_TImpl (walkEquiv s) hin
  have hK : numTerms κ 1 ε ≤ 2 ^ numTerms κ 1 ε := Nat.lt_two_pow_self.le
  have hpos := coeffs_pos (κ := κ) (ε := ε) one_pos
  have hne : coeffs κ 1 ε ≠ 0 := by
    have h1 : 0 < numTerms κ 1 ε :=
      lt_min (Nat.succ_pos _) (bPar_pos hκ one_pos hε hε2)
    intro h0
    exact (hpos ⟨0, h1⟩).ne' (congrFun h0 _)
  obtain ⟨V, hV, hVk⟩ := exists_prepare hK (fun i => (hpos i).le) hne
  have hU := select_mem_unitaryGroup (b := numTerms κ 1 ε)
    (walkBlocks_mem_unitaryGroup (walkEquiv s) hin hUT κ ε)
  obtain ⟨P, hP, hrun⟩ := LCUNONUNIT.Sanity.exists_run (one_mem _) hU hV hc
  exact ⟨1, isHermitian_one, 1, ν, r, numTerms κ 1 ε, s + 2, walkEquiv s, UT, 1, _, V, ket 0,
    QLSP.isQLSPMatrix_one hκ, hin, hUT, hTI, hK, one_mem _, hU, hV, hVk, select_isSelectOn _,
    by rw [act_one]; rfl, P, hP, hrun⟩

end

end QCertBench.CKSCHEB.Sanity
