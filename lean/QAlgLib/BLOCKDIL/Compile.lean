import QAlgLib.BLOCKDIL.Encode
import QAlgLib.CTMODEL.Main
import QAlgLib.RECURSIVECSD.Blocks
import QAlgLib.TANUCU.Main
import QAlgLib.TANUCU.Sanity

/-!
# BLOCKDIL: `W` is unitary, and its Clifford+T cost (YZZ26 Lemma IV.2, p. 6)

The paper's proof, in its order:

1. `W` consists of two Walsh transforms, the `(2r, k+1)`-UCU `SELECT` and a swap.
   `selectOp_eq_ucOp`: `SELECT` is item `RECURSIVECSD`'s `ucOp` with the `2r`-bit control `(I, J)`.
   With (47) this makes `W` unitary (`dilW_mem_unitaryGroup`).
2. Lemma II.2 with error `δ`: item `TANUCU` (`tanLemma43_blockForm`) at `n' = 2r + k + 1` and
   `k' = k + 1`. `ucuBound_le`: its bound (9) is at most `8` times (64).
3. `H_D` and the swap are Clifford, so adjoining them does not increase the `T`-count or the
   error: `walsh_clifford`, `swap_clifford`, `epsApprox_dilW`.
4. (66), `norm_encoded_sub_le`: `J = ιJ₀`, `ι†ι = I`, and all embeddings have norm at most one.

`lifted_mul_iota` is the line after (62), `Ŵι = ιW`. It is not a claim of the statement (R1) and no
proof here uses it; §V does.
-/

namespace QAlgLib.BLOCKDIL

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.RECURSIVECSD
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {r k : ℕ}

/-! ## The parts of `W` -/

/-- The block of `SELECT` at the `2r`-bit control `x = (I, J)`: `Hal(C_{IJ})`. -/
def selBlock (C : Qubits r → Qubits r → Op k) (x : Qubits (r + r)) : Op (1 + k) :=
  HALMOSDIL.halOp (C (fun i => x (Fin.castAdd r i)) (fun i => x (Fin.natAdd r i)))

/-- **`SELECT` (48) is a `(2r, k+1)`-UCU**, YZZ26 Eq. (8) with control `x = (I, J)`. -/
lemma selectOp_eq_ucOp (C : Qubits r → Qubits r → Op k) : selectOp C = ucOp (selBlock C) := by
  refine DENSITY.op_ext_append fun p q a b => ?_
  obtain ⟨⟨I, J⟩, rfl⟩ := (Fin.appendEquiv r r).surjective p
  obtain ⟨⟨I', J'⟩, rfl⟩ := (Fin.appendEquiv r r).surjective q
  have h := ucOp_apply (selBlock C) (Fin.append I J) (Fin.append I' J') a b
  have he : ∀ {m n : ℕ} (x : Qubits m) (y : Qubits n),
      Fin.appendEquiv m n (x, y) = Fin.append x y := fun x y => funext fun i => by
    rw [Fin.appendEquiv_apply]
  rw [he, he] at h ⊢
  rw [h, selectOp]
  simp only [Matrix.sum_apply, DENSITY.kron_apply, proj, single_apply, DENSITY.append_inj, selBlock,
    Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single I, Finset.sum_eq_single J]
  · by_cases h1 : I = I' <;> by_cases h2 : J = J' <;> simp [h1, h2]
  · intro J₀ _ hJ
    simp [hJ]
  · simp
  · intro I₀ _ hI
    simp [hI]
  · simp

/-- The blocks of `SELECT` are unitary, by (47). -/
lemma selBlock_mem_unitaryGroup {V : Op (r + k)} (hV : IsBlockFlat V) (x : Qubits (r + r)) :
    selBlock (normBlock V) x ∈ unitaryGroup (Qubits (1 + k)) ℂ :=
  HALMOSDIL.halOp_mem_unitaryGroup (norm_normBlock_le hV _ _)

/-- A circuit of Clifford letters is exact, with no `T` gate and no ancilla. -/
lemma epsApprox_of_clifford {n : ℕ} {C : Program n} {U : Op n} (hT : tCount C = 0)
    (hU : progOp C = U) : EpsApprox U 0 0 0 := by
  subst hU
  exact ⟨C, hT, (exactIsZeroError_claim n 0 C (progOp C)).1 (exactImpl_self C)⟩

/-- **`H_D` is a Clifford circuit**: one `H` on each wire. -/
lemma walsh_clifford (r : ℕ) : ∃ C : Program r, tCount C = 0 ∧ progOp C = COUNT.walsh r := by
  refine ⟨(List.finRange r).map fun t => ⟨CTGate.H, QFT.wire1 t⟩, ?_, ?_⟩
  · rw [tCount, Circuit.count, List.countP_eq_zero]
    intro i hi
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi
    simp [isT]
  · have h : ∀ l : List (Fin r),
        Circuit.eval ctMat (l.map fun t => (⟨CTGate.H, QFT.wire1 t⟩ : Instr CTGate r)) =
          Circuit.eval (fun _ g => g.mat) (l.map QFT.hInstr) := by
      intro l
      induction l with
      | nil => rfl
      | cons t l ih =>
        rw [List.map_cons, List.map_cons, Circuit.eval_cons, Circuit.eval_cons, ih]
        rfl
    exact h _

/-- `SWAP(X, B)` as a permutation of wires: wire `i` of `X` and wire `i` of `B` change places. -/
lemma swapReg_eq_permOp (r : ℕ) :
    swapReg r = permOp (finAddFlip : Fin (r + r) ≃ Fin (r + r)) := by
  ext z w
  have h : w ∘ (finAddFlip : Fin (r + r) ≃ Fin (r + r)).symm =
      Fin.append (fun i => w (Fin.natAdd r i)) (fun i => w (Fin.castAdd r i)) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Function.comp_apply, Fin.append_left,
        (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd i r).symm]
    · rw [Function.comp_apply, Fin.append_right,
        (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd i r).symm]
  rw [swapReg, permOp, of_apply, of_apply, h]

/-- **`SWAP(X, B)` is a Clifford circuit.** -/
lemma swap_clifford (r : ℕ) : ∃ C : Program (r + r), tCount C = 0 ∧ progOp C = swapReg r := by
  rw [swapReg_eq_permOp]
  exact (permutations_claim (r + r) _).2

/-! ## `W` is unitary -/

lemma selectOp_mem_unitaryGroup {V : Op (r + k)} (hV : IsBlockFlat V) :
    selectOp (normBlock V) ∈ unitaryGroup (Qubits (r + r + (1 + k))) ℂ := by
  rw [selectOp_eq_ucOp]
  exact ucOp_mem_unitaryGroup (selBlock_mem_unitaryGroup hV)

lemma swapReg_mem_unitaryGroup (r : ℕ) : swapReg r ∈ unitaryGroup (Qubits (r + r)) ℂ := by
  obtain ⟨C, _, h⟩ := swap_clifford r
  exact h ▸ progOp_mem_unitaryGroup C

/-- **"Construct a unitary `W`"** (YZZ26 p. 5). -/
theorem dilW_mem_unitaryGroup {V : Op (r + k)} (hV : IsBlockFlat V) :
    dilW V ∈ unitaryGroup (Qubits (r + r + (1 + k))) ℂ :=
  mul_mem (mul_mem (mul_mem (embed_mem_unitaryGroup _ (swapReg_mem_unitaryGroup r))
    (embed_mem_unitaryGroup _ (BLOCKFLAT.walsh_unitary r))) (selectOp_mem_unitaryGroup hV))
    (embed_mem_unitaryGroup _ (BLOCKFLAT.walsh_unitary r))

/-- The claim `UnitaryW`. -/
theorem unitaryW : UnitaryW :=
  fun _ _ _ _ hV => dilW_mem_unitaryGroup hV

/-! ## The cost -/

/-- **From Lemma II.2's bound (9) to (64)**: at `n' = 2r + k + 1` and `k' = k + 1`, (9) is at most
`8` times (64). Here `2^{(n'+k')/2} = 2d` and `4^{k'} = 4b²` (YZZ26 Eq. (132) at `M = 1`), and
`k' + log₂(1/δ) ≤ 2(k + log₂(1/δ))` since `k ≥ 1`. -/
lemma ucuBound_le (r : ℕ) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    TANUCU.ucuBound (r + r + (1 + k)) (1 + k) δ ≤ 8 * dilCost (r + k) k δ := by
  have hL : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [TANUCU.ucuBound, dilCost]
  set x : ℝ := k + Real.logb 2 (1 / δ) with hx
  have hx1 : 1 ≤ x := by linarith
  have hy : ((1 + k : ℕ) : ℝ) + Real.logb 2 (1 / δ) = 1 + x := by
    push_cast
    ring
  have hd : (2 : ℝ) ^ ((((r + r + (1 + k) : ℕ) : ℝ) + ((1 + k : ℕ) : ℝ)) / 2) =
      2 * 2 ^ (r + k) := by
    have he : (((r + r + (1 + k) : ℕ) : ℝ) + ((1 + k : ℕ) : ℝ)) / 2 = ((r + k + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [he, Real.rpow_natCast, pow_succ, mul_comm]
  have hb : (4 : ℝ) ^ (1 + k) = 4 * (2 ^ k) ^ 2 := by
    rw [pow_add, pow_one, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hs : √(1 + x) ≤ 2 * √x := by
    have h4 : √(4 * x) = 2 * √x := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [hy, hd, hb]
  have h1 : 2 * 2 ^ (r + k) * √(1 + x) ≤ 2 * 2 ^ (r + k) * (2 * √x) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : 4 * (2 ^ k) ^ 2 * (1 + x) ≤ 4 * (2 ^ k) ^ 2 * (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (0 : ℝ) ≤ 2 ^ (r + k) * √x := by positivity
  linarith

/-- **Adjoining `H_D` and `SWAP(X, B)` does not increase the `T`-count, the ancillas or the error**
(YZZ26 p. 6). -/
lemma epsApprox_dilW {V : Op (r + k)} (hV : IsBlockFlat V) {δ : ℝ} {ℓ m : ℕ}
    (h : EpsApprox (selectOp (normBlock V)) δ ℓ m) : EpsApprox (dilW V) δ ℓ m := by
  have hH : ∀ e : Fin r ↪ Fin (r + r + (1 + k)), EpsApprox (embed e (COUNT.walsh r)) 0 0 0 := by
    intro e
    obtain ⟨C, hT, hC⟩ := walsh_clifford r
    exact (relabel_claim.2.2 _ _ 0 0 e _ 0 0 le_rfl).1 (epsApprox_of_clifford hT hC)
  have hX : EpsApprox (embed (regXB r k) (swapReg r)) 0 0 0 := by
    obtain ⟨C, hT, hC⟩ := swap_clifford r
    exact (relabel_claim.2.2 _ _ 0 0 _ _ 0 0 le_rfl).1 (epsApprox_of_clifford hT hC)
  have key := (programComposition_claim (r + r + (1 + k)) 4 m ![0, 0, m, 0] ![0, 0, ℓ, 0]
    ![embed (regXB r k) (swapReg r), embed (regB r k) (COUNT.walsh r), selectOp (normBlock V),
      embed (regX r k) (COUNT.walsh r)] ![0, 0, δ, 0] (by
        intro i
        fin_cases i <;> simp)).1
    (by
      intro i
      fin_cases i
      · exact embed_mem_unitaryGroup _ (swapReg_mem_unitaryGroup r)
      · exact embed_mem_unitaryGroup _ (BLOCKFLAT.walsh_unitary r)
      · exact selectOp_mem_unitaryGroup hV
      · exact embed_mem_unitaryGroup _ (BLOCKFLAT.walsh_unitary r))
    (by
      intro i
      fin_cases i
      · exact hX
      · exact hH _
      · exact h
      · exact hH _)
  have hp : (List.ofFn ![embed (regXB r k) (swapReg r), embed (regB r k) (COUNT.walsh r),
      selectOp (normBlock V), embed (regX r k) (COUNT.walsh r)]).prod = dilW V := by
    simp [List.ofFn_succ, dilW, Matrix.mul_assoc]
  rw [hp] at key
  simpa [Fin.sum_univ_four] using key

/-! ## The encoded block of a circuit near `W` -/

lemma norm_cleanEmb_le (r k : ℕ) : ‖cleanEmb r k‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (cleanEmb r k)
  rw [cleanEmb_conj_mul_self, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (cleanEmb r k)]

/-- `J = ιJ₀` (61) is an isometry. -/
lemma cleanEmbWork_conj_mul_self (r k m : ℕ) :
    (cleanEmbWork r k m)ᴴ * cleanEmbWork r k m = 1 := by
  rw [cleanEmbWork, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (EXACTUNIV.J _ _)ᴴ,
    J_conj_mul_J, Matrix.one_mul, cleanEmb_conj_mul_self]

/-- **The line after (62)**: `Ŵι = ιW` for the lifted query `Ŵ = W ⊗ I_work`. Not a claim of the
statement (R1). -/
lemma lifted_mul_iota (V : Op (r + k)) (m : ℕ) :
    DENSITY.kron (dilW V) (1 : Op m) * EXACTUNIV.J (r + r + (1 + k)) m =
      EXACTUNIV.J (r + r + (1 + k)) m * dilW V := by
  rw [← DENSITY.embed_castAddEmb_eq_kron, embed_castAdd_mul_J]

/-- **YZZ26 Eq. (66)**: `‖J†W̃J − V/ρ‖ = ‖J₀†ι†(W̃ι − ιW)J₀‖ ≤ ‖W̃ι − ιW‖ ≤ δ`. -/
lemma norm_encoded_sub_le (hk : 1 ≤ k) {V : Op (r + k)} (hV : IsBlockFlat V) {m : ℕ}
    {Wt : Op (r + r + (1 + k) + m)} {δ : ℝ} (h : ImplementsWithin Wt (dilW V) δ) :
    ‖(cleanEmbWork r k m)ᴴ * Wt * cleanEmbWork r k m - ((rho r k : ℝ) : ℂ)⁻¹ • V‖ ≤ δ := by
  obtain ⟨h1, h2⟩ := lemmaIV1 r k hk V hV
  set ι := EXACTUNIV.J (r + r + (1 + k)) m with hι
  have hJ : ιᴴ * ι = 1 := J_conj_mul_J _ _
  have e : (cleanEmbWork r k m)ᴴ * Wt * cleanEmbWork r k m - ((rho r k : ℝ) : ℂ)⁻¹ • V =
      (cleanEmb r k)ᴴ * (ιᴴ * ((Wt * ι - ι * dilW V) * cleanEmb r k)) := by
    rw [← h2, ← h1, cleanEmbWork, ← hι, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub]
    congr 1
    · simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc ι, ← Matrix.mul_assoc ιᴴ, hJ, Matrix.one_mul, Matrix.mul_assoc]
  have hc := norm_cleanEmb_le r k
  have hc' : ‖(cleanEmb r k)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact hc
  have hι' : ‖ιᴴ‖ ≤ 1 := norm_J_conj_le _ _
  rw [e]
  calc ‖(cleanEmb r k)ᴴ * (ιᴴ * ((Wt * ι - ι * dilW V) * cleanEmb r k))‖
      ≤ ‖(cleanEmb r k)ᴴ‖ * (‖ιᴴ‖ * (‖Wt * ι - ι * dilW V‖ * ‖cleanEmb r k‖)) :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))
    _ ≤ 1 * (1 * (‖Wt * ι - ι * dilW V‖ * 1)) := by gcongr
    _ = ‖Wt * ι - ι * dilW V‖ := by ring
    _ ≤ δ := h

/-! ## Lemma IV.2 -/

/-- **YZZ26 Lemma IV.2.** The flagged hypothesis is used only through item `TANUCU`'s Lemma 4.3. -/
theorem lemmaIV2 (hCT : FLAGGED.SingleQubitCliffordTApprox) : LemmaIV2 := by
  obtain ⟨C₀, hC₀⟩ := TANUCU.tanLemma43_blockForm (TANUCU.statement hCT)
  refine ⟨8 * |C₀|, fun r k hr hk V hV δ hδ hδ2 => ?_⟩
  have hδ1 : δ < 1 := by linarith
  obtain ⟨ℓ, m, hA, hℓ, hm⟩ := hC₀ (r + r) (1 + k) (by omega) (by omega)
    (selBlock (normBlock V)) (selBlock_mem_unitaryGroup hV) δ hδ hδ1
  rw [← selectOp_eq_ucOp] at hA
  have hB : C₀ * TANUCU.ucuBound (r + r + (1 + k)) (1 + k) δ ≤
      8 * |C₀| * dilCost (r + k) k δ := by
    have h0 := TANUCU.one_le_ucuBound (r + r + (1 + k)) (1 + k) (by omega) hδ hδ1
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (zero_le_one.trans h0)
    have h2 := mul_le_mul_of_nonneg_left (ucuBound_le r hk hδ hδ1) (abs_nonneg C₀)
    linarith
  obtain ⟨Wt, hT, hW⟩ := epsApprox_dilW hV hA
  refine ⟨m, Wt, hW, ?_, hm.trans hB, norm_encoded_sub_le hk hV hW⟩
  rw [hT]
  exact hℓ.trans hB

end

end QAlgLib.BLOCKDIL
