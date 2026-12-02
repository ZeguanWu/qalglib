import QCertBench.DYSONSIM.Compare
import QCertBench.BEPROD.Basic
import QCertBench.DYSONTRUNC.Statement

/-!
# DYSONSIM: the matrix elements of `TDS_β`, LW18 (B12)–(B15), corrected

Registers: `A = a + (d + 1)` (the ancillas of `HAM-T`, then `e, f`) and `S = d + s` (time, system).

* `Vj`: the unitaries `U_1, U_2, …` of (B12): `U†·HAM-T·U` and `U†·HAM-T·LT·U`;
* `block_Vj`: their blocks, `H_1 = U†DU`, `H_{j+1} = U†DGU`;
* `pH_eq_Yseq`, `inner_pH`: the products `H_k ⋯ H_1` on `|0⟩_d`, by item `Series`;
* `bLab`, `hp_bLab`: the label of `k` in the counter `b`, which holds `k − 1`, and its control (issue DSIM-11);
* `onB`: `COEF` on the register `b`;
* `inner_tds`: the matrix element of `TDS_β = COEF'† DYS_K COEF`, for any `COEF, COEF'` (B15).
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

variable {a d s nc : ℕ}

/-! ## The unitaries of (B12) -/

/-- `U` on the time register. -/
def onS (s : ℕ) (Ud : Op d) : Op (d + s) :=
  embed (Fin.castAddEmb s) Ud

/-- `U` on the time register, with the ancillas `A` in front. -/
def Uh (a s : ℕ) (Ud : Op d) : Op ((a + (d + 1)) + (d + s)) :=
  embed (Fin.natAddEmb (a + (d + 1))) (onS s Ud)

/-- The factor `LT` of (B12), absent for `k = 1`. -/
def Lj (s : ℕ) (Ud : Op d) (j : ℕ) : Op ((d + 1) + (d + s)) :=
  if j = 0 then 1 else ltOp Ud

/-- **(B12).** `U_{j+1} = U† · HAM-T · LT · U`, without `LT` for `j = 0`. -/
def Vj (O : Op (a + (d + s))) (Ud : Op d) (j : ℕ) : Op ((a + (d + 1)) + (d + s)) :=
  (Uh a s Ud)ᴴ * BEPROD.prodOp O (Lj s Ud j) * Uh a s Ud

lemma op_eq_of_inner {n : ℕ} {P Q : Op n} (h : ∀ ξ' ξ : State n, ⟪ξ', act P ξ⟫_ℂ = ⟪ξ', act Q ξ⟫_ℂ) :
    P = Q :=
  AA.op_ext fun y => ext_inner_left ℂ fun ξ' => h ξ' _

/-- The block of `E† Y E`, for `E = 𝟙 ⊗ X`. -/
lemma block_conj_natAdd {b n : ℕ} (X : Op n) (Y : Op (b + n)) :
    block ((embed (Fin.natAddEmb b) X)ᴴ * Y * embed (Fin.natAddEmb b) X) = Xᴴ * block Y * X := by
  refine op_eq_of_inner fun ξ' ξ => ?_
  rw [inner_block, AA.act_mul_apply, AA.act_mul_apply, inner_act_conj, AE.act_embed_natAdd,
    AE.act_embed_natAdd, ← inner_block, AA.act_mul_apply, AA.act_mul_apply, inner_act_conj]

/-- The blocks of (B12): `H_{j+1} = U† D G_j U`, with `G_0 = 𝟙`. -/
lemma block_Vj (O : Op (a + (d + s))) (Ud : Op d) (j : ℕ) :
    block (Vj O Ud j) = (onS s Ud)ᴴ * (block O * block (Lj s Ud j)) * onS s Ud := by
  rw [Vj, Uh, block_conj_natAdd, BEPROD.block_prodOp]

/-! ## The products -/

section Products

variable {O : Op (a + (d + s))} {Ud : Op d} {F : ℕ → Op s} {M : ℕ}

lemma pH_stable (V : ℕ → Op ((a + (d + 1)) + (d + s))) (m : ℕ) (χ : State (d + s)) {j : ℕ} (hj : m ≤ j) :
    pH V m χ j = pH V m χ m := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    show (if j < m then _ else pH V m χ j) = _
    rw [if_neg (by omega), ih]

/-- `H_k ⋯ H_1 |0⟩_d|ψ⟩ = U† (DG)^{k−1} D U|0⟩_d|ψ⟩`. -/
lemma pH_eq_Yseq (hM : 0 < M) (hUu : Ud ∈ unitaryGroup (Qubits d) ℂ) (hU : act Ud (ket 0) = uState M d)
    (ψ : State s) (m k : ℕ) (hk : k ≤ m) :
    pH (Vj O Ud) m (tensor (ket 0) ψ) k =
      act (onS s Ud)ᴴ (Yseq (block O) (embed (Fin.castAddEmb s) (gMat M d)) (tensor (uState M d) ψ) k) := by
  have hUS : onS s Ud ∈ unitaryGroup (Qubits (d + s)) ℂ := embed_mem_unitaryGroup _ hUu
  have hact : ∀ Y : State (d + s), act (onS s Ud) (act (onS s Ud)ᴴ Y) = Y :=
    OAA2D.act_adjoint_act hUS
  induction k with
  | zero =>
    show tensor (ket 0) ψ = act (onS s Ud)ᴴ (tensor (uState M d) ψ)
    have h : tensor (uState M d) ψ = act (onS s Ud) (tensor (ket 0) ψ) := by
      rw [onS, UNCOMPUTE.act_embed_castAdd_tensor, hU]
    rw [h, OAA2D.adjoint_act_act hUS]
  | succ k ih =>
    have hk' : k < m := by omega
    show (if k < m then act (block (Vj O Ud k)) (pH (Vj O Ud) m (tensor (ket 0) ψ) k) else _) = _
    rw [if_pos hk', ih (by omega), block_Vj, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, hact]
    congr 1
    cases k with
    | zero =>
      have hb : block (Lj s Ud 0) = 1 := by rw [Lj, if_pos rfl, block_one]
      rw [hb, act_one]
      rfl
    | succ k =>
      have hb : block (Lj s Ud (k + 1)) = embed (Fin.castAddEmb s) (gMat M d) := by
        rw [Lj, if_neg (by omega)]
        exact block_ltOp hM hU
      rw [hb]
      rfl

/-- **(B11) with (B12)**: `⟨0|_d H_k ⋯ H_1 |0⟩_d = chainB F k M / M^k`. -/
theorem inner_pH (hM : 0 < M) (hd : M ≤ 2 ^ d) (hUu : Ud ∈ unitaryGroup (Qubits d) ℂ)
    (hU : act Ud (ket 0) = uState M d)
    (hO : ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act (block O) (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ))
    (ψ' ψ : State s) (k K : ℕ) (hk : k ≤ K) :
    ⟪tensor (ket 0) ψ', pH (Vj O Ud) k (tensor (ket 0) ψ) K⟫_ℂ =
      ((M : ℂ)⁻¹) ^ k * ⟪ψ', act (chainB F k M) ψ⟫_ℂ := by
  rw [pH_stable _ _ _ hk, pH_eq_Yseq hM hUu hU ψ k k le_rfl, inner_act_conj, onS,
    UNCOMPUTE.act_embed_castAdd_tensor, hU]
  exact inner_Yseq hM hd hO ψ' ψ k

end Products

/-! ## The counter -/

/-- The control of `CC-U_k`, (B3): both leading bits are `0`, written with the numbers. -/
def pCtl (nc : ℕ) : Qubits (nc + 1) → Qubits nc → Bool :=
  fun l c => decide (toNat l < 2 ^ nc ∧ toNat c < 2 ^ (nc - 1))

lemma lab_lt {nc k : ℕ} : k % 2 ^ (nc + 1) < 2 ^ (nc + 1) :=
  Nat.mod_lt _ (by positivity)

/-- The label of `k` in the counter `b`: it holds `k − 1` modulo `2^{n_b}` (issue DSIM-11). -/
def bLab (nc k : ℕ) : Qubits (nc + 1) :=
  decP (nc + 1) (labelOf (nc + 1) (k % 2 ^ (nc + 1)) lab_lt)

lemma bLab_inj {nc k k' : ℕ} (hk : k < 2 ^ (nc + 1)) (hk' : k' < 2 ^ (nc + 1))
    (h : bLab nc k = bLab nc k') : k = k' := by
  have h1 := (decP (nc + 1)).injective h
  have h2 := congrArg toNat h1
  rwa [toNat_labelOf, toNat_labelOf, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2

/-- The control on the branch with no failure: on for exactly the first `k` steps. -/
theorem hp_bLab {nc K k : ℕ} (hK : K + 1 ≤ 2 ^ nc) (hk : k ≤ K) (j : ℕ) (hj : j < K) :
    pCtl nc ((decP (nc + 1))^[j] (bLab nc k)) (0 : Qubits nc) = decide (j < k) := by
  have hpow : 2 ^ (nc + 1) = 2 * 2 ^ nc := by rw [pow_succ]; ring
  have hkN : k < 2 ^ (nc + 1) := by omega
  have ht : toNat ((decP (nc + 1))^[j] (bLab nc k)) = (k + 2 ^ (nc + 1) - (j + 1)) % 2 ^ (nc + 1) := by
    rw [bLab, ← Function.iterate_succ_apply, toNat_decP_iter _ (by omega), toNat_labelOf,
      Nat.mod_eq_of_lt hkN]
  have hzero : toNat (0 : Qubits nc) < 2 ^ (nc - 1) := by
    rw [toNat_zero]
    positivity
  rw [pCtl, ht, toNat_zero]
  by_cases hc : j < k
  · have e : k + 2 ^ (nc + 1) - (j + 1) = k - (j + 1) + 2 ^ (nc + 1) := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1 : k - (j + 1) < 2 ^ nc := by omega
    have h2 : 0 < 2 ^ (nc - 1) := by positivity
    simp [h1, h2, hc]
  · have e : k + 2 ^ (nc + 1) - (j + 1) < 2 ^ (nc + 1) := by omega
    rw [Nat.mod_eq_of_lt e]
    have h1 : ¬ k + 2 ^ (nc + 1) - (j + 1) < 2 ^ nc := by omega
    simp [h1, hc]

/-! ## `COEF` on the register `b` -/

variable {nb A S : ℕ}

/-- `COEF` on the register `b`. -/
def onB (nc A S : ℕ) (X : Op nb) : Op (1 + ((nb + nc) + (A + S))) :=
  embed (Fin.natAddEmb 1) (embed (Fin.castAddEmb (A + S)) (embed (Fin.castAddEmb nc) X))

lemma act_onB (X : Op nb) (g : Fin 2) (l : Qubits nb) (c : Qubits nc) (φ : State (A + S))
    {ι : Type*} (T : Finset ι) (q : ι → ℂ) (L : ι → Qubits nb)
    (h : act X (ket l) = ∑ k ∈ T, q k • ket (L k)) :
    act (onB nc A S X) (J g l c φ) = ∑ k ∈ T, q k • J g (L k) c φ := by
  rw [J, onB, AE.act_embed_natAdd, ← tensor_ket l c, UNCOMPUTE.act_embed_castAdd_tensor,
    UNCOMPUTE.act_embed_castAdd_tensor, h, UNCOMPUTE.tensor_sum_left, UNCOMPUTE.tensor_sum_left,
    UNCOMPUTE.tensor_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensor_smul_left, tensor_smul_left, tensor_smul_right, tensor_ket]
  rfl

/-! ## `TDS_β` -/

section Tds

variable {O : Op (a + (d + s))} {Ud : Op d} {F : ℕ → Op s} {M K : ℕ}

/-- `TDS_β = COEF'† DYS_K COEF` of (B15), with `Vj` for the unitaries of the gadget. -/
def tdsOp (nc K : ℕ) (X' X : Op (nc + 1)) (O : Op (a + (d + s))) (Ud : Op d) :
    Op (1 + (((nc + 1) + nc) + ((a + (d + 1)) + (d + s)))) :=
  (onB nc (a + (d + 1)) (d + s) X')ᴴ * dysOp (pCtl nc) (decP (nc + 1)) (Vj O Ud) K *
    onB nc (a + (d + 1)) (d + s) X

/-- `|0⟩_g|0⟩_b|0⟩_c|0⟩_A|0⟩_d|ψ⟩`. -/
def J0 (nc a d : ℕ) (ψ : State s) : State (1 + (((nc + 1) + nc) + ((a + (d + 1)) + (d + s)))) :=
  J 0 0 0 (tensor (ket 0) (tensor (ket 0) ψ))

/-- **(B15), for any amplitudes**: if `COEF|0⟩ = ∑_k q_k|k⟩` and `COEF'|0⟩ = ∑_k q'_k|k⟩`, the block of `TDS_β`
is `∑_k q'_k^* q_k chainB F k M / M^k`. -/
theorem inner_tds (hM : 0 < M) (hd : M ≤ 2 ^ d) (hUu : Ud ∈ unitaryGroup (Qubits d) ℂ)
    (hU : act Ud (ket 0) = uState M d)
    (hO : ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act (block O) (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ))
    (hK : K + 1 ≤ 2 ^ nc) {X' X : Op (nc + 1)} {q' q : ℕ → ℂ}
    (hX' : act X' (ket 0) = ∑ k ∈ Finset.range (K + 1), q' k • ket (bLab nc k))
    (hX : act X (ket 0) = ∑ k ∈ Finset.range (K + 1), q k • ket (bLab nc k))
    (ψ' ψ : State s) :
    ⟪J0 nc a d ψ', act (tdsOp nc K X' X O Ud) (J0 nc a d ψ)⟫_ℂ =
      ∑ k ∈ Finset.range (K + 1), (starRingEnd ℂ) (q' k) * q k *
        (((M : ℂ)⁻¹) ^ k * ⟪ψ', act (chainB F k M) ψ⟫_ℂ) := by
  have hN : 2 ^ nc ≤ 2 ^ (nc + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [tdsOp, AA.act_mul_apply, AA.act_mul_apply, inner_act_conj, J0, J0, act_onB X' 0 0 0 _ _ q' _ hX',
    act_onB X 0 0 0 _ _ q _ hX, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkK : k ≤ K := by have := Finset.mem_range.1 hk; omega
  rw [map_smul, inner_smul_right, sum_inner, Finset.sum_eq_single k]
  · rw [inner_smul_left,
      inner_run (pCtl nc) (decP (nc + 1)) (Vj O Ud) (bLab nc k) (bLab nc k) k K (by omega)
        (fun j hj => hp_bLab hK hkK j hj) _ _,
      if_pos rfl, one_mul, inner_pH hM hd hUu hU hO ψ' ψ k K hkK]
    ring
  · intro k' hk' hne
    have hk'K : k' ≤ K := by have := Finset.mem_range.1 hk'; omega
    rw [inner_smul_left,
      inner_run (pCtl nc) (decP (nc + 1)) (Vj O Ud) (bLab nc k) (bLab nc k') k K (by omega)
        (fun j hj => hp_bLab hK hkK j hj) _ _,
      if_neg (fun h => hne (bLab_inj (by omega) (by omega) h))]
    simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end Tds

end

end QCertBench.DYSONSIM
