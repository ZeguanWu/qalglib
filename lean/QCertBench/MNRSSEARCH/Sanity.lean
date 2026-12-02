import QCertBench.MNRSSEARCH.Statement
import QCertBench.APPROXREFL.Sanity

/-!
# MNRSSEARCH: sanity checks

* `chainHyps_jump2`: for every `δ ∈ (0, 1]` and every `ε ∈ (0, 1]` (`eigGap ≤ 1` always), the
  two-state chain with all entries `1/2` (item APPROXREFL's `jump`), its uniform `π` and `M = X`
  satisfy item MARKOV's `ChainHyps`; with `M = ∅` too.
* `isBoxes_jump2`: for every `M`, the encoding `x ↦ |x⟩` in one qubit (`0̄ = 0` at code `0`) and four
  one-gate boxes (a Hadamard on one wire for the set-up and the updates, a diagonal sign for the
  check) satisfy `IsBoxes`. So the hypotheses of `Theorem7` and `Cost7` hold together.
* **Issue MNRSSEARCH-1, the leak.** For the same chain and `M = {0}`, `n = |−⟩|−⟩` is orthogonal to
  every `|x⟩|p_x⟩` and every `|p*_y⟩|y⟩` (so `n ∈ (A + B)^⊥`), the walk `W(P)` fixes it
  (`mu_nVec`), and the phase flip `−ref(M)` maps `|p*_0⟩|0⟩ ∈ B` to a vector with a non-zero
  component along `n` (`leak`). Theorem 6's property 3 covers `A + B` only, and `R(P)` acts as the
  identity on `n` (`W(P)` does), while Lemma 2's hypothesis 3 asks for `−n` up to `β`.
-/

namespace QCertBench.MNRSSEARCH.Sanity

open QCertBench.CIRCUIT QCertBench.Query Matrix
open QCertBench.SZEGEDYSPEC (walkA walkB)
open QCertBench.BACKTRACK (encode IsReflBox)
open QCertBench.APPROXREFL.Sanity (jump unif)
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Coordinates -/

lemma sum_apply' {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → EuclideanSpace ℂ κ) (p : κ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma single_apply' {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) (a : ℂ) :
    EuclideanSpace.single i a j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

lemma tensor_add_right {m k : ℕ} (u : State m) (v v' : State k) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma encode_apply_enc {V : Type*} [Fintype V] {q : ℕ} (enc : V ↪ Qubits q)
    (v : EuclideanSpace ℂ V) (p : V) : encode enc v (enc p) = v p := by
  rw [encode, sum_apply', Finset.sum_eq_single p]
  · simp [ket_apply]
  · intro b _ hb
    simp only [PiLp.smul_apply, ket_apply, smul_eq_mul]
    rw [ite_eq_right fun h => hb (enc.injective h).symm, mul_zero]
  · simp

/-! ## The chain -/

lemma jump2_apply (x y : Fin 2) : jump (Fin 2) x y = 1 / 2 := by
  show MARKOV.Sanity.family (fun _ : Fin 2 => 1 / (Fintype.card (Fin 2) : ℝ)) 1 x y = 1 / 2
  rw [MARKOV.Sanity.family_apply]
  simp

lemma unif2_apply (x : Fin 2) : unif (Fin 2) x = 1 / 2 := by
  simp [unif]

/-- **The chain hypotheses hold** for every `δ, ε ∈ (0, 1]`, with `M = X`. -/
theorem chainHyps_jump2 {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    MARKOV.ChainHyps (jump (Fin 2)) (unif (Fin 2)) δ ε Finset.univ := by
  have h := APPROXREFL.Sanity.chainHyps_jump (X := Fin 2) (by simp)
  have hgap := (SZEGEDYDETECT.Sanity.detectHyps_family (X := Fin 2) (δ := 1) (ε := 1) one_pos
    le_rfl one_pos le_rfl).δ_le
  refine ⟨h.stochastic, h.ergodic, h.stationary, h.reversible, hδ, hδ1.trans hgap, hε, hε1,
    fun _ => ?_⟩
  rw [h.stationary.sum_eq_one]
  exact hε1

/-- With `M = ∅`, for every `δ, ε ∈ (0, 1]`. -/
theorem chainHyps_jump2_empty {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    MARKOV.ChainHyps (jump (Fin 2)) (unif (Fin 2)) δ ε ∅ := by
  have h := chainHyps_jump2 hδ hδ1 hε hε1
  exact ⟨h.stochastic, h.ergodic, h.stationary, h.reversible, hδ, h.δ_le, hε, hε1,
    fun hM => absurd hM Finset.not_nonempty_empty⟩

/-! ## The boxes -/

/-- The encoding `x ↦ |x⟩` in one qubit. -/
def e1 : Fin 2 ↪ Qubits 1 :=
  ⟨fun i => ![i], fun a b h => by simpa using congrFun h 0⟩

lemma e1_zero : e1 0 = 0 := by
  funext j
  rw [Fin.fin_one_eq_zero j]
  rfl

lemma pairEnc_e1 (x y : Fin 2) : pairEnc e1 (x, y) = Fin.append ![x] ![y] := rfl

/-- A Hadamard on the first wire, `H ⊗ I`. -/
def hX : Op (1 + 1) := embed (Fin.castAddEmb 1) (op1 hadamardMat)

/-- A Hadamard on the second wire, `I ⊗ H`. -/
def hY : Op (1 + 1) := embed (Fin.natAddEmb 1) (op1 hadamardMat)

/-- The sign `−1` on `|x⟩` for `x ∈ M`. -/
def signMat (M : Finset (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i ∈ M then -1 else 1

/-- The check: the sign on the first wire. -/
def chk (M : Finset (Fin 2)) : Op (1 + 1) := embed (Fin.castAddEmb 1) (op1 (signMat M))

/-- The four boxes. -/
def boxes (M : Finset (Fin 2)) : ∀ b : Box, Op (size 1 b)
  | .setup => hX
  | .updA => hY
  | .updB => hX
  | .check => chk M

lemma hadamard_unitary : op1 hadamardMat ∈ unitaryGroup (Qubits 1) ℂ :=
  (gates_unitary 1 Gate.H).1

lemma hX_unitary : hX ∈ unitaryGroup (Qubits (1 + 1)) ℂ :=
  embed_mem_unitaryGroup _ hadamard_unitary

lemma hY_unitary : hY ∈ unitaryGroup (Qubits (1 + 1)) ℂ :=
  embed_mem_unitaryGroup _ hadamard_unitary

lemma signMat_unitary (M : Finset (Fin 2)) : op1 (signMat M) ∈ unitaryGroup (Qubits 1) ℂ := by
  refine op1_mem_unitaryGroup ?_
  rw [signMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i ∈ M <;> simp [h]

lemma chk_unitary (M : Finset (Fin 2)) : chk M ∈ unitaryGroup (Qubits (1 + 1)) ℂ :=
  embed_mem_unitaryGroup _ (signMat_unitary M)

lemma ket_pair (x y : Fin 2) :
    (ket (Fin.append ![x] ![y]) : State (1 + 1)) = tensor (ket ![x]) (ket ![y]) :=
  (tensor_ket _ _).symm

lemma act_hX (x y : Fin 2) :
    act hX (ket (Fin.append ![x] ![y])) =
      tensor (act (op1 hadamardMat) (ket ![x])) (ket ![y]) := by
  rw [hX, embed_castAddEmb, ket_pair, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_hY (x y : Fin 2) :
    act hY (ket (Fin.append ![x] ![y])) =
      tensor (ket ![x]) (act (op1 hadamardMat) (ket ![y])) := by
  rw [hY, embed_natAddEmb, ket_pair, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_hadamard_zero :
    act (op1 hadamardMat) (ket ![0]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![0] + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![1] := by
  rw [act_op1_ket]
  simp [hadamardMat]

lemma sqrt_half : ((Real.sqrt (1 / 2) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [one_div, Real.sqrt_inv, Complex.ofReal_inv]

lemma encode_apply_e1 (v : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    encode (pairEnc e1) v = ∑ x : Fin 2, ∑ y : Fin 2, v (x, y) • tensor (ket ![x]) (ket ![y]) := by
  rw [encode, Fintype.sum_prod_type]
  simp only [pairEnc_e1, ket_pair]

lemma walkA_apply (x : Fin 2) (p : Fin 2 × Fin 2) :
    walkA (jump (Fin 2)) x p = if p.1 = x then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  rw [walkA]
  simp only [sum_apply', PiLp.smul_apply, single_apply', jump2_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases p with ⟨a, b⟩
  by_cases h : a = x
  · subst h
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · simp [h]

lemma walkB_apply (y : Fin 2) (p : Fin 2 × Fin 2) :
    walkB (jump (Fin 2)) y p = if p.2 = y then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  rw [walkB]
  simp only [sum_apply', PiLp.smul_apply, single_apply', jump2_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases p with ⟨a, b⟩
  by_cases h : b = y
  · subst h
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · simp [h]

lemma setupState_apply (p : Fin 2 × Fin 2) :
    setupState (unif (Fin 2)) 0 p = if p.2 = 0 then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  rw [setupState]
  simp only [sum_apply', PiLp.smul_apply, single_apply', unif2_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases p with ⟨a, b⟩
  by_cases h : b = 0
  · subst h
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp
  · simp [h]

/-- Every state of the two qubits is the encoding of a walk vector. -/
lemma exists_encode (u : State (1 + 1)) :
    ∃ w, u = encode (pairEnc e1) w := by
  refine ⟨WithLp.toLp 2 fun p => u (pairEnc e1 p), ?_⟩
  ext z
  obtain ⟨b, c, rfl⟩ : ∃ b c : Qubits 1, z = Fin.append b c :=
    ⟨fun j => z (Fin.castAdd 1 j), fun j => z (Fin.natAdd 1 j), by
      rw [eq_append_iff]; exact ⟨rfl, rfl⟩⟩
  have hz : Fin.append b c = pairEnc e1 (b 0, c 0) := by
    rw [pairEnc_e1, ← qubits1_eq b, ← qubits1_eq c]
  rw [hz, encode_apply_enc]

lemma act_chk (M : Finset (Fin 2)) (x y : Fin 2) :
    act (chk M) (tensor (ket ![x]) (ket ![y])) =
      (if x ∈ M then (-1 : ℂ) else 1) • tensor (ket ![x]) (ket ![y]) := by
  rw [chk, embed_castAddEmb, act_reindex_kronecker, act_one, act_op1_ket, ← tensor_smul_left]
  congr 1
  fin_cases x <;> simp [signMat]

/-- **The boxes satisfy `IsBoxes`** for the two-state chain, every `M`, `e = e1`, `x₀ = 0`. -/
theorem isBoxes_jump2 (M : Finset (Fin 2)) :
    IsBoxes (jump (Fin 2)) (unif (Fin 2)) M e1 0 (boxes M) := by
  refine ⟨hX_unitary, ?_, ⟨hY_unitary, fun v => exists_encode _, fun x => ?_, hX_unitary,
    fun v => exists_encode _, fun y => ?_⟩, chk_unitary M, fun v => ?_⟩
  · show act hX (ket (Fin.append ![0] ![0])) = _
    rw [act_hX, act_hadamard_zero, encode_apply_e1]
    simp only [setupState_apply, Fin.sum_univ_two]
    simp [tensor_add_left, tensor_smul_left]
  · show act hY (ket (Fin.append ![x] ![0])) = _
    rw [act_hY, act_hadamard_zero, encode_apply_e1]
    simp only [walkA_apply, Fin.sum_univ_two]
    fin_cases x <;> simp [tensor_add_right, tensor_smul_right]
  · show act hX (ket (Fin.append ![0] ![y])) = _
    rw [act_hX, act_hadamard_zero, encode_apply_e1]
    simp only [walkB_apply, Fin.sum_univ_two]
    fin_cases y <;> simp [tensor_add_left, tensor_smul_left]
  · show act (chk M) (encode (pairEnc e1) v) = encode (pairEnc e1) (markFlip M v)
    rw [encode_apply_e1, encode_apply_e1, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, act_chk, smul_smul, markFlip]
    by_cases h : x ∈ M <;> simp [h]

/-! ## Issue MNRSSEARCH-1: the phase flip leaves `A + B` -/

/-- `|−⟩|−⟩` on the walk register: amplitude `1/2` on `|x⟩|x⟩` and `−1/2` on `|x⟩|y⟩`, `x ≠ y`. -/
def nVec : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then (1 / 2 : ℂ) else -1 / 2

lemma inner_walkA_nVec (x : Fin 2) : ⟪walkA (jump (Fin 2)) x, nVec⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [walkA_apply, Fin.sum_univ_two, nVec]
  fin_cases x <;> simp <;> ring

lemma inner_walkB_nVec (y : Fin 2) : ⟪walkB (jump (Fin 2)) y, nVec⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [walkB_apply, Fin.sum_univ_two, nVec]
  fin_cases y <;> simp <;> ring

lemma proj_nVec_A : SZEGEDYSPEC.proj (walkA (jump (Fin 2))) nVec = 0 := by
  simp [SZEGEDYSPEC.proj, inner_walkA_nVec]

lemma proj_nVec_B : SZEGEDYSPEC.proj (walkB (jump (Fin 2))) nVec = 0 := by
  simp [SZEGEDYSPEC.proj, inner_walkB_nVec]

/-- **`W(P)` fixes `|−⟩|−⟩`**: `ref(A)` and `ref(B)` both give `−n`. -/
theorem mu_nVec : SZEGEDYDETECT.mu (jump (Fin 2)) nVec = nVec := by
  have hB : SZEGEDYSPEC.proj (walkB (jump (Fin 2))) (-nVec) = 0 := by
    rw [map_neg, proj_nVec_B, neg_zero]
  simp only [SZEGEDYDETECT.mu, SZEGEDYSPEC.walkOp, JORDANROT.reflProd, JORDANROT.refl,
    mul_apply_eq_comp, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, proj_nVec_A, smul_zero, zero_sub, hB, neg_neg]

/-- **`|−⟩|−⟩ ∈ (A + B)^⊥`, and the phase flip leaks into it**: `n` is orthogonal to every
`|x⟩|p_x⟩` and every `|p*_y⟩|y⟩`, but `−ref(M)` with `M = {0}` maps `|p*_0⟩|0⟩ ∈ B` to a vector
whose inner product with `n` is `−1/√2`. -/
theorem leak :
    (∀ x, ⟪walkA (jump (Fin 2)) x, nVec⟫_ℂ = 0) ∧ (∀ y, ⟪walkB (jump (Fin 2)) y, nVec⟫_ℂ = 0) ∧
      SZEGEDYDETECT.mu (jump (Fin 2)) nVec = nVec ∧
      ⟪nVec, markFlip {0} (walkB (jump (Fin 2)) 0)⟫_ℂ = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  refine ⟨inner_walkA_nVec, inner_walkB_nVec, mu_nVec, ?_⟩
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [markFlip, walkB_apply, Fin.sum_univ_two, nVec, sqrt_half]
  simp [map_ofNat]
  ring

end

end QCertBench.MNRSSEARCH.Sanity
