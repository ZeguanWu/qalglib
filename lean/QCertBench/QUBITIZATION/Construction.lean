import QCertBench.QUBITIZATION.Lemma8

/-!
# QUBITIZATION: LC16 Lemma 10 and Theorem 2

**Lemma 10** (pp. 10–11). The circuit is `V̂₂`, then `V̂₁`: `V̂₂ = |0⟩⟨0| ⊗ Û + |1⟩⟨1| ⊗ Î` is
controlled-`Û` with the control on `|0⟩`, so `X`, controlled-`Û`, `X` on the flag, and
`V̂₁ = |0⟩⟨0| ⊗ Î + |1⟩⟨1| ⊗ Û†` is controlled-`Û†` (`uCore_eq`). Eq. (18):
`⟨G'|Û'|G'⟩ = ⟨+|0⟩⟨0|+⟩⟨G|Û|G⟩ + ⟨+|1⟩⟨1|+⟩⟨G|Û†|G⟩ = ½(Ĥ + Ĥ†) = Ĥ` (`sig_uPrime`); `Ŝ|G'⟩ = |G'⟩`
(`X|+⟩ = |+⟩`), so `⟨G'|ŜÛ'|G'⟩ = ⟨G'|Û'|G'⟩`; and `ŜÛ'ŜÛ' = I` because `Ŝ` swaps the flags
(`uCore_sq`).

**Theorem 2.** The program is Lemma 10's circuit, then `Ŝ = X` on the flag, then the reflection
`2|G'⟩⟨G'| − I = Ĝ'(2|0⟩⟨0| − I)Ĝ'†` with `Ĝ' = H ⊗ Ĝ` (block `refl`: `conj_refl0`), where
`2|0⟩⟨0| − I` is item `AA`'s `zeroRefl` from elementary gates. Its operator is Eq. (16)'s
`((2|G'⟩⟨G'| − I) ⊗ I)ŜÛ'`, so Lemma 8 with Lemma 10's conditions makes it an iterate.
-/

namespace QCertBench.QUBITIZATION

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.Query
open scoped InnerProductSpace ComplexConjugate Kronecker

noncomputable section

variable {a s : ℕ}

/-! ## Wires -/

/-- `embed` along a composite of embeddings. -/
lemma embed_trans {k m n : ℕ} (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) (U : Op k) :
    embed (w.trans e) U = embed e (embed w U) := by
  ext x y
  rw [embed_apply, embed_apply, embed_apply]
  have hiff : Agree (w.trans e) x y ↔ Agree e x y ∧ Agree w (x ∘ e) (y ∘ e) := by
    constructor
    · intro h
      exact ⟨fun j hj => h j fun i hi => hj (w i) hi,
        fun j hj => h (e j) fun i hi => hj i (e.injective hi)⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hje : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hje
        exact h2 i fun i' hi' => hj i' (congrArg e hi')
      · simp only [not_exists] at hje
        exact h1 j hje
  by_cases h : Agree (w.trans e) x y
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    rfl
  · rw [ite_eq_right h]
    by_cases h1 : Agree e x y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-- The flag qubit, wire `0` of `(1 + a) + s` qubits. -/
def flagW (a s : ℕ) : Fin 1 ↪ Fin (1 + a + s) :=
  (Fin.castAddEmb a).trans (Fin.castAddEmb s)

/-- The `a` ancilla qubits of `Ĝ`, wires `1, …, a`. -/
def ancW (a s : ℕ) : Fin a ↪ Fin (1 + a + s) :=
  (Fin.natAddEmb 1).trans (Fin.castAddEmb s)

lemma flagW_eq : flagW a s = (Fin.castAddEmb (a + s)).trans (regroup a s) :=
  Function.Embedding.ext fun i => Fin.ext (by simp [flagW, regroup])

lemma embed_flagW (V : Op 1) : embed (flagW a s) V = onAnc s (onAnc a V) := by
  rw [flagW, embed_trans]
  rfl

lemma embed_flagW' (V : Op 1) : embed (flagW a s) V = embed (regroup a s) (onAnc (a + s) V) := by
  rw [flagW_eq, embed_trans]
  rfl

lemma embed_ancW (V : Op a) : embed (ancW a s) V = onAnc s (embed (Fin.natAddEmb 1) V) := by
  rw [ancW, embed_trans]
  rfl

/-- A label of `(1 + a) + s` qubits read on the `1 + (a + s)` wires. -/
def regroupEquiv (a s : ℕ) : Qubits (1 + a + s) ≃ Qubits (1 + (a + s)) where
  toFun z := z ∘ regroup a s
  invFun w := w ∘ finCongr (Nat.add_assoc 1 a s)
  left_inv z := by
    funext i
    simp [regroup]
  right_inv w := by
    funext i
    simp [regroup]

lemma regroupEquiv_apply (z : Qubits (1 + a + s)) : regroupEquiv a s z = z ∘ regroup a s :=
  rfl

/-- On a bijection of the wires, `embed` only renames the labels. -/
lemma embed_regroup (M : Op (1 + (a + s))) :
    embed (regroup a s) M = M.submatrix (regroupEquiv a s) (regroupEquiv a s) := by
  ext z z'
  have hA : Agree (regroup a s) z z' := by
    intro j hj
    exact absurd (by simp [regroup] : regroup a s (Fin.cast (Nat.add_assoc 1 a s) j) = j)
      (hj _)
  rw [embed_apply, ite_eq_left hA]
  rfl

lemma regroupEquiv_append (f : Qubits 1) (x : Qubits a) (y : Qubits s) :
    regroupEquiv a s (Fin.append (Fin.append f x) y) = Fin.append f (Fin.append x y) := by
  rw [regroupEquiv_apply, Fin.append_assoc]
  funext i
  simp [regroup]

lemma exists_append3 (z : Qubits (1 + a + s)) :
    ∃ (f : Qubits 1) (x : Qubits a) (y : Qubits s), z = Fin.append (Fin.append f x) y := by
  refine ⟨fun i => z (Fin.castAdd s (Fin.castAdd a i)), fun j => z (Fin.castAdd s (Fin.natAdd 1 j)),
    fun j => z (Fin.natAdd (1 + a) j), ?_⟩
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  congr 1
  exact (Fin.append_castAdd_natAdd (f := fun i => z (Fin.castAdd s i))).symm

/-! ## One flag qubit -/

/-- Operators on `1 + k` qubits agree if they agree on `|b⟩ ⊗ v`. -/
lemma op_ext_flag {k : ℕ} {M N : Op (1 + k)}
    (h : ∀ (b : Fin 2) (v : State k), act M (tensor (ket ![b]) v) = act N (tensor (ket ![b]) v)) :
    M = N := by
  refine AA.op_ext fun z => ?_
  rw [ket_eq_tensor (a := 1) (s := k) z, qubits1_eq (fun i => z (Fin.castAdd k i))]
  exact h _ _

lemma act_flagX {k : ℕ} (b : Fin 2) (v : State k) :
    act (onAnc k Gate.X.mat) (tensor (ket ![b]) v) = tensor (ket ![1 - b]) v := by
  rw [act_onAnc_tensor, AA.act_X_ket]
  rfl

/-- The operator `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ U†` on `1 + k` qubits (before regrouping). -/
def uCore {k : ℕ} (U : Op k) : Op (1 + k) :=
  reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (proj ![0] ⊗ₖ U + proj ![1] ⊗ₖ Uᴴ)

lemma uPrime_eq (U : Op (a + s)) : uPrime U = embed (regroup a s) (uCore U) :=
  rfl

lemma act_uCore {k : ℕ} (U : Op k) (b : Fin 2) (v : State k) :
    act (uCore U) (tensor (ket ![b]) v) =
      tensor (ket ![b]) (if b = 0 then act U v else act Uᴴ v) := by
  rw [uCore, act_reindex_add, _root_.add_apply, act_reindex_kronecker, act_reindex_kronecker,
    act_proj_ket, act_proj_ket]
  fin_cases b
  · simp [tensor_zero_left]
  · simp [vec1_zero_ne_one.symm, tensor_zero_left]

lemma act_conjTranspose_act_of_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (φ : State n) : act Uᴴ (act U φ) = φ := by
  have h : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [← AA.act_mul_apply, h, act_one_apply]

lemma act_act_conjTranspose_of_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (φ : State n) : act U (act Uᴴ φ) = φ := by
  have h : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  rw [← AA.act_mul_apply, h, act_one_apply]

/-- **LC16 Lemma 10's circuit**: `V̂₁V̂₂ = (controlled-Û†)(X ⊗ I)(controlled-Û)(X ⊗ I)`. -/
lemma uCore_eq {k : ℕ} (U : Op k) :
    controlled Uᴴ * onAnc k Gate.X.mat * controlled U * onAnc k Gate.X.mat = uCore U := by
  refine op_ext_flag fun b v => ?_
  rw [AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_flagX, act_controlled_tensor,
    act_flagX, act_controlled_tensor, act_uCore]
  fin_cases b <;> simp [act_one_apply]

/-- `Ŝ` swaps the flags: `(XÛ')² = I`. -/
lemma uCore_sq {k : ℕ} {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) :
    onAnc k Gate.X.mat * uCore U * (onAnc k Gate.X.mat * uCore U) = 1 := by
  refine op_ext_flag fun b v => ?_
  rw [AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_uCore, act_flagX, act_uCore,
    act_flagX, act_one_apply]
  fin_cases b <;> simp [act_conjTranspose_act_of_mem hU, act_act_conjTranspose_of_mem hU]
/-! ## `⟨G'|·|G'⟩` for `|G'⟩ = |+⟩|G⟩` -/

/-- `|+⟩|G⟩ ⊗ I = (|+⟩ ⊗ I)(|G⟩ ⊗ I)`, with the rows regrouped. -/
lemma ancIn_tensor (p : State 1) (g : State a) :
    ancIn s (tensor p g) = (ancIn (a + s) p * ancIn s g).submatrix (regroupEquiv a s) id := by
  ext z y
  obtain ⟨f, x, y', rfl⟩ := exists_append3 (a := a) (s := s) z
  rw [submatrix_apply, regroupEquiv_append, ancIn_apply, LCUEXACT.tensor_append,
    LCUEXACT.tensor_append, ket_apply, id, mul_apply]
  simp only [LCUEXACT.ancIn_append, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  split_ifs <;> ring

/-- `⟨p ⊗ g|M|p ⊗ g⟩ = ⟨G|⟨p|M|p⟩|G⟩` for `M` on the regrouped wires. -/
lemma sig_tensor_submatrix (p : State 1) (g : State a) (M : Op (1 + (a + s))) :
    sig (tensor p g) (M.submatrix (regroupEquiv a s) (regroupEquiv a s)) = sig g (sig p M) := by
  rw [sig, ancIn_tensor, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id, sig, sig, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `⟨p|K ⊗ N|p⟩ = ⟨p, Kp⟩ N`. -/
lemma sig_kron {m n : ℕ} (p : State m) (K : Op m) (N : Op n) :
    sig p (reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (K ⊗ₖ N)) =
      ⟪p, act K p⟫_ℂ • N := by
  ext y y'
  rw [sig, LCUEXACT.ancIn_conj_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [LCUEXACT.reindex_kronecker_apply, PiLp.inner_apply, RCLike.inner_apply, act_apply,
    Finset.sum_mul, RCLike.star_def]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring

lemma sig_add (g : State a) (M N : Op (a + s)) : sig g (M + N) = sig g M + sig g N := by
  rw [sig, sig, sig, Matrix.mul_add, Matrix.add_mul]

lemma sig_smul (g : State a) (c : ℂ) (M : Op (a + s)) : sig g (c • M) = c • sig g M := by
  rw [sig, sig, Matrix.mul_smul, Matrix.smul_mul]

lemma ketPlus_eq : ketPlus = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![0] +
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • ket ![1] := by
  rw [ketPlus]
  show act (op1 hadamardMat) (ket ![0]) = _
  rw [act_op1_ket]
  simp [hadamardMat]

lemma ketPlus_apply (b : Fin 2) : ketPlus ![b] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [ketPlus_eq]
  fin_cases b <;> simp [ket_apply, vec1_zero_ne_one.symm]

lemma inner_proj_ketPlus (b : Fin 2) : ⟪ketPlus, act (proj ![b]) ketPlus⟫_ℂ = 1 / 2 := by
  rw [AA.act_proj, inner_smul_right, AA.inner_ket_right, ketPlus_apply, ← Complex.ofReal_inv,
    Complex.conj_ofReal, Complex.ofReal_inv, inv_sqrt_two_mul_self]

lemma hadamard_mem : Gate.H.mat ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [hadamardMat_conjTranspose, hadamardMat_mul_self])

lemma pauliX_mem : Gate.X.mat ∈ unitaryGroup (Qubits 1) ℂ :=
  op1_mem_unitaryGroup (by rw [pauliXMat_conjTranspose, pauliXMat_mul_self])

lemma norm_ketPlus : ‖ketPlus‖ = 1 := by
  rw [ketPlus, AA.norm_act_unitary hadamard_mem, norm_ket]

lemma norm_gPrime {g : State a} (hg : ‖g‖ = 1) : ‖gPrime g‖ = 1 := by
  rw [gPrime, norm_tensor, norm_ketPlus, hg, one_mul]

lemma uCore_eq_add {k : ℕ} (U : Op k) :
    uCore U = reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (proj ![0] ⊗ₖ U) +
      reindex (Fin.appendEquiv 1 k) (Fin.appendEquiv 1 k) (proj ![1] ⊗ₖ Uᴴ) := by
  ext i j
  rfl

/-- **LC16 Eq. (18)**, its middle step: `⟨G'|Û'|G'⟩ = ½(⟨G|Û|G⟩ + ⟨G|Û|G⟩†)`. -/
lemma sig_uPrime (g : State a) (U : Op (a + s)) :
    sig (gPrime g) (uPrime U) = (1 / 2 : ℂ) • sig g U + (1 / 2 : ℂ) • (sig g U)ᴴ := by
  rw [uPrime_eq, embed_regroup, gPrime, sig_tensor_submatrix, uCore_eq_add, sig_add, sig_kron,
    sig_kron, inner_proj_ketPlus, inner_proj_ketPlus, sig_add, sig_smul, sig_smul,
    sig_conjTranspose]

lemma conjTranspose_ancIn_mul_onAnc (u : State a) (B : Op a) :
    (ancIn s u)ᴴ * onAnc s B = (ancIn s (act Bᴴ u))ᴴ := by
  have h : onAnc s Bᴴ * ancIn s u = ancIn s (act Bᴴ u) := by
    refine mv_ext fun w => ?_
    rw [mv_mul, mv_ancIn, ← act_eq_mv, act_onAnc_tensor, mv_ancIn]
  rw [← h, conjTranspose_mul, onAnc, onAnc, ← embed_conjTranspose, conjTranspose_conjTranspose]

lemma sPrime_eq : sPrime a = onAnc a Gate.X.mat :=
  rfl

lemma sPrime_conjTranspose : (sPrime a)ᴴ = sPrime a := by
  rw [sPrime, ← embed_conjTranspose]
  congr 1
  show (op1 pauliXMat)ᴴ = op1 pauliXMat
  rw [← op1_conjTranspose, pauliXMat_conjTranspose]

lemma sPrime_mem : sPrime a ∈ unitaryGroup (Qubits (1 + a)) ℂ :=
  embed_mem_unitaryGroup _ pauliX_mem

lemma act_X_ketPlus : act Gate.X.mat ketPlus = ketPlus := by
  rw [ketPlus_eq, map_add, map_smul, map_smul, AA.act_X_ket, AA.act_X_ket, add_comm]
  rfl

lemma act_sPrime_gPrime (g : State a) : act (sPrime a) (gPrime g) = gPrime g := by
  rw [sPrime_eq, gPrime, act_onAnc_tensor, act_X_ketPlus]

lemma onAnc_sPrime : onAnc s (sPrime a) = embed (regroup a s) (onAnc (a + s) Gate.X.mat) := by
  rw [sPrime_eq, ← embed_flagW, embed_flagW']

lemma uCore_mem {k : ℕ} {U : Op k} (hU : U ∈ unitaryGroup (Qubits k) ℂ) :
    uCore U ∈ unitaryGroup (Qubits (1 + k)) ℂ := by
  have hUh : Uᴴ ∈ unitaryGroup (Qubits k) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hU
  rw [← uCore_eq]
  exact mul_mem (mul_mem (mul_mem (controlled_mem_unitaryGroup hUh)
    (embed_mem_unitaryGroup _ pauliX_mem)) (controlled_mem_unitaryGroup hU))
    (embed_mem_unitaryGroup _ pauliX_mem)

lemma uPrime_mem {U : Op (a + s)} (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) :
    uPrime U ∈ unitaryGroup (Qubits (1 + a + s)) ℂ :=
  embed_mem_unitaryGroup _ (uCore_mem hU)

/-- **LC16 Lemma 10's conditions, Eq. (18).** -/
theorem lemma10_conditions {H : Op s} {g : State a} {U : Op (a + s)} (hg : ‖g‖ = 1)
    (hU : U ∈ unitaryGroup (Qubits (a + s)) ℂ) (hH : H.IsHermitian) (hUH : sig g U = H) :
    sig (gPrime g) (uPrime U) = H ∧
      sig (gPrime g) (onAnc s (sPrime a) * uPrime U) = H ∧
      sig (gPrime g) (onAnc s (sPrime a) * uPrime U * (onAnc s (sPrime a) * uPrime U)) = 1 := by
  have h1 : sig (gPrime g) (uPrime U) = H := by
    rw [sig_uPrime, hUH, hH.eq, ← add_smul]
    norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [sig, ← Matrix.mul_assoc, conjTranspose_ancIn_mul_onAnc, sPrime_conjTranspose,
      act_sPrime_gPrime]
    exact h1
  · rw [onAnc_sPrime, uPrime_eq, ← embed_mul, ← embed_mul, uCore_sq hU, embed_one,
      sig_one (norm_gPrime hg)]

/-! ## Lemma 10's circuit as a program -/

/-- **LC16 Lemma 10's circuit** in the query model: `X`, controlled-`Û`, `X` on the flag (that is
`V̂₂`), then controlled-`Û†` (`V̂₁`). -/
def lemma10Prog (a s : ℕ) : Program Unit (fun _ => a + s) (fun _ => access .U) (1 + a + s) :=
  [⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, regroup a s⟩,
    ⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨(), BoxSym.ctrlInv rfl rfl⟩, regroup a s⟩]

lemma uPart_eq (U : Op (a + s)) (Y : Op (1 + a + s)) :
    Y * embed (regroup a s) (controlled Uᴴ) * embed (flagW a s) Gate.X.mat *
        embed (regroup a s) (controlled U) * embed (flagW a s) Gate.X.mat = Y * uPrime U := by
  rw [embed_flagW', uPrime_eq, ← uCore_eq, embed_mul, embed_mul, embed_mul]
  simp only [Matrix.mul_assoc]

lemma eval_lemma10Prog (U : Op (a + s)) : (lemma10Prog a s).eval (fun _ => U) = uPrime U := by
  rw [← Matrix.one_mul (uPrime U), ← uPart_eq]
  rfl

/-- **LC16 Lemma 10.** -/
theorem lemma10_proof : Lemma10 := by
  intro a s
  exact ⟨lemma10Prog a s, rfl, rfl, rfl, fun H g U hg hU hH hUH =>
    ⟨eval_lemma10Prog U, lemma10_conditions hg hU hH hUH⟩⟩

/-! ## Theorem 2's program -/

/-- **LC16 Theorem 2's program**: Lemma 10's circuit; `Ŝ = X` on the flag; then the reflection
`Ĝ'(2|0⟩⟨0| − I)Ĝ'†` about `|G'⟩ = Ĝ'|0⟩` with `Ĝ' = H ⊗ Ĝ`: `Ĝ†` and `H`, item `AA`'s
`zeroRefl` on the `1 + a` ancilla wires, `H` and `Ĝ`. -/
def thm2Prog (a s : ℕ) : Program Box (size a s) access (1 + a + s) :=
  [⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.U, BoxSym.ctrl rfl⟩, regroup a s⟩,
    ⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.U, BoxSym.ctrlInv rfl rfl⟩, regroup a s⟩,
    ⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.G, BoxSym.inv rfl⟩, ancW a s⟩,
    ⟨Sum.inl Gate.H, flagW a s⟩] ++
  Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb s) (AA.zeroRefl (1 + a))) ++
  [⟨Sum.inl Gate.H, flagW a s⟩, ⟨Sum.inr ⟨.G, BoxSym.fwd⟩, ancW a s⟩]

section Counts

variable {ι : Type} {sz : ι → ℕ} {acc : ι → Access} {N : ℕ}

lemma calls_append' [DecidableEq ι] (i : ι) (c : Call) (P Q : Program ι sz acc N) :
    (P ++ Q).calls i c = P.calls i c + Q.calls i c :=
  List.countP_append

lemma queries_append' (P Q : Program ι sz acc N) : (P ++ Q).queries = P.queries + Q.queries :=
  List.countP_append

lemma calls_ofCircuit' [DecidableEq ι] (i : ι) (c : Call) (C : Circuit Gate N) :
    (Program.ofCircuit C : Program ι sz acc N).calls i c = 0 := by
  rw [Program.calls, Circuit.count, Program.ofCircuit, List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

lemma queries_ofCircuit' (C : Circuit Gate N) :
    (Program.ofCircuit C : Program ι sz acc N).queries = 0 := by
  rw [Program.queries, Circuit.count, Program.ofCircuit, List.countP_eq_zero]
  intro j hj
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 hj
  simp

end Counts

lemma calls_thm2Prog (i : Box) (c : Call) : (thm2Prog a s).calls i c = allowance i c := by
  rw [thm2Prog, calls_append', calls_append', calls_ofCircuit']
  cases i <;> cases c <;> rfl

lemma queries_thm2Prog : (thm2Prog a s).queries = 4 := by
  rw [thm2Prog, queries_append', queries_append', queries_ofCircuit']
  rfl

/-- `B|0⟩⟨0|B† = |B0⟩⟨B0|`. -/
lemma mul_proj_zero_mul {n : ℕ} (B : Op n) :
    B * proj 0 * Bᴴ = SVD.outer (act B (ket 0)) (act B (ket 0)) := by
  ext x y
  simp [Matrix.mul_apply, proj, Matrix.single_apply, SVD.outer, act_ket, conjTranspose_apply,
    ite_and, Finset.sum_ite_eq, ite_mul, zero_mul]

/-- Block `refl`: `B(2|0⟩⟨0| − I)B† = 2|B0⟩⟨B0| − I` for a unitary `B`. -/
lemma conj_refl0 {n : ℕ} {B : Op n} (hB : B ∈ unitaryGroup (Qubits n) ℂ) :
    B * ((2 : ℂ) • proj 0 - 1) * Bᴴ = reflG (act B (ket 0)) := by
  have hBB : B * Bᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hB
  rw [reflG, ← mul_proj_zero_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hBB]

lemma act_embed_natAdd_tensor {m n : ℕ} (V : Op n) (u : State m) (w : State n) :
    act (embed (Fin.natAddEmb m) V) (tensor u w) = tensor u (act V w) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- `Ĝ' = H ⊗ Ĝ` prepares `|G'⟩ = |+⟩Ĝ|0⟩`. -/
lemma act_gPrep_ket_zero (G : Op a) :
    act (embed (Fin.natAddEmb 1) G * onAnc a Gate.H.mat) (ket 0) = gPrime (act G (ket 0)) := by
  rw [ket_eq_tensor (a := 1) (s := a) 0, AA.act_mul_apply, act_onAnc_tensor,
    act_embed_natAdd_tensor, gPrime, ketPlus]
  have h0 : (fun i : Fin 1 => (0 : Qubits (1 + a)) (Fin.castAdd a i)) = ![0] := by
    funext i
    fin_cases i
    rfl
  rw [h0]
  rfl

lemma hadamard_onAnc_conjTranspose : (onAnc a Gate.H.mat)ᴴ = onAnc a Gate.H.mat := by
  rw [onAnc, ← embed_conjTranspose]
  congr 1
  show (op1 hadamardMat)ᴴ = op1 hadamardMat
  rw [← op1_conjTranspose, hadamardMat_conjTranspose]

/-- The operator of Theorem 2's program is Eq. (16)'s iterate for Lemma 10's `Û'`, `|G'⟩` and
`Ŝ`. -/
lemma eval_thm2Prog {G : Op a} (hG : G ∈ unitaryGroup (Qubits a) ℂ) (U : Op (a + s)) :
    (thm2Prog a s).eval (boxes G U) = iterate (gPrime (act G (ket 0))) (sPrime a) (uPrime U) := by
  set Gn := embed (Fin.natAddEmb 1) G with hGn
  set Hf := onAnc a Gate.H.mat with hHf
  have hB : (Gn * Hf) ∈ unitaryGroup (Qubits (1 + a)) ℂ :=
    mul_mem (embed_mem_unitaryGroup _ hG) (embed_mem_unitaryGroup _ hadamard_mem)
  have hrefl : reflG (gPrime (act G (ket 0))) =
      Gn * Hf * ((2 : ℂ) • proj 0 - 1) * (Hf * Gnᴴ) := by
    rw [← act_gPrep_ket_zero, ← conj_refl0 hB, conjTranspose_mul, hadamard_onAnc_conjTranspose]
  have hR0 : Program.eval (boxes G U) (Program.ofCircuit (Circuit.mapWires (Fin.castAddEmb s)
      (AA.zeroRefl (1 + a))) : Program Box (size a s) access (1 + a + s)) =
      onAnc s ((2 : ℂ) • proj 0 - 1) := by
    rw [AA.Program.eval_ofCircuit, Circuit.eval_mapWires_castAdd, onAnc, embed_castAddEmb,
      AA.eval_zeroRefl]
  have e1 : Program.eval (boxes G U) ([⟨Sum.inl Gate.H, flagW a s⟩, ⟨Sum.inr ⟨.G, BoxSym.fwd⟩, ancW a s⟩] :
      Program Box (size a s) access (1 + a + s)) =
      1 * embed (ancW a s) G * embed (flagW a s) Gate.H.mat := rfl
  have e2 : Program.eval (boxes G U) ([⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.U, BoxSym.ctrl rfl⟩, regroup a s⟩,
      ⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.U, BoxSym.ctrlInv rfl rfl⟩, regroup a s⟩,
      ⟨Sum.inl Gate.X, flagW a s⟩, ⟨Sum.inr ⟨.G, BoxSym.inv rfl⟩, ancW a s⟩,
      ⟨Sum.inl Gate.H, flagW a s⟩] : Program Box (size a s) access (1 + a + s)) =
      1 * embed (flagW a s) Gate.H.mat * embed (ancW a s) Gᴴ * embed (flagW a s) Gate.X.mat *
        embed (regroup a s) (controlled Uᴴ) * embed (flagW a s) Gate.X.mat *
        embed (regroup a s) (controlled U) * embed (flagW a s) Gate.X.mat := rfl
  rw [thm2Prog, AA.Program.eval_append, AA.Program.eval_append, hR0, e1, e2, uPart_eq, iterate,
    hrefl, embed_ancW, embed_ancW, embed_flagW, embed_flagW, ← sPrime_eq, embed_conjTranspose]
  simp only [Matrix.one_mul, onAnc_mul, Matrix.mul_assoc]
  rfl

/-- **LC16 Theorem 2**, without its gate count. -/
theorem theorem2_proof : Theorem2 := by
  intro a s
  refine ⟨thm2Prog a s, fun i c => (calls_thm2Prog i c).le, queries_thm2Prog.le,
    fun H G U hSF hH => ?_⟩
  obtain ⟨hG, hU, _, hsig⟩ := hSF
  have hg : ‖act G (ket 0)‖ = 1 := AA.norm_act_ket_zero hG
  obtain ⟨h1, h2, h3⟩ := lemma10_conditions hg hU hH hsig
  rw [eval_thm2Prog hG]
  exact (lemma8_proof (1 + a) s H (gPrime (act G (ket 0))) (uPrime U) (sPrime a)
    (norm_gPrime hg) (uPrime_mem hU) sPrime_mem hH h1).2 ⟨h2, h3⟩

end

end QCertBench.QUBITIZATION
