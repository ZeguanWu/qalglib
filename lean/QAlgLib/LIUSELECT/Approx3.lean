import QAlgLib.LIUSELECT.Lemma9
import QAlgLib.LIUSELECT.StatementPart3
import QAlgLib.LIUQSVTSIM.Wires
import QAlgLib.RECURSIVECSD.Sanity
import QAlgLib.TANUCU.Main

/-!
# LIUSELECT, part 3: tools for implementations to error `η` (proof)

Tools for item `CTMODEL`'s `EpsApprox` (one program on `n + m` wires, the `m` ancillas clean):
* `epsApprox_more`, `epsApprox_mono`, `epsApprox_clifford`: more ancillas, a larger error, a
  program with no `T` letter.
* `epsApprox_permOp9`: a program that permutes the basis labels of its first `k` wires, with all
  other wires clean before and after, implements the permutation operator exactly.
* `relOp_eq_embed`, `selOp_eq_ucOp`: part 2's relabelled operators are placed operators, and the
  select operator of part 1 is item `RECURSIVECSD`'s uniformly controlled operator `∑_x |x⟩⟨x| ⊗ G_x`.
* `epsApprox_adj`: the adjoint program (part 2's `adjProg`: the letters in reverse order, each
  replaced by its adjoint) implements `U†` to the same error, for unitary `U`, with the same T-count.
* `implementsWithin_absorb`: clean data wires join the ancillas.
* `epsApprox_uncontrol`: a program for `controlled U` with its control moved into a clean ancilla,
  which `X` gates set to `|1⟩` and back, implements `U` with one more ancilla, the same T-count and
  the same error.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.BOOLORCL
open QAlgLib.LIUQSVTSIM (Jd embed_mul_Jd Jd_mul_Jd norm_Jd_le J_eq_Jd mul_Jd_apply Jd_mul_apply)
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Basic facts -/

lemma epsApprox_more {n : ℕ} {U : Op n} {ε : ℝ} {ℓ m m' : ℕ} (hm : m ≤ m')
    (h : EpsApprox U ε ℓ m) : EpsApprox U ε ℓ m' := by
  have h' := (relabel_claim.2.2 n n m m' (Function.Embedding.refl _) U ε ℓ hm).1 h
  rwa [embed_refl] at h'

lemma epsApprox_mono {n : ℕ} {U : Op n} {ε ε' : ℝ} {ℓ m : ℕ} (hε : ε ≤ ε')
    (h : EpsApprox U ε ℓ m) : EpsApprox U ε' ℓ m := by
  obtain ⟨C, hT, hC⟩ := h
  exact ⟨C, hT, implementsWithin_mono hC hε⟩

/-- A program with no `T` letter implements its operator exactly, with any number of ancillas. -/
lemma epsApprox_clifford {n : ℕ} (C : Program n) (hT : tCount C = 0) (m : ℕ) :
    EpsApprox (progOp C) 0 0 m :=
  epsApprox_more (Nat.zero_le m)
    ⟨C, hT, (exactIsZeroError_claim n 0 C (progOp C)).1 (exactImpl_self C)⟩

/-! ## Programs that permute basis labels -/

lemma maps_mapWires {k N : ℕ} (e : Fin k ↪ Fin N) {C : Program k} {v v' : Qubits k}
    (h : Maps C v v') (b : Qubits N) :
    Maps (Circuit.mapWires e C) (fill e v b) (fill e v' b) := by
  rw [Maps, progOp_mapWires, ← lift_ket9 e b v, act_embed_lift, h, lift_ket9]

/-- The labels of `(a + b) + c` wires as those of `a + (b + c)`. -/
lemma fill_assocW {a b c : ℕ} (x : Qubits a) (y : Qubits b) (u : Qubits c)
    (t : Qubits (a + (b + c))) :
    fill (LIUQSVTSIM.assocW a b c) (Fin.append (Fin.append x y) u) t =
      Fin.append x (Fin.append y u) := by
  have hc : Fin.append x (Fin.append y u) ∘ LIUQSVTSIM.assocW a b c =
      Fin.append (Fin.append x y) u := by
    rw [Fin.append_assoc]
    rfl
  rw [← hc]
  refine fill_of_agree fun j hj => ?_
  exact absurd (Fin.ext rfl : LIUQSVTSIM.assocW a b c ⟨j.val, by have := j.isLt; omega⟩ = j)
    (hj _)

/-- **A program that permutes the basis labels of its first `k` wires**, with the other wires clean
before and after, implements the permutation operator exactly. -/
theorem epsApprox_permOp9 {k w B : ℕ} {C : Program ((k + w) + (B + 1))}
    {π : Qubits k → Qubits k}
    (h : ∀ z, Maps C (Fin.append (Fin.append z 0) 0) (Fin.append (Fin.append (π z) 0) 0)) :
    EpsApprox (permOp9 π) 0 (tCount C) (w + (B + 1)) := by
  refine ⟨Circuit.mapWires (LIUQSVTSIM.assocW k w (B + 1)) C, tCount_mapWires _ _,
    (exactIsZeroError_claim _ _ _ _).1 ?_⟩
  intro ψ
  show act (progOp (Circuit.mapWires (LIUQSVTSIM.assocW k w (B + 1)) C)) _ = _
  rw [eq_sum_ket ψ]
  simp only [tensor_sum_left', tensor_smul_left, map_sum, map_smul, tensor_ket, act_permOp9_ket]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  have h1 := maps_mapWires (LIUQSVTSIM.assocW k w (B + 1)) (h z) 0
  rw [fill_assocW, fill_assocW, append_zero9] at h1
  exact h1

/-! ## Relabelled and select operators -/

/-- Part 2's relabelled operator is the operator placed by the bijection. -/
lemma relOp_eq_embed {a a' : ℕ} (eq : Fin a ≃ Fin a') (M : Op a) :
    relOp eq M = embed eq.toEmbedding M := by
  ext Z' Z
  have hA : Agree eq.toEmbedding Z' Z := fun j hj => (hj (eq.symm j) (by simp)).elim
  rw [relOp_apply, embed_apply, ite_eq_left hA]
  rfl

/-- **Part 1's select operator is the uniformly controlled operator** `∑_x |x⟩⟨x| ⊗ G_x` of item
`RECURSIVECSD`, with the address as the control. -/
lemma selOp_eq_ucOp {μ κ : ℕ} (G : Qubits μ → Op κ) : selOp G = RECURSIVECSD.ucOp G := by
  ext z z'
  obtain ⟨x, y, rfl⟩ := split_append9 z
  obtain ⟨x', y', rfl⟩ := split_append9 z'
  have he : ∀ {a b : ℕ} (u : Qubits a) (v : Qubits b),
      Fin.appendEquiv a b (u, v) = Fin.append u v := fun u v => funext fun i => by
    rw [Fin.appendEquiv_apply]
  have h := RECURSIVECSD.ucOp_apply G x x' y y'
  rw [he, he] at h
  rw [h, selOp_append]
  by_cases hx : x = x'
  · subst hx
    simp
  · rw [ite_eq_right hx, ite_eq_right hx]

/-! ## The adjoint -/

/-- **The adjoint program implements `U†` to the same error** (for unitary `U`), with the same
T-count and the same ancillas. -/
theorem epsApprox_adj {n : ℕ} {U : Op n} {ε : ℝ} {ℓ m : ℕ}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (h : EpsApprox U ε ℓ m) : EpsApprox Uᴴ ε ℓ m := by
  obtain ⟨C, hT, hC⟩ := h
  refine ⟨adjProg C, by rw [tCount_adjProg, hT], ?_⟩
  rw [implementsWithin_iff_norm] at hC ⊢
  rw [progOp_adjProg]
  have hV := progOp_mem_unitaryGroup C
  have hVV : (progOp C)ᴴ * progOp C = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hV
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  have e : (progOp C)ᴴ * EXACTUNIV.J n m - EXACTUNIV.J n m * Uᴴ =
      -((progOp C)ᴴ * (progOp C * EXACTUNIV.J n m - EXACTUNIV.J n m * U) * Uᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc (progOp C)ᴴ (progOp C), hVV, Matrix.one_mul, neg_sub]
  rw [e, norm_neg]
  have h1 : ‖(progOp C)ᴴ‖ ≤ 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact norm_le_one_of_unitary (Unitary.star_mem hV)
  have h2 : ‖Uᴴ‖ ≤ 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact norm_le_one_of_unitary (Unitary.star_mem hU)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hC
  calc ‖(progOp C)ᴴ * (progOp C * EXACTUNIV.J n m - EXACTUNIV.J n m * U) * Uᴴ‖
      ≤ ‖(progOp C)ᴴ * (progOp C * EXACTUNIV.J n m - EXACTUNIV.J n m * U)‖ * ‖Uᴴ‖ :=
        l2_opNorm_mul _ _
    _ ≤ (‖(progOp C)ᴴ‖ * ‖progOp C * EXACTUNIV.J n m - EXACTUNIV.J n m * U‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ε) * 1 := by
        gcongr
    _ = ε := by ring

/-! ## Clean data wires join the ancillas -/

/-- **Clean data wires join the ancillas.** `V` on `n' + m` wires implements `W` to error `ε`; the
data of `U` sit on the wires `d` of the `n'` data wires, the others start in `|0⟩`, and there `W`
acts as `U` (`W Jd = Jd U`). If `τ` puts the data of `U` on the first `n` wires, then `V` placed by
`τ` implements `U` to error `ε`. -/
theorem implementsWithin_absorb {n n' m N : ℕ} (d : Fin n ↪ Fin n')
    (τ : Fin (n' + m) ↪ Fin (n + N)) (hτ : (d.trans (Fin.castAddEmb m)).trans τ = Fin.castAddEmb N)
    {V : Op (n' + m)} {W : Op n'} {U : Op n} {ε : ℝ} (h : ImplementsWithin V W ε)
    (hW : W * Jd d = Jd d * U) : ImplementsWithin (embed τ V) U ε := by
  rw [implementsWithin_iff_norm] at h ⊢
  have hJ : EXACTUNIV.J n N = Jd τ * (EXACTUNIV.J n' m * Jd d) := by
    rw [J_eq_Jd, J_eq_Jd, Jd_mul_Jd, Jd_mul_Jd, hτ]
  have e : embed τ V * EXACTUNIV.J n N - EXACTUNIV.J n N * U =
      Jd τ * ((V * EXACTUNIV.J n' m - EXACTUNIV.J n' m * W) * Jd d) := by
    rw [hJ, ← Matrix.mul_assoc (embed τ V) (Jd τ), embed_mul_Jd]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hW]
  rw [e]
  refine (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_Jd_le _)).trans ?_)
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_Jd_le d)).trans h)

/-! ## The control set to `|1⟩` -/

section Uncontrol

variable {n m : ℕ}

/-- The wires of a program for `controlled U` (control, data, ancillas) in the register of `U`:
the data first, then the control as the first ancilla, then the other ancillas. -/
def ucT (n m : ℕ) : Fin ((1 + n) + m) → Fin (n + (1 + m)) :=
  Fin.append (Fin.append (fun _ : Fin 1 => Fin.natAdd n (Fin.castAdd m 0))
    (fun j : Fin n => Fin.castAdd (1 + m) j)) (fun l : Fin m => Fin.natAdd n (Fin.natAdd 1 l))

lemma ucT_inj : Function.Injective (ucT n m) := by
  refine append_inj9 (append_inj9 ?_ ?_ ?_) ?_ ?_
  · intro i j _
    exact Subsingleton.elim i j
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro i j h
    simp [Fin.ext_iff] at h
    omega
  · intro i j h
    simpa [Fin.ext_iff] using h
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.ext_iff]
    omega

/-- The wire map as an embedding. -/
def ucTE (n m : ℕ) : Fin ((1 + n) + m) ↪ Fin (n + (1 + m)) :=
  ⟨ucT n m, ucT_inj⟩

lemma ucTE_comp :
    ((Fin.natAddEmb 1).trans (Fin.castAddEmb m)).trans (ucTE n m) = Fin.castAddEmb (1 + m) := by
  ext j
  simp [ucTE, ucT]

/-- The `X` gate on a wire permutes the basis labels. -/
lemma progOp_ctX_eq {N : ℕ} (t : Fin N) :
    progOp (ctX t) = permOp9 fun y : Qubits N => y + Pi.single t 1 :=
  op_eq_permOp9 fun z => maps_X t z

lemma mul_permOp9_apply {ι : Type*} {N : ℕ} (M : Matrix ι (Qubits N) ℂ)
    (π : Qubits N → Qubits N) (i : ι) (y : Qubits N) : (M * permOp9 π) i y = M i (π y) := by
  rw [mul_apply, Finset.sum_eq_single (π y)]
  · rw [permOp9, of_apply, ite_eq_left rfl, mul_one]
  · intro w _ hw
    rw [permOp9, of_apply, ite_eq_right hw, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma permOp9_mul_apply {ι : Type*} {N : ℕ} {π : Qubits N → Qubits N} (hπ : ∀ z, π (π z) = z)
    (M : Matrix (Qubits N) ι ℂ) (z : Qubits N) (i : ι) : (permOp9 π * M) z i = M (π z) i := by
  rw [mul_apply, Finset.sum_eq_single (π z)]
  · rw [permOp9, of_apply, ite_eq_left (hπ z).symm, one_mul]
  · intro w _ hw
    rw [permOp9, of_apply, ite_eq_right, zero_mul]
    intro h
    exact hw (by rw [h, hπ])
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma fill_natAdd_one (x : Qubits n) :
    LIUQSVTSIM.fill (Fin.natAddEmb 1) x = Fin.append (fun _ : Fin 1 => 0) x := by
  symm
  refine (LIUQSVTSIM.eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, funext fun i => ?_⟩
  · refine Fin.addCases (fun i hj => ?_) (fun i hj => absurd rfl (hj i)) j hj
    simp
  · simp

lemma append1_add_single (c b : Fin 2) (y : Qubits n) :
    Fin.append (fun _ : Fin 1 => c) y + Pi.single (Fin.castAdd n 0) b =
      Fin.append (fun _ : Fin 1 => c + b) y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.fin_one_eq_zero i]
    simp
  · simp [(castAdd_ne_natAdd _ _).symm]

lemma agree_natAdd_one_iff (c : Fin 2) (y : Qubits n) :
    Agree (Fin.natAddEmb 1) (Fin.append (fun _ : Fin 1 => c) y) 0 ↔ c = 0 := by
  constructor
  · intro h
    have := h (Fin.castAdd n 0) fun i hi => castAdd_ne_natAdd _ _ hi.symm
    simpa using this
  · rintro rfl j hj
    refine Fin.addCases (fun i hj => ?_) (fun i hj => absurd rfl (hj i)) j hj
    simp

lemma append_comp_natAdd_one (c : Fin 2) (y : Qubits n) :
    Fin.append (fun _ : Fin 1 => c) y ∘ Fin.natAddEmb 1 = y :=
  funext fun i => by simp

/-- **`X` on the control, `controlled U`, `X` again acts as `U` when the control starts in
`|0⟩`.** -/
lemma flip_controlled_mul_Jd (U : Op n) :
    progOp (ctX (Fin.castAdd n (0 : Fin 1))) * controlled U *
        progOp (ctX (Fin.castAdd n (0 : Fin 1))) * Jd (Fin.natAddEmb 1 : Fin n ↪ Fin (1 + n)) =
      Jd (Fin.natAddEmb 1 : Fin n ↪ Fin (1 + n)) * U := by
  have hπ : ∀ z : Qubits (1 + n),
      z + Pi.single (Fin.castAdd n 0) 1 + Pi.single (Fin.castAdd n 0) 1 = z := by
    intro z
    rw [add_assoc, qubits_add_self, add_zero]
  rw [progOp_ctX_eq]
  ext z x
  obtain ⟨c, y, rfl⟩ : ∃ (c : Fin 2) (y : Qubits n), z = Fin.append (fun _ : Fin 1 => c) y :=
    ⟨_, _, split1_9 z⟩
  rw [mul_Jd_apply, mul_permOp9_apply, permOp9_mul_apply hπ]
  simp only [fill_natAdd_one, append1_add_single, zero_add]
  rw [controlled_entry9, Jd_mul_apply, append_comp_natAdd_one]
  have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  rcases hc c with rfl | rfl
  · have h01 : (0 : Fin 2) + 1 = 1 := by decide
    rw [ite_eq_left h01, ite_eq_left rfl, ite_eq_left ((agree_natAdd_one_iff 0 y).2 rfl)]
  · have h11 : (1 : Fin 2) + 1 ≠ 1 := by decide
    rw [ite_eq_right h11, ite_eq_right fun h => absurd ((agree_natAdd_one_iff 1 y).1 h) (by decide)]

/-- `X` on the control wire of a program for `controlled U`. -/
def xCtl (n m : ℕ) : Program ((1 + n) + m) :=
  Circuit.mapWires (Fin.castAddEmb m) (ctX (Fin.castAdd n (0 : Fin 1)))

/-- **The control set to `|1⟩`**: `X` on the control, the program of `controlled U`, `X` again,
with the control wire moved to the first ancilla. One more ancilla, the same T-count and error. -/
theorem epsApprox_uncontrol {U : Op n} {ε : ℝ} {ℓ : ℕ} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (h : EpsApprox (controlled U) ε ℓ m) : EpsApprox U ε ℓ (1 + m) := by
  obtain ⟨C, hT, hC⟩ := h
  have hX : ImplementsWithin (progOp (xCtl n m)) (progOp (ctX (Fin.castAdd n (0 : Fin 1)))) 0 := by
    rw [implementsWithin_iff_norm, xCtl, progOp_mapWires, embed_castAdd_mul_J, sub_self,
      norm_zero]
  have hXu := progOp_mem_unitaryGroup (ctX (Fin.castAdd n (0 : Fin 1)))
  have hcU := controlled_mem_unitaryGroup hU
  have h1 := implementsWithin_mul (norm_le_one_of_unitary (progOp_mem_unitaryGroup C))
    (norm_le_one_of_unitary hXu) hX hC
  have h2 := implementsWithin_mul (norm_le_one_of_unitary (progOp_mem_unitaryGroup (xCtl n m)))
    (norm_le_one_of_unitary (mul_mem hcU hXu)) h1 hX
  have h3 := implementsWithin_absorb (Fin.natAddEmb 1) (ucTE n m) ucTE_comp h2
    (by rw [← Matrix.mul_assoc]; exact flip_controlled_mul_Jd U)
  refine ⟨Circuit.mapWires (ucTE n m) (xCtl n m ++ C ++ xCtl n m), ?_, ?_⟩
  · rw [tCount_mapWires, tCount_append, tCount_append, xCtl, tCount_mapWires, tCount_ctX, hT]
    omega
  · rw [progOp_mapWires, progOp_append, progOp_append]
    simpa using h3

end Uncontrol

end

end QAlgLib.LIUSELECT
