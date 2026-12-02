import QCertBench.KITAEVPE.Statement
import QCertBench.QPE.Run

/-!
# KITAEVPE: the program's state (Kit (16)–(17), Lemma 7, Lemma 8)

* A one-qubit gate on a result wire acts on the product state of the result register.
* The device in round `k` (power `j`), with the result wire on the control position `Fin.rev j` and
  the work register in `|0⟩`, maps `|x⟩|0⟩|v⟩` to `|x⟩|0⟩U^{x_k 2^j}|v⟩` (Kit Lemma 7 with
  `F(a) = 2^j a`); on the eigenvector `ξ` this is the phase `c^{x_k 2^j}`, so the device multiplies
  the `|1⟩` amplitude of result wire `k` by `c^{2^j}` (KICKBACK's kickback).
* A round turns `|0⟩` on its result wire into `roundAmp` (Kit (16), with `iU` for variant `1`), and
  the program leaves `(⨂_k η_k)|0⟩|ξ⟩` (claim `Product`, first part).
* The Born rule on the result register gives `∏_k ‖η_k(z_k)‖²` (Kit Lemma 8 (19)).
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT Matrix
open scoped Kronecker

noncomputable section

/-! ## Gates on a result wire -/

lemma wire1_castAdd {N m : ℕ} (k : Fin N) :
    wire1 (Fin.castAdd m k) = (wire1 k).trans (Fin.castAddEmb m) := by
  ext i
  rfl

/-- A one-qubit gate on result wire `k` of `(⨂_i w_i) ⊗ v`. -/
lemma act_wire1_prodState_tensor {N m : ℕ} (k : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin N → Fin 2 → ℂ) (v : State m) :
    act (embed (wire1 (Fin.castAdd m k)) (op1 A)) (tensor (prodState w) v) =
      tensor (prodState (Function.update w k (A *ᵥ w k))) v := by
  rw [wire1_castAdd, embed_trans_castAdd, act_reindex_kronecker, act_one]
  congr 1
  rw [← extend_wire1]
  exact act_embed_prodState (wire1 k) (op1 A) w _ (act_op1_prodState _ _)

/-! ## The device -/

variable {l q N : ℕ}

lemma devWires_apply (k : Fin N) (j : Fin l) (p : Fin (l + q)) :
    devWires l q N k j p =
      if p = Fin.castAdd q (Fin.rev j) then Fin.castAdd (l + q) k else Fin.natAdd N p :=
  rfl

lemma devWires_castAdd_rev (k : Fin N) (j : Fin l) :
    devWires l q N k j (Fin.castAdd q (Fin.rev j)) = Fin.castAdd (l + q) k := by
  rw [devWires_apply, ite_eq_left rfl]

lemma devWires_castAdd_ne (k : Fin N) (j : Fin l) (i : Fin l) (hi : i ≠ Fin.rev j) :
    devWires l q N k j (Fin.castAdd q i) = Fin.natAdd N (Fin.castAdd q i) := by
  have hne : Fin.castAdd q i ≠ Fin.castAdd q (Fin.rev j) := fun h =>
    hi (Fin.castAdd_injective l q h)
  rw [devWires_apply, ite_eq_right hne]

lemma devWires_natAdd (k : Fin N) (j : Fin l) (t : Fin q) :
    devWires l q N k j (Fin.natAdd l t) = Fin.natAdd N (Fin.natAdd l t) := by
  have hne : Fin.natAdd l t ≠ Fin.castAdd q (Fin.rev j) := (castAdd_ne_natAdd _ _).symm
  rw [devWires_apply, ite_eq_right hne]

/-- The label the device reads in round `k` (power `j`): the result bit `x_k` on position
`Fin.rev j`, the work register elsewhere, then the register of `U`. -/
lemma append_comp_devWires (k : Fin N) (j : Fin l) (x : Qubits N) (a : Qubits l) (u : Qubits q) :
    Fin.append x (Fin.append a u) ∘ devWires l q N k j =
      Fin.append (Function.update a (Fin.rev j) (x k)) u := by
  funext p
  induction p using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, Fin.append_left]
    by_cases hi : i = Fin.rev j
    · subst hi
      rw [devWires_castAdd_rev, Fin.append_left, Function.update_self]
    · rw [devWires_castAdd_ne k j i hi, Fin.append_right, Fin.append_left,
        Function.update_of_ne hi]
  | right t =>
    rw [Function.comp_apply, devWires_natAdd, Fin.append_right, Fin.append_right, Fin.append_right]

lemma agree_devWires (k : Fin N) (j : Fin l) (x : Qubits N) (a : Qubits l) (u u' : Qubits q) :
    Agree (devWires l q N k j) (Fin.append x (Fin.append a u)) (Fin.append x (Fin.append a u')) := by
  intro J hJ
  induction J using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]
  | right p =>
    induction p using Fin.addCases with
    | left i => rw [Fin.append_right, Fin.append_right, Fin.append_left, Fin.append_left]
    | right t => exact absurd (devWires_natAdd k j t) (hJ (Fin.natAdd l t))

lemma fill_devWires (k : Fin N) (j : Fin l) (x : Qubits N) (a : Qubits l) (u u' : Qubits q) :
    fill (devWires l q N k j) (Fin.append (Function.update a (Fin.rev j) (x k)) u')
        (Fin.append x (Fin.append a u)) = Fin.append x (Fin.append a u') := by
  apply eq_of_agree_of_comp_eq (w := devWires l q N k j)
  · exact (agree_fill _ _ _).symm.trans (agree_devWires k j x a u u')
  · rw [fill_comp, append_comp_devWires]

/-- A sum over the labels of two joined registers against `|a⟩ ⊗ φ` is a sum over the second. -/
lemma sum_tensor_ket {m n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E] (a : Qubits m)
    (φ : State n) (F : Qubits (m + n) → E) :
    ∑ v : Qubits (m + n), (tensor (ket a) φ) v • F v = ∑ u : Qubits n, φ u • F (Fin.append a u) := by
  have hA : ∀ p : Qubits m × Qubits n, Fin.appendEquiv m n p = Fin.append p.1 p.2 :=
    fun p => funext fun i => by rw [Fin.appendEquiv_apply]
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp only [hA, QPE.tensor_apply_append, ket_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The control wire `Fin.rev j` has the weight `2^j`. -/
lemma toNat_update_zero_rev (j : Fin l) (b : Fin 2) :
    toNat (Function.update (0 : Qubits l) (Fin.rev j) b) = (b : ℕ) * 2 ^ (j : ℕ) := by
  rw [CIRCUIT.toNat, Finset.sum_eq_single (Fin.rev j)]
  · rw [Function.update_self, Fin.val_rev]
    congr 2
    have := j.isLt
    omega
  · intro i _ hi
    rw [Function.update_of_ne hi]
    simp
  · simp

/-- **Kit Lemma 7 for `F(a) = 2^j a`.** In round `k` (power `j`), the device performing `U^{[0,r]}`
maps `|x⟩|0⟩|u⟩` to `|x⟩|0⟩U^{x_k 2^j}|u⟩`. -/
lemma act_dev_ket (U : Op q) (k : Fin N) (j : Fin l) (x : Qubits N) (u : Qubits q) :
    act (embed (devWires l q N k j) (powerOp l q U)) (tensor (ket x) (tensor (ket 0) (ket u))) =
      tensor (ket x) (tensor (ket 0) (act (U ^ ((x k : ℕ) * 2 ^ (j : ℕ))) (ket u))) := by
  rw [tensor_ket, tensor_ket, QPE.act_embed_ket, append_comp_devWires]
  have hcol : ∀ v, powerOp l q U v (Fin.append (Function.update 0 (Fin.rev j) (x k)) u) =
      (tensor (ket (Function.update (0 : Qubits l) (Fin.rev j) (x k)))
        (act (U ^ ((x k : ℕ) * 2 ^ (j : ℕ))) (ket u))) v := by
    intro v
    have h := KICKBACK.act_condOp_tensor (fun a : Qubits l => U ^ toNat a)
      (Function.update (0 : Qubits l) (Fin.rev j) (x k)) (ket u)
    rw [tensor_ket, act_ket, toNat_update_zero_rev] at h
    exact congrArg (fun φ : State (l + q) => φ v) h
  simp_rw [hcol]
  rw [sum_tensor_ket]
  simp_rw [fill_devWires, ← tensor_ket]
  rw [← QPE.tensor_sum_smul_right, ← QPE.tensor_sum_smul_right, ← QFT.eq_sum_ket]

lemma act_dev_tensor (U : Op q) (k : Fin N) (j : Fin l) (x : Qubits N) (v : State q) :
    act (embed (devWires l q N k j) (powerOp l q U)) (tensor (ket x) (tensor (ket 0) v)) =
      tensor (ket x) (tensor (ket 0) (act (U ^ ((x k : ℕ) * 2 ^ (j : ℕ))) v)) := by
  rw [QFT.eq_sum_ket v]
  simp only [QPE.tensor_sum_smul_right, map_sum, map_smul, act_dev_ket]

/-- On the eigenvector, the device is the phase `c^{x_k 2^j}`. -/
lemma act_dev_eigen (U : Op q) (ξ : State q) (c : ℂ) (hξ : act U ξ = c • ξ) (k : Fin N)
    (j : Fin l) (x : Qubits N) :
    act (embed (devWires l q N k j) (powerOp l q U)) (tensor (ket x) (tensor (ket 0) ξ)) =
      (c ^ ((x k : ℕ) * 2 ^ (j : ℕ))) • tensor (ket x) (tensor (ket 0) ξ) := by
  rw [act_dev_tensor, KICKBACK.act_pow_eigen U ξ c hξ, tensor_smul_right, tensor_smul_right]

lemma prodState_update_apply (w : Fin N → Fin 2 → ℂ) (k : Fin N) (f : Fin 2 → ℂ) (x : Qubits N) :
    prodState (Function.update w k f) x = f (x k) * ∏ i ∈ Finset.univ.erase k, w i (x i) := by
  rw [prodState_apply]
  have h : (fun i => Function.update w k f i (x i)) = Function.update (fun i => w i (x i)) k (f (x k)) := by
    funext i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase]

/-- **Kickback on a result wire.** On `(⨂_i w_i)|0⟩|ξ⟩`, the device of round `k` (power `j`)
multiplies the `|1⟩` amplitude of result wire `k` by `c^{2^j}`. -/
lemma act_dev_prodState (U : Op q) (ξ : State q) (c : ℂ) (hξ : act U ξ = c • ξ) (k : Fin N)
    (j : Fin l) (w : Fin N → Fin 2 → ℂ) :
    act (embed (devWires l q N k j) (powerOp l q U)) (tensor (prodState w) (tensor (ket 0) ξ)) =
      tensor (prodState (Function.update w k (fun b => c ^ ((b : ℕ) * 2 ^ (j : ℕ)) * w k b)))
        (tensor (ket 0) ξ) := by
  have hcoef : ∀ x : Qubits N, prodState (Function.update w k (fun b => c ^ ((b : ℕ) * 2 ^ (j : ℕ)) * w k b)) x =
      c ^ ((x k : ℕ) * 2 ^ (j : ℕ)) * prodState w x := by
    intro x
    rw [prodState_update_apply, prodState_apply,
      ← Finset.mul_prod_erase Finset.univ (fun i => w i (x i)) (Finset.mem_univ k)]
    ring
  conv_rhs => rw [QFT.eq_sum_ket (prodState _)]
  rw [QFT.eq_sum_ket (prodState w)]
  simp only [KICKBACK.tensor_sum_left, tensor_smul_left, map_sum, map_smul, act_dev_eigen U ξ c hξ,
    hcoef, smul_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm]

/-! ## A round -/

section Round

variable {s : ℕ}

lemma eval_cons_act (W : Unit → Op (l + q)) (i : Instr (QSym Unit (devSize l q) devAccess) (2 * l * s + (l + q)))
    (L : KProgram l q (2 * l * s + (l + q))) (ψ : State (2 * l * s + (l + q))) :
    act (Program.eval W (i :: L)) ψ = act (Program.eval W L) (act (i.eval (interp W)) ψ) := by
  rw [AA.Program.eval_cons, QFT.act_mul_apply]

/-- `H|0⟩ = (1/√2)(|0⟩ + |1⟩)`. -/
lemma hadamard_basisVec_zero :
    hadamardMat *ᵥ basisVec 0 = ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by
  funext a
  fin_cases a <;> simp [hadamardMat, basisVec, mulVec, dotProduct]

/-- `H (1/√2)(|0⟩ + μ|1⟩) = ½(1 + μ)|0⟩ + ½(1 − μ)|1⟩`. -/
lemma hadamard_final (μ : ℂ) :
    hadamardMat *ᵥ ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * μ] =
      ![(1 + μ) / 2, (1 - μ) / 2] := by
  have h := inv_sqrt_two_mul_self
  funext a
  fin_cases a
  · simp [hadamardMat, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 + μ) * h
  · simp [hadamardMat, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 - μ) * h

lemma exp_pi_div_two_mul_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma roundVar_lt (s k : ℕ) : roundVar s k < 2 :=
  Nat.mod_lt _ (by norm_num)

/-- `μ = exp(2πi(2^jφ + v/4))` is `c^{2^j}` in variant `0` and `i c^{2^j}` in variant `1`. -/
lemma exp_roundPhase (s k : ℕ) (φ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ) =
      (if roundVar s k = 1 then Complex.I else 1) *
        Complex.exp (2 * Real.pi * Complex.I * φ) ^ (2 ^ roundPow s k) := by
  have key : 2 * Real.pi * Complex.I * (roundPhase s k φ : ℂ) =
      (((roundVar s k : ℝ) / 4 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I +
        ((2 ^ roundPow s k : ℕ) : ℂ) * (2 * Real.pi * Complex.I * φ) := by
    unfold roundPhase
    push_cast
    ring
  rw [key, Complex.exp_add, Complex.exp_nat_mul]
  have hv := roundVar_lt s k
  by_cases h1 : roundVar s k = 1
  · rw [ite_eq_left h1, h1, show (((1 : ℕ) : ℝ) / 4 * (2 * Real.pi) : ℝ) = Real.pi / 2 by
      push_cast; ring, exp_pi_div_two_mul_I]
  · have h0 : roundVar s k = 0 := by omega
    rw [ite_eq_right h1, h0]
    simp

/-- **A round** (Kit (16), with `iU` in variant `1`): on `(⨂_i w_i)|0⟩|ξ⟩` with `w_k = |0⟩`, round `k`
replaces `w_k` by `roundAmp`. -/
lemma act_round (U : Op q) (W : Unit → Op (l + q)) (hW : W () = powerOp l q U) (ξ : State q)
    (φ : ℝ) (hξ : act U ξ = Complex.exp (2 * Real.pi * Complex.I * φ) • ξ) (k : Fin (2 * l * s))
    (w : Fin (2 * l * s) → Fin 2 → ℂ) (hw : w k = basisVec 0) :
    act (Program.eval W (roundProgram l q s k)) (tensor (prodState w) (tensor (ket 0) ξ)) =
      tensor (prodState (Function.update w k (roundAmp s φ k))) (tensor (ket 0) ξ) := by
  set c := Complex.exp (2 * Real.pi * Complex.I * φ)
  have hH : ∀ (t : Fin (2 * l * s + (l + q))),
      (⟨Sum.inl Gate.H, wire1 t⟩ : Instr (QSym Unit (devSize l q) devAccess) _).eval (interp W) =
        embed (wire1 t) (op1 hadamardMat) := fun _ => rfl
  have hP : ∀ (t : Fin (2 * l * s + (l + q))),
      (⟨Sum.inl (Gate.phase (Real.pi / 2)), wire1 t⟩ :
        Instr (QSym Unit (devSize l q) devAccess) _).eval (interp W) =
        embed (wire1 t) (op1 (phaseMat (Real.pi / 2))) := fun _ => rfl
  have hD : (⟨Sum.inr ⟨(), BoxSym.fwd⟩, devWires l q (2 * l * s) k (roundPowFin l s k)⟩ :
      Instr (QSym Unit (devSize l q) devAccess) _).eval (interp W) =
        embed (devWires l q (2 * l * s) k (roundPowFin l s k)) (powerOp l q U) := by
    rw [← hW]
    rfl
  have hj : ((roundPowFin l s k : Fin l) : ℕ) = roundPow s k := rfl
  -- the vector after the first `H` and the device
  have hpre : (fun b : Fin 2 => c ^ ((b : ℕ) * 2 ^ ((roundPowFin l s k : Fin l) : ℕ)) *
      (hadamardMat *ᵥ w k) b) =
      ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c ^ (2 ^ roundPow s k)] := by
    rw [hw, hadamard_basisVec_zero, hj]
    funext b
    fin_cases b <;> simp [mul_comm]
  have hμ := exp_roundPhase s k φ
  unfold roundProgram
  by_cases h1 : roundVar s k = 1
  · rw [ite_eq_left h1]
    simp only [List.cons_append, List.nil_append]
    rw [eval_cons_act, eval_cons_act, eval_cons_act, eval_cons_act]
    simp only [AA.Program.eval_nil, act_one, one_apply_eq_self]
    rw [hH, act_wire1_prodState_tensor, hD, act_dev_prodState U ξ c hξ, hP,
      act_wire1_prodState_tensor, act_wire1_prodState_tensor]
    simp only [Function.update_idem, Function.update_self]
    congr 2
    rw [hpre]
    rw [ite_eq_left h1] at hμ
    have hph : phaseMat (Real.pi / 2) *ᵥ ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹,
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * c ^ (2 ^ roundPow s k)] =
        ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ)] := by
      rw [hμ]
      funext b
      fin_cases b <;> simp [phaseMat, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hph, hadamard_final]
    rfl
  · rw [ite_eq_right h1]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [eval_cons_act, eval_cons_act, eval_cons_act]
    simp only [AA.Program.eval_nil, act_one, one_apply_eq_self]
    rw [hH, act_wire1_prodState_tensor, hD, act_dev_prodState U ξ c hξ,
      act_wire1_prodState_tensor]
    simp only [Function.update_idem, Function.update_self]
    congr 2
    rw [hpre]
    rw [ite_eq_right h1, one_mul] at hμ
    rw [← hμ, hadamard_final]
    rfl

/-- The rounds of a list `L` of distinct result wires, all in `|0⟩`. -/
lemma act_rounds (U : Op q) (W : Unit → Op (l + q)) (hW : W () = powerOp l q U) (ξ : State q)
    (φ : ℝ) (hξ : act U ξ = Complex.exp (2 * Real.pi * Complex.I * φ) • ξ) :
    ∀ (L : List (Fin (2 * l * s))) (w : Fin (2 * l * s) → Fin 2 → ℂ), L.Nodup →
      (∀ k ∈ L, w k = basisVec 0) →
      act (Program.eval W (L.flatMap (roundProgram l q s))) (tensor (prodState w) (tensor (ket 0) ξ)) =
        tensor (prodState fun i => if i ∈ L then roundAmp s φ i else w i) (tensor (ket 0) ξ)
  | [], w, _, _ => by
    simp [AA.Program.eval_nil, act_one]
  | k :: L, w, hnd, hw => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, AA.Program.eval_append, QFT.act_mul_apply,
      act_round U W hW ξ φ hξ k w (hw k List.mem_cons_self)]
    rw [act_rounds U W hW ξ φ hξ L _ hnd.2 fun i hi => by
      rw [Function.update_of_ne (by rintro rfl; exact hnd.1 hi)]
      exact hw i (List.mem_cons_of_mem k hi)]
    congr 2
    funext i
    by_cases hik : i = k
    · subst hik
      simp [hnd.1]
    · by_cases hiL : i ∈ L
      · simp [hiL]
      · simp [hiL, hik]

/-- **Claim `Product`, first part.** -/
theorem run_kitaev (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ)
    (h : Setup l q U W ξ φ) :
    (kitaevProgram l q s).run W (tensor (ket 0) (tensor (ket 0) ξ)) =
      tensor (prodState fun k : Fin (2 * l * s) => roundAmp s φ k) (tensor (ket 0) ξ) := by
  obtain ⟨_, hW, hξ⟩ := h
  have h0 : (ket 0 : State (2 * l * s)) = prodState fun _ => basisVec 0 := by
    rw [ket_eq_prodState]
    rfl
  rw [Program.run, kitaevProgram, h0,
    act_rounds U W hW ξ φ hξ _ _ (List.nodup_finRange _) fun _ _ => rfl]
  congr 2
  funext i
  simp [List.mem_finRange]

end Round

/-! ## The Born rule on the result register -/

lemma measProj_tensor {m k : ℕ} (a : Qubits m) (u : State m) (v : State k) :
    measProj (Fin.castAddEmb k) a (tensor u v) = u a • tensor (ket a) v := by
  rw [measProj_eq, embed_castAddEmb, act_reindex_kronecker, AA.act_proj, act_one, one_apply_eq_self, tensor_smul_left]

lemma prob_tensor {m k : ℕ} (a : Qubits m) (u : State m) (v : State k) :
    prob (measProj (Fin.castAddEmb k)) (tensor u v) a = ‖u a‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [prob, measProj_tensor, norm_smul, norm_tensor, norm_ket, one_mul, mul_pow]

/-- **Kit Lemma 8 (19) for the program** (claim `Product`, last part). -/
theorem outcomeProb_eq {s : ℕ} (U : Op q) (W : Unit → Op (l + q)) (ξ : State q) (φ : ℝ)
    (h : Setup l q U W ξ φ) (hξ1 : ‖ξ‖ = 1) (z : Qubits (2 * l * s)) :
    outcomeProb l q s W ξ z = ∏ k, ‖roundAmp s φ k (z k)‖ ^ 2 := by
  rw [outcomeProb, run_kitaev U W ξ φ h, prob_tensor, norm_tensor, norm_ket, hξ1, prodState_apply,
    norm_prod, ← Finset.prod_pow]
  simp

/-! ## The probabilities of a round -/

lemma norm_sq_one_sub_exp (θ : ℝ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * θ)‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * θ) := by
  rw [show (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * θ)

lemma norm_sq_one_add_exp (θ : ℝ) :
    ‖1 + Complex.exp (2 * Real.pi * Complex.I * θ)‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * θ) := by
  rw [show (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * θ)

lemma norm_sq_roundAmp_one (s : ℕ) (φ : ℝ) {N : ℕ} (k : Fin N) :
    ‖roundAmp s φ k 1‖ ^ 2 = (1 - Real.cos (2 * Real.pi * roundPhase s k φ)) / 2 := by
  have h : roundAmp s φ k 1 = (1 - Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ)) / 2 := rfl
  rw [h, norm_div, div_pow, norm_sq_one_sub_exp, Complex.norm_two]
  ring

lemma norm_sq_roundAmp_zero (s : ℕ) (φ : ℝ) {N : ℕ} (k : Fin N) :
    ‖roundAmp s φ k 0‖ ^ 2 = (1 + Real.cos (2 * Real.pi * roundPhase s k φ)) / 2 := by
  have h : roundAmp s φ k 0 = (1 + Complex.exp (2 * Real.pi * Complex.I * roundPhase s k φ)) / 2 := rfl
  rw [h, norm_div, div_pow, norm_sq_one_add_exp, Complex.norm_two]
  ring

/-- The probabilities of a round's two outcomes add up to `1`. -/
lemma norm_sq_roundAmp_add (s : ℕ) (φ : ℝ) {N : ℕ} (k : Fin N) :
    ‖roundAmp s φ k 0‖ ^ 2 + ‖roundAmp s φ k 1‖ ^ 2 = 1 := by
  rw [norm_sq_roundAmp_zero, norm_sq_roundAmp_one]
  ring

/-- The probability of reading `1` (claim `Product`, middle part). -/
lemma norm_sq_roundAmp_one_eq (s : ℕ) (φ : ℝ) {N : ℕ} (k : Fin N) :
    ‖roundAmp s φ k 1‖ ^ 2 =
      if roundVar s k = 0 then (1 - Real.cos (2 * Real.pi * (2 ^ roundPow s k * φ))) / 2
      else (1 + Real.sin (2 * Real.pi * (2 ^ roundPow s k * φ))) / 2 := by
  rw [norm_sq_roundAmp_one]
  have hv := roundVar_lt s k
  unfold roundPhase
  by_cases h0 : roundVar s k = 0
  · rw [ite_eq_left h0, h0]
    simp
  · have h1 : roundVar s k = 1 := by omega
    rw [ite_eq_right h0, h1]
    rw [show 2 * Real.pi * (2 ^ roundPow s k * φ + ((1 : ℕ) : ℝ) / 4) =
      2 * Real.pi * (2 ^ roundPow s k * φ) + Real.pi / 2 by push_cast; ring, Real.cos_add_pi_div_two]
    ring

end

end QCertBench.KITAEVPE
