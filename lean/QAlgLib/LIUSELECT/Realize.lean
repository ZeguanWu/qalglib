import QAlgLib.LIUSELECT.Core
import QAlgLib.TANPROD.Main
import QAlgLib.RECURSIVECSD.Main
import QAlgLib.EXACTUNIV.Euler

/-!
# LIUSELECT, part 1: the operators that the steps realize (proof)

* `realize_zero`, `realize_append`, `realize_rev_neg`: the zero table gives the identity, tables
  side by side give the product, and the reversed sequence with negated integers gives the
  adjoint (Liu26 p. 18: "the inverse is obtained by reversing"; the adjoint pairs of Lemma 9 use
  the angle lists `(θ_x, 0)` and `(0, −θ_x^rev)`).
* `realize_gate`: three steps realize one uniformly controlled single-qubit gate
  `e^{iα} R_z(β) R_y(γ) R_z(δ)` with angles `2πq/2^B` (Liu26 p. 18: `R_z` by kickback,
  `R_y = S H R_z H S†`, the phase by adding `2q`).
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

lemma ofFn_reverse_eq {α : Type*} : ∀ {n : ℕ} (f : Fin n → α),
    (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i)
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.ofFn_succ, List.reverse_cons, ofFn_reverse_eq (fun i => f i.succ), List.ofFn_succ',
      List.concat_eq_append]
    simp [Fin.rev_castSucc]

/-! ## One-qubit gates on a target wire -/

/-- A one-qubit matrix on wire `t` is the uniformly controlled gate with that matrix on every
branch. -/
lemma embed_wire_op1 {n : ℕ} (t : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed (AA.wire t) (op1 A) = TANPROD.mcOne t (fun _ => A) := by
  ext x y
  simp only [embed, of_apply, op1, Function.comp_apply, TANPROD.mcOne]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun j hj => h1 j (fun i e => hj e.symm)) h2
  · exact absurd (fun j hj => h2 j (fun e => hj 0 e.symm)) h1
  · rfl

lemma progOp_postC {κ : ℕ} (t : Fin κ) :
    progOp (postC t) = TANPROD.mcOne t (fun _ => phaseMat (Real.pi / 2) * hadamardMat) := by
  rw [postC, progOp_append, progOp_S, progOp_H, wire_mul, embed_wire_op1]

lemma progOp_preC {κ : ℕ} (t : Fin κ) :
    progOp (preC t) = TANPROD.mcOne t (fun _ => hadamardMat * phaseMat (-(Real.pi / 2))) := by
  rw [preC, progOp_append, progOp_H, progOp_ctSdg, wire_mul, embed_wire_op1]

lemma sh_hs : phaseMat (Real.pi / 2) * hadamardMat * (hadamardMat * phaseMat (-(Real.pi / 2))) =
    1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc hadamardMat, hadamardMat_mul_self, Matrix.one_mul,
    phaseMat_mul, add_neg_cancel, EXACTUNIV.phaseMat_zero]

lemma post_mul_pre {κ : ℕ} (t : Fin κ) : progOp (postC t) * progOp (preC t) = 1 := by
  rw [progOp_postC, progOp_preC, TANPROD.mcOne_mul, ← TANPROD.mcOne_one t]
  congr 1
  funext c
  exact sh_hs

lemma pre_eq_conjTranspose_post {κ : ℕ} (t : Fin κ) :
    progOp (preC t) = (progOp (postC t))ᴴ := by
  have h1 : (progOp (postC t))ᴴ * progOp (postC t) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 (progOp_mem_unitaryGroup (postC t))
    rwa [Matrix.star_eq_conjTranspose] at this
  calc progOp (preC t) = ((progOp (postC t))ᴴ * progOp (postC t)) * progOp (preC t) := by
        rw [h1, Matrix.one_mul]
    _ = (progOp (postC t))ᴴ * (progOp (postC t) * progOp (preC t)) := by rw [Matrix.mul_assoc]
    _ = (progOp (postC t))ᴴ := by rw [post_mul_pre, Matrix.mul_one]

/-! ## Steps -/

lemma phz_mul_star (B : ℕ) (a : ℤ) : phz B a * star (phz B a) = 1 := by
  rw [star_phz, ← phz_add, add_neg_cancel, phz_zero]

lemma diagonal_phz_mem {κ : ℕ} (B : ℕ) (a : Qubits κ → ℤ) :
    Matrix.diagonal (fun y => phz B (a y)) ∈ unitaryGroup (Qubits κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  exact phz_mul_star B (a y)

lemma stepOp_mem (B : ℕ) {κ : ℕ} (o : Option (Fin κ)) (a : Qubits κ → ℤ) :
    stepOp B o a ∈ unitaryGroup (Qubits κ) ℂ := by
  cases o with
  | none => exact diagonal_phz_mem B a
  | some t =>
    exact Submonoid.mul_mem _ (progOp_mem_unitaryGroup _)
      (Submonoid.mul_mem _ (diagonal_phz_mem B a) (progOp_mem_unitaryGroup _))

lemma stepOp_zero (B : ℕ) {κ : ℕ} (o : Option (Fin κ)) : stepOp B o (0 : Qubits κ → ℤ) = 1 := by
  cases o with
  | none => simp [stepOp, phz_zero]
  | some t => simp [stepOp, phz_zero, post_mul_pre]

lemma stepOp_neg (B : ℕ) {κ : ℕ} (o : Option (Fin κ)) (a : Qubits κ → ℤ) :
    stepOp B o (-a) = (stepOp B o a)ᴴ := by
  have hd : (Matrix.diagonal fun y => phz B ((-a) y)) =
      (Matrix.diagonal fun y => phz B (a y))ᴴ := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext y
    simp [star_phz]
  cases o with
  | none => exact hd
  | some t =>
    simp only [stepOp]
    rw [hd, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pre_eq_conjTranspose_post,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ## Sequences of steps -/

lemma realize_mem (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ)) (tab : Fin L → Qubits κ → ℤ) :
    realize B sq tab ∈ unitaryGroup (Qubits κ) ℂ := by
  refine Submonoid.list_prod_mem _ fun U hU => ?_
  rw [List.mem_reverse] at hU
  obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hU
  exact stepOp_mem B _ _

lemma realize_zero (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ)) :
    realize B sq (0 : Fin L → Qubits κ → ℤ) = 1 := by
  simp [realize, stepOp_zero]

lemma realize_append (B : ℕ) {κ L₁ L₂ : ℕ} (sq₁ : Fin L₁ → Option (Fin κ))
    (sq₂ : Fin L₂ → Option (Fin κ)) (t₁ : Fin L₁ → Qubits κ → ℤ) (t₂ : Fin L₂ → Qubits κ → ℤ) :
    realize B (Fin.append sq₁ sq₂) (Fin.append t₁ t₂) = realize B sq₂ t₂ * realize B sq₁ t₁ := by
  have e : (fun s => stepOp B (Fin.append sq₁ sq₂ s) (Fin.append t₁ t₂ s)) =
      Fin.append (fun s => stepOp B (sq₁ s) (t₁ s)) (fun s => stepOp B (sq₂ s) (t₂ s)) := by
    funext s
    induction s using Fin.addCases with
    | left i => simp
    | right i => simp
  rw [realize, e, List.ofFn_fin_append, List.reverse_append, List.prod_append]
  rfl

/-- **The reversed sequence with negated integers realizes the adjoint.** -/
lemma realize_rev_neg (B : ℕ) {κ L : ℕ} (sq : Fin L → Option (Fin κ))
    (tab : Fin L → Qubits κ → ℤ) :
    realize B (sq ∘ Fin.rev) (fun s => -tab (Fin.rev s)) = (realize B sq tab)ᴴ := by
  unfold realize
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn,
    ofFn_reverse_eq]
  congr 1
  refine List.ofFn_inj.2 (funext fun s => ?_)
  simp only [Function.comp_apply, Fin.rev_rev]
  exact stepOp_neg B _ _

/-! ## One uniformly controlled gate in three steps -/

/-- **A diagonal that depends on the target bit and the other bits** is the uniformly controlled
gate of its two-by-two blocks. -/
lemma diagonal_eq_mcOne {κ : ℕ} (t : Fin κ)
    (f : ({j : Fin κ // j ≠ t} → Fin 2) → Fin 2 → ℂ) :
    (Matrix.diagonal fun y : Qubits κ => f (fun j => y j.1) (y t)) =
      TANPROD.mcOne t (fun c => Matrix.diagonal (f c)) := by
  ext x y
  simp only [Matrix.diagonal_apply, TANPROD.mcOne, of_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [ite_eq_right hxy]
    split_ifs with h1 h2
    · exact absurd (EXACTUNIV.eq_update_of_agree h1 |>.trans (by rw [h2, Function.update_eq_self]))
        hxy
    · rfl
    · rfl

/-- `−q + 2q·b`: the integer whose kickback is `diag(e^{−iπq/2^B}, e^{iπq/2^B})` on bit `b`. -/
def zInt (q : ℤ) (b : Fin 2) : ℤ := -q + 2 * q * ((b : ℕ) : ℤ)

/-- `diag(e^{−iπq/2^B}, e^{iπq/2^B})`, that is `R_z(2πq/2^B)`. -/
def zq (B : ℕ) (q : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun b => phz B (zInt q b)

/-- The integers of the three steps of a uniformly controlled gate on target wire `t`, with the
rounded angles `qa, qb, qg, qd` of each branch: `R_z(δ)`, then `R_y(γ)` (a conjugated step), then
`e^{iα} R_z(β)`. -/
def gateTab {κ : ℕ} (t : Fin κ) (qa qb qg qd : ({j : Fin κ // j ≠ t} → Fin 2) → ℤ) :
    Fin 3 → Qubits κ → ℤ
  | 0 => fun y => zInt (qd fun j => y j.1) (y t)
  | 1 => fun y => zInt (qg fun j => y j.1) (y t)
  | 2 => fun y => 2 * qa (fun j => y j.1) + zInt (qb fun j => y j.1) (y t)

/-- The three steps of a uniformly controlled gate on target wire `t`. -/
def gateSq {κ : ℕ} (t : Fin κ) : Fin 3 → Option (Fin κ)
  | 0 => none
  | 1 => some t
  | 2 => none

/-- The two-by-two matrix that the three steps apply on the branch `c`. -/
def gateMat (B : ℕ) (qa qb qg qd : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (phz B (2 * qa) • zq B qb) *
    (phaseMat (Real.pi / 2) * hadamardMat * (zq B qg * (hadamardMat * phaseMat (-(Real.pi / 2)))) *
      zq B qd)

/-- **Three steps realize the uniformly controlled gate** of the matrices `gateMat`. -/
lemma realize_gate (B : ℕ) {κ : ℕ} (t : Fin κ) (qa qb qg qd : ({j : Fin κ // j ≠ t} → Fin 2) → ℤ) :
    realize B (gateSq t) (gateTab t qa qb qg qd) =
      TANPROD.mcOne t (fun c => gateMat B (qa c) (qb c) (qg c) (qd c)) := by
  have hz : ∀ q : ({j : Fin κ // j ≠ t} → Fin 2) → ℤ,
      (Matrix.diagonal fun y : Qubits κ => phz B (zInt (q fun j => y j.1) (y t))) =
        TANPROD.mcOne t (fun c => zq B (q c)) :=
    fun q => diagonal_eq_mcOne t (fun c b => phz B (zInt (q c) b))
  have hp : (Matrix.diagonal fun y : Qubits κ =>
      phz B (2 * qa (fun j => y j.1) + zInt (qb fun j => y j.1) (y t))) =
        TANPROD.mcOne t (fun c => phz B (2 * qa c) • zq B (qb c)) := by
    have e : (fun c => phz B (2 * qa c) • zq B (qb c)) =
        fun c => Matrix.diagonal fun b => phz B (2 * qa c) * phz B (zInt (qb c) b) := by
      funext c
      ext i j
      by_cases h : i = j <;> simp [zq, h]
    rw [e, ← diagonal_eq_mcOne t (fun c b => phz B (2 * qa c) * phz B (zInt (qb c) b))]
    congr 1
    funext y
    rw [phz_add]
  simp only [realize, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
  simp only [gateSq, gateTab, stepOp, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [hz, hz, hp, progOp_postC, progOp_preC, TANPROD.mcOne_mul, TANPROD.mcOne_mul,
    TANPROD.mcOne_mul, TANPROD.mcOne_mul]
  rfl

end

end QAlgLib.LIUSELECT
