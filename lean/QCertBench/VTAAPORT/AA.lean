import QCertBench.VTAAPORT.Structure

/-!
# Amplitude amplification

For a circuit `B` and a set of labels `S`, `ampCircuit B S k` applies `B`
and then `k` rounds of `Q = B R₀ B† R_S`, with `R₀ = 2|0⟩⟨0| - I` and
`R_S = I - 2Π_S`.  Its cost is `(2k+1) cost(B)`; its `S`-part is a real
multiple of the `S`-part of `B|0⟩`; its `S`-weight is `sin²((2k+1)θ)`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-! ### Inverse circuits -/

/-- Inverse of a gate. -/
def Gate.inv : Gate m W → Gate m W
  | .query j => .queryInv j
  | .queryInv j => .query j
  | .free V => .free (star V)

lemma Gate.toMatrix_inv (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (g : Gate m W) :
    g.inv.toMatrix U = (g.toMatrix U)ᴴ := by
  cases g with
  | query j => rfl
  | queryInv j => simp [Gate.inv, Gate.toMatrix]
  | free V => simp [Gate.inv, Gate.toMatrix, star_eq_conjTranspose]

lemma Gate.cost_inv (t : Fin m → ℕ) (g : Gate m W) : g.inv.cost t = g.cost t := by
  cases g <;> rfl

/-- Inverse of a circuit. -/
def Circuit.inv (c : Circuit m W) : Circuit m W := (c.map Gate.inv).reverse

lemma Circuit.toMatrix_inv (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    ∀ c : Circuit m W, (Circuit.inv c).toMatrix U = (c.toMatrix U)ᴴ
  | [] => by simp [Circuit.inv, Circuit.toMatrix]
  | g :: c => by
    rw [Circuit.inv, List.map_cons, List.reverse_cons, Circuit.toMatrix_append,
      ← Circuit.inv, Circuit.toMatrix_inv U c]
    simp [Circuit.toMatrix, Gate.toMatrix_inv, conjTranspose_mul]

lemma Circuit.cost_inv (t : Fin m → ℕ) (c : Circuit m W) : (Circuit.inv c).cost t = c.cost t := by
  simp [Circuit.inv, Circuit.cost, List.map_reverse, List.sum_reverse, Function.comp_def,
    Gate.cost_inv]

/-! ### Reflections -/

/-- A diagonal unitary. -/
def diagU (d : Idx m W → ℂ) (hd : ∀ i, star (d i) * d i = 1) : unitaryGroup (Idx m W) ℂ :=
  ⟨diagonal d, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    have : (fun i => (star d) i * d i) = fun _ => (1 : ℂ) := funext fun i => hd i
    rw [this, diagonal_one]⟩

/-- `R₀ = 2|0⟩⟨0| - I`. -/
def refl0 : unitaryGroup (Idx m W) ℂ :=
  diagU (fun i => if i = zeroIdx then 1 else -1) (fun i => by split_ifs <;> simp)

/-- `R_S = I - 2Π_S`. -/
def reflS (S : Set (Idx m W)) : unitaryGroup (Idx m W) ℂ :=
  diagU (fun i => if i ∈ S then -1 else 1) (fun i => by split_ifs <;> simp)

lemma refl0_mulVec (y : State m W) :
    ((refl0 : unitaryGroup (Idx m W) ℂ) : Matrix (Idx m W) (Idx m W) ℂ) *ᵥ y =
      (2 * y zeroIdx) • ket0 - y := by
  funext i
  simp only [refl0, diagU, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket0]
  split_ifs with h
  · subst h; ring
  · ring

lemma reflS_mulVec (S : Set (Idx m W)) (x : State m W) :
    ((reflS S : unitaryGroup (Idx m W) ℂ) : Matrix (Idx m W) (Idx m W) ℂ) *ᵥ x =
      fun i => if i ∈ S then -x i else x i := by
  funext i
  simp only [reflS, diagU, mulVec_diagonal]
  split_ifs <;> ring

/-! ### The amplification circuit -/

/-- One round `Q = B R₀ B† R_S` (head first: `R_S`, `B†`, `R₀`, `B`). -/
def ampIter (B : Circuit m W) (S : Set (Idx m W)) : Circuit m W :=
  [Gate.free (reflS S)] ++ Circuit.inv B ++ [Gate.free refl0] ++ B

/-- `B` followed by `k` rounds of `Q`. -/
def ampCircuit (B : Circuit m W) (S : Set (Idx m W)) (k : ℕ) : Circuit m W :=
  B ++ (List.replicate k (ampIter B S)).flatten

lemma Circuit.toMatrix_replicate (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ)
    (c : Circuit m W) : ∀ k, Circuit.toMatrix U ((List.replicate k c).flatten) = (c.toMatrix U) ^ k
  | 0 => by simp [Circuit.toMatrix]
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, Circuit.toMatrix_append,
      Circuit.toMatrix_replicate U c k, pow_succ]

lemma Circuit.cost_replicate (t : Fin m → ℕ) (c : Circuit m W) :
    ∀ k, Circuit.cost t ((List.replicate k c).flatten) = k * c.cost t
  | 0 => by simp [Circuit.cost]
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons, Circuit.cost_append,
      Circuit.cost_replicate t c k]; ring

lemma ampIter_toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (B : Circuit m W)
    (S : Set (Idx m W)) :
    (ampIter B S).toMatrix U =
      B.toMatrix U * ((refl0 : unitaryGroup (Idx m W) ℂ) : Matrix (Idx m W) (Idx m W) ℂ) *
        (B.toMatrix U)ᴴ * ((reflS S : unitaryGroup (Idx m W) ℂ) : Matrix (Idx m W) (Idx m W) ℂ) := by
  simp only [ampIter, Circuit.toMatrix_append, Circuit.toMatrix_inv]
  simp [Circuit.toMatrix, Gate.toMatrix, Matrix.mul_assoc]

lemma ampCircuit_toMatrix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (B : Circuit m W)
    (S : Set (Idx m W)) (k : ℕ) :
    (ampCircuit B S k).toMatrix U = ((ampIter B S).toMatrix U) ^ k * B.toMatrix U := by
  rw [ampCircuit, Circuit.toMatrix_append, Circuit.toMatrix_replicate]

lemma ampCircuit_cost (t : Fin m → ℕ) (B : Circuit m W) (S : Set (Idx m W)) (k : ℕ) :
    (ampCircuit B S k).cost t = (2 * k + 1) * B.cost t := by
  have h : (ampIter B S).cost t = 2 * B.cost t := by
    simp only [ampIter, Circuit.cost_append, Circuit.cost_inv]
    simp [Circuit.cost, Gate.cost]; ring
  rw [ampCircuit, Circuit.cost_append, Circuit.cost_replicate, h]; ring

/-! ### One round acting on vectors -/

lemma ip_proj_self (S : Set (Idx m W)) (v : State m W) : ip v (proj S v) = (weight S v : ℂ) := by
  simp only [ip_apply, proj, weight, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  · simp

lemma ampIter_mulVec {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (B : Circuit m W) (S : Set (Idx m W)) (x : State m W) :
    (ampIter B S).toMatrix U *ᵥ x =
      (2 * ip (B.run U) (fun i => if i ∈ S then -x i else x i)) • B.run U -
        (fun i => if i ∈ S then -x i else x i) := by
  have hBB : B.toMatrix U * (B.toMatrix U)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).1 (B.toMatrix_mem_unitary hU)
  set w : State m W := fun i => if i ∈ S then -x i else x i
  have hy : ((B.toMatrix U)ᴴ *ᵥ w) zeroIdx = ip (B.run U) w := by
    simp only [mulVec, dotProduct, conjTranspose_apply, ip_apply, Circuit.run, ket0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single zeroIdx]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [ampIter_toMatrix, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, reflS_mulVec,
    refl0_mulVec, hy, mulVec_sub, mulVec_smul, mulVec_mulVec, hBB, one_mulVec]
  rfl

/-! ### The two-dimensional recurrence -/

/-- Coefficient of the `S`-part after `k` rounds (depends on `s2 = ‖Π_S v‖²`). -/
def aSeq (s2 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := aSeq s2 k
    (p.1 * (1 - 2 * s2) + 2 * p.2 * (1 - s2), -2 * p.1 * s2 + p.2 * (1 - 2 * s2))

theorem ampCircuit_run {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (B : Circuit m W) (S : Set (Idx m W)) :
    ∀ k, (ampCircuit B S k).run U =
      (((aSeq (weight S (B.run U)) k).1 : ℝ) : ℂ) • proj S (B.run U) +
        (((aSeq (weight S (B.run U)) k).2 : ℝ) : ℂ) • proj Sᶜ (B.run U)
  | 0 => by
    simp only [aSeq, Complex.ofReal_one, one_smul]
    rw [proj_add]
    simp [Circuit.run, ampCircuit_toMatrix]
  | k + 1 => by
    have hrun : (ampCircuit B S (k + 1)).run U =
        (ampIter B S).toMatrix U *ᵥ (ampCircuit B S k).run U := by
      simp only [Circuit.run, ampCircuit_toMatrix, pow_succ', Matrix.mul_assoc, mulVec_mulVec]
    rw [hrun, ampCircuit_run hU B S k, ampIter_mulVec hU]
    set v := B.run U
    set s2 := weight S v
    set a := (aSeq s2 k).1
    set b := (aSeq s2 k).2
    have hc2 : weight Sᶜ v = 1 - s2 := by
      have := weight_add_compl S v; rw [Circuit.nsq_run hU] at this; linarith
    have hw : (fun i => if i ∈ S then -(((a : ℂ) • proj S v + (b : ℂ) • proj Sᶜ v) i)
        else ((a : ℂ) • proj S v + (b : ℂ) • proj Sᶜ v) i) =
        (-(a : ℂ)) • proj S v + (b : ℂ) • proj Sᶜ v := by
      funext i; simp only [proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_compl_iff]
      split_ifs <;> ring
    have hip : ip v ((-(a : ℂ)) • proj S v + (b : ℂ) • proj Sᶜ v) =
        -(a : ℂ) * s2 + b * (1 - s2) := by
      simp only [ip, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [← ip, ← ip, ip_proj_self, ip_proj_self, hc2]
      push_cast; ring
    rw [hw, hip]
    funext i
    simp only [aSeq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, proj,
      Set.mem_compl_iff]
    push_cast
    have hv : v i = (if i ∈ S then v i else 0) + (if i ∉ S then v i else 0) := by
      split_ifs <;> simp_all
    conv_lhs => rw [hv]
    split_ifs <;> ring

/-- The amplitude identity: `aSeq · s = sin((2k+1)θ)`, `aSeq.2 · c = cos((2k+1)θ)`. -/
theorem aSeq_trig {s2 : ℝ} (h0 : 0 ≤ s2) (h1 : s2 ≤ 1) :
    ∀ k, (aSeq s2 k).1 * √s2 = Real.sin ((2 * k + 1) * Real.arcsin (√s2)) ∧
      (aSeq s2 k).2 * √(1 - s2) = Real.cos ((2 * k + 1) * Real.arcsin (√s2))
  | 0 => by
    simp only [aSeq, one_mul, Nat.cast_zero, mul_zero, zero_add]
    have hs : √s2 ≤ 1 := Real.sqrt_le_one.mpr h1
    refine ⟨(Real.sin_arcsin (by linarith [Real.sqrt_nonneg s2]) hs).symm, ?_⟩
    rw [Real.cos_arcsin, Real.sq_sqrt h0]
  | k + 1 => by
    obtain ⟨ha, hb⟩ := aSeq_trig h0 h1 k
    set θ := Real.arcsin (√s2)
    have hs : √s2 ≤ 1 := Real.sqrt_le_one.mpr h1
    have hsin : Real.sin θ = √s2 := Real.sin_arcsin (by linarith [Real.sqrt_nonneg s2]) hs
    have hcos : Real.cos θ = √(1 - s2) := by rw [Real.cos_arcsin, Real.sq_sqrt h0]
    have hss : √s2 * √s2 = s2 := Real.mul_self_sqrt h0
    have hcc : √(1 - s2) * √(1 - s2) = 1 - s2 := Real.mul_self_sqrt (by linarith)
    have e : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ := by push_cast; ring
    rw [e, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, ← ha, ← hb, hsin, hcos]
    simp only [aSeq]
    have hc2 : √(1 - s2) ^ 2 = 1 - s2 := Real.sq_sqrt (by linarith)
    constructor
    · linear_combination (-(2 * (aSeq s2 k).1 * √s2 + 2 * (aSeq s2 k).2 * √s2)) * hc2
    · linear_combination (2 * (aSeq s2 k).1 * √(1 - s2)) * hss +
        (-2 * (aSeq s2 k).2 * √(1 - s2)) * hc2

lemma nsq_smul_ofReal (r : ℝ) (x : State m W) : nsq (((r : ℝ) : ℂ) • x) = r ^ 2 * nsq x := by
  unfold nsq; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_mul, Complex.normSq_ofReal, sq]

/-- `S`-weight after `k` rounds. -/
theorem weight_ampCircuit {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (B : Circuit m W) (S : Set (Idx m W)) (k : ℕ) :
    weight S ((ampCircuit B S k).run U) =
      Real.sin ((2 * k + 1) * Real.arcsin (√(weight S (B.run U)))) ^ 2 := by
  have h0 := weight_nonneg S (B.run U)
  have h1 := weight_run_le_one hU S B
  rw [← (aSeq_trig h0 h1 k).1, ampCircuit_run hU, weight_eq_nsq_proj]
  have : proj S ((((aSeq (weight S (B.run U)) k).1 : ℝ) : ℂ) • proj S (B.run U) +
      (((aSeq (weight S (B.run U)) k).2 : ℝ) : ℂ) • proj Sᶜ (B.run U)) =
      (((aSeq (weight S (B.run U)) k).1 : ℝ) : ℂ) • proj S (B.run U) := by
    funext i; simp only [proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_compl_iff]
    split_ifs <;> simp_all
  rw [this, mul_pow, Real.sq_sqrt h0, nsq_smul_ofReal, ← weight_eq_nsq_proj]

/-- The `S`-part after amplification is a real multiple of the original `S`-part. -/
theorem proj_ampCircuit {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (B : Circuit m W) (S : Set (Idx m W)) (k : ℕ) :
    proj S ((ampCircuit B S k).run U) =
      (((aSeq (weight S (B.run U)) k).1 : ℝ) : ℂ) • proj S (B.run U) := by
  rw [ampCircuit_run hU]
  funext i; simp only [proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_compl_iff]
  split_ifs <;> simp_all

end

end QCertBench.VTAAPORT
