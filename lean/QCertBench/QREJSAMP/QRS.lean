import QCertBench.QREJSAMP.Upper

/-!
# QREJSAMP: Lemma 3, part 2: the algorithm `A_QRS` and its final state

ORR13 (arXiv:1103.2774v4) §4.2, "Quantum rejection sampling algorithm `A_QRS(O, π, σ)`" (p. 9):
prepare `U_ε|0̄⟩|0̄⟩|0⟩`, apply `S_QRS(ref_{|π^ξ⟩|0⟩}, ε, t) = (ref_{Ψε} · ref_{Id⊗In⊗|1⟩⟨1|})^t`, then
measure the coin. In the query model of `Defs.lean` this is `qrsAlg`, with `2t + 1` queries in the
order `O, O†, O, …, O†, O`:

* `U₀ = I`; after the first `O`: `R_ε† Z R_ε` (or `(−1)^t R_ε` if `t = 0`);
* after each `O†`: `I − 2|0̄00⟩⟨0̄00|`; after each later `O`: `R_ε† Z R_ε`, and `(−1)^t R_ε` after the
  last one.

Each round `O† ⊗ I`, `I − 2|0̄00⟩⟨0̄00|`, `O ⊗ I` between `R_ε†` and `R_ε` is ORR13's
`ref_{Ψε} = (Id ⊗ R_ε) ref_{|π^ξ⟩|0⟩} (Id ⊗ R_ε)†` with (16) (`round_eq`), so (`qrs_run`) the final
state is `(−1)^t (R_Ψ R_K)^t |Ψ⟩ = (−R_Ψ R_K)^t |Ψ⟩`, item ROT2's iterate. The factor `(−1)^t` is the
sign correction of `ITEM.md` R11 (issue QREJSAMP-1).
-/

namespace QCertBench.QREJSAMP

open Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {d n : ℕ} [NeZero d] [NeZero n]

/-- `|0̄, 0̄, 0⟩`. -/
def e000 (d n : ℕ) [NeZero d] [NeZero n] : C2 d n :=
  EuclideanSpace.single (((0 : Fin d), (0 : Fin n)), (0 : Fin 2)) 1

theorem norm_e000 : ‖e000 d n‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 _

theorem hcs_neg {co si : Fin n → ℝ} (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) :
    ∀ k, co k ^ 2 + (fun k => -si k) k ^ 2 = 1 := fun k => by
  simp only [neg_sq]
  exact hcs k

/-- `R_ε` (as `Id ⊗ R_ε`). -/
def rotU (d : ℕ) (co si : Fin n → ℝ) (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) :
    unitary (C2 d n →L[ℂ] C2 d n) :=
  unitaryOfIsometry (coinRot co si) (norm_coinRot hcs)

/-- `R_ε†`. -/
def rotInvU (d : ℕ) (co si : Fin n → ℝ) (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) :
    unitary (C2 d n →L[ℂ] C2 d n) :=
  unitaryOfIsometry (coinRot co fun k => -si k) (norm_coinRot (hcs_neg hcs))

/-- `Id ⊗ In ⊗ Z`, ROT2's `reflSub K`. -/
def zU (d n : ℕ) : unitary (C2 d n →L[ℂ] C2 d n) :=
  unitaryOfIsometry (ROT2.reflSub goodSub) norm_reflSub_goodSub

/-- `I − 2|0̄00⟩⟨0̄00|`. -/
def refl0U (d n : ℕ) [NeZero d] [NeZero n] : unitary (C2 d n →L[ℂ] C2 d n) :=
  unitaryOfIsometry (ROT2.reflState (𝕜 := ℂ) (e000 d n)) (norm_reflState norm_e000)

/-- `R_ε† Z R_ε`. -/
def midU (d : ℕ) (co si : Fin n → ℝ) (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) :
    unitary (C2 d n →L[ℂ] C2 d n) :=
  rotInvU d co si hcs * zU d n * rotU d co si hcs

/-- `(−1)^t R_ε`. -/
def lastU (d : ℕ) (co si : Fin n → ℝ) (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) (t : ℕ) :
    unitary (C2 d n →L[ℂ] C2 d n) :=
  unitaryOfIsometry (((-1 : ℂ) ^ t) • coinRot co si) fun x => by
    rw [ContinuousLinearMap.smul_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_coinRot hcs]

/-- The `i`-th known unitary of `A_QRS` with `t` rounds. -/
def qrsU (d n : ℕ) [NeZero d] [NeZero n] (co si : Fin n → ℝ)
    (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) (t i : ℕ) : unitary (C2 d n →L[ℂ] C2 d n) :=
  if i = 0 then 1 else if i % 2 = 0 then refl0U d n else if i < 2 * t + 1 then midU d co si hcs
    else lastU d co si hcs t

/-- **`A_QRS`** with `t` rounds of amplitude amplification and the sign correction: `2t + 1` queries
`O, O†, O, …, O`; the coin is the workspace, starting in `|0⟩`; the standard state is `|1⟩`. -/
def qrsAlg (d n : ℕ) [NeZero d] [NeZero n] (co si : Fin n → ℝ)
    (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) (t : ℕ) : Algorithm d n where
  W := Fin 2
  w₀ := 0
  std := EuclideanSpace.single 1 1
  T := 2 * t + 1
  dag := fun i => decide (i.val % 2 = 1)
  U := fun i => qrsU d n co si hcs t i.val

section Psi

variable (O : unitary (H d n →L[ℂ] H d n)) (co si : Fin n → ℝ)

/-- `|Ψ⟩ = (Id ⊗ R_ε)(O ⊗ I₂)|0̄00⟩` (ORR13 (13)). -/
def psiQ : C2 d n :=
  coinRot co si (liftOp (Fin 2) (O : H d n →L[ℂ] H d n) (e000 d n))

/-- `(R_Ψ R_K)^j |Ψ⟩`. -/
def xQ (j : ℕ) : C2 d n :=
  (((ROT2.reflState (𝕜 := ℂ) (psiQ O co si) * ROT2.reflSub (goodSub (d := d) (n := n))) ^ j :
    C2 d n →L[ℂ] C2 d n)) (psiQ O co si)

theorem xQ_succ (j : ℕ) :
    xQ O co si (j + 1) =
      ROT2.reflState (𝕜 := ℂ) (psiQ O co si) (ROT2.reflSub goodSub (xQ O co si j)) := by
  rw [xQ, pow_succ']
  rfl

theorem xQ_zero : xQ O co si 0 = psiQ O co si := by
  simp [xQ]

/-- One round: `R_ε (O ⊗ I) R_{|0̄00⟩} (O† ⊗ I) R_ε† = R_Ψ`. -/
theorem round_eq (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) (x : C2 d n) :
    coinRot co si (liftOp (Fin 2) (O : H d n →L[ℂ] H d n) (ROT2.reflState (𝕜 := ℂ) (e000 d n)
      (liftOp (Fin 2) (ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n))
        (coinRot co (fun k => -si k) x)))) =
      ROT2.reflState (𝕜 := ℂ) (psiQ O co si) x := by
  have hU : ∀ x, ‖(coinRot co si ∘L liftOp (Fin 2) (O : H d n →L[ℂ] H d n)) x‖ = ‖x‖ :=
    fun x => by
      rw [ContinuousLinearMap.comp_apply, norm_coinRot hcs, norm_liftOp_unitary]
  have hOO : (O : H d n →L[ℂ] H d n) * ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n) = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.coe_mul_star_self O
  have hUU : ∀ x, (coinRot co si ∘L liftOp (Fin 2) (O : H d n →L[ℂ] H d n))
      ((liftOp (Fin 2) (ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n)) ∘L
        coinRot co fun k => -si k) x) = x := fun x => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← liftOp_mul, hOO, liftOp_one, coinRot_coinRot_neg hcs]
  exact reflState_conj _ _ hU hUU (e000 d n) x

end Psi

section Run

variable {co si : Fin n → ℝ} (hcs : ∀ k, co k ^ 2 + si k ^ 2 = 1) {t : ℕ}
  (O : unitary (H d n →L[ℂ] H d n))

theorem qrs_stateAt_zero :
    (qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) 0 = e000 d n := by
  change (qrsU d n co si hcs t 0 : C2 d n →L[ℂ] C2 d n) (e000 d n) = e000 d n
  rw [qrsU, if_pos rfl]
  rfl

theorem qrs_stateAt_succ (k : ℕ) (h : k < 2 * t + 1) :
    (qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) (k + 1) =
      (qrsU d n co si hcs t (k + 1) : C2 d n →L[ℂ] C2 d n)
        (liftOp (Fin 2) (if decide (k % 2 = 1) = true then
            ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n) else (O : H d n →L[ℂ] H d n))
          ((qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) k)) :=
  Algorithm.stateAt_succ (qrsAlg d n co si hcs t) _ h

theorem qrsU_even (j : ℕ) (x : C2 d n) :
    (qrsU d n co si hcs t (2 * j + 2) : C2 d n →L[ℂ] C2 d n) x =
      ROT2.reflState (𝕜 := ℂ) (e000 d n) x := by
  rw [qrsU, if_neg (by omega), if_pos (by omega)]
  rfl

theorem qrsU_odd_mid (j : ℕ) (hj : 2 * j + 1 < 2 * t + 1) (x : C2 d n) :
    (qrsU d n co si hcs t (2 * j + 1) : C2 d n →L[ℂ] C2 d n) x =
      coinRot co (fun k => -si k) (ROT2.reflSub goodSub (coinRot co si x)) := by
  rw [qrsU, if_neg (by omega), if_neg (by omega), if_pos hj]
  rfl

theorem qrsU_odd_last (j : ℕ) (hj : ¬ 2 * j + 1 < 2 * t + 1) (x : C2 d n) :
    (qrsU d n co si hcs t (2 * j + 1) : C2 d n →L[ℂ] C2 d n) x =
      ((-1 : ℂ) ^ t) • coinRot co si x := by
  rw [qrsU, if_neg (by omega), if_neg (by omega), if_neg hj]
  rfl

omit hcs in
theorem if_even {α : Type*} (j : ℕ) (a b : α) :
    (if decide (2 * j % 2 = 1) = true then a else b) = b := by
  rw [if_neg]
  simp only [decide_eq_true_eq]
  omega

omit hcs in
theorem if_odd {α : Type*} (j : ℕ) (a b : α) :
    (if decide ((2 * j + 1) % 2 = 1) = true then a else b) = a := by
  rw [if_pos]
  simp only [decide_eq_true_eq]
  omega

/-- The states after an odd number of steps. -/
theorem qrs_stateAt (j : ℕ) (hj : j ≤ t) :
    (qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) (2 * j + 1) =
      if j < t then coinRot co (fun k => -si k) (ROT2.reflSub goodSub (xQ O co si j))
      else ((-1 : ℂ) ^ t) • xQ O co si j := by
  induction j with
  | zero =>
    rw [show 2 * 0 + 1 = 0 + 1 by ring, qrs_stateAt_succ hcs O 0 (by omega),
      qrs_stateAt_zero hcs O, show (0 : ℕ) = 2 * 0 by ring, if_even, xQ_zero]
    split_ifs with ht
    · rw [qrsU_odd_mid hcs 0 (by omega)]
      rfl
    · rw [qrsU_odd_last hcs 0 (by omega)]
      rfl
  | succ j ih =>
    have hjt : j < t := by omega
    have ih' := ih (by omega)
    rw [if_pos hjt] at ih'
    have e2 : (qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) (2 * j + 2) =
        ROT2.reflState (𝕜 := ℂ) (e000 d n) (liftOp (Fin 2)
          (ContinuousLinearMap.adjoint (O : H d n →L[ℂ] H d n))
          (coinRot co (fun k => -si k) (ROT2.reflSub goodSub (xQ O co si j)))) := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, qrs_stateAt_succ hcs O _ (by omega), ih',
        if_odd, show 2 * j + 1 + 1 = 2 * j + 2 by ring, qrsU_even hcs]
    rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, qrs_stateAt_succ hcs O _ (by omega), e2,
      show 2 * j + 2 = 2 * (j + 1) by ring, if_even]
    split_ifs with ht
    · rw [qrsU_odd_mid hcs (j + 1) (by omega), round_eq O co si hcs, xQ_succ]
    · rw [qrsU_odd_last hcs (j + 1) (by omega), round_eq O co si hcs, xQ_succ]

omit [NeZero d] [NeZero n] in
/-- `(−M)^t x = (−1)^t M^t x`. -/
theorem neg_pow_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →L[ℂ] E) (t : ℕ) (x : E) : ((-M) ^ t) x = ((-1 : ℂ) ^ t) • ((M ^ t) x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_succ (-M) t, ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.neg_apply, map_neg,
      pow_succ M t, ContinuousLinearMap.mul_apply, pow_succ (-1 : ℂ) t, mul_smul, neg_one_smul]

/-- **The final state of `A_QRS`** is ROT2's iterate `Q^t|Ψ⟩`, `Q = −R_Ψ R_K`. -/
theorem qrs_run :
    (qrsAlg d n co si hcs t).run (O : H d n →L[ℂ] H d n) =
      (ROT2.iter goodSub (psiQ O co si) ^ t) (psiQ O co si) := by
  rw [Algorithm.run]
  change (qrsAlg d n co si hcs t).stateAt (O : H d n →L[ℂ] H d n) (2 * t + 1) = _
  rw [qrs_stateAt hcs O t le_rfl, if_neg (lt_irrefl t), ROT2.iter, neg_pow_apply]
  rfl

end Run

end

end QCertBench.QREJSAMP
