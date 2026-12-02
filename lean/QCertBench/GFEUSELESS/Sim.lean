import QCertBench.GFEUSELESS.Model

/-!
# GFEUSELESS: the coin-flip algorithm

GFE09 p. 2: "This string is fed into the same classical postprocessing algorithm as before. If the
random string causes the classical part of the computation to output a result after `t` time
steps, check whether it solves the problem F. … If the result is valid, output it and abort.
Otherwise repeat the procedure with another random string. The probability of not having obtained
a valid outcome after `k` trials is bounded above by `(1 - 2^{-δ-1})^k`."

* `cprob_trial`: one trial succeeds with the probability `p` that the classical tree outputs an
  accepted `y` within the `r` steps; otherwise the algorithm goes on with `next`.
* `cprob_coinSim`: `k` trials succeed with probability `1 - (1 - p)^k`, where `p` is the
  probability that the computer with fair coins in place of the measurements outputs a certified
  solution within `t` steps.
* `time_coinSim`: every run of `k` trials takes at most `k (t + C)` steps.
-/

namespace QCertBench.GFEUSELESS

noncomputable section

universe u

variable {Y : Type u}

namespace Ctrl

lemma cprob_congr (A : Ctrl 0 Y) {E E' : Y → ℕ → Prop} (h : ∀ y T, E y T ↔ E' y T) :
    A.cprob E = A.cprob E' := by
  rw [show E = E' from funext fun y => funext fun T => propext (h y T)]

lemma cprob_nonneg (A : Ctrl 0 Y) : ∀ E : Y → ℕ → Prop, 0 ≤ A.cprob E := by
  induction A with
  | done c y =>
    intro E
    simp only [cprob]
    split_ifs <;> norm_num
  | flip c k ih =>
    intro E
    simp only [cprob]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (by norm_num) (ih b _)
  | meas c q u k ih => exact q.elim0

lemma cprob_le_one (A : Ctrl 0 Y) : ∀ E : Y → ℕ → Prop, A.cprob E ≤ 1 := by
  induction A with
  | done c y =>
    intro E
    simp only [cprob]
    split_ifs <;> norm_num
  | flip c k ih =>
    intro E
    simp only [cprob, Fin.sum_univ_two]
    linarith [ih 0 (fun y T => E y (c + 1 + T)), ih 1 (fun y T => E y (c + 1 + T))]
  | meas c q u k ih => exact q.elim0

lemma cprob_false (A : Ctrl 0 Y) : A.cprob (fun _ _ => False) = 0 := by
  induction A with
  | done c y => simp [cprob]
  | flip c k ih => simp [cprob, ih]
  | meas c q u k ih => exact q.elim0

lemma cprob_delay (a : ℕ) (A : Ctrl 0 Y) (E : Y → ℕ → Prop) :
    (A.delay a).cprob E = A.cprob (fun y T => E y (a + T)) := by
  cases A with
  | done c y => rfl
  | flip c k =>
    simp only [delay, cprob]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact cprob_congr _ fun y T => by rw [show a + c + 1 + T = a + (c + 1 + T) by omega]
  | meas c q u k => exact q.elim0

lemma time_delay (a : ℕ) (A : Ctrl 0 Y) : (A.delay a).time = a + A.time := by
  cases A with
  | done c y => rfl
  | flip c k =>
    simp only [delay, time]
    omega
  | meas c q u k => exact q.elim0

end Ctrl

lemma cprob_delay_outputs (V : Verifier Y) (a : ℕ) (A : Ctrl 0 (Option Y)) :
    (A.delay a).cprob (outputsSolution V) = A.cprob (outputsSolution V) := by
  rw [Ctrl.cprob_delay]
  rfl

/-- **One trial**: it succeeds exactly when the classical tree outputs an accepted `y` within the
`r` steps; otherwise the algorithm goes on with `next`. -/
theorem cprob_trial (V : Verifier Y) (next : Ctrl 0 (Option Y)) (A : Ctrl 0 Y) :
    ∀ r : ℕ, (trial V next A r).cprob (outputsSolution V) =
      A.cprob (solvedWithin V r) +
        (1 - A.cprob (solvedWithin V r)) * next.cprob (outputsSolution V) := by
  induction A with
  | done c y =>
    intro r
    by_cases hc : c ≤ r
    · by_cases ha : V.accept y = true
      · simp [trial, hc, ha, Ctrl.cprob, outputsSolution, solvedWithin]
      · simp only [trial, ite_eq_left hc, ha, Bool.false_eq_true, ite_false, cprob_delay_outputs,
          Ctrl.cprob, solvedWithin, false_and]
        ring
    · simp only [trial, cprob_delay_outputs, Ctrl.cprob, solvedWithin, hc, and_false, ite_false]
      ring
  | flip c k ih =>
    intro r
    by_cases hc : c + 1 ≤ r
    · have hs : ∀ b, (k b).cprob (fun y T => solvedWithin V r y (c + 1 + T)) =
          (k b).cprob (solvedWithin V (r - (c + 1))) := fun b =>
        Ctrl.cprob_congr _ fun y T => by
          simp only [solvedWithin]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, by omega⟩
      have hG : (fun (o : Option Y) (T : ℕ) => outputsSolution V o (c + 1 + T)) =
          outputsSolution V := rfl
      simp only [trial, ite_eq_left hc, Ctrl.cprob, hG, hs, ih, Fin.sum_univ_two]
      ring
    · have hs : ∀ b, (k b).cprob (fun y T => solvedWithin V r y (c + 1 + T)) = 0 := fun b => by
        rw [Ctrl.cprob_congr _ (E' := fun _ _ => False) fun y T => by
          simp only [solvedWithin, iff_false, not_and]
          intro _
          omega, Ctrl.cprob_false]
      simp only [trial, ite_eq_right hc, cprob_delay_outputs, Ctrl.cprob, hs, Fin.sum_univ_two]
      ring
  | meas c q u k ih => exact q.elim0

/-- **`k` trials** succeed with probability `1 - (1 - p)^k`. -/
theorem cprob_coinSim (V : Verifier Y) (t : ℕ) {n : ℕ} (S : Ctrl n Y) (k : ℕ) :
    (coinSim V t S k).cprob (outputsSolution V) =
      1 - (1 - S.coins.cprob (solvedWithin V t)) ^ k := by
  induction k with
  | zero => simp [coinSim, Ctrl.cprob, outputsSolution]
  | succ k ih =>
    rw [coinSim, cprob_trial, ih, pow_succ]
    ring

/-- **One trial** takes at most `r + C` steps before `next`. -/
theorem time_trial (V : Verifier Y) {C : ℕ} (hC : ∀ y, V.cost y ≤ C) (next : Ctrl 0 (Option Y))
    (A : Ctrl 0 Y) : ∀ r : ℕ, (trial V next A r).time ≤ r + C + next.time := by
  induction A with
  | done c y =>
    intro r
    have hy := hC y
    simp only [trial]
    split_ifs with h1 h2
    · simp only [Ctrl.time]
      omega
    · rw [Ctrl.time_delay]
      omega
    · rw [Ctrl.time_delay]
      omega
  | flip c k ih =>
    intro r
    simp only [trial]
    split_ifs with h1
    · simp only [Ctrl.time]
      have hm := max_le (ih 0 (r - (c + 1))) (ih 1 (r - (c + 1)))
      omega
    · rw [Ctrl.time_delay]
      omega
  | meas c q u k ih => exact q.elim0

/-- **The time of `k` trials**: at most `k (t + C)` steps on every run. -/
theorem time_coinSim (V : Verifier Y) (t : ℕ) {C : ℕ} (hC : ∀ y, V.cost y ≤ C) {n : ℕ}
    (S : Ctrl n Y) (k : ℕ) : (coinSim V t S k).time ≤ k * (t + C) := by
  induction k with
  | zero => simp [coinSim, Ctrl.time]
  | succ k ih =>
    rw [coinSim, add_one_mul]
    have h := time_trial V hC (coinSim V t S k) S.coins t
    generalize k * (t + C) = X at ih ⊢
    omega

end

end QCertBench.GFEUSELESS
