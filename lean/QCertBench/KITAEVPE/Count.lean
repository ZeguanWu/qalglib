import QCertBench.KITAEVPE.Statement

/-!
# KITAEVPE: the rounds and what the program calls

* `card_group`: for `j < l` and `v < 2`, exactly `s` of the `2ls` rounds measure the power `j` in the
  variant `v` (the `s` repetitions).
* `cost`: claim `Cost`, counted from the program's instruction list.
* `cost_le`: `7 l ⌈K log(4l/ϵ)⌉ ≤ (21K + 14) l log(l/ϵ)` for `ϵ ≤ 1/2` (the `O(l log(l/ϵ))` bound).
-/

namespace QCertBench.KITAEVPE

open QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## The groups of rounds -/

lemma roundPow_lt {l s : ℕ} (k : Fin (2 * l * s)) : roundPow s k < l :=
  (roundPowFin l s k).isLt

/-- Round `k` has power `j` and variant `v` exactly when `⌊k/s⌋ = 2j + v`. -/
lemma group_iff (s k j v : ℕ) (hs : 0 < s) (hv : v < 2) :
    (roundPow s k = j ∧ roundVar s k = v) ↔ ((2 * j + v) * s ≤ k ∧ k < (2 * j + v + 1) * s) := by
  unfold roundPow roundVar
  rw [show 2 * s = s * 2 by ring, ← Nat.div_div_eq_div_mul]
  have h1 : (k / s / 2 = j ∧ k / s % 2 = v) ↔ k / s = 2 * j + v := by
    constructor
    · rintro ⟨h1, h2⟩
      have := Nat.div_add_mod (k / s) 2
      omega
    · intro h
      omega
  rw [h1]
  constructor
  · intro h
    refine ⟨(Nat.le_div_iff_mul_le hs).1 h.ge, ?_⟩
    exact (Nat.div_lt_iff_lt_mul hs).1 (by omega)
  · rintro ⟨h1, h2⟩
    have a := (Nat.le_div_iff_mul_le hs).2 h1
    have b := (Nat.div_lt_iff_lt_mul hs).2 h2
    omega

/-- The rounds of power `j` and variant `v`. -/
def group (l s j v : ℕ) : Finset (Fin (2 * l * s)) :=
  Finset.univ.filter fun k => roundPow s k = j ∧ roundVar s k = v

/-- **The `s` repetitions**: for `j < l` and `v < 2`, `s` rounds have power `j` and variant `v`. -/
lemma card_group (l s j v : ℕ) (hj : j < l) (hv : v < 2) : (group l s j v).card = s := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp [group]
  rw [← Finset.card_map Fin.valEmbedding]
  have : (group l s j v).map Fin.valEmbedding = Finset.Ico ((2 * j + v) * s) ((2 * j + v + 1) * s) := by
    ext n
    simp only [group, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (group_iff s k j v hs hv).1 hk
    · intro hn
      have hle : (2 * j + v + 1) * s ≤ 2 * l * s := by
        apply Nat.mul_le_mul_right
        omega
      exact ⟨⟨n, by omega⟩, (group_iff s n j v hs hv).2 hn, rfl⟩
  rw [this, Nat.card_Ico]
  ring_nf
  omega

/-- `ls` of the `2ls` rounds have variant `1`. -/
lemma card_var_one (l s : ℕ) :
    (Finset.univ.filter fun k : Fin (2 * l * s) => roundVar s k = 1).card = l * s := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin (2 * l * s) => roundPow s k)
    (t := Finset.range l) fun k _ => Finset.mem_range.2 (roundPow_lt k)]
  have : ∀ j ∈ Finset.range l,
      ((Finset.univ.filter fun k : Fin (2 * l * s) => roundVar s k = 1).filter
        fun k : Fin (2 * l * s) => roundPow s k = j).card = s := by
    intro j hj
    rw [Finset.filter_filter]
    have hg : (Finset.univ.filter fun k : Fin (2 * l * s) => roundVar s k = 1 ∧ roundPow s k = j) =
        group l s j 1 := by
      ext k
      simp [group, and_comm]
    rw [hg]
    exact card_group l s j 1 (Finset.mem_range.1 hj) (by norm_num)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ## The counts of a round and of the program -/

lemma calls_round (l q s : ℕ) (k : Fin (2 * l * s)) :
    Circuit.count (fun _ s => Sum.elim (fun _ => false)
      (fun b : Σ i : Unit, BoxSym (devSize l q i) (devAccess i) _ =>
        decide (b.1 = () ∧ b.2.call = Call.fwd)) s) (roundProgram l q s k) = 1 := by
  unfold roundProgram Circuit.count
  split_ifs <;> simp [BoxSym.call]

lemma queries_round (l q s : ℕ) (k : Fin (2 * l * s)) :
    Circuit.count (fun _ s => s.isRight) (roundProgram l q s k) = 1 := by
  unfold roundProgram Circuit.count
  split_ifs <;> simp [List.countP_cons]

lemma gates_round (l q s : ℕ) (k : Fin (2 * l * s)) :
    Circuit.count (fun _ g => g.isLeft) (roundProgram l q s k) = 2 + if roundVar s k = 1 then 1 else 0 := by
  unfold roundProgram Circuit.count
  split_ifs <;> simp [List.countP_cons]

lemma length_round (l q s : ℕ) (k : Fin (2 * l * s)) :
    (roundProgram l q s k).length = 3 + if roundVar s k = 1 then 1 else 0 := by
  unfold roundProgram
  split_ifs <;> simp

lemma sum_ite_var (l s : ℕ) :
    ∑ k : Fin (2 * l * s), (if roundVar s k = 1 then 1 else 0 : ℕ) = l * s := by
  rw [Finset.sum_boole, card_var_one]
  rfl

lemma count_program (l q s : ℕ)
    (p : ∀ k, QSym Unit (devSize l q) devAccess k → Bool) :
    Circuit.count p (kitaevProgram l q s) = ∑ k, Circuit.count p (roundProgram l q s k) := by
  rw [kitaevProgram, Circuit.count, List.countP_flatMap, ← Fin.sum_univ_def]
  rfl

/-- **Claim `Cost`.** -/
theorem cost : Cost := by
  intro l q s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Program.calls, count_program, Finset.sum_congr rfl fun k _ => calls_round l q s k]
    simp
  · rw [Program.queries, count_program, Finset.sum_congr rfl fun k _ => queries_round l q s k]
    simp
  · rw [count_program, Finset.sum_congr rfl fun k _ => gates_round l q s k, Finset.sum_add_distrib,
      sum_ite_var]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · rw [Circuit.size, kitaevProgram, List.length_flatMap]
    simp only [length_round]
    rw [← Fin.sum_univ_def, Finset.sum_add_distrib, sum_ite_var]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · intro i hi hleft
    rw [kitaevProgram, List.mem_flatMap] at hi
    obtain ⟨k, _, hk⟩ := hi
    unfold roundProgram at hk
    split_ifs at hk <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk <;>
      rcases hk with ((rfl | rfl) | rfl) | rfl <;> first | rfl | simp at hleft

/-! ## The bound `O(l log(l/ϵ))` -/

lemma log_ge_half {l : ℕ} {ε : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log 2 ≤ Real.log (l / ε) := by
  apply Real.log_le_log (by norm_num)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [le_div_iff₀ hε]
  linarith

/-- `7 l ⌈K log(4l/ϵ)⌉ ≤ (21K + 14) l log(l/ϵ)` for `K ≥ 0`, `l ≥ 1` and `0 < ϵ ≤ 1/2`. -/
lemma cost_le (K : ℝ) (hK : 0 ≤ K) {l : ℕ} {ε : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (7 * l * reps K l ε : ℝ) ≤ (21 * K + 14) * l * Real.log (l / ε) := by
  have hL := log_ge_half hl hε hε2
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hlog4 : Real.log (4 * l / ε) = Real.log 4 + Real.log (l / ε) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hpos : 0 ≤ K * Real.log (4 * l / ε) := by
    apply mul_nonneg hK
    rw [hlog4, h4]
    linarith
  have hs : (reps K l ε : ℝ) ≤ K * Real.log (4 * l / ε) + 1 :=
    (Nat.ceil_lt_add_one hpos).le
  have hs' : (reps K l ε : ℝ) ≤ (3 * K + 2) * Real.log (l / ε) := by
    rw [hlog4, h4] at hs
    nlinarith
  calc (7 * l * reps K l ε : ℝ) = 7 * l * (reps K l ε : ℝ) := by norm_cast
    _ ≤ 7 * l * ((3 * K + 2) * Real.log (l / ε)) := by gcongr
    _ = (21 * K + 14) * l * Real.log (l / ε) := by ring

end

end QCertBench.KITAEVPE
