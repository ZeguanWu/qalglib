import QCertBench.BACKTRACK.Detect
import QCertBench.BACKTRACK.Repeat

/-!
# BACKTRACK: the main theorem

`statement : Statement`, with `β = 1/16`, `γ = 32`, `C = 2048`.

* The rounds' claims: `accept_pos` (at least `1/2`, every precision) and `accept_neg` with
  `2^s ≥ 16√(Tn)`: `(2π/2^s)² n|V| ≤ π²/64`, and `π²/64 + 1/16 ≤ 1/4` since `π < 3.15`.
* Step 2: Hoeffding's bound (`prob_frac_le`) with margin `1/8` around the threshold `3/8`:
  `exp(−2K/64) ≤ δ` for `K ≥ 32 log(1/δ)`.
* The count: `2^s < 32√(Tn)` and `K < 32 log(1/δ) + 1`.
-/

namespace QCertBench.BACKTRACK

open scoped Classical
open QCertBench.CIRCUIT QCertBench.Query MeasureTheory ProbabilityTheory

universe u

set_option linter.unusedSectionVars false

noncomputable section

/-! ## The precision -/

section Constants

variable {T n : ℕ}

lemma one_le_Tn (hT : 1 ≤ T) (hn : 1 ≤ n) : (1 : ℝ) ≤ T * n := by
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma bits_arg (hT : 1 ≤ T) (hn : 1 ≤ n) :
    Real.sqrt (T * n) / (1 / 16) = 16 * Real.sqrt (T * n) ∧ 16 ≤ 16 * Real.sqrt (T * n) := by
  refine ⟨by field_simp, ?_⟩
  have := Real.one_le_sqrt.2 (one_le_Tn hT hn)
  linarith

/-- `2^s ≥ 16√(Tn)` at precision `β/√(Tn)`, `β = 1/16`. -/
lemma bits_pow_ge (hT : 1 ≤ T) (hn : 1 ≤ n) :
    16 * Real.sqrt (T * n) ≤ (2 : ℝ) ^ precisionBits (1 / 16) T n := by
  obtain ⟨harg, h16⟩ := bits_arg hT hn
  have hx : 0 < Real.sqrt (T * n) / (1 / 16) := by rw [harg]; linarith
  have h1 := Nat.le_ceil (Real.logb 2 (Real.sqrt (T * n) / (1 / 16)))
  have h2 : Real.sqrt (T * n) / (1 / 16) = 2 ^ Real.logb 2 (Real.sqrt (T * n) / (1 / 16)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
  rw [← harg, h2, precisionBits, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1

/-- `2^s < 32√(Tn)` at precision `β/√(Tn)`, `β = 1/16`. -/
lemma bits_pow_lt (hT : 1 ≤ T) (hn : 1 ≤ n) :
    (2 : ℝ) ^ precisionBits (1 / 16) T n < 32 * Real.sqrt (T * n) := by
  obtain ⟨harg, h16⟩ := bits_arg hT hn
  have hx : 0 < Real.sqrt (T * n) / (1 / 16) := by rw [harg]; linarith
  have hl0 : 0 ≤ Real.logb 2 (Real.sqrt (T * n) / (1 / 16)) :=
    Real.logb_nonneg (by norm_num) (by rw [harg]; linarith)
  have h1 := Nat.ceil_lt_add_one hl0
  rw [precisionBits, ← Real.rpow_natCast]
  calc (2 : ℝ) ^ (⌈Real.logb 2 (Real.sqrt (T * n) / (1 / 16))⌉₊ : ℝ)
      < 2 ^ (Real.logb 2 (Real.sqrt (T * n) / (1 / 16)) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    _ = 2 * (Real.sqrt (T * n) / (1 / 16)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
          Real.rpow_one, mul_comm]
    _ = 32 * Real.sqrt (T * n) := by rw [harg]; ring

end Constants

/-! ## The rounds -/

section Rounds

variable {δ : ℝ}

lemma log_inv_pos (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < Real.log (1 / δ) := by
  apply Real.log_pos
  rw [lt_div_iff₀ hδ0]
  linarith

lemma rounds_ge (hδ0 : 0 < δ) (hδ1 : δ < 1) : 32 * Real.log (1 / δ) ≤ rounds 32 δ :=
  Nat.le_ceil _

lemma rounds_lt (hδ0 : 0 < δ) (hδ1 : δ < 1) : (rounds 32 δ : ℝ) < 32 * Real.log (1 / δ) + 1 :=
  Nat.ceil_lt_add_one (by have := log_inv_pos hδ0 hδ1; positivity)

lemma rounds_pos (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < rounds 32 δ :=
  Nat.ceil_pos.2 (by have := log_inv_pos hδ0 hδ1; positivity)

/-- `exp(−2K(1/8)²) ≤ δ`. -/
lemma exp_le_delta (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp (-2 * (rounds 32 δ : ℕ) * (1 / 8 : ℝ) ^ 2) ≤ δ := by
  have hK := rounds_ge hδ0 hδ1
  have hlog : Real.log (1 / δ) = - Real.log δ := by rw [one_div, Real.log_inv]
  calc Real.exp (-2 * (rounds 32 δ : ℕ) * (1 / 8 : ℝ) ^ 2)
      ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.2
        rw [hlog] at hK
        nlinarith
    _ = δ := Real.exp_log hδ0

end Rounds

/-! ## The claims -/

/-- The negative round claim at precision `β/√(Tn)`, `β = 1/16`. -/
lemma accept_neg_bits {V : Type u} [Fintype V] {root : V} {parent : V → V} {depth : V → ℕ}
    (ht : IsRootedTree root parent depth) {n T : ℕ} (hn : 1 ≤ n) (hT : Fintype.card V ≤ T)
    {q : ℕ} {enc : V ↪ Qubits q} {UA UB : Op q} (hA : IsReflBox (reflA root parent depth n ∅) enc UA)
    (hB : IsReflBox (reflB root parent depth n ∅) enc UB) :
    roundProb (precisionBits (1 / 16) T n) q enc root UA UB 0 ≤ 1 / 4 := by
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨root⟩
  have hT1 : 1 ≤ T := hV.trans hT
  have h := accept_neg ht hn hA hB (precisionBits (1 / 16) T n)
  set P := (2 : ℝ) ^ precisionBits (1 / 16) T n with hP
  have hPge := bits_pow_ge hT1 hn
  rw [← hP] at hPge
  have hTn := one_le_Tn hT1 hn
  have hsq : Real.sqrt (T * n) ^ 2 = T * n := Real.sq_sqrt (by linarith)
  have hPpos : 0 < P := by positivity
  have hnV : (n : ℝ) * Fintype.card V ≤ T * n := by
    have : (Fintype.card V : ℝ) ≤ T := by exact_mod_cast hT
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hP2 : 256 * (T * n) ≤ P ^ 2 := by
    have hs0 : 0 ≤ Real.sqrt (T * n) := Real.sqrt_nonneg _
    nlinarith
  have hsmall : (2 * Real.pi / P) ^ 2 * (n * Fintype.card V) ≤ Real.pi ^ 2 / 64 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpi := Real.pi_pos
    have : (2 * Real.pi) ^ 2 * (n * Fintype.card V) ≤ (2 * Real.pi) ^ 2 * (T * n) :=
      mul_le_mul_of_nonneg_left hnV (by positivity)
    nlinarith
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  nlinarith

/-- **The rounds' claims**, `β = 1/16`. -/
theorem roundClaims : RoundClaims.{u} (1 / 16) := by
  intro n T hn V _ root parent depth ht hd hT q enc M UA UB hr hA hB
  refine ⟨fun hM s => accept_pos ht hn hd hM hr hA hB s, fun hM => ?_⟩
  subst hM
  exact accept_neg_bits ht hn hT hA hB

/-- **`Mon18` Lemma 6**, `β = 1/16`, `γ = 32`, `C = 2048`. -/
theorem lemma6 : Lemma6.{u} (1 / 16) 32 2048 := by
  intro n T δ hn hδ0 hδ1 V _ root parent depth ht hd hT q enc
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨root⟩
  have hT1 : 1 ≤ T := hV.trans hT
  set s := precisionBits (1 / 16) T n with hs
  set K := rounds 32 δ with hKdef
  have hL := log_inv_pos hδ0 hδ1
  have hKlt := rounds_lt hδ0 hδ1
  have hPlt := bits_pow_lt hT1 hn
  have hsqrt0 : 0 ≤ Real.sqrt (T * n) := Real.sqrt_nonneg _
  have hcount : ((K * (2 ^ s - 1) : ℕ) : ℝ) ≤ (32 * Real.log (1 / δ) + 1) * (32 * Real.sqrt (T * n)) := by
    have h1 : ((2 ^ s - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]
      exact_mod_cast Nat.sub_le _ _
    rw [Nat.cast_mul]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc (K : ℝ) * ((2 ^ s - 1 : ℕ) : ℝ) ≤ K * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ (32 * Real.log (1 / δ) + 1) * (32 * Real.sqrt (T * n)) :=
          mul_le_mul hKlt.le hPlt.le (by positivity) (by positivity)
  refine ⟨calls_A, calls_B, queries_round, ?_, fun hδ2 => ?_, ?_⟩
  · refine hcount.trans ?_
    nlinarith
  · have hlog2 : Real.log 2 ≤ Real.log (1 / δ) := by
      apply Real.log_le_log (by norm_num)
      rw [le_div_iff₀ hδ0]
      linarith
    have hl2 := Real.log_two_gt_d9
    refine hcount.trans ?_
    nlinarith
  · intro M UA UB hr hA hB Ω _ P _ Y hY hind hlaw
    have hK0 : 0 < K := rounds_pos hδ0 hδ1
    have hexp := exp_le_delta hδ0 hδ1
    have hm0 : ∀ i, MeasurableSet {ω | Y i ω = 0} := fun i => (hY i) (measurableSet_singleton 0)
    constructor
    · intro hM
      have hacc := accept_pos ht hn hd hM hr hA hB s
      have hfail : ∀ i, P.real {ω | Y i ω ∈ {y : Qubits s | y ≠ 0}} ≤ 1 / 2 := by
        intro i
        have hc : {ω | Y i ω ∈ {y : Qubits s | y ≠ 0}} = {ω | Y i ω = 0}ᶜ := by
          ext ω; simp
        rw [hc, probReal_compl_eq_one_sub (hm0 i), hlaw]
        linarith
      have hH := prob_frac_le P hK0 Y (S := {y : Qubits s | y ≠ 0})
        (measurableSet_singleton 0).compl hY hind (p := 1 / 2) (a := 5 / 8) (by norm_num) hfail
      refine le_trans (measureReal_mono ?_) (hH.trans ?_)
      · intro ω hω
        simp only [Set.mem_setOf_eq, ne_eq] at hω ⊢
        unfold answersMarked at hω
        dsimp only at hω
        have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
          (fun i => Y i ω = 0)
        rw [Finset.card_univ, Fintype.card_fin] at hcard
        have h8 : 5 * K ≤ 8 * (Finset.univ.filter fun i => ¬ Y i ω = 0).card := by omega
        have h8' : ((5 * K : ℕ) : ℝ) ≤
            ((8 * (Finset.univ.filter fun i => ¬ Y i ω = 0).card : ℕ) : ℝ) := by
          exact_mod_cast h8
        push_cast at h8'
        linarith
      · calc Real.exp (-2 * (K : ℝ) * (5 / 8 - 1 / 2) ^ 2) = Real.exp (-2 * (K : ℝ) * (1 / 8) ^ 2) := by
              norm_num
          _ ≤ δ := hexp
    · intro hM
      subst hM
      have hrej := accept_neg_bits ht hn hT hA hB
      have hfail : ∀ i, P.real {ω | Y i ω ∈ ({0} : Set (Qubits s))} ≤ 1 / 4 := by
        intro i
        simp only [Set.mem_singleton_iff]
        rw [hlaw]
        exact hrej
      have hH := prob_frac_le P hK0 Y (S := ({0} : Set (Qubits s)))
        (measurableSet_singleton 0) hY hind (p := 1 / 4) (a := 3 / 8) (by norm_num) hfail
      refine le_trans (measureReal_mono ?_) (hH.trans ?_)
      · intro ω hω
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hω ⊢
        unfold answersMarked at hω
        dsimp only at hω
        have h3 : ((3 * K : ℕ) : ℝ) ≤ ((8 * (Finset.univ.filter fun i => Y i ω = 0).card : ℕ) : ℝ) := by
          exact_mod_cast hω
        push_cast at h3
        linarith
      · calc Real.exp (-2 * (K : ℝ) * (3 / 8 - 1 / 4) ^ 2) = Real.exp (-2 * (K : ℝ) * (1 / 8) ^ 2) := by
              norm_num
          _ ≤ δ := hexp

/-- **The statement of item `BACKTRACK`**, with `β = 1/16`, `γ = 32`, `C = 2048`. -/
theorem statement : Statement.{u} :=
  ⟨1 / 16, 32, 2048, by norm_num, by norm_num, roundClaims, lemma6⟩

end

end QCertBench.BACKTRACK
