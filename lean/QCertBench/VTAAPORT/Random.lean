import QCertBench.VTAAPORT.Prob

/-!
# Randomized iteration counts (BBHT)

Free coins come from a Hadamard on the flag qubit followed by a flag
measurement. `ℓ` coins give a uniform `k ∈ [0, 2^ℓ)`. A *trial* runs
`Q^k B` for such a random `k` and measures `S`; it succeeds with probability
`P̄ = 2^{-ℓ} ∑_k sin²((2k+1)θ)`. BBHT's averaging identity gives `P̄ ≥ 1/4`
once `2^ℓ sin 2θ ≥ 1`, and `P̄ ≤ 4·4^ℓ θ²` always.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-! ### BBHT averaging -/

lemma two_sin_mul_sum_cos (θ : ℝ) : ∀ M : ℕ,
    2 * Real.sin (2 * θ) * ∑ k ∈ Finset.range M, Real.cos ((4 * k + 2) * θ) = Real.sin (4 * M * θ)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, mul_add, two_sin_mul_sum_cos θ M]
    have h1 : Real.sin (4 * ((M + 1 : ℕ) : ℝ) * θ) = Real.sin ((4 * M + 2) * θ + 2 * θ) := by
      congr 1; push_cast; ring
    have h2 : Real.sin (4 * (M : ℝ) * θ) = Real.sin ((4 * M + 2) * θ - 2 * θ) := by
      congr 1; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

lemma sin_sq_eq_half (x : ℝ) : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring

/-- BBHT Lemma 2, sum form. -/
lemma sum_sin_sq (θ : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, Real.sin ((2 * k + 1) * θ) ^ 2 =
      M / 2 - (∑ k ∈ Finset.range M, Real.cos ((4 * k + 2) * θ)) / 2 := by
  have : ∀ k : ℕ, Real.sin ((2 * k + 1) * θ) ^ 2 = 1 / 2 - Real.cos ((4 * k + 2) * θ) / 2 := by
    intro k; rw [sin_sq_eq_half]; ring_nf
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
  ring

/-- Once `M sin 2θ ≥ 1`, the average success probability is at least `1/4`. -/
theorem avg_lower {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {M : ℕ}
    (hM : 1 ≤ M * Real.sin (2 * θ)) :
    (M : ℝ) / 4 ≤ ∑ k ∈ Finset.range M, Real.sin ((2 * k + 1) * θ) ^ 2 := by
  have hs : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos := two_sin_mul_sum_cos θ M
  have hle : Real.sin (4 * M * θ) ≤ 1 := Real.sin_le_one _
  set S := ∑ k ∈ Finset.range M, Real.cos ((4 * k + 2) * θ)
  have hS : S ≤ 1 / (2 * Real.sin (2 * θ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hinv : 1 / (2 * Real.sin (2 * θ)) ≤ M / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [sum_sin_sq]; linarith

/-- Small-angle bound: the sum is at most `4 M³ θ²`. -/
theorem sum_upper (θ : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, Real.sin ((2 * k + 1) * θ) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * θ ^ 2 := by
  have hterm : ∀ k ∈ Finset.range M, Real.sin ((2 * k + 1) * θ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 * θ ^ 2 := by
    intro k hk
    have hk' : (2 * (k : ℝ) + 1) ≤ 2 * M := by
      have : k + 1 ≤ M := Finset.mem_range.1 hk
      have : ((k : ℝ) + 1) ≤ M := by exact_mod_cast this
      linarith
    have h1 : Real.sin ((2 * k + 1) * θ) ^ 2 ≤ ((2 * k + 1) * θ) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((2 * (k : ℝ) + 1) * θ)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have h2 : ((2 * (k : ℝ) + 1) * θ) ^ 2 ≤ (2 * M * θ) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk' 2) (sq_nonneg _)
    nlinarith
  calc _ ≤ ∑ k ∈ Finset.range M, 4 * (M : ℝ) ^ 2 * θ ^ 2 := Finset.sum_le_sum hterm
    _ = 4 * (M : ℝ) ^ 3 * θ ^ 2 := by simp; ring

/-! ### Free coins -/

/-- Hadamard entries, `(±1)/√2`. -/
def hR (a b : Fin 2) : ℝ := (if a = 1 ∧ b = 1 then -1 else 1) / √2

lemma hR_orth (x y : Fin 2) : ∑ b : Fin 2, hR b x * hR b y = if x = y then 1 else 0 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : √2 ≠ 0 := by positivity
  fin_cases x <;> fin_cases y <;> simp [hR, Fin.sum_univ_two] <;> field_simp <;> linarith

/-- Hadamard on the flag qubit. -/
def hadF : Matrix (Idx m W) (Idx m W) ℂ :=
  fun r s => if r.1 = s.1 ∧ r.2.2 = s.2.2 then ((hR r.2.1 s.2.1 : ℝ) : ℂ) else 0

lemma sum_flag (s : Idx m W) (f : Idx m W → ℂ) :
    (∑ r : Idx m W, if r.1 = s.1 ∧ r.2.2 = s.2.2 then f r else 0) = ∑ b : Fin 2, f (s.1, b, s.2.2) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun r => r.2.1) (fun b => (s.1, b, s.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro b _; simp
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨c, f', w⟩ := r
    simp only at hr ⊢
    rw [hr.1, hr.2]
  · intro b _; rfl
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨c, f', w⟩ := r
    simp only at hr ⊢
    rw [hr.1, hr.2]

lemma hadF_mem : (hadF : Matrix (Idx m W) (Idx m W) ℂ) ∈ unitaryGroup (Idx m W) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext s s'
  simp only [mul_apply, conjTranspose_apply, hadF, one_apply]
  by_cases hag : s.1 = s'.1 ∧ s.2.2 = s'.2.2
  · have key : ∀ r : Idx m W,
        star (if r.1 = s.1 ∧ r.2.2 = s.2.2 then ((hR r.2.1 s.2.1 : ℝ) : ℂ) else 0) *
          (if r.1 = s'.1 ∧ r.2.2 = s'.2.2 then ((hR r.2.1 s'.2.1 : ℝ) : ℂ) else 0) =
        if r.1 = s.1 ∧ r.2.2 = s.2.2 then ((hR r.2.1 s.2.1 * hR r.2.1 s'.2.1 : ℝ) : ℂ) else 0 := by
      intro r
      by_cases hr : r.1 = s.1 ∧ r.2.2 = s.2.2
      · have hr' : r.1 = s'.1 ∧ r.2.2 = s'.2.2 := ⟨hr.1.trans hag.1, hr.2.trans hag.2⟩
        rw [ite_eq_left hr, ite_eq_left hr', ite_eq_left hr]; simp
      · rw [ite_eq_right hr, ite_eq_right hr, star_zero, zero_mul]
    rw [Finset.sum_congr rfl fun r _ => key r, sum_flag]
    simp only
    have := hR_orth s.2.1 s'.2.1
    have hc : (∑ b : Fin 2, ((hR b s.2.1 * hR b s'.2.1 : ℝ) : ℂ)) = (((∑ b : Fin 2, hR b s.2.1 * hR b s'.2.1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, this]
    by_cases hf : s.2.1 = s'.2.1
    · have hss : s = s' := by
        obtain ⟨c, f, w⟩ := s; obtain ⟨c', f', w'⟩ := s'
        simp only at hag hf; rw [hag.1, hf, hag.2]
      rw [ite_eq_left hf, ite_eq_left hss]; simp
    · have hss : s ≠ s' := by rintro rfl; exact hf rfl
      rw [ite_eq_right hf, ite_eq_right hss]; simp
  · have hss : s ≠ s' := by rintro rfl; exact hag ⟨rfl, rfl⟩
    rw [ite_eq_right hss]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.1 = s.1 ∧ r.2.2 = s.2.2
    · have hr' : ¬ (r.1 = s'.1 ∧ r.2.2 = s'.2.2) := fun h => hag ⟨hr.1.symm.trans h.1, hr.2.symm.trans h.2⟩
      rw [ite_eq_right hr', mul_zero]
    · rw [ite_eq_right hr, star_zero, zero_mul]

/-- The coin circuit (free). -/
def coinC : Circuit m W := [Gate.free ⟨hadF, hadF_mem⟩]

lemma coinC_cost (t : Fin m → ℕ) : (coinC : Circuit m W).cost t = 0 := by
  simp [coinC, Circuit.cost, Gate.cost]

lemma coinC_prob (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) :
    weight flagSet ((coinC : Circuit m W).run U) = 1 / 2 := by
  have hrun : ∀ r : Idx m W, ((coinC : Circuit m W).run U) r =
      if r.1 = (zeroIdx : Idx m W).1 ∧ r.2.2 = (zeroIdx : Idx m W).2.2 then
        ((hR r.2.1 (zeroIdx : Idx m W).2.1 : ℝ) : ℂ) else 0 := by
    intro r
    simp only [coinC, Circuit.run, Circuit.toMatrix, Gate.toMatrix, Matrix.one_mul, mulVec, dotProduct,
      ket0]
    rw [Finset.sum_eq_single zeroIdx]
    · simp [hadF]
    · intro b _ hb; simp [hb]
    · simp
  unfold weight
  rw [Finset.sum_eq_single ((zeroIdx : Idx m W).1, 1, (zeroIdx : Idx m W).2.2)]
  · rw [ite_eq_left (show _ ∈ flagSet from rfl), hrun, ite_eq_left ⟨rfl, rfl⟩]
    simp only [Complex.normSq_ofReal, hR, zeroIdx]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : √2 ≠ 0 := by positivity
    simp; field_simp; linarith
  · intro b _ hb
    split_ifs with hf
    · rw [hrun, ite_eq_right]; · simp
      intro h; apply hb
      obtain ⟨c, f, w⟩ := b
      simp only [flagSet, Set.mem_ofPred_eq] at hf
      simp only at h hf ⊢; rw [h.1, hf, h.2]
    · rfl
  · simp

/-! ### Last-state and cost independence -/

/-- A post-condition that ignores the last state. -/
def IgnLast {α : Type} (post : Post α m W) : Prop := ∀ a l l' c, post a l c = post a l' c

theorem wp_ignLast (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) :
    ∀ (n : ℕ) {α : Type} (p : Prog m W α) (post : Post α m W), IgnLast post →
      ∀ l l' c, wp U t n p post l c = wp U t n p post l' c := by
  intro n
  induction n with
  | zero => intro α p post _ l l' c; rfl
  | succ n ih =>
    intro α p post h l l' c
    cases p with
    | ret a => exact h a l l' c
    | measure cc S k => rfl
    | iterate body k =>
      rw [wp_iterate, wp_iterate]
      apply ih
      intro r l1 l2 c'
      cases r with
      | none => exact ih _ _ h _ _ _
      | some b => exact ih _ _ h _ _ _

/-! ### Trials (continuation-passing, no `bind`) -/

variable (B : Circuit m W) (S : Set (Idx m W))

/-- `ℓ` coins starting from prefix `k`, then run `Q^k B`, measure `S`, continue. -/
def trialC {α : Type} (cont : Bool → Prog m W α) : ℕ → ℕ → Prog m W α
  | 0, k => .measure (ampCircuit B S k) S cont
  | ℓ + 1, k => .measure coinC flagSet (fun b => trialC cont ℓ (2 * k + if b then 1 else 0))

variable (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ)

/-- Success weight of `Q^k B`. -/
def wK (k : ℕ) : ℝ := weight S ((ampCircuit B S k).run U)

variable {B S U t}

/-- Exact value of a trial for posts that ignore the last state. -/
theorem wp_trialC {α : Type} (cont : Bool → Prog m W α) (post : Post α m W) (hpost : IgnLast post) :
    ∀ (ℓ n k : ℕ) (l : Option (State m W)) (c : ℕ),
      wp U t (n + ℓ + 1) (trialC B S cont ℓ k) post l c =
        (1 / 2 ^ ℓ : ℝ) * ∑ j ∈ Finset.range (2 ^ ℓ),
          (wK B S U (k * 2 ^ ℓ + j) *
              wp U t n (cont true) post none (c + (ampCircuit B S (k * 2 ^ ℓ + j)).cost t) +
            (1 - wK B S U (k * 2 ^ ℓ + j)) *
              wp U t n (cont false) post none (c + (ampCircuit B S (k * 2 ^ ℓ + j)).cost t))
  | 0, n, k, l, c => by
    simp only [trialC, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero,
      div_one, one_mul]
    rw [wp_measure]
    rw [wp_ignLast U t n _ post hpost _ none, wp_ignLast U t n (cont false) post hpost _ none]
    rfl
  | ℓ + 1, n, k, l, c => by
    rw [show n + (ℓ + 1) + 1 = (n + ℓ + 1) + 1 by ring, trialC, wp_measure, coinC_prob, coinC_cost,
      add_zero]
    simp only [ite_true, ite_false, Bool.false_eq_true, add_zero]
    rw [wp_trialC cont post hpost ℓ n (2 * k + 1), wp_trialC cont post hpost ℓ n (2 * k)]
    have hsplit : ∀ F : ℕ → ℝ, ∑ j ∈ Finset.range (2 ^ (ℓ + 1)), F (k * 2 ^ (ℓ + 1) + j) =
        ∑ j ∈ Finset.range (2 ^ ℓ), F ((2 * k) * 2 ^ ℓ + j) +
          ∑ j ∈ Finset.range (2 ^ ℓ), F ((2 * k + 1) * 2 ^ ℓ + j) := by
      intro F
      rw [show 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ by ring, Finset.sum_range_add]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by congr 1; ring
      · exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hsplit (fun x => wK B S U x * wp U t n (cont true) post none (c + (ampCircuit B S x).cost t) +
      (1 - wK B S U x) * wp U t n (cont false) post none (c + (ampCircuit B S x).cost t))]
    rw [pow_succ]
    field_simp
    ring

/-- Average success probability of a level-`ℓ` trial. -/
def pBar (B : Circuit m W) (S : Set (Idx m W)) (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ)
    (ℓ : ℕ) : ℝ := (1 / 2 ^ ℓ : ℝ) * ∑ k ∈ Finset.range (2 ^ ℓ), wK B S U k

end

end QCertBench.VTAAPORT
