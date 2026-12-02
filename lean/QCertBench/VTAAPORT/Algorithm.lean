import QCertBench.VTAAPORT.Estimate

/-!
# The VTAA algorithm

Public data: `m, W, t`.  Blocks `e = blockEnd t`, `n = numBlocks t`.
For each block, a level search (with `N = 120 n` samples per level) picks
`k` via `chooseK`; finally up to `R = 64800 n` runs of `A'_n` measure the flag.

This file: definitions, prefix-dependence, the selection rule, the per-block
good condition and its consequences, and correctness of the output state.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]

/-- Target angle scale `λ = 1/(9√n)`. -/
def lamN (n : ℕ) : ℝ := 1 / (9 * √(n : ℝ))

/-- Amplification count from the accepted level `ℓ` and target scale `λ`:
with `θ_lo = π/(18·3^ℓ)` and `x = λ/θ_lo`, take `k = 0` if `x < 1`, else the
largest `k` with `2k+1 ≤ x`. -/
def chooseK (ℓ : ℕ) (lam : ℝ) : ℕ :=
  if lam / (Real.pi / (18 * 3 ^ ℓ)) < 1 then 0
  else ⌊(lam / (Real.pi / (18 * 3 ^ ℓ)) - 1) / 2⌋₊

/-- Output stage: up to `R` runs of `c`, measuring the flag; stop at the first success. -/
def outputTrials (c : Circuit m W) : ℕ → Prog m W Bool
  | 0 => .ret false
  | R + 1 => .measure c flagSet (fun b => if b then .ret true else outputTrials c R)

/-- Blocks `j, j+1, …` (with `r` remaining), then the output stage. -/
def blocksFrom (t : Fin m → ℕ) : ℕ → ℕ → (ℕ → ℕ) → Prog m W Bool
  | 0, _, kf => outputTrials (schedCirc (blockEnd t) kf (numBlocks t)) (64800 * numBlocks t)
  | r + 1, j, kf =>
      (searchFrom (blockIn (blockEnd t) kf j) (mgSet (blockEnd t (j + 1))) (120 * numBlocks t) 0).bind
        (fun ℓ => blocksFrom t r (j + 1)
          (Function.update kf (j + 1) (chooseK ℓ (lamN (numBlocks t)))))

/-- The VTAA algorithm (depends only on the public data). -/
def vtaaAlg (t : Fin m → ℕ) : Prog m W Bool := blocksFrom t (numBlocks t) 0 (fun _ => 0)

/-! ### Prefix dependence -/

variable {e : ℕ → ℕ}

lemma schedCirc_congr {kf kf' : ℕ → ℕ} :
    ∀ i, (∀ l ≤ i, kf l = kf' l) → (schedCirc e kf i : Circuit m W) = schedCirc e kf' i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [schedCirc]
    rw [schedCirc_congr i (fun l hl => h l (by omega)), h (i + 1) le_rfl]

lemma blockIn_congr {kf kf' : ℕ → ℕ} {i : ℕ} (h : ∀ l ≤ i, kf l = kf' l) :
    (blockIn e kf i : Circuit m W) = blockIn e kf' i := by
  simp only [blockIn]; rw [schedCirc_congr i h]

lemma beta2_congr (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf kf' : ℕ → ℕ} {i : ℕ}
    (h : ∀ l ≤ i, kf l = kf' l) : beta2 (W := W) e kf U i = beta2 (W := W) e kf' U i := by
  simp only [beta2]; rw [blockIn_congr h]

lemma cSeq_congr (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf kf' : ℕ → ℕ} :
    ∀ i, (∀ l ≤ i, kf l = kf' l) → cSeq (W := W) e kf U i = cSeq (W := W) e kf' U i
  | 0, _ => rfl
  | i + 1, h => by
    simp only [cSeq]
    rw [cSeq_congr U i (fun l hl => h l (by omega)), beta2_congr U (fun l hl => h l (by omega)),
      h (i + 1) le_rfl]

/-! ### The per-block good condition -/

/-- Block `l+1` (0-indexed `l`) was amplified well: positive amplitude, angle
at least `λ/3`, and (if amplified at all) at most `9λ`. -/
def BlockGood (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e kf : ℕ → ℕ) (lam : ℝ) (l : ℕ) :
    Prop :=
  0 < beta2 (W := W) e kf U l ∧
    lam / 3 ≤ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) ∧
    (kf (l + 1) = 0 ∨ (2 * kf (l + 1) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l)) ≤ 9 * lam)

/-- All blocks before `j` are good. -/
def GoodPrefix (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (e kf : ℕ → ℕ) (lam : ℝ) (j : ℕ) :
    Prop := ∀ l < j, BlockGood (W := W) U e kf lam l

lemma blockGood_congr (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf kf' : ℕ → ℕ}
    {lam : ℝ} {l : ℕ} (h : ∀ i ≤ l + 1, kf i = kf' i) :
    BlockGood (W := W) U e kf lam l ↔ BlockGood (W := W) U e kf' lam l := by
  unfold BlockGood
  rw [beta2_congr U (fun i hi => h i (by omega)), h (l + 1) le_rfl]

lemma goodPrefix_update (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) {kf : ℕ → ℕ} {lam : ℝ}
    {j : ℕ} (hg : GoodPrefix (W := W) U e kf lam j) (k : ℕ)
    (hnew : BlockGood (W := W) U e (Function.update kf (j + 1) k) lam j) :
    GoodPrefix (W := W) U e (Function.update kf (j + 1) k) lam (j + 1) := by
  intro l hl
  rcases Nat.lt_or_ge l j with hlj | hlj
  · refine (blockGood_congr U (fun i hi => ?_)).2 (hg l hlj)
    rw [Function.update_of_ne (by omega)]
  · have : l = j := by omega
    subst this; exact hnew

/-- From a good block: `λ/4 ≤ α_{l+1}`. -/
theorem alpha_ge_of_blockGood {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    {kf : ℕ → ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 9) {l : ℕ}
    (hg : BlockGood (W := W) U e kf lam l) :
    (lam / 4) ^ 2 ≤ weight (mgSet (e (l + 1))) ((schedCirc e kf (l + 1) : Circuit m W).run U) := by
  obtain ⟨hb, hlo, hhi⟩ := hg
  rw [schedCirc_succ, weight_ampCircuit hU]
  set x := (2 * (kf (l + 1) : ℝ) + 1) * Real.arcsin (√(beta2 (W := W) e kf U l))
  have hx : (2 * ((kf (l + 1) : ℕ) : ℝ) + 1) * Real.arcsin (√(weight (mgSet (e (l + 1)))
      ((blockIn e kf l : Circuit m W).run U))) = x := rfl
  rw [hx]
  have hxle : x ≤ Real.pi / 2 := by
    rcases hhi with h0 | h1
    · have : x = Real.arcsin (√(beta2 (W := W) e kf U l)) := by simp [x, h0]
      rw [this]; exact Real.arcsin_le_pi_div_two _
    · linarith [Real.pi_gt_three]
  have hy0 : 0 < lam / 3 := by positivity
  have hsin : Real.sin (lam / 3) ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hxle hlo
  have hs3 := sin_gt_sub_cube_four hy0 (by linarith)
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  have hcube : (lam / 3) ^ 3 / 4 ≤ lam / 12 := by
    have e1 : (lam / 3) ^ 3 / 4 = lam * lam ^ 2 / 108 := by ring
    rw [e1]; have := mul_le_mul_of_nonneg_left hl2 hlam0.le; linarith
  have h4 : lam / 4 ≤ Real.sin x := by linarith
  exact pow_le_pow_left₀ (by positivity) h4 2

/-! ### The selection rule -/

/-- With `ℓ ∈ {ℓ*-1, ℓ*}`, the chosen `k` puts the amplified angle in `[λ/3, 9λ]`
(or `k = 0`), and `3^{ℓ*} λ ≤ 15 (2k+1)`. -/
theorem chooseK_spec {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ Real.pi / 2) {ℓ : ℕ}
    (hℓ : ℓ + 1 = lstar θ hθ ∨ ℓ = lstar θ hθ) {lam : ℝ} (hlam0 : 0 < lam) :
    lam / 3 ≤ (2 * (chooseK ℓ lam : ℝ) + 1) * θ ∧
      (chooseK ℓ lam = 0 ∨ (2 * (chooseK ℓ lam : ℝ) + 1) * θ ≤ 9 * lam) ∧
      (3 : ℝ) ^ lstar θ hθ * lam ≤ 15 * (2 * chooseK ℓ lam + 1) := by
  set L := lstar θ hθ with hL
  have hpi := Real.pi_pos
  -- `3^ℓ θ ∈ [π/18, π/2]`
  have hlow : Real.pi / 18 ≤ 3 ^ ℓ * θ := by
    rcases hℓ with h | h
    · have := lstar_spec θ hθ
      rw [← hL, ← h, pow_succ] at this; linarith
    · have := lstar_spec θ hθ
      rw [← hL, ← h] at this; linarith
  have hhigh : 3 ^ ℓ * θ ≤ Real.pi / 2 := by
    rcases hℓ with h | h
    · have := lt_lstar θ hθ (show ℓ < L by omega); linarith
    · rcases Nat.eq_zero_or_pos ℓ with hz | hz
      · rw [hz]; simpa using hθ2
      · have := lt_lstar θ hθ (show ℓ - 1 < L by omega)
        have e3 : (3 : ℝ) ^ ℓ = 3 * 3 ^ (ℓ - 1) := by rw [← pow_succ']; congr 1; omega
        rw [e3]; linarith
  have h3pos : (0 : ℝ) < 3 ^ ℓ := by positivity
  set θlo := Real.pi / (18 * 3 ^ ℓ) with hθlo
  have hθlo_pos : 0 < θlo := by positivity
  have hθ_lo : θlo ≤ θ := by
    rw [hθlo, div_le_iff₀ (by positivity)]; linarith
  have hθ_hi : θ ≤ 9 * θlo := by
    rw [hθlo, mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  set x := lam / θlo with hx
  have hxpos : 0 < x := by positivity
  have hLle : (3 : ℝ) ^ L ≤ 3 * 3 ^ ℓ := by
    rcases hℓ with h | h
    · rw [← h, pow_succ]; linarith
    · rw [← h]; linarith
  have hcost : ∀ kk : ℕ, lam / 3 ≤ (2 * (kk : ℝ) + 1) * θ →
      (3 : ℝ) ^ L * lam ≤ 15 * (2 * kk + 1) := by
    intro kk hkk
    have h1 : 3 ^ ℓ * lam ≤ 3 ^ ℓ * (3 * ((2 * kk + 1) * θ)) :=
      mul_le_mul_of_nonneg_left (by linarith) h3pos.le
    have h2 : 3 ^ ℓ * (3 * ((2 * (kk : ℝ) + 1) * θ)) = 3 * (2 * kk + 1) * (3 ^ ℓ * θ) := by ring
    have hk0 : (0 : ℝ) ≤ 2 * kk + 1 := by positivity
    have h3 : (3 : ℝ) ^ L * lam ≤ 3 * (3 ^ ℓ * lam) := by nlinarith
    have hpi' := Real.pi_lt_d2
    nlinarith
  unfold chooseK
  rw [← hθlo, ← hx]
  by_cases hx1 : x < 1
  · rw [ite_eq_left hx1]
    have hlt : lam < θlo := by rw [hx, div_lt_one hθlo_pos] at hx1; exact hx1
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hlo : lam / 3 ≤ θ := by linarith
    exact ⟨hlo, by simp, by have := hcost 0 (by simpa using hlo); simpa using this⟩
  · rw [ite_eq_right hx1]
    push Not at hx1
    set kk := ⌊(x - 1) / 2⌋₊
    have hk1 : (kk : ℝ) ≤ (x - 1) / 2 := Nat.floor_le (by linarith)
    have hk2 : (x - 1) / 2 < kk + 1 := Nat.lt_floor_add_one _
    have hup : 2 * (kk : ℝ) + 1 ≤ x := by linarith
    have hdown : x / 3 ≤ 2 * (kk : ℝ) + 1 := by
      rcases le_or_gt x 3 with h | h
      · have : (0 : ℝ) ≤ kk := Nat.cast_nonneg _; linarith
      · linarith
    have hxθ : x * θlo = lam := by rw [hx]; field_simp
    have hlo : lam / 3 ≤ (2 * (kk : ℝ) + 1) * θ := by
      calc lam / 3 = (x / 3) * θlo := by rw [← hxθ]; ring
        _ ≤ (2 * kk + 1) * θ := mul_le_mul hdown hθ_lo hθlo_pos.le (by positivity)
    refine ⟨hlo, Or.inr ?_, hcost kk hlo⟩
    calc (2 * (kk : ℝ) + 1) * θ ≤ x * (9 * θlo) := mul_le_mul hup hθ_hi hθ.le hxpos.le
      _ = 9 * lam := by rw [← hxθ]; ring

/-! ### Correctness of the output state -/

/-- Whenever the flag measurement on any schedule succeeds with positive
probability, the post-measurement state is `|succ⟩` up to a sign. -/
theorem isSucc_collapse {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} (hU : Unitaries U)
    (hhalt : ∑ j, haltProb U j = 1) (he0 : e 0 = 0) (hmono : Monotone e) {n : ℕ} (hen : e n = m)
    (kf : ℕ → ℕ) (hpos : 0 < weight flagSet ((schedCirc e kf n : Circuit m W).run U)) :
    IsSucc U (some (collapse flagSet true ((schedCirc e kf n : Circuit m W).run U))) := by
  set v := (schedCirc e kf n : Circuit m W).run U
  set c := cSeq e kf U n
  have hproj : proj flagSet v = ((c : ℝ) : ℂ) • flagProj (finalState U) := by
    have h1 : proj flagSet v = proj flagSet (proj (mgSet (e n)) v) := by
      rw [proj_inter, Set.inter_eq_left.2 (by rw [hen]; exact flagSet_subset_mgSet m)]
    rw [h1, proj_sched hU he0 hmono n, hen, gVec_m hU hhalt, proj_smul]
    congr 1
    funext i; by_cases h : i.2.1 = 1 <;> simp [proj, flagProj, flagSet, h]
  have hnsq : nsq (proj flagSet v) = c ^ 2 * pSucc U := by
    rw [hproj, nsq_smul_ofReal]
    congr 1
    rw [pSucc, weight_eq_nsq_proj]
    congr 1
    funext i; by_cases h : i.2.1 = 1 <;> simp [proj, flagProj, h]
  have hwpos : 0 < c ^ 2 * pSucc U := by rw [← hnsq, ← weight_eq_nsq_proj]; exact hpos
  have hp : 0 < pSucc U := by
    rcases (mul_pos_iff.1 hwpos) with h | h
    · exact h.2
    · exact absurd h.1 (not_lt.2 (sq_nonneg c))
  have hc : c ≠ 0 := by rintro hc; rw [hc] at hwpos; simp at hwpos
  refine ⟨((c / |c| : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs, div_self (abs_ne_zero.2 hc)]
  · have hw : (fun i => if (i ∈ (flagSet : Set (Idx m W)) ↔ true = true) then v i else 0) =
        proj flagSet v := by
      funext i; simp [proj]
    have hcol : collapse flagSet true v =
        (((√(∑ i, Complex.normSq (proj flagSet v i)))⁻¹ : ℝ) : ℂ) • proj flagSet v := by
      show (((√(∑ i, Complex.normSq ((fun i => if (i ∈ (flagSet : Set (Idx m W)) ↔ true = true)
          then v i else 0) i)))⁻¹ : ℝ) : ℂ) •
          (fun i => if (i ∈ (flagSet : Set (Idx m W)) ↔ true = true) then v i else 0) = _
      rw [hw]
    have hsum : (∑ i, Complex.normSq (proj flagSet v i)) = c ^ 2 * pSucc U := hnsq
    rw [hcol, hsum, hproj, succState, smul_smul, smul_smul]
    congr 2
    have habs : |c| ≠ 0 := abs_ne_zero.2 hc
    have hsp : √(pSucc U) ≠ 0 := Real.sqrt_ne_zero'.2 hp
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    push_cast
    field_simp

end

end QCertBench.VTAAPORT
