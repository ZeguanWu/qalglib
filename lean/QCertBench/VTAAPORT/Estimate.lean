import QCertBench.VTAAPORT.Prob

/-!
# Level search: estimating the amplification angle

For a circuit `B` with `S`-amplitude `sin θ > 0`, level `ℓ` runs
`Q^((3^ℓ-1)/2) B` (angle `3^ℓ θ`) `N` times and accepts when at least `N/8`
runs land in `S`.  The search returns the first accepted level.  With
`ℓ*` the least level with `3^ℓ θ ≥ π/6`, the search returns `ℓ* - 1` or
`ℓ*` and spends at most `∑_{ℓ ≤ ℓ*} N 3^ℓ cost(B)`, except with probability
at most `20/N`.  No lower bound on `θ` is needed.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ} {t : Fin m → ℕ}
variable (B : Circuit m W) (S : Set (Idx m W)) (N : ℕ)

/-- Level `ℓ`: `2k+1 = 3^ℓ` amplification rounds. -/
def levelCirc (ℓ : ℕ) : Circuit m W := ampCircuit B S ((3 ^ ℓ - 1) / 2)

/-- One level: sample `N` times, accept iff `N ≤ 8 · successes`. -/
def testProg (ℓ : ℕ) : Prog m W (Option ℕ) :=
  (countFrom (levelCirc B S ℓ) S N 0).bind
    (fun cnt => .ret (if N ≤ 8 * cnt then some ℓ else none))

/-- Search from level `ℓ0` upward. -/
def searchFrom (ℓ0 : ℕ) : Prog m W ℕ :=
  .iterate (fun i => testProg B S N (ℓ0 + i)) (fun ℓ => .ret ℓ)

lemma three_pow_odd (ℓ : ℕ) : 2 * ((3 ^ ℓ - 1) / 2) + 1 = 3 ^ ℓ := by
  obtain ⟨j, hj⟩ : Odd (3 ^ ℓ) := Odd.pow (by decide)
  rw [hj]; omega

lemma levelCirc_cost (ℓ : ℕ) : (levelCirc B S ℓ).cost t = 3 ^ ℓ * B.cost t := by
  rw [levelCirc, ampCircuit_cost, three_pow_odd]

lemma levelCirc_weight (hU : Unitaries U) (ℓ : ℕ) :
    weight S ((levelCirc B S ℓ).run U) =
      Real.sin (3 ^ ℓ * Real.arcsin (√(weight S (B.run U)))) ^ 2 := by
  rw [levelCirc, weight_ampCircuit hU]
  congr 3
  have := three_pow_odd ℓ
  exact_mod_cast this

/-- Acceptance probability at level `ℓ`. -/
def accProb (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (t : Fin m → ℕ) (ℓ : ℕ) : ℝ :=
  wp U t (N + 1) (countFrom (levelCirc B S ℓ) S N 0)
    (fun cnt _ _ => if N ≤ 8 * cnt then 1 else 0) none 0

lemma accProb_nonneg (hU : Unitaries U) (ℓ : ℕ) : 0 ≤ accProb B S N U t ℓ :=
  wp_nonneg hU _ _ _ (fun a _ _ => by split_ifs <;> norm_num) _ _

lemma accProb_le_one (hU : Unitaries U) (ℓ : ℕ) : accProb B S N U t ℓ ≤ 1 := by
  have := wp_mono (t := t) hU (N + 1) (countFrom (levelCirc B S ℓ) S N 0)
    (fun cnt _ _ => if N ≤ 8 * cnt then (1 : ℝ) else 0) (fun _ _ _ => 1)
    (fun a _ _ => by split_ifs <;> norm_num) none 0
  rwa [wp_countFrom_one hU] at this

/-- Expected value of a count-only post: affine in the acceptance probability. -/
lemma wp_countFrom_two (hU : Unitaries U) (ℓ : ℕ) (xa xr : ℝ) (l : Option (State m W)) (c : ℕ) :
    wp U t (N + 1) (countFrom (levelCirc B S ℓ) S N 0)
        (fun cnt _ _ => if N ≤ 8 * cnt then xa else xr) l c =
      xa * accProb B S N U t ℓ + xr * (1 - accProb B S N U t ℓ) := by
  have hfun : (fun (cnt : ℕ) (_ : Option (State m W)) (_ : ℕ) => if N ≤ 8 * cnt then xa else xr) =
      fun cnt l' c' => (fun _ _ _ => xr) cnt l' c' +
        (fun a l c => (xa - xr) * (fun (cnt : ℕ) (_ : Option (State m W)) (_ : ℕ) =>
          if N ≤ 8 * cnt then (1 : ℝ) else 0) a l c) cnt l' c' := by
    funext cnt l' c'; simp only; split_ifs <;> ring
  rw [hfun, wp_add, wp_smul]
  have h1 : wp U t (N + 1) (countFrom (levelCirc B S ℓ) S N 0) (fun _ _ _ => xr) l c = xr := by
    have := wp_smul (U := U) (t := t) (N + 1) (countFrom (levelCirc B S ℓ) S N 0) xr
      (fun _ _ _ => 1) l c
    simp only [mul_one] at this
    rw [this, wp_countFrom_one hU, mul_one]
  rw [h1, accProb, ← wp_countFrom_eq.wp_countFrom_indep hU _ S _ N 0 l c]
  ring

lemma search_shift (ℓ0 : ℕ) :
    (Prog.iterate (fun i => (fun i => testProg B S N (ℓ0 + i)) (i + 1)) (fun ℓ => .ret ℓ) :
      Prog m W ℕ) = searchFrom B S N (ℓ0 + 1) := by
  unfold searchFrom
  congr 1
  funext i
  show testProg B S N (ℓ0 + (i + 1)) = testProg B S N (ℓ0 + 1 + i)
  congr 1; omega

/-- One level of the search. -/
theorem search_step (hU : Unitaries U) (ℓ0 n : ℕ) (hn : N + 2 ≤ n)
    (post : Post ℕ m W) (hpost : ∀ a l c, 0 ≤ post a l c)
    (xa xr : ℝ) (hxa : 0 ≤ xa) (hxr : 0 ≤ xr) (l : Option (State m W)) (c : ℕ)
    (ha : ∀ l' c', c' ≤ c + N * (levelCirc B S ℓ0).cost t → xa ≤ post ℓ0 l' c')
    (hr : ∀ l' c', c' ≤ c + N * (levelCirc B S ℓ0).cost t →
      xr ≤ wp U t n (searchFrom B S N (ℓ0 + 1)) post l' c') :
    xa * accProb B S N U t ℓ0 + xr * (1 - accProb B S N U t ℓ0) ≤
      wp U t (n + 1) (searchFrom B S N ℓ0) post l c := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set Kc := c + N * (levelCirc B S ℓ0).cost t
  let Q' : Post (Option ℕ) m W := fun r _ c' =>
    if c' ≤ Kc then (match r with | some b => if b = ℓ0 then xa else 0 | none => xr) else 0
  have hQ'nn : ∀ r l' c', 0 ≤ Q' r l' c' := by
    intro r l' c'; simp only [Q']
    split_ifs with hc
    · cases r with
      | some b => show 0 ≤ (if b = ℓ0 then xa else 0); split_ifs <;> linarith
      | none => show 0 ≤ xr; exact hxr
    · exact le_rfl
  have hcalc : xa * accProb B S N U t ℓ0 + xr * (1 - accProb B S N U t ℓ0) ≤
      wp U t (n' + 1) (testProg B S N ℓ0) Q' l c := by
    calc xa * accProb B S N U t ℓ0 + xr * (1 - accProb B S N U t ℓ0)
        = wp U t (N + 1) (countFrom (levelCirc B S ℓ0) S N 0)
            (fun cnt _ _ => if N ≤ 8 * cnt then xa else xr) l c :=
          (wp_countFrom_two B S N hU ℓ0 xa xr l c).symm
      _ ≤ wp U t (N + 1) (countFrom (levelCirc B S ℓ0) S N 0)
            (fun cnt l' c' => wp U t 1 (Prog.ret (if N ≤ 8 * cnt then some ℓ0 else none)) Q' l' c')
            l c := by
          apply wp_countFrom_ge hU
          intro cnt l' c' hc
          simp only [wp_ret, Q']
          split_ifs <;> simp
      _ ≤ wp U t (N + 1 + 1) (testProg B S N ℓ0) Q' l c :=
          wp_bind_ge hU (N + 1) 1 _ _ Q' hQ'nn l c
      _ ≤ wp U t (n' + 1) (testProg B S N ℓ0) Q' l c :=
          wp_fuel_le hU (by omega) _ _ hQ'nn l c
  rw [show searchFrom B S N ℓ0 = Prog.iterate (fun i => testProg B S N (ℓ0 + i)) (fun ℓ => .ret ℓ)
    from rfl, wp_iterate, search_shift]
  refine le_trans hcalc (wp_mono hU (n' + 1) _ Q' _ ?_ l c)
  intro r l' c'
  cases r with
  | some b =>
    show Q' (some b) l' c' ≤ post b l' c'
    simp only [Q']
    split_ifs with hc hb
    · subst hb; exact ha l' c' hc
    · exact hpost _ _ _
    · exact hpost _ _ _
  | none =>
    show Q' none l' c' ≤ wp U t (n' + 1) (searchFrom B S N (ℓ0 + 1)) post l' c'
    simp only [Q']
    split_ifs with hc
    · exact hr l' c' hc
    · exact wp_nonneg hU _ _ _ hpost _ _


/-! ### Tail bounds at a single level -/

lemma accProb_eq_cheb_ge (hU : Unitaries U) (ℓ : ℕ) (d : ℝ) (hd : 0 < d)
    (himp : ∀ cnt : ℕ, N ≤ 8 * cnt →
      d ≤ |(cnt : ℝ) - N * weight S ((levelCirc B S ℓ).run U)|) :
    accProb B S N U t ℓ ≤
      N * weight S ((levelCirc B S ℓ).run U) * (1 - weight S ((levelCirc B S ℓ).run U)) / d ^ 2 := by
  refine le_trans ?_ (wp_countFrom_cheb (t := t) hU (levelCirc B S ℓ) S N d hd none 0)
  apply wp_mono hU
  intro cnt _ _
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (himp cnt h1) h2
  · norm_num
  · exact le_rfl

lemma rejProb_le (hU : Unitaries U) (hN : 0 < N) (ℓ : ℕ)
    (hπ : 1 / 4 ≤ weight S ((levelCirc B S ℓ).run U)) :
    1 - accProb B S N U t ℓ ≤ 16 / N := by
  set π := weight S ((levelCirc B S ℓ).run U)
  have hπ1 : π ≤ 1 := born_le_one hU _ _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- `1 - accProb` is the probability of rejecting
  have hsplit := wp_countFrom_two B S N (t := t) hU ℓ 0 1 none 0
  simp only [zero_mul, one_mul, zero_add] at hsplit
  rw [← hsplit]
  refine le_trans ?_ ((wp_countFrom_cheb (t := t) hU (levelCirc B S ℓ) S N (N / 8) (by positivity) none 0).trans ?_)
  · apply wp_mono hU
    intro cnt _ _
    split_ifs with h1 h2 h2 <;> try norm_num
    exfalso; apply h2
    have : (8 * cnt : ℝ) < N := by exact_mod_cast (not_le.1 h1)
    rw [abs_sub_comm, le_abs]; left; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hNr]
    have : π * (1 - π) ≤ 1 / 4 := by nlinarith [sq_nonneg (π - 1 / 2)]
    nlinarith

lemma accProb_le_small (hU : Unitaries U) (hN : 0 < N) (ℓ : ℕ)
    (hπ : weight S ((levelCirc B S ℓ).run U) ≤ 1 / 32) :
    accProb B S N U t ℓ ≤ 1024 / 9 * weight S ((levelCirc B S ℓ).run U) / N := by
  set π := weight S ((levelCirc B S ℓ).run U)
  have hπ0 : 0 ≤ π := born_nonneg _ _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (accProb_eq_cheb_ge B S N hU ℓ (3 * N / 32) (by positivity) ?_).trans ?_
  · intro cnt h
    have : (N : ℝ) ≤ 8 * cnt := by exact_mod_cast h
    rw [le_abs]; left; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hNr]
    have : 1 - π ≤ 1 := by linarith
    nlinarith [mul_nonneg hπ0 hNr.le]

/-! ### The search theorem -/

variable {B S}

/-- The first level `ℓ*` with `3^ℓ θ ≥ π/6`. -/
def lstar (θ : ℝ) (hθ : 0 < θ) : ℕ :=
  Nat.find (show ∃ ℓ : ℕ, Real.pi / 6 ≤ 3 ^ ℓ * θ by
    obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (Real.pi / 6 / θ) (by norm_num : (1 : ℝ) < 3)
    exact ⟨ℓ, by rw [div_lt_iff₀ hθ] at hℓ; linarith⟩)

lemma lstar_spec (θ : ℝ) (hθ : 0 < θ) : Real.pi / 6 ≤ 3 ^ lstar θ hθ * θ :=
  Nat.find_spec (p := fun ℓ : ℕ => Real.pi / 6 ≤ 3 ^ ℓ * θ) _

lemma lt_lstar (θ : ℝ) (hθ : 0 < θ) {ℓ : ℕ} (h : ℓ < lstar θ hθ) : 3 ^ ℓ * θ < Real.pi / 6 :=
  not_le.1 (Nat.find_min (p := fun ℓ : ℕ => Real.pi / 6 ≤ 3 ^ ℓ * θ) _ h)

lemma sin_sq_le_sq_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi) : Real.sin x ^ 2 ≤ x ^ 2 := by
  have := Real.sin_le h0
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  nlinarith

/-- **Search theorem.**  With probability at least `1 - 20/N` the search returns
`ℓ* - 1` or `ℓ*` within the cost budget. -/
theorem search_good (hU : Unitaries U) (hN : 16 ≤ N) (hβ : 0 < weight S (B.run U))
    (B0 : ℕ) (l : Option (State m W)) (c : ℕ)
    (hc : c + ∑ ℓ ∈ Finset.range (lstar (Real.arcsin (√(weight S (B.run U))))
        (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) + 1), N * (3 ^ ℓ * B.cost t) ≤ B0) :
    1 - 20 / N ≤ wp U t (N + 3 + lstar (Real.arcsin (√(weight S (B.run U))))
        (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ))) (searchFrom B S N 0)
      (fun ℓ _ c' => if (ℓ + 1 = lstar (Real.arcsin (√(weight S (B.run U))))
          (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)) ∨
        ℓ = lstar (Real.arcsin (√(weight S (B.run U)))) (Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ))) ∧
          c' ≤ B0 then 1 else 0) l c := by
  set θ := Real.arcsin (√(weight S (B.run U)))
  have hθ : 0 < θ := Real.arcsin_pos.2 (Real.sqrt_pos.2 hβ)
  set L := lstar θ hθ with hL
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set π : ℕ → ℝ := fun ℓ => weight S ((levelCirc B S ℓ).run U)
  have hπeq : ∀ ℓ, π ℓ = Real.sin (3 ^ ℓ * θ) ^ 2 := fun ℓ => levelCirc_weight B S hU ℓ
  set post : Post ℕ m W := fun ℓ _ c' => if (ℓ + 1 = L ∨ ℓ = L) ∧ c' ≤ B0 then 1 else 0
  have hpost : ∀ a l c, 0 ≤ post a l c := fun a l c => by simp only [post]; split_ifs <;> norm_num
  set fa : ℕ → ℝ := fun ℓ => 1024 / 9 * π ℓ / N
  set V : ℕ → ℝ := fun ℓ0 => 1 - 16 / N - ∑ ℓ ∈ Finset.Ico ℓ0 (L - 1), fa ℓ
  have hθle : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  -- level facts
  have hsmall : ∀ ℓ, ℓ + 2 ≤ L → π ℓ ≤ 9 ^ ℓ * θ ^ 2 ∧ π ℓ ≤ 1 / 32 := by
    intro ℓ hℓ
    have h1 : 3 ^ (ℓ + 1) * θ < Real.pi / 6 := lt_lstar θ hθ (by omega)
    have hx0 : 0 ≤ 3 ^ ℓ * θ := by positivity
    have hx1 : 3 ^ ℓ * θ < Real.pi / 18 := by rw [pow_succ] at h1; linarith
    have hsq := sin_sq_le_sq_of_nonneg hx0 (by linarith [Real.pi_pos])
    rw [hπeq]
    have h9 : (3 ^ ℓ * θ) ^ 2 = 9 ^ ℓ * θ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
    refine ⟨by rw [← h9]; exact hsq, ?_⟩
    have hpi := Real.pi_lt_d2
    nlinarith
  have hbig : 1 / 4 ≤ π L := by
    rw [hπeq]
    have h0 : Real.pi / 6 ≤ 3 ^ L * θ := lstar_spec θ hθ
    have h1 : 3 ^ L * θ ≤ Real.pi / 2 := by
      rcases Nat.eq_zero_or_pos L with hz | hz
      · rw [hz]; simpa using hθle
      · have := lt_lstar θ hθ (show L - 1 < L by omega)
        have e : (3 : ℝ) ^ L = 3 * 3 ^ (L - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [e]; linarith
    have hs : Real.sin (Real.pi / 6) ≤ Real.sin (3 ^ L * θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h0
    rw [Real.sin_pi_div_six] at hs
    nlinarith
  -- induction over the remaining levels
  have key : ∀ d ℓ0, ℓ0 + d = L → ∀ (l : Option (State m W)) (c : ℕ),
      c + ∑ ℓ ∈ Finset.Ico ℓ0 (L + 1), N * (3 ^ ℓ * B.cost t) ≤ B0 →
      V ℓ0 ≤ wp U t (N + 3 + d) (searchFrom B S N ℓ0) post l c := by
    intro d
    induction d with
    | zero =>
      intro ℓ0 hℓ0 l c hc
      simp only [add_zero] at hℓ0
      subst hℓ0
      have hV : V L = 1 - 16 / N := by simp [V, show L - 1 ≤ L by omega]
      rw [hV]
      have hstep := search_step B S N hU L (N + 2) le_rfl post hpost 1 0 (by norm_num) le_rfl l c
        (fun l' c' hc' => by
          show (1 : ℝ) ≤ (if (L + 1 = L ∨ L = L) ∧ c' ≤ B0 then 1 else 0)
          rw [levelCirc_cost (t := t)] at hc'
          have hle : N * (3 ^ L * B.cost t) ≤ ∑ ℓ ∈ Finset.Ico L (L + 1), N * (3 ^ ℓ * B.cost t) := by
            simp
          rw [ite_eq_left ⟨Or.inr rfl, by omega⟩])
        (fun l' c' _ => wp_nonneg hU _ _ _ hpost _ _)
      simp only [one_mul, zero_mul, add_zero] at hstep
      have hrej := rejProb_le B S N (t := t) hU hNpos L hbig
      rw [show N + 3 + 0 = N + 2 + 1 by ring]
      linarith
    | succ d ih =>
      intro ℓ0 hℓ0 l c hc
      have hlt : ℓ0 < L := by omega
      have hIco : ∑ ℓ ∈ Finset.Ico ℓ0 (L + 1), N * (3 ^ ℓ * B.cost t) =
          N * (3 ^ ℓ0 * B.cost t) + ∑ ℓ ∈ Finset.Ico (ℓ0 + 1) (L + 1), N * (3 ^ ℓ * B.cost t) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hnext : ∀ l' c', c' ≤ c + N * (levelCirc B S ℓ0).cost t →
          V (ℓ0 + 1) ≤ wp U t (N + 3 + d) (searchFrom B S N (ℓ0 + 1)) post l' c' := by
        intro l' c' hc'
        apply ih (ℓ0 + 1) (by omega)
        rw [levelCirc_cost (t := t)] at hc'
        omega
      have hnext' : ∀ l' c', c' ≤ c + N * (levelCirc B S ℓ0).cost t →
          max 0 (V (ℓ0 + 1)) ≤ wp U t (N + 3 + d) (searchFrom B S N (ℓ0 + 1)) post l' c' :=
        fun l' c' hc' => max_le (wp_nonneg hU _ _ _ hpost _ _) (hnext l' c' hc')
      have ha0 := accProb_nonneg B S N (t := t) hU ℓ0
      have ha1 := accProb_le_one B S N (t := t) hU ℓ0
      have hVle : V (ℓ0 + 1) ≤ 1 := by
        simp only [V]
        have : 0 ≤ ∑ ℓ ∈ Finset.Ico (ℓ0 + 1) (L - 1), fa ℓ :=
          Finset.sum_nonneg fun ℓ _ => by simp only [fa]; have := born_nonneg (U := U) (levelCirc B S ℓ) S; positivity
        have : 0 ≤ 16 / (N : ℝ) := by positivity
        linarith
      rw [show N + 3 + (d + 1) = (N + 3 + d) + 1 by ring]
      by_cases hcase : ℓ0 + 1 = L
      · -- accepting `ℓ* - 1` is good
        have hstep := search_step B S N hU ℓ0 (N + 3 + d) (by omega) post hpost 1 (max 0 (V (ℓ0 + 1)))
          (by norm_num) (le_max_left _ _) l c
          (fun l' c' hc' => by
            show (1 : ℝ) ≤ (if (ℓ0 + 1 = L ∨ ℓ0 = L) ∧ c' ≤ B0 then 1 else 0)
            rw [levelCirc_cost (t := t)] at hc'
            rw [ite_eq_left ⟨Or.inl hcase, by omega⟩])
          hnext'
        have hV : V ℓ0 = V (ℓ0 + 1) := by
          simp only [V]
          rw [Finset.Ico_eq_empty_of_le (show L - 1 ≤ ℓ0 by omega),
            Finset.Ico_eq_empty_of_le (show L - 1 ≤ ℓ0 + 1 by omega)]
        rw [hV]
        have hm : V (ℓ0 + 1) ≤ max 0 (V (ℓ0 + 1)) := le_max_right _ _
        have hm1 : max 0 (V (ℓ0 + 1)) ≤ 1 := max_le (by norm_num) hVle
        nlinarith
      · -- accepting early is bad but unlikely
        have hle2 : ℓ0 + 2 ≤ L := by omega
        obtain ⟨_, hπs⟩ := hsmall ℓ0 hle2
        have hfa := accProb_le_small B S N (t := t) hU hNpos ℓ0 hπs
        have hstep := search_step B S N hU ℓ0 (N + 3 + d) (by omega) post hpost 0 (max 0 (V (ℓ0 + 1)))
          le_rfl (le_max_left _ _) l c (fun l' c' _ => hpost ℓ0 l' c') hnext'
        have hV : V ℓ0 = V (ℓ0 + 1) - fa ℓ0 := by
          simp only [V]
          rw [Finset.sum_eq_sum_Ico_succ_bot (show ℓ0 < L - 1 by omega)]
          ring
        rw [hV]
        have hm : V (ℓ0 + 1) ≤ max 0 (V (ℓ0 + 1)) := le_max_right _ _
        have hm1 : max 0 (V (ℓ0 + 1)) ≤ 1 := max_le (by norm_num) hVle
        have hm0 : 0 ≤ max 0 (V (ℓ0 + 1)) := le_max_left _ _
        simp only [zero_mul, zero_add] at hstep
        have : fa ℓ0 = 1024 / 9 * π ℓ0 / N := rfl
        nlinarith
  have h0 := key L 0 (by simp) l c (by rw [← Finset.range_eq_Ico]; exact hc)
  -- the false-accept total is at most `4/N`
  have hgeo : ∑ ℓ ∈ Finset.Ico 0 (L - 1), fa ℓ ≤ 4 / N := by
    have hfa_sum : ∑ ℓ ∈ Finset.Ico 0 (L - 1), fa ℓ =
        1024 / 9 / N * ∑ ℓ ∈ Finset.range (L - 1), π ℓ := by
      rw [← Finset.range_eq_Ico, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ (_ : ℓ ∈ Finset.range (L - 1)) => by simp only [fa]; ring
    rw [hfa_sum]
    rcases Nat.lt_or_ge L 2 with hL2 | hL2
    · have : L - 1 = 0 := by omega
      rw [this, Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
    have hsum : ∑ ℓ ∈ Finset.range (L - 1), π ℓ ≤ θ ^ 2 * (9 ^ (L - 1) / 8) := by
      calc ∑ ℓ ∈ Finset.range (L - 1), π ℓ ≤ ∑ ℓ ∈ Finset.range (L - 1), 9 ^ ℓ * θ ^ 2 :=
            Finset.sum_le_sum fun ℓ (hℓ : ℓ ∈ Finset.range (L - 1)) =>
              (hsmall ℓ (by rw [Finset.mem_range] at hℓ; omega)).1
        _ = θ ^ 2 * ((9 ^ (L - 1) - 1) / 8) := by
            rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (9 : ℝ) ≠ 1)]; ring
        _ ≤ θ ^ 2 * (9 ^ (L - 1) / 8) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
    have hθL : θ ^ 2 * 9 ^ (L - 1) ≤ (Real.pi / 6) ^ 2 := by
      have := lt_lstar θ hθ (show L - 1 < L by omega)
      have h9 : (9 : ℝ) ^ (L - 1) = (3 ^ (L - 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h9]
      have : 0 ≤ 3 ^ (L - 1) * θ := by positivity
      nlinarith
    have hsig : ∑ ℓ ∈ Finset.range (L - 1), π ℓ ≤ (Real.pi / 6) ^ 2 / 8 := by
      have e : θ ^ 2 * (9 ^ (L - 1) / 8) = θ ^ 2 * 9 ^ (L - 1) / 8 := by ring
      linarith
    have hpi := Real.pi_lt_d2
    have hpos := Real.pi_pos
    have h2 : (Real.pi / 6) ^ 2 / 8 ≤ 0.0345 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hNr hNr]
    nlinarith [hsig, h2, hNr]
  have hV0 : 1 - 20 / N ≤ V 0 := by
    simp only [V]
    have : 4 / (N : ℝ) + 16 / N = 20 / N := by ring
    linarith
  exact hV0.trans h0

end

end QCertBench.VTAAPORT
