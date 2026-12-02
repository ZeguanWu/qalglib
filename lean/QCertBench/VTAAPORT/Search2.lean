import QCertBench.VTAAPORT.Count

/-!
# Budget-capped randomized level search

Level `ℓ` runs `N` randomized trials (`2^ℓ` possible iteration counts) and accepts
iff at least `N/8` succeed. The level is attempted only if the cumulative
worst-case cost `cumC ℓ` fits in the budget `r`; otherwise the search returns
`none`.
-/

open Matrix
open scoped ComplexOrder

namespace QCertBench.VTAAPORT

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {m : ℕ} {W : Type} [Fintype W] [DecidableEq W] [Inhabited W]
variable {U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ}

variable (B : Circuit m W) (S : Set (Idx m W)) (N : ℕ) (t : Fin m → ℕ)

/-- Worst-case cost of level `ℓ`. -/
def lvlCost (ℓ : ℕ) : ℕ := N * ((2 ^ (ℓ + 1) - 1) * B.cost t)

/-- Worst-case cost of levels `0, …, ℓ`. -/
def cumC (ℓ : ℕ) : ℕ := ∑ i ∈ Finset.range (ℓ + 1), lvlCost B N t i

/-- One level, or abort if the budget cannot cover it. -/
def bodyC (r ℓ : ℕ) : Prog m W (Option (Option ℕ)) :=
  if cumC B N t ℓ ≤ r then
    countC B S ℓ (fun a => .ret (if N ≤ 8 * a then some (some ℓ) else none)) N 0
  else .ret (some none)

/-- The search from level `ℓ0` with budget `r`: `some ℓ` (accepted) or `none` (aborted). -/
def searchC (r ℓ0 : ℕ) : Prog m W (Option ℕ) :=
  .iterate (fun i => bodyC B S N t r (ℓ0 + i)) (fun x => .ret x)

/-- Acceptance probability at level `ℓ`. -/
def accP (U : Fin m → Matrix (LocalIdx W) (LocalIdx W) ℂ) (ℓ : ℕ) : ℝ :=
  cVal (pBar B S U ℓ) (fun a => if N ≤ 8 * a then 1 else 0) N 0

variable {B S N t}

lemma searchC_shift (r ℓ0 : ℕ) :
    (Prog.iterate (fun i => (fun i => bodyC B S N t r (ℓ0 + i)) (i + 1)) (fun x => .ret x) :
      Prog m W (Option ℕ)) = searchC B S N t r (ℓ0 + 1) := by
  unfold searchC; congr 1; funext i
  show bodyC B S N t r (ℓ0 + (i + 1)) = bodyC B S N t r (ℓ0 + 1 + i)
  congr 1; omega

lemma accP_nonneg (hU : Unitaries U) (ℓ : ℕ) : 0 ≤ accP B S N U ℓ := by
  have := cVal_mono (pBar_nonneg B S (U := U) ℓ) (pBar_le_one B S hU ℓ)
    (f := fun _ => (0 : ℝ)) (g := fun a => if N ≤ 8 * a then 1 else 0)
    (fun a => by split_ifs <;> norm_num) N 0
  rwa [cVal_const] at this

lemma accP_le_one (hU : Unitaries U) (ℓ : ℕ) : accP B S N U ℓ ≤ 1 := by
  have := cVal_mono (pBar_nonneg B S (U := U) ℓ) (pBar_le_one B S hU ℓ)
    (f := fun a => if N ≤ 8 * a then (1 : ℝ) else 0) (g := fun _ => 1)
    (fun a => by split_ifs <;> norm_num) N 0
  rwa [cVal_const] at this

lemma cVal_two (pb xa xr : ℝ) (N : ℕ) :
    cVal pb (fun a => if N ≤ 8 * a then xa else xr) N 0 =
      xa * cVal pb (fun a => if N ≤ 8 * a then 1 else 0) N 0 +
        xr * (1 - cVal pb (fun a => if N ≤ 8 * a then 1 else 0) N 0) := by
  have h : (fun a : ℕ => if N ≤ 8 * a then xa else xr) =
      fun a => (fun _ => xr) a + (fun a => (xa - xr) * (fun a : ℕ => if N ≤ 8 * a then (1 : ℝ) else 0) a) a := by
    funext a; simp only; split_ifs <;> ring
  rw [h, cVal_add, cVal_smul, cVal_const]; ring

/-- One level of the capped search, when the budget covers it. -/
theorem searchC_step (hU : Unitaries U) (r ℓ0 n : ℕ) (hcap : cumC B N t ℓ0 ≤ r)
    (hn : 1 + N * (ℓ0 + 1) + 1 ≤ n) (post : Post (Option ℕ) m W) (hpost : ∀ a l c, 0 ≤ post a l c)
    (xa xr : ℝ) (hxa : 0 ≤ xa) (hxr : 0 ≤ xr) (l : Option (State m W)) (c : ℕ)
    (ha : ∀ l' c', c' ≤ c + lvlCost B N t ℓ0 → xa ≤ post (some ℓ0) l' c')
    (hr : ∀ l' c', c' ≤ c + lvlCost B N t ℓ0 →
      xr ≤ wp U t n (searchC B S N t r (ℓ0 + 1)) post l' c') :
    xa * accP B S N U ℓ0 + xr * (1 - accP B S N U ℓ0) ≤
      wp U t (n + 1) (searchC B S N t r ℓ0) post l c := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set Kc := c + lvlCost B N t ℓ0
  let X : Option (Option ℕ) → ℝ := fun r' => match r' with
    | some (some b) => if b = ℓ0 then xa else 0
    | some none => 0
    | none => xr
  let Q' : Post (Option (Option ℕ)) m W := fun r' _ c' => if c' ≤ Kc then X r' else 0
  have hX0 : ∀ r', 0 ≤ X r' := by
    intro r'; rcases r' with _ | _ | b
    · exact hxr
    · exact le_rfl
    · show 0 ≤ (if b = ℓ0 then xa else 0); split_ifs <;> linarith
  have hQ'nn : ∀ r' l' c', 0 ≤ Q' r' l' c' := by
    intro r' l' c'; show 0 ≤ (if c' ≤ Kc then X r' else 0); split_ifs; exact hX0 r'; exact le_rfl
  have hQl : IgnLast Q' := fun _ _ _ _ => rfl
  have hcalc : xa * accP B S N U ℓ0 + xr * (1 - accP B S N U ℓ0) ≤
      wp U t (n' + 1) (bodyC B S N t r ℓ0) Q' l c := by
    rw [accP, ← cVal_two, bodyC, ite_eq_left hcap]
    have h := wp_countC_ge B S (t := t) hU ℓ0 (fun a => if N ≤ 8 * a then some (some ℓ0) else none) Q' hQl X hX0
      N 0 l c (fun a l' c' hc' => by
        show X _ ≤ (if c' ≤ Kc then X _ else 0)
        rw [ite_eq_left (show c' ≤ Kc from hc')])
    have hconv : (fun a => X (if N ≤ 8 * a then some (some ℓ0) else none)) =
        fun a => if N ≤ 8 * a then xa else xr := by
      funext a; split_ifs <;> simp [X]
    rw [hconv] at h
    exact h.trans (wp_fuel_le hU (by omega) _ _ hQ'nn l c)
  rw [show searchC B S N t r ℓ0 = Prog.iterate (fun i => bodyC B S N t r (ℓ0 + i)) (fun x => .ret x)
    from rfl, wp_iterate, searchC_shift]
  refine le_trans hcalc (wp_mono hU (n' + 1) _ Q' _ ?_ l c)
  intro r' l' c'
  rcases r' with _ | _ | b
  · show (if c' ≤ Kc then xr else 0) ≤ wp U t (n' + 1) (searchC B S N t r (ℓ0 + 1)) post l' c'
    split_ifs with hc
    · exact hr l' c' hc
    · exact wp_nonneg hU _ _ _ hpost _ _
  · show (if c' ≤ Kc then (0 : ℝ) else 0) ≤ post none l' c'
    split_ifs <;> exact hpost _ _ _
  · show (if c' ≤ Kc then (if b = ℓ0 then xa else 0) else 0) ≤ post (some b) l' c'
    split_ifs with hc hb
    · subst hb; exact ha l' c' hc
    · exact hpost _ _ _
    · exact hpost _ _ _

/-! ### Tail bounds at one level -/

theorem accP_ge (hU : Unitaries U) (hN : 0 < N) (ℓ : ℕ) (hp : 1 / 4 ≤ pBar B S U ℓ) :
    1 - 16 / N ≤ accP B S N U ℓ := by
  set pb := pBar B S U ℓ
  have hp1 : pb ≤ 1 := pBar_le_one B S hU ℓ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrej : 1 - accP B S N U ℓ ≤ 16 / N := by
    have hsplit := cVal_two pb 0 1 N
    simp only [zero_mul, one_mul, zero_add] at hsplit
    rw [accP, ← hsplit]
    refine (cVal_mono (pBar_nonneg B S ℓ) hp1 (g := fun a => if (N : ℝ) / 8 ≤ |(a : ℝ) - N * pb| then 1 else 0)
      (fun a => ?_) N 0).trans ((cVal_cheb (pBar_nonneg B S ℓ) hp1 N (N / 8) (by positivity)).trans ?_)
    · split_ifs with h1 h2 h2 <;> try norm_num
      exfalso; apply h2
      have : (8 * a : ℝ) < N := by exact_mod_cast (not_le.1 h1)
      rw [abs_sub_comm, le_abs]; left; nlinarith
    · rw [div_le_div_iff₀ (by positivity) hNr]
      have : pb * (1 - pb) ≤ 1 / 4 := by nlinarith [sq_nonneg (pb - 1 / 2)]
      nlinarith
  linarith

theorem accP_le (hU : Unitaries U) (hN : 0 < N) (ℓ : ℕ) (hp : pBar B S U ℓ ≤ 1 / 64) :
    accP B S N U ℓ ≤ 84 * pBar B S U ℓ / N := by
  set pb := pBar B S U ℓ
  have hp0 : 0 ≤ pb := pBar_nonneg B S ℓ
  have hp1 : pb ≤ 1 := pBar_le_one B S hU ℓ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (cVal_mono hp0 hp1 (g := fun a => if 7 * (N : ℝ) / 64 ≤ |(a : ℝ) - N * pb| then 1 else 0)
    (fun a => ?_) N 0).trans ((cVal_cheb hp0 hp1 N (7 * N / 64) (by positivity)).trans ?_)
  · split_ifs with h1 h2 h2 <;> try norm_num
    exfalso; apply h2
    have : (N : ℝ) ≤ 8 * a := by exact_mod_cast h1
    rw [le_abs]; left; nlinarith
  · rw [div_le_div_iff₀ (by positivity) hNr]
    have : 1 - pb ≤ 1 := by linarith
    nlinarith [mul_nonneg hp0 hNr.le]

end

end QCertBench.VTAAPORT
