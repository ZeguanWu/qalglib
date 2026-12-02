import QCertBench.APPROXTAYLOR.Comb

/-!
# APPROXTAYLOR: Theorem 68

`core68`, when every `[x_j − r_j − δ_j, x_j + r_j + δ_j]` lies in `[−1, 1]` and `ε < B`: the proof's
`f_j` from Corollary 66 at `(x_j, r_j, δ)` and precision `ε/(4J)`, applied to the series around `x_j`
(which equals `f` on `[x_j − r_j − δ/2, x_j + r_j + δ/2]`, R9); the sign polynomials of `GSLW` Lemma 25
at `x − g_j` with gap `δ/2` and precision `ε/(6JB)`; the induction `comb_bounds`; and the final rescaling
by `m/(m + ε/(4J))`, `m = sup_{I+[−δ/2,δ/2]} |f|`, which gives the printed bound `|P| ≤ m` (R12,
APPROXTAYLOR-7). `theorem68`: `P = 0` for `ε ≥ B`; otherwise `core68` after `x ↦ x/5` (R13).
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial

noncomputable section

/-- The body of `Corollary66` for a fixed constant `C`. -/
def Cor66At (C : ℝ) : Prop :=
  ∀ x₀ r δ : ℝ, x₀ ∈ Set.Icc (-1 : ℝ) 1 → r ∈ Set.Ioc (0 : ℝ) 2 → δ ∈ Set.Ioc 0 r →
    ∀ (f : ℝ → ℂ) (a : ℕ → ℂ) (B : ℝ), 0 < B → LocalTaylor x₀ (r + δ) B f a →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * B) →
      ∃ P : ℂ[X], (P.natDegree : ℝ) ≤ C * (1 / δ * max 1 (Real.log (B / ε))) ∧
        (∀ x ∈ Set.Icc (x₀ - r) (x₀ + r), ‖f x - P.eval (x : ℂ)‖ ≤ ε) ∧
        (∀ M : ℝ, (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ M) →
          ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ ε + M) ∧
        (∀ y ∈ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2), ‖f y‖ ≤ B) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (x₀ - r - δ / 2) (x₀ + r + δ / 2),
          ‖P.eval (x : ℂ)‖ ≤ ε

theorem cor66At : ∃ C, Cor66At C := corollary66

/-- **Theorem 68 inside `[−1, 1]`**, for `ε < B`. -/
theorem core68 {K66 K25 : ℝ} (h66 : Cor66At K66) (h25 : Sign25 K25)
    {J : ℕ} {x r d : ℕ → ℝ} {δ : ℝ} (hJ : 1 ≤ J)
    (hrange : ∀ j < J, x j ∈ Set.Icc (-1 : ℝ) 1 ∧ r j ∈ Set.Ioc (0 : ℝ) 2 ∧ d j ∈ Set.Ioc (0 : ℝ) 1 ∧
      d j ≤ r j)
    (hleast : IsLeast (d '' Set.Iio J ∪ (fun j => |gapAt x r j|) '' {j | j + 1 < J}) δ) (hδ : 0 < δ)
    (hends : ∀ j, j + 1 < J → x j - r j ≤ x (j + 1) - r (j + 1) ∧ x j + r j ≤ x (j + 1) + r (j + 1))
    (hinside : ∀ j < J, -1 ≤ x j - r j - d j ∧ x j + r j + d j ≤ 1)
    {f : ℝ → ℂ} {a : ℕ → ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (hser : ∀ j < J, Summable (fun k : ℕ => ‖a j k‖ * (r j + d j) ^ k) ∧
      ∑' k : ℕ, ‖a j k‖ * (r j + d j) ^ k ≤ B ∧
      ∀ y ∈ Set.Icc (x j - r j - d j / 2) (x j + r j + d j / 2) ∩ unionIcc J x r (δ / 2),
        f y = ∑' k : ℕ, a j k * ((y - x j : ℝ) : ℂ) ^ k)
    {ε : ℝ} (hε : 0 < ε) (hεB : ε < B) (hεJ : ε ≤ 1 / (2 * B * J)) :
    ∃ P : ℂ[X],
      (P.natDegree : ℝ) ≤ (8 * max K66 0 + 24 * max K25 0) * (J / δ * max 1 (Real.log (B * J / ε))) ∧
      (∀ y ∈ unionIcc J x r 0, ‖f y - P.eval (y : ℂ)‖ ≤ ε) ∧
      (∀ M : ℝ, (∀ y ∈ unionIcc J x r (δ / 2), ‖f y‖ ≤ M) →
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (y : ℂ)‖ ≤ M) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1 \ unionIcc J x r (δ / 2), ‖P.eval (y : ℂ)‖ ≤ ε := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hδd : ∀ j < J, δ ≤ d j := fun j hj => hleast.2 (Or.inl ⟨j, hj, rfl⟩)
  have hgap : ∀ j, j + 1 < J → δ ≤ |gapAt x r j| := fun j hj => hleast.2 (Or.inr ⟨j, hj, rfl⟩)
  have hin : ∀ j < J, -1 ≤ x j - r j ∧ x j + r j ≤ 1 := by
    intro j hj
    have h := hinside j hj
    have hd := (hrange j hj).2.2.1.1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  -- the series around each centre, equal to `f` near its interval
  set F : ℕ → ℝ → ℂ := fun j y => ∑' k, a j k * ((y - x j : ℝ) : ℂ) ^ k with hFdef
  have hwin : ∀ j < J, ∀ y ∈ Set.Icc (x j - r j - δ / 2) (x j + r j + δ / 2), f y = F j y := by
    intro j hj y hy
    have hd := hδd j hj
    exact (hser j hj).2.2 y ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨j, hj, hy⟩⟩
  have hLT : ∀ j < J, LocalTaylor (x j) (r j + δ) B (F j) (a j) := by
    intro j hj
    obtain ⟨hs, hsB, -⟩ := hser j hj
    have h0 : 0 ≤ r j + δ := by linarith [(hrange j hj).2.1.1]
    have hle : r j + δ ≤ r j + d j := by linarith [hδd j hj]
    refine ⟨summable_norm_mul_pow_of_le h0 hle hs, (tsum_norm_mul_pow_le h0 hle hs).trans hsB, ?_⟩
    intro s _
    simp only [hFdef, add_sub_cancel_left]
  have hFB : ∀ j < J, ∀ y ∈ Set.Icc (x j - r j - δ / 2) (x j + r j + δ / 2), ‖F j y‖ ≤ B :=
    fun j hj y hy => (hLT j hj).norm_le' ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hfIδ : ∀ y ∈ unionIcc J x r (δ / 2), ‖f y‖ ≤ B := by
    rintro y ⟨j, hj, hy⟩
    rw [hwin j hj y hy]
    exact hFB j hj y hy
  -- `m = sup_{I + [−δ/2, δ/2]} |f|`
  set Iδ := unionIcc J x r (δ / 2) with hIδ
  have hx0 : x 0 ∈ Iδ := by
    have hr0 := (hrange 0 (by omega)).2.1.1
    exact ⟨0, by omega, by linarith, by linarith⟩
  set m := sSup ((fun y => ‖f y‖) '' Iδ) with hmdef
  have hne : ((fun y => ‖f y‖) '' Iδ).Nonempty := ⟨_, x 0, hx0, rfl⟩
  have hbdd : BddAbove ((fun y => ‖f y‖) '' Iδ) := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact hfIδ y hy⟩
  have hfm : ∀ y ∈ Iδ, ‖f y‖ ≤ m := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hmB : m ≤ B := csSup_le hne (by rintro _ ⟨y, hy, rfl⟩; exact hfIδ y hy)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hfm _ hx0)
  -- the precisions
  set ε₁ := ε / (4 * J) with hε₁def
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁ε : ε₁ ≤ ε := by
    rw [hε₁def, div_le_iff₀ (by positivity)]
    nlinarith
  have hε₁B : ε₁ ≤ 1 / (2 * B) := by
    refine hε₁ε.trans (hεJ.trans ?_)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  set η := ε / (6 * J * B) with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by
    rw [hηdef, div_lt_iff₀ (by positivity)]
    nlinarith
  have hηe : η / 2 * (3 * B) ≤ ε₁ := by
    apply le_of_eq
    rw [hηdef, hε₁def]
    field_simp
    ring
  -- the polynomials `f_j` of Corollary 66
  set XP := max K66 0 * (1 / δ * max 1 (Real.log (B / ε₁))) with hXPdef
  have hA0 : 0 ≤ 1 / δ * max 1 (Real.log (B / ε₁)) :=
    mul_nonneg (by positivity) (by linarith [le_max_left 1 (Real.log (B / ε₁))])
  have hXP0 : 0 ≤ XP := mul_nonneg (le_max_right _ _) hA0
  have hPex : ∀ j, ∃ Q : ℂ[X], Q.natDegree ≤ ⌊XP⌋₊ ∧ (j < J →
      (∀ y ∈ Set.Icc (x j - r j) (x j + r j), ‖f y - Q.eval (y : ℂ)‖ ≤ ε₁) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖Q.eval (y : ℂ)‖ ≤ m + ε₁) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ∉ Set.Icc (x j - r j - δ / 2) (x j + r j + δ / 2) →
        ‖Q.eval (y : ℂ)‖ ≤ ε₁) := by
    intro j
    by_cases hj : j < J
    · obtain ⟨hxj, hrj, -, hdr⟩ := hrange j hj
      obtain ⟨Q, hQdeg, h62, h63, -, h64⟩ := h66 (x j) (r j) δ hxj hrj ⟨hδ, (hδd j hj).trans hdr⟩
        (F j) (a j) B hB (hLT j hj) ε₁ hε₁0 hε₁B
      refine ⟨Q, Nat.le_floor (hQdeg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0)),
        fun _ => ⟨fun y hy => ?_, fun y hy => ?_, fun y hy hny => h64 y ⟨hy, hny⟩⟩⟩
      · rw [hwin j hj y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
        exact h62 y hy
      · have := h63 m (fun z hz => by rw [← hwin j hj z hz]; exact hfm z ⟨j, hj, hz⟩) y hy
        linarith
    · exact ⟨0, by simp, fun h => absurd h hj⟩
  choose P hPdeg hPprops using hPex
  -- the sign polynomials of Lemma 25, shifted to `g_j`
  obtain ⟨P25, -, h25deg, h25bd, h25sgn⟩ := h25 (δ / 2) η (by positivity) hη0 hη1
  set S : ℕ → ℝ[X] := fun j => P25.comp (X - C (gmid x r j)) with hSdef
  have hSev : ∀ j y, (S j).eval y = P25.eval (y - gmid x r j) := by
    intro j y
    simp [hSdef, eval_comp]
  have hSdeg : ∀ j, (S j).natDegree ≤ P25.natDegree := by
    intro j
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]
  have hgm : ∀ j, j + 1 < J → gmid x r j ∈ Set.Icc (-1 : ℝ) 1 := by
    intro j hj
    have h1 := hin j (by omega)
    have h2 := hin (j + 1) hj
    have hr1 := (hrange j (by omega)).2.1.1
    have hr2 := (hrange (j + 1) hj).2.1.1
    unfold gmid
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hS1 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(S j).eval y| ≤ 1 := by
    intro j hj y hy
    rw [hSev]
    have hg := hgm j hj
    exact h25bd _ ⟨by linarith [hy.1, hg.2], by linarith [hy.2, hg.1]⟩
  have hS2 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, y ≤ gmid x r j - δ / 2 →
      |(S j).eval y + 1| ≤ η := by
    intro j hj y hy hyg
    rw [hSev]
    have hg := hgm j hj
    have h := h25sgn (y - gmid x r j)
      ⟨⟨by linarith [hy.1, hg.2], by linarith [hy.2, hg.1]⟩, fun h => by linarith [h.1]⟩
    rw [Real.sign_of_neg (by linarith), sub_neg_eq_add] at h
    exact h
  have hS3 : ∀ j, j + 1 < J → ∀ y ∈ Set.Icc (-1 : ℝ) 1, gmid x r j + δ / 2 ≤ y →
      |(S j).eval y - 1| ≤ η := by
    intro j hj y hy hyg
    rw [hSev]
    have hg := hgm j hj
    have h := h25sgn (y - gmid x r j)
      ⟨⟨by linarith [hy.1, hg.2], by linarith [hy.2, hg.1]⟩, fun h => by linarith [h.2]⟩
    rw [Real.sign_of_pos (by linarith)] at h
    exact h
  have hfI : ∀ j < J, ∀ y ∈ Set.Icc (x j - r j) (x j + r j), ‖f y‖ ≤ m :=
    fun j hj y hy => hfm y ⟨j, hj, by linarith [hy.1], by linarith [hy.2]⟩
  -- the induction, at `k = J − 1`
  obtain ⟨hba, hbb, hbc⟩ := comb_bounds (J := J) (x := x) (r := r) hδ hends hgap hin (f := f) (m := m)
    (e := ε₁) (B := B) (η := η) hmB (hε₁ε.trans hεB.le) hε₁0.le hη0.le hηe hfI (P := P) (S := S)
    (fun j hj => (hPprops j hj).1) (fun j hj => (hPprops j hj).2.1) (fun j hj => (hPprops j hj).2.2)
    hS1 hS2 hS3 (J - 1) (by omega)
  set G := comb P S (J - 1) with hGdef
  have hJc : ((J - 1 : ℕ) : ℝ) + 1 = J := by
    rw [Nat.cast_sub hJ]
    push_cast
    ring
  rw [hJc] at hba
  -- the final rescaling `λ = m/(m + ε₁)`
  set lam := m / (m + ε₁) with hlamdef
  have hmε : 0 < m + ε₁ := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg hm0 hmε.le
  have hlam1 : lam ≤ 1 := by rw [hlamdef, div_le_one hmε]; linarith
  have hlamb : lam * (m + ε₁) = m := by rw [hlamdef]; field_simp
  have hev : ∀ y : ℝ, (C ((lam : ℝ) : ℂ) * G).eval (y : ℂ) = (lam : ℂ) * G.eval (y : ℂ) := by
    intro y
    rw [eval_mul, eval_C]
  have hnorm : ∀ y : ℝ, ‖(C ((lam : ℝ) : ℂ) * G).eval (y : ℂ)‖ = lam * ‖G.eval (y : ℂ)‖ := by
    intro y
    rw [hev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0]
  refine ⟨C ((lam : ℝ) : ℂ) * G, ?_, ?_, ?_, ?_⟩
  · -- the degree
    set N := ⌊XP⌋₊ + P25.natDegree with hNdef
    have hdegG : G.natDegree ≤ (2 * (J - 1) + 1) * N :=
      natDegree_comb (fun j => (hPdeg j).trans (Nat.le_add_right _ _))
        (fun j => (hSdeg j).trans (Nat.le_add_left _ _)) (J - 1)
    have hdeg1 : (C ((lam : ℝ) : ℂ) * G).natDegree ≤ 2 * J * N :=
      (natDegree_C_mul_le _ _).trans (hdegG.trans (Nat.mul_le_mul_right _ (by omega)))
    set L := Real.log (B * J / ε) with hLdef
    set A := max 1 L with hAdef
    have hBJ : 1 < B * J / ε := by rw [lt_div_iff₀ hε]; nlinarith
    have hA1 : 1 ≤ A := le_max_left _ _
    have hLA : L ≤ A := le_max_right _ _
    have hlog4 : Real.log (B / ε₁) ≤ 4 * A := by
      have e : B / ε₁ = 4 * (B * J / ε) := by rw [hε₁def]; field_simp
      rw [e, Real.log_mul (by norm_num) (div_pos (mul_pos hB hJ0) hε).ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hlog6 : Real.log (1 / η) ≤ 6 * A := by
      have e : 1 / η = 6 * (B * J / ε) := by rw [hηdef]; field_simp
      rw [e, Real.log_mul (by norm_num) (div_pos (mul_pos hB hJ0) hε).ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    have hK66 : 0 ≤ max K66 0 := le_max_right _ _
    have hK25 : 0 ≤ max K25 0 := le_max_right _ _
    have hXPb : XP ≤ max K66 0 * (4 * A / δ) := by
      rw [hXPdef]
      apply mul_le_mul_of_nonneg_left _ hK66
      rw [one_div_mul_eq_div]
      apply div_le_div_of_nonneg_right _ hδ.le
      exact max_le (by linarith) hlog4
    have hlog1 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
    have h25b : (P25.natDegree : ℝ) ≤ max K25 0 * (12 * A / δ) := by
      refine h25deg.trans ?_
      calc K25 * (Real.log (1 / η) / (δ / 2)) ≤ max K25 0 * (Real.log (1 / η) / (δ / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max K25 0 * (12 * A / δ) := by
            apply mul_le_mul_of_nonneg_left _ hK25
            rw [div_div_eq_mul_div]
            apply div_le_div_of_nonneg_right _ hδ.le
            linarith
    have hNb : (N : ℝ) ≤ max K66 0 * (4 * A / δ) + max K25 0 * (12 * A / δ) := by
      rw [hNdef]
      push_cast
      linarith [Nat.floor_le hXP0]
    calc ((C ((lam : ℝ) : ℂ) * G).natDegree : ℝ) ≤ ((2 * J * N : ℕ) : ℝ) := by exact_mod_cast hdeg1
      _ = 2 * J * (N : ℝ) := by push_cast; ring
      _ ≤ 2 * J * (max K66 0 * (4 * A / δ) + max K25 0 * (12 * A / δ)) :=
          mul_le_mul_of_nonneg_left hNb (by positivity)
      _ = (8 * max K66 0 + 24 * max K25 0) * (J / δ * A) := by ring
  · -- the first bound, on `I`
    rintro y ⟨j, hj, hy⟩
    simp only [sub_zero, add_zero] at hy
    have hy1 : y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hy.1, (hin j hj).1], by linarith [hy.2, (hin j hj).2]⟩
    have h1 := hba y ⟨j, by omega, hy⟩
    have h2 := hbb y hy1
    rw [hev]
    have e : f y - (lam : ℂ) * G.eval (y : ℂ) =
        (f y - G.eval (y : ℂ)) + ((1 - lam : ℝ) : ℂ) * G.eval (y : ℂ) := by push_cast; ring
    rw [e]
    have h3 : ‖((1 - lam : ℝ) : ℂ) * G.eval (y : ℂ)‖ ≤ ε₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc (1 - lam) * ‖G.eval (y : ℂ)‖ ≤ (1 - lam) * (m + ε₁) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = ε₁ := by linarith
    have h4 : (J : ℝ) * ε₁ + ε₁ ≤ ε := by
      rw [hε₁def]
      have e2 : (J : ℝ) * (ε / (4 * J)) + ε / (4 * J) = ε * (J + 1) / (4 * J) := by
        field_simp
      rw [e2, div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖(f y - G.eval (y : ℂ)) + ((1 - lam : ℝ) : ℂ) * G.eval (y : ℂ)‖
        ≤ ‖f y - G.eval (y : ℂ)‖ + ‖((1 - lam : ℝ) : ℂ) * G.eval (y : ℂ)‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  · -- the second bound, `|P| ≤ sup |f|`
    intro M hM y hy
    rw [hnorm]
    have hmM : m ≤ M := csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)
    calc lam * ‖G.eval (y : ℂ)‖ ≤ lam * (m + ε₁) := mul_le_mul_of_nonneg_left (hbb y hy) hlam0
      _ = m := hlamb
      _ ≤ M := hmM
  · -- the third bound, away from `I + [−δ/2, δ/2]`
    intro y hy
    rw [hnorm]
    have h := hbc y hy.1 (fun i hi hmem => hy.2 ⟨i, by omega, hmem⟩)
    calc lam * ‖G.eval (y : ℂ)‖ ≤ 1 * ε₁ := mul_le_mul hlam1 h (norm_nonneg _) zero_le_one
      _ ≤ ε := by linarith

theorem mem_unionIcc_fifth {J : ℕ} {x r : ℕ → ℝ} {w y : ℝ} :
    y ∈ unionIcc J (fun j => x j / 5) (fun j => r j / 5) w ↔ 5 * y ∈ unionIcc J x r (5 * w) := by
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    dsimp only at h1 h2
    exact ⟨j, hj, by linarith, by linarith⟩
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j, hj, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- **`GSLW` (arXiv:1806.01838v1) Theorem 68**, with nondecreasing interval ends (R8–R14). -/
theorem theorem68 : Theorem68 := by
  obtain ⟨K66, h66⟩ := cor66At
  obtain ⟨K25, h25⟩ := sign25
  have hK : 0 ≤ 8 * max K66 0 + 24 * max K25 0 := by
    have := le_max_right K66 0
    have := le_max_right K25 0
    linarith
  refine ⟨5 * (8 * max K66 0 + 24 * max K25 0), ?_⟩
  intro J x r d δ hJ hrange hmono hnonadj hleast hδ hends f a B hB hser ε hε hεJ
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hδd : ∀ j < J, δ ≤ d j := fun j hj => hleast.2 (Or.inl ⟨j, hj, rfl⟩)
  have hA1 : 1 ≤ max 1 (Real.log (B * J / ε)) := le_max_left _ _
  by_cases hdeg : B ≤ ε
  · -- `P = 0`: `|f| ≤ B ≤ ε` on `I`
    have hx0 : x 0 ∈ unionIcc J x r (δ / 2) := by
      have hr0 := (hrange 0 (by omega)).2.1.1
      exact ⟨0, by omega, by linarith, by linarith⟩
    refine ⟨0, ?_, ?_, fun M hM y _ => ?_, fun y _ => ?_⟩
    · rw [natDegree_zero, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hK) (mul_nonneg (by positivity) (by linarith))
    · rintro y ⟨j, hj, hy⟩
      simp only [sub_zero, add_zero] at hy
      obtain ⟨hs, hsB, hid⟩ := hser j hj
      have hd := (hrange j hj).2.2.1.1
      have hdδ := hδd j hj
      rw [eval_zero, sub_zero, hid y ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
        ⟨j, hj, by linarith [hy.1], by linarith [hy.2]⟩⟩]
      have hyx : |y - x j| ≤ r j + d j := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ((norm_series_le hyx hs).trans hsB).trans hdeg
    · rw [eval_zero, norm_zero]
      exact (norm_nonneg _).trans (hM _ hx0)
    · rw [eval_zero, norm_zero]
      exact hε.le
  · have hεB : ε < B := not_le.mp hdeg
    -- the data rescaled by `1/5`
    set x' : ℕ → ℝ := fun j => x j / 5 with hx'
    set r' : ℕ → ℝ := fun j => r j / 5 with hr'
    set d' : ℕ → ℝ := fun j => d j / 5 with hd'
    have hgap' : ∀ j, |gapAt x' r' j| = |gapAt x r j| / 5 := by
      intro j
      have : gapAt x' r' j = gapAt x r j / 5 := by simp only [gapAt, hx', hr']; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hleast' : IsLeast (d' '' Set.Iio J ∪ (fun j => |gapAt x' r' j|) '' {j | j + 1 < J}) (δ / 5) := by
      refine ⟨?_, ?_⟩
      · rcases hleast.1 with ⟨j, hj, hjδ⟩ | ⟨j, hj, hjδ⟩
        · exact Or.inl ⟨j, hj, by simp only [hd']; rw [hjδ]⟩
        · have hjδ' : |gapAt x r j| = δ := hjδ
          exact Or.inr ⟨j, hj, by simp only; rw [hgap', hjδ']⟩
      · rintro z (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · have := hleast.2 (Or.inl ⟨j, hj, rfl⟩)
          simp only [hd']
          linarith
        · have := hleast.2 (Or.inr ⟨j, hj, rfl⟩)
          simp only
          rw [hgap']
          linarith
    have hser' : ∀ j < J, Summable (fun k : ℕ => ‖a j k * (5 : ℂ) ^ k‖ * (r' j + d' j) ^ k) ∧
        ∑' k : ℕ, ‖a j k * (5 : ℂ) ^ k‖ * (r' j + d' j) ^ k ≤ B ∧
        ∀ y ∈ Set.Icc (x' j - r' j - d' j / 2) (x' j + r' j + d' j / 2) ∩ unionIcc J x' r' (δ / 5 / 2),
          (fun u => f (5 * u)) y = ∑' k : ℕ, a j k * (5 : ℂ) ^ k * ((y - x' j : ℝ) : ℂ) ^ k := by
      intro j hj
      obtain ⟨hs, hsB, hid⟩ := hser j hj
      have hw : (fun k : ℕ => ‖a j k * (5 : ℂ) ^ k‖ * (r' j + d' j) ^ k) =
          fun k => ‖a j k‖ * (r j + d j) ^ k := by
        funext k
        simp only [hr', hd']
        rw [norm_mul, norm_pow, show ‖(5 : ℂ)‖ = 5 by simp, mul_assoc, ← mul_pow]
        congr 2
        ring
      refine ⟨by rw [hw]; exact hs, by rw [hw]; exact hsB, ?_⟩
      intro y ⟨hy1, hy2⟩
      have hy2' := mem_unionIcc_fifth.mp hy2
      rw [show 5 * (δ / 5 / 2) = δ / 2 by ring] at hy2'
      simp only [hx', hr', hd'] at hy1 ⊢
      rw [hid (5 * y) ⟨⟨by linarith [hy1.1], by linarith [hy1.2]⟩, hy2'⟩]
      refine tsum_congr fun k => ?_
      push_cast
      rw [mul_assoc, ← mul_pow]
      congr 2
      ring
    obtain ⟨Q, hQdeg, hQ1, hQ2, hQ3⟩ := core68 (J := J) (x := x') (r := r') (d := d') (δ := δ / 5)
      (f := fun u => f (5 * u)) (a := fun j k => a j k * (5 : ℂ) ^ k) h66 h25 hJ
      (fun j hj => by
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := hrange j hj
        simp only [hx', hr', hd']
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith⟩)
      hleast' (by positivity)
      (fun j hj => by
        obtain ⟨h1, h2⟩ := hends j hj
        simp only [hx', hr']
        exact ⟨by linarith, by linarith⟩)
      (fun j hj => by
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := hrange j hj
        simp only [hx', hr', hd']
        exact ⟨by linarith, by linarith⟩)
      hB hser' hε hεB hεJ
    refine ⟨Q.comp (C ((1 / 5 : ℝ) : ℂ) * X), ?_, fun y hy => ?_, fun M hM y hy => ?_, fun y hy => ?_⟩
    · have e : (J : ℝ) / (δ / 5) = 5 * (J / δ) := by field_simp
      calc ((Q.comp (C ((1 / 5 : ℝ) : ℂ) * X)).natDegree : ℝ) ≤ Q.natDegree := by
            exact_mod_cast natDegree_comp_fifth Q
        _ ≤ (8 * max K66 0 + 24 * max K25 0) * (J / (δ / 5) * max 1 (Real.log (B * J / ε))) := hQdeg
        _ = 5 * (8 * max K66 0 + 24 * max K25 0) * (J / δ * max 1 (Real.log (B * J / ε))) := by
            rw [e]; ring
    · rw [eval_comp_fifth]
      have hy' : y / 5 ∈ unionIcc J x' r' 0 := by
        rw [mem_unionIcc_fifth, show 5 * (y / 5) = y by ring, mul_zero]
        exact hy
      have h := hQ1 (y / 5) hy'
      simp only [show 5 * (y / 5) = y by ring] at h
      exact h
    · rw [eval_comp_fifth]
      refine hQ2 M (fun u hu => ?_) (y / 5) ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hu' := mem_unionIcc_fifth.mp hu
      rw [show 5 * (δ / 5 / 2) = δ / 2 by ring] at hu'
      exact hM (5 * u) hu'
    · rw [eval_comp_fifth]
      refine hQ3 (y / 5) ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, fun h => hy.2 ?_⟩
      have h' := mem_unionIcc_fifth.mp h
      rw [show 5 * (y / 5) = y by ring, show 5 * (δ / 5 / 2) = δ / 2 by ring] at h'
      exact h'

end

end QCertBench.APPROXTAYLOR
