import QCertBench.MMW.Statement

/-!
# MMW: Kale07 Lemma 3 (proof of `PrimalFromFailure`)

The thesis's proof (p. 37) takes the LP `max Σ_j (A_j • X) y_j` subject to `b · y ≤ α`, `y ≥ 0`
and its dual `min αφ` subject to `b_j φ ≥ A_j • X`, `φ ≥ 0`: the LP optimum is below `C • X`, so by
LP duality a dual optimum `φ*` has `αφ* < C • X`, and `φ* ≥ 1` from the constraint `A_1 = I`,
`b_1 = R`; then `X* = X/φ*`.

Here (route change, `ITEM.md` R5) the certificate `φ` is built directly from the one-constraint
polytope `D_α` (Mathlib's Farkas lemma needs a closed cone). Write `a_j = A_j • X`, `c = C • X`.
* **Directions** (`dir_nonpos`): if `d ≥ 0` and `b · d ≤ 0`, then `a · d ≤ 0`; otherwise
  `y⁰ + t d` with `y⁰ ∈ D_α` and `t = −gap(y⁰)/(a · d)` lies in `P_0(X)`. With `d = e_j` this gives
  `a_j ≤ 0` when `b_j ≤ 0`; with `d = e_i/b_i + e_j/|b_j|` it gives `a_i/b_i ≤ a_j/b_j` when
  `b_i > 0 > b_j`.
* **Vertices** (`vertex_lt`): `y = (α/b_j) e_j` lies in `D_α` when `α/b_j ≥ 0`, so
  `α a_j/b_j < c`.
* **The certificate**: for `α ≥ 0`, `φ = max_{b_i>0} a_i/b_i`; for `α < 0`, `φ = min_{b_j<0} a_j/b_j`
  (`D_α ≠ ∅` makes some `b_j` negative). Then `a_j ≤ φ b_j` for all `j`, `φα < c` and `φ ≥ 1`
  (`a_{j₀}/b_{j₀} = R/R = 1`), and `s = 1/φ`.
-/

namespace QCertBench.MMW

open Matrix
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
lemma sum_single_mul (j : κ) (t : ℝ) (f : κ → ℝ) :
    ∑ k, (Pi.single j t : κ → ℝ) k * f k = t * f j := by
  simp [Pi.single_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma mul_sum_single (j : κ) (t : ℝ) (f : κ → ℝ) :
    ∑ k, f k * (Pi.single j t : κ → ℝ) k = f j * t := by
  simp [Pi.single_apply]

namespace SDP

variable (P : SDP ι κ)

omit [DecidableEq ι] [DecidableEq κ] in
lemma gap_add (y d : κ → ℝ) (X : Matrix ι ι ℂ) :
    P.gap (y + d) X = P.gap y X + ∑ k, d k * ip (P.A k) X := by
  simp only [gap, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma dualValue_add (y d : κ → ℝ) : P.dualValue (y + d) = P.dualValue y + ∑ k, P.b k * d k := by
  simp only [dualValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Directions of `D_α`**: if `P_0(X)` is empty and `D_α` is not, every direction `d ≥ 0` with
`b · d ≤ 0` has `a · d ≤ 0`. -/
lemma dir_nonpos {α : ℝ} {X : Matrix ι ι ℂ} (hne : (P.dualBox α).Nonempty)
    (hempty : P.polytope α 0 X = ∅) (d : κ → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hb : ∑ k, P.b k * d k ≤ 0) : ∑ k, d k * ip (P.A k) X ≤ 0 := by
  obtain ⟨y0, hy0, hv0⟩ := hne
  have hg0 : P.gap y0 X < 0 := by
    by_contra h
    have : y0 ∈ P.polytope α 0 X := ⟨⟨hy0, hv0⟩, by linarith [not_lt.1 h]⟩
    rw [hempty] at this
    exact this
  by_contra hpos
  push Not at hpos
  set s := ∑ k, d k * ip (P.A k) X
  set t := -P.gap y0 X / s
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have hmem : y0 + t • d ∈ P.polytope α 0 X := by
    refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (hy0 k) (mul_nonneg ht (hd k))
    · rw [dualValue_add]
      have : ∑ k, P.b k * (t • d) k = t * ∑ k, P.b k * d k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      nlinarith
    · rw [gap_add]
      have : ∑ k, (t • d) k * ip (P.A k) X = t * s := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      have : t * s = -P.gap y0 X := div_mul_cancel₀ _ hpos.ne'
      linarith
  rw [hempty] at hmem
  exact hmem

omit [DecidableEq ι] in
/-- **Vertices of `D_α`**: if `P_0(X)` is empty and `α/b_j ≥ 0`, then `α a_j/b_j < c`. -/
lemma vertex_lt {α : ℝ} {X : Matrix ι ι ℂ} (hempty : P.polytope α 0 X = ∅) (j : κ)
    (hbj : P.b j ≠ 0) (hpos : 0 ≤ α / P.b j) :
    α / P.b j * ip (P.A j) X < ip P.C X := by
  by_contra h
  push Not at h
  have hmem : Pi.single j (α / P.b j) ∈ P.polytope α 0 X := by
    refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
    · by_cases hk : k = j
      · subst hk
        simpa using hpos
      · simp [hk]
    · rw [dualValue, mul_sum_single]
      rw [mul_div_cancel₀ _ hbj]
    · rw [gap, sum_single_mul]
      linarith
  rw [hempty] at hmem
  exact hmem

end SDP

lemma ip_smul (A X : Matrix ι ι ℂ) (s : ℝ) : ip A (s • X) = s * ip A X := by
  simp [ip, Matrix.trace_smul]

/-- **Kale07 Lemma 3.** -/
theorem primalFromFailure : PrimalFromFailure.{u, v} := by
  intro ι κ _ _ _ P j₀ R α X _ hA0 hb0 hR hX htr hne hempty
  classical
  set a : κ → ℝ := fun j => ip (P.A j) X with ha
  set c := ip P.C X
  have ha0 : a j₀ = R := by
    simp only [ha, hA0, ip, one_mul, htr, Complex.ofReal_re]
  -- directions
  have hzero : ∀ j, P.b j ≤ 0 → a j ≤ 0 := by
    intro j hbj
    have := P.dir_nonpos hne hempty (Pi.single j 1) (fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]) (by rw [mul_sum_single]; linarith)
    rwa [sum_single_mul, one_mul] at this
  have hpair : ∀ i j, 0 < P.b i → P.b j < 0 → a i / P.b i ≤ a j / P.b j := by
    intro i j hbi hbj
    have hij : i ≠ j := fun h => by subst h; linarith
    set d : κ → ℝ := Pi.single i (1 / P.b i) + Pi.single j (1 / -P.b j)
    have hd : ∀ k, 0 ≤ d k := fun k => by
      simp only [d, Pi.add_apply]
      refine add_nonneg ?_ ?_
      · by_cases hk : k = i
        · subst hk; simp [hbi.le]
        · simp [hk]
      · by_cases hk : k = j
        · subst hk; simp; linarith
        · simp [hk]
    have hbd : ∑ k, P.b k * d k = 0 := by
      simp only [d, Pi.add_apply, mul_add, Finset.sum_add_distrib, mul_sum_single]
      field_simp [hbi.ne', hbj.ne]
      norm_num
    have := P.dir_nonpos hne hempty d hd hbd.le
    simp only [d, Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_single_mul] at this
    have e1 : 1 / P.b i * ip (P.A i) X = a i / P.b i := by simp [ha]; ring
    have e2 : 1 / -P.b j * ip (P.A j) X = -(a j / P.b j) := by simp [ha]; ring
    rw [e1, e2] at this
    linarith
  -- the certificate
  have hcert : ∃ φ : ℝ, 1 ≤ φ ∧ (∀ j, a j ≤ φ * P.b j) ∧ φ * α < c := by
    by_cases hα : 0 ≤ α
    · set Sp := Finset.univ.filter fun j => 0 < P.b j
      have hj₀ : j₀ ∈ Sp := by simp [Sp, hb0, hR]
      obtain ⟨i, hi, hmax⟩ := Sp.exists_mem_eq_sup' ⟨j₀, hj₀⟩ fun j => a j / P.b j
      have hbi : 0 < P.b i := (Finset.mem_filter.1 hi).2
      set φ := Sp.sup' ⟨j₀, hj₀⟩ fun j => a j / P.b j
      refine ⟨φ, ?_, fun j => ?_, ?_⟩
      · have := Sp.le_sup' (fun j => a j / P.b j) hj₀
        simp only [ha0, hb0, div_self hR.ne'] at this
        exact this
      · rcases lt_trichotomy (P.b j) 0 with hbj | hbj | hbj
        · have h1 := hpair i j hbi hbj
          rw [← hmax] at h1
          have := (le_div_iff_of_neg hbj).1 h1
          linarith
        · rw [hbj, mul_zero]
          exact hzero j hbj.le
        · have h1 := Sp.le_sup' (fun j => a j / P.b j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbj⟩)
          exact (div_le_iff₀ hbj).1 h1
      · have hv := P.vertex_lt hempty i hbi.ne' (div_nonneg hα hbi.le)
        rw [hmax]
        calc a i / P.b i * α = α / P.b i * ip (P.A i) X := by simp only [ha]; ring
          _ < c := hv
    · push Not at hα
      have hneg : ∃ j, P.b j < 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨y0, hy0, hv0⟩ := hne
        have : 0 ≤ P.dualValue y0 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hall k) (hy0 k)
        linarith
      obtain ⟨jn, hjn⟩ := hneg
      set Sn := Finset.univ.filter fun j => P.b j < 0
      have hjnS : jn ∈ Sn := by simp [Sn, hjn]
      obtain ⟨j, hj, hmin⟩ := Sn.exists_mem_eq_inf' ⟨jn, hjnS⟩ fun j => a j / P.b j
      have hbj : P.b j < 0 := (Finset.mem_filter.1 hj).2
      set φ := Sn.inf' ⟨jn, hjnS⟩ fun j => a j / P.b j
      refine ⟨φ, ?_, fun k => ?_, ?_⟩
      · have h1 := hpair j₀ j (by rw [hb0]; exact hR) hbj
        rw [ha0, hb0, div_self hR.ne', ← hmin] at h1
        exact h1
      · rcases lt_trichotomy (P.b k) 0 with hbk | hbk | hbk
        · have h1 := Sn.inf'_le (fun j => a j / P.b j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbk⟩)
          have := (le_div_iff_of_neg hbk).1 h1
          linarith
        · rw [hbk, mul_zero]
          exact hzero k hbk.le
        · have h1 := hpair k j hbk hbj
          rw [← hmin] at h1
          exact (div_le_iff₀ hbk).1 h1
      · have hv := P.vertex_lt hempty j hbj.ne (div_nonneg_of_nonpos hα.le hbj.le)
        rw [hmin]
        calc a j / P.b j * α = α / P.b j * ip (P.A j) X := by simp only [ha]; ring
          _ < c := hv
  obtain ⟨φ, hφ1, hφb, hφc⟩ := hcert
  have hφ0 : 0 < φ := by linarith
  refine ⟨1 / φ, by positivity, by rw [div_le_one hφ0]; exact hφ1, ⟨hX.smul (by positivity), ?_⟩, ?_⟩
  · intro j
    rw [ip_smul]
    have := hφb j
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hφ0]
    linarith
  · rw [SDP.primalValue, ip_smul, div_mul_eq_mul_div, one_mul, le_div_iff₀ hφ0]
    linarith

end QCertBench.MMW
