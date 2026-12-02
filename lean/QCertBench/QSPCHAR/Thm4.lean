import QCertBench.QSPCHAR.Thm3
import QCertBench.QSPCHAR.Roots

/-!
# QSPCHAR: GSLW Theorem 4, as far as GSLW prove it

GSLW (arXiv:1806.01838v1) Theorem 4, p. 10.

* `theorem4Fwd`, "⟹" for both parts: GSLW's one line, the identity
  `P(x)P*(x) + (1 − x²)Q(x)Q*(x) = 1` for all `x ∈ ℂ`, read at real `x` and at `x = iy`.
* `theorem4BwdOddP`, "⟸" for the first part with `k` odd: GSLW's proof. `A = 1 − PP*` is a real
  even polynomial, `A(x) = Ã(x²)`; `Ã ≥ 0` on `[0, 1]`, `≤ 0` on `[1, ∞)` and `≥ 1` on `(−∞, 0]`
  (`P` odd), so `Ã = (1 − y)G` with `G ≥ 0` on `ℝ`, `G = WW*` (`sos`), and `Q := W(x²)`.
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set
open scoped ComplexOrder

/-- The identity (5) at `x = iy`. -/
theorem unit_at_I {P Q : ℂ[X]} (hU : unitExpr P Q = 1) (y : ℝ) :
    P.eval (I * y) * (conjPoly P).eval (I * y) +
      (1 + (y : ℂ) ^ 2) * (Q.eval (I * y) * (conjPoly Q).eval (I * y)) = 1 := by
  have := congrArg (eval (I * (y : ℂ))) hU
  simp only [unitExpr, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X] at this
  have hI : (1 : ℂ) - (I * y) ^ 2 = 1 + (y : ℂ) ^ 2 := by
    rw [mul_pow, I_sq]
    ring
  rw [hI] at this
  exact this

/-- `Q*(iy) = ± conj Q(iy)`, with the sign of `Q`'s parity. -/
theorem conjPoly_eval_I {d : ℤ} {Q : ℂ[X]} (h : Sh d Q) (y : ℝ) :
    (conjPoly Q).eval (I * y) = (if Even d then 1 else -1) * (starRingEnd ℂ) (Q.eval (I * y)) := by
  have hc : (starRingEnd ℂ) (I * (y : ℂ)) = -(I * y) := by simp
  rw [eval_conjPoly, hc, h.eval_neg, map_mul]
  split_ifs <;> simp

theorem real_identity {P Q : ℂ[X]} (hU : unitExpr P Q = 1) (x : ℝ) :
    ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1 := by
  have := eval_unitExpr_ofReal P Q x
  rw [hU, eval_one] at this
  exact_mod_cast this.symm

theorem theorem4Fwd : Theorem4Fwd := by
  intro k
  constructor
  · rintro P ⟨Q, hPQ⟩
    obtain ⟨-, hQ, hU⟩ := (props_iff_good k P Q).mp hPQ
    obtain ⟨hdeg, hpar, -⟩ := hPQ
    refine ⟨⟨hdeg.1, hpar.1⟩, fun x hx => ?_, fun x hx => ?_, fun hk x => ?_⟩
    · have h1 := real_identity hU x
      have h2 : 0 ≤ (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 :=
        mul_nonneg (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · have hx2 : 1 ≤ x ^ 2 := by
        rcases hx with hx | hx
        · simp only [mem_Iic] at hx; nlinarith
        · simp only [mem_Ici] at hx; nlinarith
      have h1 := real_identity hU x
      have h2 : (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      nlinarith [norm_nonneg (P.eval (x : ℂ))]
    · have hodd : ¬ Even ((k : ℤ) - 1) := by
        rw [Int.even_sub_one, not_not]
        exact_mod_cast hk.natCast
      have h1 := unit_at_I hU x
      simp only [conjPoly_eval_I hQ x, hodd, ↓reduceIte] at h1
      have h2 : P.eval (I * x) * (conjPoly P).eval (I * x) =
          ((1 + (1 + x ^ 2) * Complex.normSq (Q.eval (I * x)) : ℝ) : ℂ) := by
        push_cast
        rw [← Complex.mul_conj]
        linear_combination h1
      rw [h2, Complex.le_def]
      simp only [Complex.one_re, Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, and_true]
      have : 0 ≤ (1 + x ^ 2) * Complex.normSq (Q.eval (I * x)) :=
        mul_nonneg (by positivity) (Complex.normSq_nonneg _)
      linarith
  · rintro Q ⟨P, hPQ⟩
    obtain ⟨hP, hQ, hU⟩ := (props_iff_good k P Q).mp hPQ
    obtain ⟨hdeg, hpar, -⟩ := hPQ
    refine ⟨⟨hdeg.2, hpar.2⟩, fun x hx => ?_, fun hk x => ?_⟩
    · have h1 := real_identity hU x
      have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hs
      have hn : 0 ≤ √(1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hsq2 : (√(1 - x ^ 2) * ‖Q.eval (x : ℂ)‖) ^ 2 ≤ 1 := by
        rw [mul_pow, hsq]
        nlinarith [sq_nonneg ‖P.eval (x : ℂ)‖]
      nlinarith
    · have hkz : Odd (k : ℤ) := by exact_mod_cast hk.natCast
      have hev : Even ((k : ℤ) - 1) := Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr hkz)
      have hoddk : ¬ Even (k : ℤ) := Int.not_even_iff_odd.mpr hkz
      have h1 := unit_at_I hU x
      simp only [conjPoly_eval_I hQ x, conjPoly_eval_I hP x, hev, hoddk, ↓reduceIte] at h1
      have h2 : (1 + (x : ℂ) ^ 2) * Q.eval (I * x) * (conjPoly Q).eval (I * x) =
          ((1 + Complex.normSq (P.eval (I * x)) : ℝ) : ℂ) := by
        simp only [conjPoly_eval_I hQ x, hev, ↓reduceIte]
        push_cast
        rw [← Complex.mul_conj]
        linear_combination h1
      rw [h2, Complex.le_def]
      simp only [Complex.one_re, Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, and_true]
      linarith [Complex.normSq_nonneg (P.eval (I * x))]

theorem theorem4BwdOddP : Theorem4BwdOddP := by
  intro k hk P hCond
  obtain ⟨⟨hdeg, hpar⟩, hiva, hivb, -⟩ := hCond
  have hP : Sh (k : ℤ) P := (sh_iff P k).mpr ⟨hdeg, hpar⟩
  have hkz : Odd (k : ℤ) := by exact_mod_cast hk.natCast
  have hPodd : ∀ z, P.eval (-z) = -P.eval z := fun z => by
    simp only [hP.eval_neg, Int.not_even_iff_odd.mpr hkz, ↓reduceIte, neg_one_mul]
  -- `A = 1 − PP*` is real and even: `A(x) = t(x²)`.
  set A : ℂ[X] := 1 - P * conjPoly P with hA
  have hAc : conjPoly A = A := by simp [hA, mul_comm]
  obtain ⟨a, ha⟩ := exists_real_of_conjPoly_eq hAc
  have hAsh : Sh ((2 * k : ℕ) : ℤ) A := by
    have h1 : Sh ((k : ℤ) + k) (P * conjPoly P) := hP.mul hP.conjPoly
    have h2 : Sh ((2 * k : ℕ) : ℤ) (1 : ℂ[X]) :=
      sh_one.mono (by positivity) ⟨k, by push_cast; ring⟩
    exact h2.sub (h1.congr (by push_cast; ring))
  have hash : Sh ((2 * k : ℕ) : ℤ) a := fun n hn =>
    hAsh n (by rw [← ha, coeff_map, Complex.ofRealHom_eq_coe]; exact_mod_cast hn)
  have haeven : IsEvenPoly a := isEvenPoly_of_sh ⟨k, by push_cast; ring⟩ hash
  set t := contract 2 a
  have hat : expand ℝ 2 t = a := expand_contract_of_even haeven
  have htdeg : t.natDegree ≤ k := by
    have h1 := hash.natDegree_le
    rw [← hat, natDegree_expand] at h1
    omega
  have hb : ∀ (z : ℂ) (y : ℝ), z ^ 2 = y → ((t.eval y : ℝ) : ℂ) = A.eval z := by
    intro z y hzy
    rw [← ha, ← hat, Polynomial.map_expand, expand_eval, hzy, eval_map_ofReal]
  -- The signs of `t`.
  have hnonneg : ∀ y : ℝ, 0 ≤ y → t.eval y = 1 - ‖P.eval ((√y : ℝ) : ℂ)‖ ^ 2 := by
    intro y hy
    have h := hb ((√y : ℝ) : ℂ) y (by rw [← Complex.ofReal_pow, Real.sq_sqrt hy])
    simp only [hA, eval_sub, eval_one, eval_mul, mul_conjPoly_eval_ofReal] at h
    exact_mod_cast h
  have hneg : ∀ y : ℝ, y ≤ 0 → 1 ≤ t.eval y := by
    intro y hy
    set z : ℂ := I * ((√(-y) : ℝ) : ℂ)
    have hz2 : z ^ 2 = (y : ℂ) := by
      simp only [z, mul_pow, I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ -y)]
      push_cast
      ring
    have h := hb z y hz2
    have hconj : (conjPoly P).eval z = -(starRingEnd ℂ) (P.eval z) := by
      have hcz : (starRingEnd ℂ) z = -z := by simp [z]
      rw [eval_conjPoly, hcz, hPodd, map_neg]
    rw [hA, eval_sub, eval_one, eval_mul, hconj, mul_neg, sub_neg_eq_add, Complex.mul_conj] at h
    have : t.eval y = 1 + Complex.normSq (P.eval z) := by exact_mod_cast h
    rw [this]
    linarith [Complex.normSq_nonneg (P.eval z)]
  have hlow : ∀ y : ℝ, y < 1 → 0 ≤ t.eval y := by
    intro y hy
    rcases le_or_gt y 0 with h0 | h0
    · linarith [hneg y h0]
    · rw [hnonneg y h0.le]
      have h1 := hiva (√y) ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.mpr hy.le⟩
      nlinarith [norm_nonneg (P.eval ((√y : ℝ) : ℂ))]
  have hhigh : ∀ y : ℝ, 1 ≤ y → t.eval y ≤ 0 := by
    intro y hy
    rw [hnonneg y (by linarith)]
    have h1 := hivb (√y) (Or.inr (Real.one_le_sqrt.mpr hy))
    nlinarith [norm_nonneg (P.eval ((√y : ℝ) : ℂ))]
  have ht1 : t.eval 1 = 0 := le_antisymm (hhigh 1 le_rfl)
    (by
      rw [hnonneg 1 zero_le_one, Real.sqrt_one, Complex.ofReal_one]
      have h1 := hiva 1 ⟨by norm_num, le_rfl⟩
      push_cast at h1
      nlinarith [norm_nonneg (P.eval 1)])
  -- `t = (1 − y) g` with `g ≥ 0` on `ℝ`.
  have hg0 : (X - C 1) * (t /ₘ (X - C 1)) = t := mul_divByMonic_eq_iff_isRoot.mpr ht1
  set g := -(t /ₘ (X - C 1))
  have htg : t = (1 - X) * g := by
    rw [← hg0]
    simp only [g, map_one]
    ring
  have heval : ∀ y : ℝ, t.eval y = (1 - y) * g.eval y := fun y => by
    conv_lhs => rw [htg]
    simp
  have hgoff : ∀ y : ℝ, y ≠ 1 → 0 ≤ g.eval y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have := hlow y h
      rw [heval] at this
      exact nonneg_of_mul_nonneg_right this (by linarith)
    · have := hhigh y h.le
      rw [heval] at this
      nlinarith
  have hgpos : ∀ y : ℝ, 0 ≤ g.eval y := by
    intro y
    by_cases hy : y = 1
    · subst hy
      refine nonneg_of_mem_closure g (T := Iio 1) (fun y hy => hgoff y (ne_of_lt hy)) ?_
      rw [closure_Iio]
      exact Set.mem_Iic.mpr le_rfl
    · exact hgoff y hy
  obtain ⟨w, hw, hwd⟩ := sos g.natDegree g rfl hgpos
  -- Degrees: `deg t = 1 + deg g ≤ k`.
  have ht0 : t ≠ 0 := by
    intro h0
    have := hneg 0 le_rfl
    rw [h0, eval_zero] at this
    linarith
  have hgne : g ≠ 0 := by
    intro h0
    apply ht0
    rw [htg, h0, mul_zero]
  have htdeg' : t.natDegree = 1 + g.natDegree := by
    rw [htg, natDegree_mul (by
      intro h1
      have := congrArg (eval 0) h1
      simp at this) hgne]
    congr 1
    rw [show (1 - X : ℝ[X]) = -(X - C 1) by simp, natDegree_neg, natDegree_X_sub_C]
  -- `Q := W(x²)`.
  refine ⟨expand ℂ 2 w, (props_iff_good k P _).mpr ⟨hP, ?_, ?_⟩⟩
  · have hev : Even (((2 * w.natDegree : ℕ) : ℤ) + ((k : ℤ) - 1)) := by
      have : Even ((k : ℤ) - 1) := Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr hkz)
      exact (by push_cast; exact (even_two_mul _).add this)
    exact (sh_expand w).mono (by push_cast; omega) hev
  · have hQQ : (1 - X ^ 2) * (expand ℂ 2 w * conjPoly (expand ℂ 2 w)) = A := by
      rw [conjPoly_expand, ← map_mul, ← hw,
        show (1 - X ^ 2 : ℂ[X]) = expand ℂ 2 (1 - X) by simp, ← map_mul,
        show (1 - X : ℂ[X]) * g.map ofRealHom = ((1 - X) * g).map ofRealHom by simp,
        ← htg, ← Polynomial.map_expand, hat, ha]
    rw [unitExpr, hQQ, hA]
    ring

theorem theorem4 : Theorem4 :=
  ⟨theorem4Fwd, theorem4BwdOddP⟩

end QCertBench.QSPCHAR
