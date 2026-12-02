import QCertBench.QEVT.Program
import QCertBench.QSPREAL.Cor10

/-!
# QEVT: Theorem 56 (`ITEM.md`, D2, D3)

* `part P r`: the polynomial with coefficients `2p_k` for `k ≡ r (mod 2)`, so `part P 0 = P(x) + P(−x)`
  and `part P 1 = P(x) − P(−x)` (the proof's `P_ℜ^{(even)}`, `P_ℜ^{(odd)}`).
* `of_parts`: with `N` steps, the part of parity `N` by Corollary 10 with `N` phases and `U`, the other
  part with `N − 1` phases and `U†`; the block of `prog` is `½(B_hi + B_lo)` and `branch` bounds each half.
* `theorem56`: `N = max(d, 2)`.
-/

namespace QCertBench.QEVT

open Matrix Polynomial QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.QSVT
open QCertBench.QSPCHAR (IsEvenPoly IsOddPoly HasParity)
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

/-! ### The even and odd parts -/

/-- `P(x) + P(−x)` (`r = 0`) and `P(x) − P(−x)` (`r = 1`): the coefficients `2p_k` for `k ≡ r`. -/
def part (P : ℝ[X]) (r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (if k % 2 = r then 2 * P.coeff k else 0) * X ^ k

theorem coeff_part (P : ℝ[X]) (r k : ℕ) :
    (part P r).coeff k = if k % 2 = r then 2 * P.coeff k else 0 := by
  rw [part, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using h1), mul_zero]
  · rfl

theorem hasParity_part (P : ℝ[X]) (z : ℕ) : HasParity (part P (z % 2)) z := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · refine Or.inl ⟨by exact_mod_cast Nat.even_iff.mpr h, fun k hk => ?_⟩
    rw [coeff_part, ite_eq_right_iff]
    intro hk'
    rw [Nat.odd_iff] at hk
    omega
  · refine Or.inr ⟨by exact_mod_cast Nat.odd_iff.mpr h, fun k hk => ?_⟩
    rw [coeff_part, ite_eq_right_iff]
    intro hk'
    rw [Nat.even_iff] at hk
    omega

theorem degree_part_le (P : ℝ[X]) (r : ℕ) : (part P r).degree ≤ P.natDegree := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  rw [coeff_part, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm)]
  simp

/-- The part of the other parity has degree below `N` when `deg P ≤ N`. -/
theorem degree_part_lt (P : ℝ[X]) {N : ℕ} (hN : P.natDegree ≤ N) (h1 : 1 ≤ N) :
    (part P ((N + 1) % 2)).degree ≤ (N - 1 : ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have hm0 : N - 1 < m := by exact_mod_cast hm
  have hm' : N ≤ m := by omega
  rw [coeff_part]
  split_ifs with h
  · rcases eq_or_lt_of_le (hN.trans hm') with he | hlt
    · rw [← he] at h
      have : m = N := by omega
      subst this
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · rfl

theorem eval_part_zero (P : ℝ[X]) (x : ℝ) : (part P 0).eval x = P.eval x + P.eval (-x) := by
  rw [part, eval_finsetSum, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_left (Nat.even_iff.mp he), he.neg_pow]
    ring
  · rw [ite_eq_right (by rw [Nat.odd_iff] at ho; omega), ho.neg_pow]
    ring

theorem eval_part_one (P : ℝ[X]) (x : ℝ) : (part P 1).eval x = P.eval x - P.eval (-x) := by
  rw [part, eval_finsetSum, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  rcases Nat.even_or_odd k with he | ho
  · rw [ite_eq_right (by rw [Nat.even_iff] at he; omega), he.neg_pow]
    ring
  · rw [ite_eq_left (Nat.odd_iff.mp ho), ho.neg_pow]
    ring

theorem bound_part (P : ℝ[X]) (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) (z : ℕ) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(part P (z % 2)).eval x| ≤ 1 := by
  intro x hx
  have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := hb x hx
  have h2 := hb (-x) hx'
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · rw [h, eval_part_zero]
    linarith [abs_add_le (P.eval x) (P.eval (-x))]
  · rw [h, eval_part_one]
    linarith [abs_sub (P.eval x) (P.eval (-x))]

/-- `P(x) = ½(part₀ + part₁)`, as an identity of polynomials evaluated at a matrix. -/
theorem aeval_parts {s : ℕ} (P : ℝ[X]) (N : ℕ) (M : Op s) :
    aeval M (part P (N % 2)) + aeval M (part P ((N + 1) % 2)) = (2 : ℂ) • aeval M P := by
  have hpoly : part P (N % 2) + part P ((N + 1) % 2) = C 2 * P := by
    ext k
    rw [coeff_add, coeff_part, coeff_part, coeff_C_mul]
    split_ifs with h1 h2 h2 <;> first | omega | ring
  rw [← map_add, hpoly, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

theorem natDegree_part_zero {P : ℝ[X]} (h : P.natDegree ≤ 1) : (part P 0).natDegree = 0 := by
  apply Nat.le_zero.mp
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_part]
  split_ifs with h'
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rfl

theorem natDegree_part_one {P : ℝ[X]} (h : P.natDegree = 0) : (part P 1).natDegree = 0 := by
  apply Nat.le_zero.mp
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_part]
  split_ifs with h'
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rfl

/-! ### The block in terms of the two parts -/

variable {a s : ℕ}

theorem signPh_zero : signPh 0 = id := by
  funext φ
  simp [signPh]

theorem signPh_one : signPh 1 = Neg.neg := by
  funext φ
  simp [signPh]

theorem sum_compress_W_one (U : Op (a + s)) {N : ℕ} (Φ : Fin (N + 1) → ℝ) (L : List (ℝ × ℝ))
    (hL : L.map Prod.snd = (List.ofFn Φ).dropLast) :
    ∑ b : Fin 2, compress (W U ((List.ofFn Φ).getLast (by simp)) L 1 b) =
      (2 : ℂ) • avgBlock (act U) Φ := by
  have hl : L.map Prod.snd ++ [(List.ofFn Φ).getLast (by simp)] = List.ofFn Φ := by
    rw [hL, List.dropLast_append_getLast]
  rw [avgBlock, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, Fin.sum_univ_two,
    W, W, ite_eq_left rfl, ite_eq_left rfl, hl, signPh_zero, signPh_one, List.map_id, Uphi_eq_alt,
    Uphi_eq_alt, List.map_ofFn]
  rfl

theorem sum_compress_W_zero (U : Op (a + s)) {n : ℕ} (Φ : Fin n → ℝ) (φN : ℝ) (L : List (ℝ × ℝ))
    (hL : L.map Prod.fst = List.ofFn Φ) :
    ∑ b : Fin 2, compress (W U φN L 0 b) = (2 : ℂ) • avgBlock (act Uᴴ) Φ := by
  rw [avgBlock, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, Fin.sum_univ_two,
    W, W, ite_eq_right (by decide), ite_eq_right (by decide), hL, signPh_zero, signPh_one, List.map_id,
    Uphi_eq_alt, Uphi_eq_alt, List.map_ofFn]
  rfl

/-- **Theorem 56 from the two parts.** `Ph` has parity `N`, degree `≤ N`, `Pl` parity `N − 1`, degree
`≤ N − 1`, both bounded by `1`, `Ph + Pl = 2P` at every matrix, and the weights `m_hi + m_lo ≤ 2d`. -/
theorem of_parts (a s : ℕ) (P : ℝ[X]) (d N : ℕ) (hN : 2 ≤ N) (Ph Pl : ℝ[X])
    (hsum : ∀ M : Op s, aeval M Ph + aeval M Pl = (2 : ℂ) • aeval M P)
    (hhd : Ph.degree ≤ N) (hhp : HasParity Ph N) (hhb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Ph.eval x| ≤ 1)
    (hld : Pl.degree ≤ (N - 1 : ℕ)) (hlp : HasParity Pl (N - 1 : ℕ))
    (hlb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pl.eval x| ≤ 1)
    (hm : (if Ph.natDegree = 0 then (0 : ℝ) else N) + (if Pl.natDegree = 0 then (0 : ℝ) else (N - 1 : ℕ))
      ≤ 2 * d) :
    ∃ C : Circuit (Sym a s) (1 + (1 + a) + s),
      countU C + countUdag C = N - 1 ∧ countCU C = 1 ∧ countPi C = 2 * N ∧
      countCrz C = N ∧ countH C = 4 ∧ Circuit.size C = 4 * N + 4 ∧
      ∀ (α ε : ℝ) (A : Op s) (U : Op (a + s)), IsBlockEncoding α a ε A U → A.IsHermitian →
        ‖A‖ ≤ α → ∀ δ : ℝ, 0 ≤ δ →
          IsBlockEncoding 1 (1 + (1 + a)) (4 * d * √(ε / α) + δ) (aeval ((α : ℂ)⁻¹ • A) P)
            (Circuit.eval (Sym.mat U) C) := by
  obtain ⟨Qh, hreh, -, Φh, hAh⟩ := QSPREAL.corollary10_of_le N (by omega) Ph hhd hhp hhb
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hld hlp hm ⊢
  obtain ⟨Ql, hrel, -, Φl, hAl⟩ := QSPREAL.corollary10_of_le n (by omega) Pl hld hlp hlb
  set Lh := List.ofFn Φh with hLh
  have hne : Lh ≠ [] := by simp [hLh]
  have hLlen : Lh.length = n + 1 := by simp [hLh]
  set L := List.zip (List.ofFn Φl) Lh.dropLast with hLdef
  have hlen : L.length = n := by simp [hLdef, List.length_zip, List.length_dropLast, hLlen]
  have hsnd : L.map Prod.snd = Lh.dropLast :=
    List.map_snd_zip (by simp [List.length_dropLast, hLlen])
  have hfst : L.map Prod.fst = List.ofFn Φl :=
    List.map_fst_zip (by simp [List.length_dropLast, hLlen])
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := counts_prog (a := a) (s := s) (Lh.getLast hne) L
  rw [hlen] at c1 c3 c4 c6
  refine ⟨prog a s (Lh.getLast hne) L, by omega, c2, c3, c4, c5, by rw [c6], ?_⟩
  intro α ε A U hBE hH hAα δ hδ
  have hα := hBE.2.1
  have hε := hBE.2.2.1
  have hBE' : IsBlockEncoding α a ε A Uᴴ := by
    have := BEPROD.isBlockEncoding_conjTranspose hBE
    rwa [hH.eq] at this
  have hbh := branch hBE hH hAα hreh hAh hhp
  have hbl := branch hBE' hH hAα hrel hAl hlp
  set M : Op s := ((α : ℂ)⁻¹ • A) with hM
  have hblock : block (Circuit.eval (Sym.mat U) (prog a s (Lh.getLast hne) L)) =
      (1 / 2 : ℂ) • (avgBlock (act U) Φh + avgBlock (act Uᴴ) Φl) := by
    rw [block_prog, Fin.sum_univ_two, sum_compress_W_zero U Φl _ L hfst,
      sum_compress_W_one U Φh L hsnd, smul_add, smul_add, smul_smul, smul_smul]
    norm_num
    rw [add_comm]
  refine ⟨prog_mem_unitaryGroup hBE.1 _ _, one_pos, by positivity, ?_⟩
  rw [Complex.ofReal_one, one_smul, hblock]
  have hP : aeval M P = (1 / 2 : ℂ) • (aeval M Ph + aeval M Pl) := by
    rw [hsum, smul_smul]
    norm_num
  rw [hP, ← smul_sub, show aeval M Ph + aeval M Pl - (avgBlock (act U) Φh + avgBlock (act Uᴴ) Φl) =
    -((avgBlock (act U) Φh - aeval M Ph) + (avgBlock (act Uᴴ) Φl - aeval M Pl)) by abel, smul_neg,
    norm_neg, norm_smul]
  have hs : 0 ≤ √(ε / α) := Real.sqrt_nonneg _
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm]
  calc 1 / 2 * ‖(avgBlock (act U) Φh - aeval M Ph) + (avgBlock (act Uᴴ) Φl - aeval M Pl)‖
      ≤ 1 / 2 * (‖avgBlock (act U) Φh - aeval M Ph‖ + ‖avgBlock (act Uᴴ) Φl - aeval M Pl‖) := by
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 / 2 * (4 * (if Ph.natDegree = 0 then 0 else ((n + 1 : ℕ) : ℝ)) * √(ε / α) +
          4 * (if Pl.natDegree = 0 then 0 else (n : ℝ)) * √(ε / α)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hbh hbl) (by norm_num)
    _ = 2 * ((if Ph.natDegree = 0 then 0 else ((n + 1 : ℕ) : ℝ)) +
          (if Pl.natDegree = 0 then 0 else (n : ℝ))) * √(ε / α) := by ring
    _ ≤ 2 * (2 * d) * √(ε / α) := by gcongr
    _ ≤ 4 * d * √(ε / α) + δ := by linarith

/-- **GSLW Theorem 56** (the statement's form). -/
theorem theorem56 : Theorem56 := by
  intro a s d P hdeg hbd
  have hN : 2 ≤ max d 2 := le_max_right _ _
  have hdN : d ≤ max d 2 := le_max_left _ _
  have h1 : max d 2 - 1 + 1 = max d 2 := by omega
  have hpl : HasParity (part P ((max d 2 + 1) % 2)) (max d 2 - 1 : ℕ) := by
    have := hasParity_part P (max d 2 - 1)
    rwa [show (max d 2 - 1) % 2 = (max d 2 + 1) % 2 by omega] at this
  refine of_parts a s P d (max d 2) hN (part P (max d 2 % 2)) (part P ((max d 2 + 1) % 2))
    (aeval_parts P (max d 2)) ((degree_part_le P _).trans (by rw [hdeg]; exact_mod_cast hdN))
    (hasParity_part P _) (bound_part P hbd _)
    (degree_part_lt P (by rw [hdeg]; exact hdN) (by omega)) hpl
    (by rw [show (max d 2 + 1) % 2 = (max d 2 - 1) % 2 by omega]; exact bound_part P hbd _) ?_
  -- the weights
  rcases le_or_gt 2 d with hd2 | hd2
  · have hmax : max d 2 = d := max_eq_left hd2
    rw [hmax]
    have e1 : (if (part P (d % 2)).natDegree = 0 then (0 : ℝ) else d) ≤ d := by
      split_ifs <;> simp
    have e2 : (if (part P ((d + 1) % 2)).natDegree = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)) ≤ d := by
      split_ifs
      · simp
      · exact_mod_cast Nat.sub_le d 1
    linarith
  · have hmax : max d 2 = 2 := max_eq_right hd2.le
    rw [hmax]
    have hz : (part P (2 % 2)).natDegree = 0 := natDegree_part_zero (by omega)
    rw [ite_eq_left hz, zero_add]
    rcases Nat.lt_or_ge d 1 with hd0 | hd1
    · have hd : P.natDegree = 0 := by omega
      have hz' : (part P ((2 + 1) % 2)).natDegree = 0 := natDegree_part_one hd
      rw [ite_eq_left hz']
      positivity
    · split_ifs
      · positivity
      · have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        norm_num
        linarith

end

end QCertBench.QEVT
