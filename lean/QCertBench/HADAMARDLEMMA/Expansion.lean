import QCertBench.HADAMARDLEMMA.Layers

/-!
# HADAMARDLEMMA: CSTWZ19 (39) and the expansion (46)–(47) of Theorem 10

* `eq39`: (39) is `taylor_conjPath` with `m = p − 1` and the substitution `τ₂ ↦ τ − τ₂`.
* `expansion`: (46) with `𝒞` given by (47), by induction on the number of layers. The induction
  step adds the innermost layer `a`: expand `e^{τa}Be^{−τa}` by Taylor's theorem to order `p − 1`
  (`taylor_conjPath`), conjugate by the outer layers, and expand each term
  `(τⁿ/n!) conj_A(ad_a^n(B))` by the induction hypothesis to order `p − n − 1`
  (CSTWZ19 (41): "We apply Taylor's theorem to the operators `e^{τA₂}Be^{−τA₂}, e^{τA₂}ad_{A₁}(B)
  e^{−τA₂}, …` to order `p − 1, p − 2, …`"). The remainders combine into (47) by `remainder_cons`;
  the polynomial parts combine into one polynomial of degree `< p` in `τ`.
-/

namespace QCertBench.HADAMARDLEMMA

open Matrix
open scoped Matrix.Norms.L2Operator Nat

/-- **CSTWZ19 Eq. (39)**. -/
theorem eq39 : Eq39 := by
  intro ι _ _ A B p hp τ
  have h := taylor_conjPath A B (p - 1) τ
  rw [Nat.sub_add_cancel hp] at h
  have hsub : ∫ u in (0 : ℝ)..τ, ((τ - u) ^ (p - 1) / (p - 1)!) • conjPath A ((ad A ^ p) B) u =
      ∫ τ₂ in (0 : ℝ)..τ, (τ₂ ^ (p - 1) / (p - 1)!) •
        (NormedSpace.exp ((τ - τ₂) • A) * (ad A ^ p) B *
          NormedSpace.exp (-((τ - τ₂) • A))) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun τ₂ : ℝ => (τ₂ ^ (p - 1) / (p - 1)!) •
        (NormedSpace.exp ((τ - τ₂) • A) * (ad A ^ p) B *
          NormedSpace.exp (-((τ - τ₂) • A)))) (a := 0) (b := τ) τ
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    rw [← this]
    rfl
  rw [← hsub]
  exact h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
/-- The polynomial parts of the induction step combine: `∑_{n<p} (τⁿ/n!) ∑_{j<p−n} τʲ C_{n,j} =
∑_{m<p} τᵐ ∑_{n≤m} C_{n,m−n}/n!`. -/
theorem sum_poly (C : ℕ → ℕ → M) (p : ℕ) (τ : ℝ) :
    ∑ n ∈ Finset.range p, (τ ^ n / n !) • ∑ j ∈ Finset.range (p - n), τ ^ j • C n j =
      ∑ m ∈ Finset.range p, τ ^ m •
        ∑ n ∈ Finset.range (m + 1), ((n ! : ℝ)⁻¹) • C n (m - n) := by
  simp_rw [Finset.smul_sum]
  rw [← Finset.sum_range_diag_flip p (fun n j => (τ ^ n / n !) • τ ^ j • C n j)]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  rw [smul_smul, smul_smul]
  congr 1
  rw [show τ ^ m = τ ^ n * τ ^ (m - n) by rw [← pow_add, Nat.add_sub_cancel' hn']]
  ring

/-- CSTWZ19 (46)–(47), with `C : ℕ → M` (only `C 0, …, C (p−1)` enter). -/
theorem expansion : ∀ (s : ℕ) (A : Fin s → M) (B : M) (p : ℕ), 1 ≤ p →
    ∃ C : ℕ → M, ∀ τ : ℝ,
      conj A B τ = ∑ j ∈ Finset.range p, τ ^ j • C j + remainder A B p τ
  | 0, A, B, p, hp => by
    refine ⟨fun j => if j = 0 then B else 0, fun τ => ?_⟩
    have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.2 (by omega)
    simp [conj_zero, remainder, Finset.sum_ite_eq', h0]
  | s + 1, A', B, p, hp => by
    obtain ⟨a, A, rfl⟩ : ∃ (a : M) (A : Fin s → M), A' = Fin.cons a A :=
      ⟨A' 0, Fin.tail A', (Fin.cons_self_tail A').symm⟩
    have ih : ∀ n, n < p → ∃ C : ℕ → M, ∀ τ : ℝ,
        conj A ((ad a ^ n) B) τ =
          ∑ j ∈ Finset.range (p - n), τ ^ j • C j + remainder A ((ad a ^ n) B) (p - n) τ :=
      fun n hn => expansion s A ((ad a ^ n) B) (p - n) (by omega)
    choose! C hC using ih
    refine ⟨fun m => ∑ n ∈ Finset.range (m + 1), ((n ! : ℝ)⁻¹) • C n (m - n), fun τ => ?_⟩
    have hT := taylor_conjPath a B (p - 1) τ
    rw [Nat.sub_add_cancel hp] at hT
    have hterm : ∀ n ∈ Finset.range p, conj A ((τ ^ n / n !) • (ad a ^ n) B) τ =
        (τ ^ n / n !) • ∑ j ∈ Finset.range (p - n), τ ^ j • C n j +
          (τ ^ n / n !) • remainder A ((ad a ^ n) B) (p - n) τ := by
      intro n hn
      rw [conj_smul, hC n (Finset.mem_range.1 hn) τ, smul_add]
    rw [conj_cons, hT, conj_add, conj_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      sum_poly, remainder_cons a A B hp τ]
    abel

end QCertBench.HADAMARDLEMMA
