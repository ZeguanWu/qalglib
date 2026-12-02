import QCertBench.HADAMARDLEMMA.Taylor

/-!
# HADAMARDLEMMA: adding the innermost layer to CSTWZ19 (47)

For layers `a, A 0, …, A (s−1)` (`Fin.cons a A`; `a` is CSTWZ's innermost `A₁`):
* `conj_cons`: the conjugation by all layers is the conjugation by `A` of `e^{τa}Be^{−τa}`;
* `remainder_cons`: for `p ≥ 1`, `𝒞(τ)` of (47) splits into the term `k = 1` (the Taylor remainder
  of the innermost layer, conjugated by the others) and the terms `k ≥ 2`, which are
  `∑_{n<p} (τⁿ/n!) 𝒞_{A, ad_a^n(B), p−n}(τ)`: a composition `(q₁, …, q_k)` of `p` with `q₁ = n`
  is `n` followed by a composition of `p − n` for the outer layers;
* `alphaComm_cons`: the same split of `α_comm` (50).
These are the induction steps for CSTWZ19's "We repeat this analysis for all the remaining layers".
-/

namespace QCertBench.HADAMARDLEMMA

open Matrix
open scoped Matrix.Norms.L2Operator Nat

section Tuples

/-- A composition of `p` into `k + 1` parts is its first part `n ≤ p` followed by a composition of
`p − n` into `k` parts. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k p : ℕ)
    (f : (Fin (k + 1) → ℕ) → M) :
    ∑ q ∈ Finset.Nat.antidiagonalTuple (k + 1) p, f q =
      ∑ n ∈ Finset.range (p + 1), ∑ q ∈ Finset.Nat.antidiagonalTuple k (p - n), f (Fin.cons n q) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun x => Fin.cons x.1 x.2) (fun q => ⟨q 0, Fin.tail q⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, q⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hx ⊢
    rw [Fin.sum_cons, hx.2]; omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.Nat.mem_antidiagonalTuple] at hq ⊢
    rw [Fin.sum_univ_succ] at hq
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]; omega
  · rintro ⟨n, q⟩ _; simp
  · intro q _; simp
  · intros; rfl

/-- The compositions of (47) for `k + 2` layers: the first part `n < p`, then a composition of
`p − n` into `k + 1` parts with a nonzero last part. -/
theorem sum_filter_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k p : ℕ)
    (f : (Fin (k + 1 + 1) → ℕ) → M) :
    ∑ q ∈ (Finset.Nat.antidiagonalTuple (k + 1 + 1) p).filter
        (fun q => q (Fin.last (k + 1)) ≠ 0), f q =
      ∑ n ∈ Finset.range p, ∑ q ∈ (Finset.Nat.antidiagonalTuple (k + 1) (p - n)).filter
        (fun q => q (Fin.last k) ≠ 0), f (Fin.cons n q) := by
  have hlast : ∀ (n : ℕ) (q : Fin (k + 1) → ℕ),
      (Fin.cons n q : Fin (k + 1 + 1) → ℕ) (Fin.last (k + 1)) = q (Fin.last k) := by
    intro n q; rw [← Fin.succ_last, Fin.cons_succ]
  rw [Finset.sum_filter, sum_antidiagonalTuple_succ, Finset.sum_range_succ, Nat.sub_self,
    Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, hlast]
  simp only [Pi.zero_apply, ne_eq, not_true_eq_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_filter]
  simp only [hlast]

end Tuples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

theorem conj_zero (A : Fin 0 → M) (X : M) (τ : ℝ) : conj A X τ = X := by
  simp [conj]

theorem conj_cons {s : ℕ} (a : M) (A : Fin s → M) (X : M) (τ : ℝ) :
    conj (Fin.cons a A : Fin (s + 1) → M) X τ = conj A (conjPath a X τ) τ := by
  simp only [conj, conjPath, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.reverse_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem conj_add {s : ℕ} (A : Fin s → M) (X Y : M) (τ : ℝ) :
    conj A (X + Y) τ = conj A X τ + conj A Y τ := by
  simp [conj, mul_add, add_mul]

theorem conj_smul {s : ℕ} (A : Fin s → M) (c : ℝ) (X : M) (τ : ℝ) :
    conj A (c • X) τ = c • conj A X τ := by
  simp [conj]

theorem conj_sum {s : ℕ} {α : Type*} (A : Fin s → M) (S : Finset α) (f : α → M) (τ : ℝ) :
    conj A (∑ i ∈ S, f i) τ = ∑ i ∈ S, conj A (f i) τ := by
  simp [conj, Finset.mul_sum, Finset.sum_mul]

theorem nestedAd_cons {k : ℕ} (a : M) (A : Fin k → M) (n : ℕ) (q : Fin k → ℕ) (X : M) :
    nestedAd (Fin.cons a A : Fin (k + 1) → M) (Fin.cons n q : Fin (k + 1) → ℕ) X =
      nestedAd A q ((ad a ^ n) X) := by
  simp only [nestedAd, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.reverse_cons,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem nestedAd_zero {k : ℕ} (A : Fin k → M) (X : M) : nestedAd A 0 X = X := by
  induction k with
  | zero => simp [nestedAd]
  | succ k ih =>
    rw [← Fin.cons_self_tail A, show (0 : Fin (k + 1) → ℕ) = Fin.cons 0 0 from by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp, nestedAd_cons, pow_zero]
    exact ih _

/-- The outer left factor of (47) for the layer `k`: `e^{τA (s−1)} ⋯ e^{τA (k+1)}`. -/
noncomputable def outerL {s : ℕ} (A : Fin s → M) (τ : ℝ) (k : Fin s) : M :=
  (List.ofFn fun i : Fin s => if k < i then NormedSpace.exp (τ • A i) else 1).reverse.prod

/-- The outer right factor of (47) for the layer `k`: `e^{−τA (k+1)} ⋯ e^{−τA (s−1)}`. -/
noncomputable def outerR {s : ℕ} (A : Fin s → M) (τ : ℝ) (k : Fin s) : M :=
  (List.ofFn fun i : Fin s => if k < i then NormedSpace.exp (-(τ • A i)) else 1).prod

/-- The scalar of (47): `(τ−τ₂)^{q_k−1} τ^{q₁+⋯+q_{k−1}} / ((q_k−1)! q_{k−1}! ⋯ q₁!)` for
`q : Fin (k + 1) → ℕ`. -/
noncomputable def coeff {k : ℕ} (q : Fin (k + 1) → ℕ) (τ τ₂ : ℝ) : ℝ :=
  (τ - τ₂) ^ (q (Fin.last k) - 1) * τ ^ (∑ i : Fin k, q (Fin.castSucc i)) /
    (((q (Fin.last k) - 1)! * ∏ i : Fin k, (q (Fin.castSucc i))! : ℕ) : ℝ)

/-- The integral of (47) for the layers `A : Fin (k + 1) → M` (the last one is CSTWZ's `A_k`). -/
noncomputable def inner {k : ℕ} (A : Fin (k + 1) → M) (q : Fin (k + 1) → ℕ) (B : M) (τ : ℝ) : M :=
  ∫ τ₂ in (0 : ℝ)..τ, coeff q τ τ₂ • conjPath (A (Fin.last k)) (nestedAd A q B) τ₂

/-- The compositions of (47) for the layer `k`. -/
def filt (k p : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Finset.Nat.antidiagonalTuple (k + 1) p).filter (fun q => q (Fin.last k) ≠ 0)

theorem remainder_eq {s : ℕ} (A : Fin s → M) (B : M) (p : ℕ) (τ : ℝ) :
    remainder A B p τ = ∑ k : Fin s, ∑ q ∈ filt k p,
      outerL A τ k * inner (fun i : Fin ((k : ℕ) + 1) => A (Fin.castLE k.isLt i)) q B τ *
        outerR A τ k := rfl

theorem remainder_zero_right {s : ℕ} (A : Fin s → M) (B : M) (τ : ℝ) : remainder A B 0 τ = 0 := by
  rw [remainder_eq]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [filt, Finset.Nat.antidiagonalTuple_zero_right, Finset.filter_singleton]

theorem outerL_cons_zero {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) :
    outerL (Fin.cons a A : Fin (s + 1) → M) τ 0 =
      (List.ofFn fun i : Fin s => NormedSpace.exp (τ • A i)).reverse.prod := by
  simp [outerL, List.ofFn_succ, Fin.succ_pos]

theorem outerR_cons_zero {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) :
    outerR (Fin.cons a A : Fin (s + 1) → M) τ 0 =
      (List.ofFn fun i : Fin s => NormedSpace.exp (-(τ • A i))).prod := by
  simp [outerR, List.ofFn_succ, Fin.succ_pos]

theorem outerL_cons_succ {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) (k : Fin s) :
    outerL (Fin.cons a A : Fin (s + 1) → M) τ k.succ = outerL A τ k := by
  simp [outerL, List.ofFn_succ, Fin.succ_lt_succ_iff]

theorem outerR_cons_succ {s : ℕ} (a : M) (A : Fin s → M) (τ : ℝ) (k : Fin s) :
    outerR (Fin.cons a A : Fin (s + 1) → M) τ k.succ = outerR A τ k := by
  simp [outerR, List.ofFn_succ, Fin.succ_lt_succ_iff]

theorem filt_zero {p : ℕ} (hp : p ≠ 0) : filt 0 p = {fun _ => p} := by
  show (Finset.Nat.antidiagonalTuple 1 p).filter (fun q => q (Fin.last 0) ≠ 0) = _
  rw [Finset.Nat.antidiagonalTuple_one, Finset.filter_singleton, ite_eq_left (by simpa using hp)]
  congr 1
  funext i
  fin_cases i
  rfl

theorem sum_filt_succ {N : Type*} [AddCommMonoid N] (k p : ℕ) (f : (Fin (k + 1 + 1) → ℕ) → N) :
    ∑ q ∈ filt (k + 1) p, f q =
      ∑ n ∈ Finset.range p, ∑ q ∈ filt k (p - n), f (Fin.cons n q) :=
  sum_filter_antidiagonalTuple_succ k p f

omit [Fintype ι] [DecidableEq ι] in
theorem castLE_cons_succ {s : ℕ} (a : M) (A : Fin s → M) (k : ℕ) (h : k + 1 + 1 ≤ s + 1)
    (h' : k + 1 ≤ s) :
    (fun i : Fin (k + 1 + 1) => (Fin.cons a A : Fin (s + 1) → M) (Fin.castLE h i)) =
      Fin.cons a (fun i : Fin (k + 1) => A (Fin.castLE h' i)) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem coeff_one (p : ℕ) (τ τ₂ : ℝ) :
    coeff (k := 0) (fun _ => p) τ τ₂ = (τ - τ₂) ^ (p - 1) / (p - 1)! := by
  simp [coeff]

theorem coeff_cons {k : ℕ} (n : ℕ) (q : Fin (k + 1) → ℕ) (τ τ₂ : ℝ) :
    coeff (Fin.cons n q : Fin (k + 1 + 1) → ℕ) τ τ₂ = τ ^ n / n ! * coeff q τ τ₂ := by
  have hlast : (Fin.cons n q : Fin (k + 1 + 1) → ℕ) (Fin.last (k + 1)) = q (Fin.last k) := by
    rw [← Fin.succ_last, Fin.cons_succ]
  have hsum : ∑ i : Fin (k + 1), (Fin.cons n q : Fin (k + 1 + 1) → ℕ) (Fin.castSucc i) =
      n + ∑ i : Fin k, q (Fin.castSucc i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
  have hprod : ∏ i : Fin (k + 1), ((Fin.cons n q : Fin (k + 1 + 1) → ℕ) (Fin.castSucc i))! =
      n ! * ∏ i : Fin k, (q (Fin.castSucc i))! := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
  unfold coeff
  rw [hlast, hsum, hprod]
  have h1 : ((q (Fin.last k) - 1)! : ℝ) ≠ 0 := by positivity
  have h2 : ((n)! : ℝ) ≠ 0 := by positivity
  have h3 : ((∏ i : Fin k, (q (Fin.castSucc i))! : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _
  push_cast at h3 ⊢
  rw [pow_add]
  field_simp

theorem inner_one (F : Fin (0 + 1) → M) (p : ℕ) (B : M) (τ : ℝ) :
    inner F (fun _ => p) B τ =
      ∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) • conjPath (F 0) ((ad (F 0) ^ p) B) τ₂ := by
  unfold inner
  congr 1
  funext τ₂
  rw [coeff_one]
  congr 2

theorem inner_cons {k : ℕ} (a : M) (A : Fin (k + 1) → M) (n : ℕ) (q : Fin (k + 1) → ℕ) (B : M)
    (τ : ℝ) :
    inner (Fin.cons a A : Fin (k + 1 + 1) → M) (Fin.cons n q : Fin (k + 1 + 1) → ℕ) B τ =
      (τ ^ n / n !) • inner A q ((ad a ^ n) B) τ := by
  unfold inner
  rw [← intervalIntegral.integral_smul]
  congr 1
  funext τ₂
  rw [coeff_cons, nestedAd_cons, ← Fin.succ_last, Fin.cons_succ, mul_smul]

/-- The layer `k = 1` (CSTWZ's numbering) of (47) for the layers `a, A`: the Taylor remainder of the
innermost conjugation, conjugated by the outer layers. -/
theorem layer_cons_zero {s : ℕ} (a : M) (A : Fin s → M) (B : M) {p : ℕ} (hp : p ≠ 0) (τ : ℝ) :
    ∑ q ∈ filt ((0 : Fin (s + 1)) : ℕ) p,
        outerL (Fin.cons a A : Fin (s + 1) → M) τ 0 *
          inner (fun i : Fin (((0 : Fin (s + 1)) : ℕ) + 1) =>
            (Fin.cons a A : Fin (s + 1) → M) (Fin.castLE (0 : Fin (s + 1)).isLt i)) q B τ *
          outerR (Fin.cons a A : Fin (s + 1) → M) τ 0 =
      conj A (∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) •
          conjPath a ((ad a ^ p) B) τ₂) τ := by
  dsimp only [Fin.val_zero]
  rw [filt_zero hp, Finset.sum_singleton, inner_one, outerL_cons_zero, outerR_cons_zero]
  rfl

/-- The layer `k + 2` (CSTWZ's numbering) of (47) for the layers `a, A`: the compositions with
`q₁ = n < p`, which are the layer `k + 1` of (47) for `A`, `ad_a^n(B)` and `p − n`. -/
theorem layer_cons_succ {s : ℕ} (a : M) (A : Fin s → M) (B : M) (p : ℕ) (τ : ℝ) (k : Fin s) :
    ∑ q ∈ filt ((k.succ : Fin (s + 1)) : ℕ) p,
        outerL (Fin.cons a A : Fin (s + 1) → M) τ k.succ *
          inner (fun i : Fin (((k.succ : Fin (s + 1)) : ℕ) + 1) =>
            (Fin.cons a A : Fin (s + 1) → M) (Fin.castLE k.succ.isLt i)) q B τ *
          outerR (Fin.cons a A : Fin (s + 1) → M) τ k.succ =
      ∑ n ∈ Finset.range p, (τ ^ n / n !) • ∑ q ∈ filt (k : ℕ) (p - n),
        outerL A τ k * inner (fun i : Fin ((k : ℕ) + 1) => A (Fin.castLE k.isLt i)) q
          ((ad a ^ n) B) τ * outerR A τ k := by
  dsimp only [Fin.val_succ]
  rw [castLE_cons_succ a A (k : ℕ) _ k.isLt, outerL_cons_succ, outerR_cons_succ]
  simp only [sum_filt_succ]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inner_cons, mul_smul_comm, smul_mul_assoc]

/-- CSTWZ19 (47) when the innermost layer `a` is added (`p ≥ 1`). -/
theorem remainder_cons {s : ℕ} (a : M) (A : Fin s → M) (B : M) {p : ℕ} (hp : 1 ≤ p) (τ : ℝ) :
    remainder (Fin.cons a A : Fin (s + 1) → M) B p τ =
      conj A (∫ τ₂ in (0 : ℝ)..τ, ((τ - τ₂) ^ (p - 1) / (p - 1)!) •
          conjPath a ((ad a ^ p) B) τ₂) τ +
        ∑ n ∈ Finset.range p, (τ ^ n / n !) • remainder A ((ad a ^ n) B) (p - n) τ := by
  rw [remainder_eq, Fin.sum_univ_succ, layer_cons_zero a A B (by omega) τ]
  congr 1
  simp only [layer_cons_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [remainder_eq, Finset.smul_sum]

/-- The multinomial coefficient as a real number: `(q₁ + ⋯ + q_k)! / (q₁! ⋯ q_k!)`. -/
theorem multinomial_real {k : ℕ} (q : Fin k → ℕ) :
    (Nat.multinomial Finset.univ q : ℝ) = ((∑ i, q i)! : ℝ) / ∏ i, ((q i)! : ℝ) := by
  have h := Nat.multinomial_spec Finset.univ q
  have hne : ∏ i, ((q i)! : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  rw [eq_div_iff hne, mul_comm]
  exact_mod_cast h

/-- `α_comm` (50) when the innermost layer `a` is added: the compositions with `q₁ = n`. -/
theorem alphaComm_cons {s : ℕ} (a : M) (A : Fin s → M) (B : M) (p : ℕ) :
    alphaComm (Fin.cons a A : Fin (s + 1) → M) B p =
      ∑ n ∈ Finset.range (p + 1), (p.choose n : ℝ) * alphaComm A ((ad a ^ n) B) (p - n) := by
  unfold alphaComm
  rw [sum_antidiagonalTuple_succ]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [nestedAd_cons, ← mul_assoc]
  congr 1
  rw [Finset.Nat.mem_antidiagonalTuple] at hq
  have hn' : n ≤ p := by have := Finset.mem_range.1 hn; omega
  rw [multinomial_real, multinomial_real, Fin.sum_cons, Fin.prod_univ_succ, hq,
    Nat.add_sub_cancel' hn', Nat.cast_choose ℝ hn']
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h1 : ((n)! : ℝ) ≠ 0 := by positivity
  have h2 : (((p - n)! : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ∏ i : Fin s, ((q i)! : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  field_simp

end QCertBench.HADAMARDLEMMA
