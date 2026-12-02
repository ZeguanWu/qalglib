import QCertBench.FACTORRED.Half
import QCertBench.FACTORRED.Fail

/-!
# FACTORRED: the probability bound `1 − 1/2^{k−1}` (Shor's sketch, NC A4.13 corrected)

Shor (p. 16): "By the Chinese remainder theorem, choosing an `x (mod n)` at random is the same as
choosing for each `i` a number `x_i (mod p_i^{a_i})` at random … for any odd prime power `p_i^{a_i}`,
the probability is at most `1/2` of choosing an `x_i` having any particular power of two as the
largest divisor of its order `r_i`. Thus each of these powers of 2 has at most a 50% probability of
agreeing with the previous ones, so all `k` of them agree with probability at most `1/2^{k−1}`."

* `crt`: the units modulo `n` are the tuples of units modulo the prime powers `p^a ∥ n` (Mathlib's
  `ZMod.prodEquivPi` and `MulEquiv.piUnits`), and `crt_coe` computes its components;
* `card_agree_le`: at most `φ(n)/2^{k−1}` tuples have local orders with equal powers of `2`
  (`half_units` for every factor but one);
* `card_bad_le`: the units that are not good are at most that many (`FailImp`);
* `goodProb`: the claim `GoodProb`.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND Finset

/-- The prime-power factor `p^a ∥ n` at a prime factor `p` of `n`. -/
abbrev ppow (n : ℕ) (p : n.primeFactors) : ℕ :=
  (p : ℕ) ^ n.factorization p

lemma ppow_ne_zero (n : ℕ) (p : n.primeFactors) : ppow n p ≠ 0 :=
  pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero

instance ppow_neZero (n : ℕ) (p : n.primeFactors) : NeZero (ppow n p) :=
  ⟨ppow_ne_zero n p⟩

lemma ppow_dvd (n : ℕ) (p : n.primeFactors) : ppow n p ∣ n :=
  Nat.ordProj_dvd n p

lemma ppow_coprime (n : ℕ) : Pairwise (Function.onFun Nat.Coprime (ppow n)) := by
  intro p q hpq
  apply Nat.Coprime.pow
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
    (Nat.prime_of_mem_primeFactors q.2)).2 fun h => hpq (Subtype.ext h)

lemma prod_ppow {n : ℕ} (hn : n ≠ 0) : ∏ p, ppow n p = n := by
  rw [prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The Chinese remainder theorem as a ring isomorphism `ZMod n ≃ Π p, ZMod (p^a)`. -/
noncomputable def crtRing {n : ℕ} (hn : n ≠ 0) : ZMod n ≃+* Π p : n.primeFactors, ZMod (ppow n p) :=
  (ZMod.ringEquivCongr (prod_ppow hn).symm).trans (ZMod.prodEquivPi (ppow n) (ppow_coprime n))

/-- The Chinese remainder theorem on units. -/
noncomputable def crt {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (ppow n p))ˣ :=
  (Units.mapEquiv (crtRing hn).toMulEquiv).trans MulEquiv.piUnits

/-- The components of the Chinese remainder map on the residue of a natural number. -/
lemma crt_coe {n : ℕ} (hn : n ≠ 0) (u : (ZMod n)ˣ) (x : ℕ) (hu : (u : ZMod n) = x)
    (p : n.primeFactors) : ((crt hn u p : (ZMod (ppow n p))ˣ) : ZMod (ppow n p)) = x := by
  have h1 : ((crt hn u p : (ZMod (ppow n p))ˣ) : ZMod (ppow n p)) = crtRing hn (u : ZMod n) p := rfl
  rw [h1, hu, map_natCast, Pi.natCast_apply]

/-- `φ(n) = ∏ φ(p^a)`, by the Chinese remainder theorem on units. -/
lemma totient_eq_prod {n : ℕ} (hn : n ≠ 0) : (Nat.totient n : ℝ) = ∏ p, (Nat.totient (ppow n p) : ℝ) := by
  have : NeZero n := ⟨hn⟩
  have h := Fintype.card_congr (crt hn).toEquiv
  rw [Fintype.card_pi, ZMod.card_units_eq_totient] at h
  rw [h]
  push_cast
  exact prod_congr rfl fun p _ => by rw [ZMod.card_units_eq_totient]

/-- **At most `φ(n)/2^{k−1}` tuples of units have local orders whose largest powers of `2`
agree**, for odd `n` with `k ≥ 1` prime factors: fixing the factor `i₀`, each other factor agrees
with it for at most half of its units (`half_units`). -/
theorem card_agree_le {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    ((univ.filter fun w : (Π p : n.primeFactors, (ZMod (ppow n p))ˣ) =>
        ∀ p q, v2 (orderOf (w p)) = v2 (orderOf (w q))).card : ℝ) * 2 ^ (numPrimeFactors n - 1) ≤
      Nat.totient n := by
  classical
  have hn0 : n ≠ 0 := by omega
  -- the factors are odd primes with positive exponents
  have hodd : ∀ p : n.primeFactors, (p : ℕ) ≠ 2 := by
    intro p hp2
    have h2n : 2 ∣ n := hp2 ▸ Nat.dvd_of_mem_primeFactors p.2
    exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h2n)
  have hexp : ∀ p : n.primeFactors, 1 ≤ n.factorization p := fun p =>
    ((Nat.prime_of_mem_primeFactors p.2).dvd_iff_one_le_factorization hn0).1
      (Nat.dvd_of_mem_primeFactors p.2)
  have hhalf : ∀ (p : n.primeFactors) (t : ℕ),
      2 * (univ.filter fun y : (ZMod (ppow n p))ˣ => v2 (orderOf y) = t).card ≤
        Nat.totient (ppow n p) := fun p t =>
    half_units (Nat.prime_of_mem_primeFactors p.2) (hodd p) (hexp p) t
  -- a fixed factor `i₀`
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h1
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨i₀, -⟩ : ∃ i : n.primeFactors, i = ⟨p₀, hp₀⟩ := ⟨_, rfl⟩
  set S : ∀ (p : n.primeFactors), ℕ → Finset (ZMod (ppow n p))ˣ :=
    fun p t => univ.filter fun y => v2 (orderOf y) = t
  set T : Finset ℕ := (univ : Finset (ZMod (ppow n i₀))ˣ).image fun y => v2 (orderOf y)
  -- the agreeing tuples lie in the union over `t` of the products of the `S p t`
  have hsub : (univ.filter fun w : (Π p : n.primeFactors, (ZMod (ppow n p))ˣ) =>
      ∀ p q, v2 (orderOf (w p)) = v2 (orderOf (w q))) ⊆
      T.biUnion fun t => Fintype.piFinset fun p => S p t := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [mem_biUnion]
    refine ⟨v2 (orderOf (w i₀)), mem_image.2 ⟨w i₀, mem_univ _, rfl⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro p
    simp only [S, mem_filter, mem_univ, true_and]
    exact hw p i₀
  have hcard := (card_le_card hsub).trans card_biUnion_le
  -- each product is at most `|S i₀ t| · ∏_{p ≠ i₀} φ(p^a)/2`
  have hprod : ∀ t, ((Fintype.piFinset fun p => S p t).card : ℝ) ≤
      (S i₀ t).card * ∏ p ∈ univ.erase i₀, ((Nat.totient (ppow n p) : ℝ) / 2) := by
    intro t
    rw [Fintype.card_piFinset, Nat.cast_prod, ← mul_prod_erase univ _ (mem_univ i₀)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    gcongr with p _
    have h := hhalf p t
    have h' : (S p t).card * 2 ≤ Nat.totient (ppow n p) := by
      simp only [S]
      omega
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast h'
  -- the `S i₀ t` partition the units at `i₀`
  have hsum : ∑ t ∈ T, ((S i₀ t).card : ℝ) = Nat.totient (ppow n i₀) := by
    have h := card_eq_sum_card_image (fun y : (ZMod (ppow n i₀))ˣ => v2 (orderOf y)) univ
    rw [card_univ, ZMod.card_units_eq_totient] at h
    rw [h]
    push_cast
    rfl
  -- the count of the factors other than `i₀`
  have hk : (univ.erase i₀).card = numPrimeFactors n - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
    rfl
  calc ((univ.filter fun w : (Π p : n.primeFactors, (ZMod (ppow n p))ˣ) =>
          ∀ p q, v2 (orderOf (w p)) = v2 (orderOf (w q))).card : ℝ) * 2 ^ (numPrimeFactors n - 1)
      ≤ (∑ t ∈ T, ((Fintype.piFinset fun p => S p t).card : ℝ)) * 2 ^ (numPrimeFactors n - 1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (∑ t ∈ T, (S i₀ t).card * ∏ p ∈ univ.erase i₀, ((Nat.totient (ppow n p) : ℝ) / 2)) *
          2 ^ (numPrimeFactors n - 1) := by
        gcongr with t _
        exact hprod t
    _ = Nat.totient (ppow n i₀) * ∏ p ∈ univ.erase i₀, (Nat.totient (ppow n p) : ℝ) := by
        rw [← sum_mul, hsum, prod_div_distrib, prod_const, hk]
        field_simp
    _ = Nat.totient n := by
        rw [totient_eq_prod hn0]
        exact mul_prod_erase univ (fun p => (Nat.totient (ppow n p) : ℝ)) (mem_univ i₀)

open Classical in
/-- The units modulo `n` that are not good are at most `φ(n)/2^{k−1}`: by `FailImp` their local
orders have equal powers of `2`, and the Chinese remainder map is injective. -/
theorem card_bad_le {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    (((units n).filter fun x => ¬ Good n x).card : ℝ) * 2 ^ (numPrimeFactors n - 1) ≤
      Nat.totient n := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have mem : ∀ {x : ℕ}, x ∈ units n ↔ x < n ∧ n.Coprime x := by
    intro x
    simp [units, mem_filter, mem_range]
  let f : ℕ → Π p : n.primeFactors, (ZMod (ppow n p))ˣ := fun x =>
    if h : n.Coprime x then crt hn0 (ZMod.unitOfCoprime x h.symm) else 1
  have hmaps : ∀ x ∈ (units n).filter fun x => ¬ Good n x,
      f x ∈ univ.filter fun w : (Π p : n.primeFactors, (ZMod (ppow n p))ˣ) =>
        ∀ p q, v2 (orderOf (w p)) = v2 (orderOf (w q)) := by
    intro x hx
    obtain ⟨hxu, hbad⟩ := mem_filter.1 hx
    have hcop : n.Coprime x := (mem.1 hxu).2
    have hfail : ¬ Even (ord n x) ∨ (x : ZMod n) ^ (ord n x / 2) = -1 := by
      unfold Good at hbad
      tauto
    have hloc : ∀ p : n.primeFactors, orderOf (f x p) = localOrd n p x := by
      intro p
      simp only [f, dite_eq_left hcop]
      rw [← orderOf_units, crt_coe hn0 _ x (ZMod.coe_unitOfCoprime x hcop.symm) p]
      rfl
    simp only [mem_filter, mem_univ, true_and]
    intro p q
    rw [hloc p, hloc q]
    exact failImp n x hn hcop.symm hfail p p.2 q q.2
  have hinj : Set.InjOn f ((units n).filter fun x => ¬ Good n x) := by
    intro x hx y hy hxy
    have hx' := mem.1 (mem_filter.1 hx).1
    have hy' := mem.1 (mem_filter.1 hy).1
    simp only [f, dite_eq_left hx'.2, dite_eq_left hy'.2] at hxy
    have hu := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) ((crt hn0).injective hxy)
    simp only [ZMod.coe_unitOfCoprime] at hu
    rw [← ZMod.val_cast_of_lt hx'.1, ← ZMod.val_cast_of_lt hy'.1, hu]
  have hle := card_le_card_of_injOn f hmaps hinj
  calc (((units n).filter fun x => ¬ Good n x).card : ℝ) * 2 ^ (numPrimeFactors n - 1)
      ≤ ((univ.filter fun w : (Π p : n.primeFactors, (ZMod (ppow n p))ˣ) =>
          ∀ p q, v2 (orderOf (w p)) = v2 (orderOf (w q))).card : ℝ) *
          2 ^ (numPrimeFactors n - 1) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    _ ≤ Nat.totient n := card_agree_le hn h1

/-- **The claim `GoodProb`** (Shor's `1 − 1/2^{k−1}`; NC Theorem 5.3 with the bound its proof
supports). -/
theorem goodProb : GoodProb := by
  classical
  intro n hn h1
  have hφ : 0 < Nat.totient n := Nat.totient_pos.2 (by omega)
  have hsplit := card_filter_add_card_filter_not (s := units n) (Good n)
  have hunits : (units n).card = Nat.totient n := (Nat.totient_eq_card_coprime n).symm
  rw [hunits] at hsplit
  have hbad := card_bad_le hn h1
  unfold goodFrac
  have hpow : (0 : ℝ) < 2 ^ (numPrimeFactors n - 1) := by positivity
  rw [le_div_iff₀ (by exact_mod_cast hφ)]
  have hgood : (((units n).filter (Good n)).card : ℝ) =
      Nat.totient n - ((units n).filter fun x => ¬ Good n x).card := by
    rw [← hsplit]
    push_cast
    ring
  rw [hgood, sub_mul, one_mul]
  have : ((units n).filter fun x => ¬ Good n x).card ≤ (Nat.totient n : ℝ) / 2 ^ (numPrimeFactors n - 1) := by
    rw [le_div_iff₀ hpow]
    exact hbad
  calc (Nat.totient n : ℝ) - 1 / 2 ^ (numPrimeFactors n - 1) * Nat.totient n
      = Nat.totient n - Nat.totient n / 2 ^ (numPrimeFactors n - 1) := by ring
    _ ≤ Nat.totient n - ((units n).filter fun x => ¬ Good n x).card := by linarith

end QCertBench.FACTORRED
