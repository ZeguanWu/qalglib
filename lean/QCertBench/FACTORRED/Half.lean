import QCertBench.FACTORRED.Gcd

/-!
# FACTORRED: half of the units of an odd prime power (NC Lemma A4.12)

NC's proof (p. 633–634): with a generator `g` of `Z*_{p^α}` (Theorem A4.10, here Mathlib's
`ZMod.isCyclic_units_of_prime_pow`), the element `g^k` has order divisible by `2^d` exactly when `k`
is odd. So exactly half of the units have order divisible by `2^d`, and at most half have any
given largest power of `2` dividing their order (Shor's form).

* `card_units_filter`: counting the units `x < n` (naturals) by a property of `(x : ZMod n)` is
  counting the units of `ZMod n`;
* `two_pow_dvd_div_gcd_iff`: for even `c` with `2^d ∥ c`, `2^d ∣ c / gcd(c, k)` iff `k` is odd;
* `half_cyclic`, `half_cyclic_v2`: the two counts in a finite cyclic group of even order;
* `halfOrder`: the claim `HalfOrder`; `half_units`: its second part on `(ZMod p^α)ˣ`.
-/

namespace QCertBench.FACTORRED

open QCertBench.ORDERFIND Finset

/-- Counting the units `x < n` by a property of `(x : ZMod n)` is counting the units of
`ZMod n`. -/
theorem card_units_filter (n : ℕ) [NeZero n] (P : ZMod n → Prop) [DecidablePred P] :
    ((units n).filter fun x : ℕ => P (x : ZMod n)).card =
      (univ.filter fun u : (ZMod n)ˣ => P (u : ZMod n)).card := by
  have mem : ∀ {x : ℕ}, x ∈ units n ↔ x < n ∧ n.Coprime x := by
    intro x
    simp [units, mem_filter, mem_range]
  refine card_bij' (fun x hx => ZMod.unitOfCoprime x (mem.1 (mem_filter.1 hx).1).2.symm)
    (fun u _ => (u : ZMod n).val) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, ZMod.coe_unitOfCoprime]
    exact (mem_filter.1 hx).2
  · intro u hu
    refine mem_filter.2 ⟨mem.2 ⟨ZMod.val_lt _, (ZMod.val_coe_unit_coprime u).symm⟩, ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (mem_filter.1 hu).2
  · intro x hx
    simp only [ZMod.coe_unitOfCoprime]
    exact ZMod.val_cast_of_lt (mem.1 (mem_filter.1 hx).1).1
  · intro u _
    ext
    simp [ZMod.coe_unitOfCoprime]

/-- The odd numbers below `2m`: there are `m`. -/
theorem card_odd_range (m : ℕ) : ((range (2 * m)).filter Odd).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, range_add_one, range_add_one, filter_insert,
      filter_insert, ite_eq_left (odd_two_mul_add_one m),
      ite_eq_right (by simp : ¬ Odd (2 * m)), card_insert_of_notMem (by simp), ih]

/-- For even `c ≠ 0` with `2^d ∥ c`: `2^d ∣ c / gcd(c, k)` exactly when `k` is odd. -/
theorem two_pow_dvd_div_gcd_iff {c : ℕ} (hc : c ≠ 0) (h2 : 2 ∣ c) (k : ℕ) :
    2 ^ v2 c ∣ c / Nat.gcd c k ↔ Odd k := by
  have hcm : 2 ^ v2 c * (c / 2 ^ v2 c) = c := Nat.ordProj_mul_ordCompl_eq_self c 2
  have hm : ¬ 2 ∣ c / 2 ^ v2 c := Nat.not_dvd_ordCompl Nat.prime_two hc
  have hg : Nat.gcd c k ∣ c := Nat.gcd_dvd_left c k
  rw [Nat.dvd_div_iff_mul_dvd hg]
  have key : Nat.gcd c k * 2 ^ v2 c ∣ c ↔ Nat.gcd c k ∣ c / 2 ^ v2 c := by
    have h : Nat.gcd c k * 2 ^ v2 c ∣ 2 ^ v2 c * (c / 2 ^ v2 c) ↔ Nat.gcd c k ∣ c / 2 ^ v2 c := by
      rw [mul_comm (Nat.gcd c k), Nat.mul_dvd_mul_iff_left (by positivity)]
    rwa [hcm] at h
  rw [key]
  constructor
  · intro hgm
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2k
    exact hm (dvd_trans (Nat.dvd_gcd h2 h2k) hgm)
  · intro hk
    have hg2 : ¬ 2 ∣ Nat.gcd c k := fun h2g =>
      (Nat.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 (dvd_trans h2g (Nat.gcd_dvd_right c k)))
    have hcop : Nat.Coprime (Nat.gcd c k) (2 ^ v2 c) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hg2).symm
    exact hcop.dvd_of_dvd_mul_left (by rw [hcm]; exact hg)

/-- **NC Lemma A4.12 in a cyclic group**: in a finite cyclic group of even order `c`, exactly half
of the elements have order divisible by `2^d`, `2^d ∥ c`. -/
theorem half_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsCyclic G]
    (h2 : 2 ∣ Fintype.card G) :
    2 * (univ.filter fun u : G => 2 ^ v2 (Fintype.card G) ∣ orderOf u).card = Fintype.card G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hc0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have himg : (range (orderOf g)).image (fun i => g ^ i) = univ := IsCyclic.image_range_orderOf hg
  have hset : (univ.filter fun u : G => 2 ^ v2 (Fintype.card G) ∣ orderOf u) =
      ((range (Fintype.card G)).filter Odd).image (fun i => g ^ i) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro hu
      have hu' : u ∈ (range (orderOf g)).image (fun i => g ^ i) := himg ▸ mem_univ u
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hu'
      rw [orderOf_pow g, hord] at hu
      exact ⟨k, ⟨by rw [← hord]; exact mem_range.1 hk, (two_pow_dvd_div_gcd_iff hc0 h2 k).1 hu⟩, rfl⟩
    · rintro ⟨k, ⟨_, hodd⟩, rfl⟩
      rw [orderOf_pow g, hord]
      exact (two_pow_dvd_div_gcd_iff hc0 h2 k).2 hodd
  rw [hset, card_image_of_injOn]
  · obtain ⟨m, hm⟩ := h2
    rw [hm, card_odd_range]
  · intro i hi j hj hij
    have hi' : i < orderOf g := by rw [hord]; exact mem_range.1 (mem_filter.1 hi).1
    have hj' : j < orderOf g := by rw [hord]; exact mem_range.1 (mem_filter.1 hj).1
    exact pow_injOn_Iio_orderOf hi' hj' hij

/-- **Shor's form**: in a finite cyclic group of even order, at most half of the elements have
`2^t` as the largest power of `2` dividing their order, for every `t`. -/
theorem half_cyclic_v2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsCyclic G]
    (h2 : 2 ∣ Fintype.card G) (t : ℕ) :
    2 * (univ.filter fun u : G => v2 (orderOf u) = t).card ≤ Fintype.card G := by
  have hc0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hhalf := half_cyclic h2
  have hiff : ∀ u : G,
      2 ^ v2 (Fintype.card G) ∣ orderOf u ↔ v2 (orderOf u) = v2 (Fintype.card G) := by
    intro u
    have hu0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
    have hle : v2 (orderOf u) ≤ v2 (Fintype.card G) :=
      Finsupp.le_def.1 ((Nat.factorization_le_iff_dvd hu0 hc0).2 orderOf_dvd_card) 2
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hu0]
    unfold v2 at hle ⊢
    omega
  have hcompl := card_filter_add_card_filter_not (s := (univ : Finset G))
    (fun u : G => 2 ^ v2 (Fintype.card G) ∣ orderOf u)
  rw [card_univ] at hcompl
  by_cases ht : t = v2 (Fintype.card G)
  · have heq : (univ.filter fun u : G => v2 (orderOf u) = v2 (Fintype.card G)) =
        univ.filter fun u : G => 2 ^ v2 (Fintype.card G) ∣ orderOf u :=
      filter_congr fun u _ => (hiff u).symm
    rw [ht, heq, hhalf]
  · have hsub : (univ.filter fun u : G => v2 (orderOf u) = t) ⊆
        univ.filter fun u : G => ¬ 2 ^ v2 (Fintype.card G) ∣ orderOf u := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [hiff u, hu]
      exact ht
    have := card_le_card hsub
    omega

/-- `φ(p^α)` is even for an odd prime `p` and `α ≥ 1`. -/
lemma two_dvd_totient_prime_pow {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    2 ∣ Nat.totient (p ^ α) := by
  rw [Nat.totient_prime_pow hp (by omega)]
  apply Dvd.dvd.mul_left
  have := hp.odd_of_ne_two hp2
  obtain ⟨j, hj⟩ := this
  exact ⟨j, by omega⟩

/-- The second part of `HalfOrder` on the units of `ZMod (p^α)`. -/
theorem half_units {p α : ℕ} [NeZero (p ^ α)] (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) (t : ℕ) :
    2 * (univ.filter fun u : (ZMod (p ^ α))ˣ => v2 (orderOf u) = t).card ≤ Nat.totient (p ^ α) := by
  have : IsCyclic (ZMod (p ^ α))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 α
  have hcard : Fintype.card (ZMod (p ^ α))ˣ = Nat.totient (p ^ α) := ZMod.card_units_eq_totient _
  have := half_cyclic_v2 (G := (ZMod (p ^ α))ˣ) (hcard ▸ two_dvd_totient_prime_pow hp hp2 hα) t
  rwa [hcard] at this

/-- **The claim `HalfOrder`** (NC Lemma A4.12, and Shor's form). -/
theorem halfOrder : HalfOrder := by
  intro p α hp hp2 hα
  have : NeZero (p ^ α) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : IsCyclic (ZMod (p ^ α))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 α
  have hcard : Fintype.card (ZMod (p ^ α))ˣ = Nat.totient (p ^ α) := ZMod.card_units_eq_totient _
  have h2 : 2 ∣ Fintype.card (ZMod (p ^ α))ˣ := hcard ▸ two_dvd_totient_prime_pow hp hp2 hα
  constructor
  · have h := half_cyclic h2
    rw [hcard] at h
    refine Eq.trans ?_ h
    congr 1
    refine (card_units_filter (p ^ α) (fun z => 2 ^ v2 (Nat.totient (p ^ α)) ∣ orderOf z)).trans ?_
    exact congrArg card (filter_congr fun u _ => by simp only [orderOf_units])
  · intro t
    refine le_of_eq_of_le ?_ (half_units hp hp2 hα t)
    congr 1
    refine (card_units_filter (p ^ α) (fun z => v2 (orderOf z) = t)).trans ?_
    exact congrArg card (filter_congr fun u _ => by simp only [orderOf_units])

end QCertBench.FACTORRED
