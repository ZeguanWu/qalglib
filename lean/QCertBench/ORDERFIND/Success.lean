import QCertBench.ORDERFIND.Bound
import QCertBench.HADAMARDTEST.Basic

/-!
# ORDERFIND: one run and `K` runs

* The outcome probabilities sum to one (`sum_outcomeProb`): the circuit is unitary, and the
  register measurement is CIRCUIT's.
* **The good states** (Shor p. 19): for each `d < r` coprime to `r`, `c_d = round(dq/r)` has
  `|rc_d − dq| ≤ r/2` (`round_close`); the `c_d` are distinct, and with the `r` values `x^k` they give
  `rφ(r)` distinct outcomes, each with candidate `r` and probability at least `1/3r²` for `n ≥ 32`.
  So one run succeeds with probability at least `φ(r)/3r` (`successProb_ge`).
* **`K` runs** (`runsProb_ge`): if some run's candidate is `r`, the output is `r` (a checked
  candidate is a multiple of `r`); the runs are independent, so all `K` fail with probability
  `(1 − p)^K ≤ (1 − φ(r)/3r)^K`.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

variable {ℓ L : ℕ}

/-! ## Total probability -/

theorem outcomeProb_nonneg (N : Qubits ℓ) (x b : ℕ) (c : Qubits L) (y : Qubits ℓ) :
    0 ≤ outcomeProb ℓ L N x b c y := by
  rw [outcomeProb, prob]; positivity

theorem sum_outcomeProb (N : Qubits ℓ) (x b : ℕ) :
    ∑ c : Qubits L, ∑ y : Qubits ℓ, outcomeProb ℓ L N x b c y = 1 := by
  have hU : Circuit.eval (fun _ g => g.mat) (program ℓ L N x b) ∈
      Matrix.unitaryGroup (Qubits (Wires L ℓ)) ℂ :=
    Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) _
  have hnorm : ‖finalState ℓ L N x b‖ = 1 := by
    rw [finalState, HADAMARDTEST.norm_act_unitary hU, norm_ket]
  have hmeas := (register_measurement (L + ℓ) (Wires L ℓ) (outW L ℓ)).2 (finalState ℓ L N x b)
  have h1 : ∑ c : Qubits L, ∑ y : Qubits ℓ, outcomeProb ℓ L N x b c y =
      ∑ a : Qubits (L + ℓ), prob (measProj (outW L ℓ)) (finalState ℓ L N x b) a := by
    rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv L ℓ).sum_comp]
    refine Fintype.sum_congr _ _ fun p => ?_
    rw [outcomeProb]
    congr 1
  rw [h1]
  simp only [hmeas]
  rw [Finset.sum_fiberwise Finset.univ (fun z : Qubits (Wires L ℓ) => z ∘ outW L ℓ)
    (fun z => ‖finalState ℓ L N x b z‖ ^ 2), ← EuclideanSpace.norm_sq_eq, hnorm, one_pow]

/-! ## The good states -/

/-- Rounding `dq/r`: `c = ⌊(2dq + r)/2r⌋` has `|rc − dq| ≤ r/2`. -/
theorem round_close (q r d : ℕ) (hr : 0 < r) :
    |((r * ((2 * d * q + r) / (2 * r)) : ℕ) : ℤ) - (d : ℤ) * q| * 2 ≤ r := by
  set c := (2 * d * q + r) / (2 * r)
  have h1 : c * (2 * r) ≤ 2 * d * q + r := Nat.div_mul_le_self _ _
  have h2 : 2 * d * q + r < c * (2 * r) + 2 * r := Nat.lt_div_mul_add (by omega)
  have h1z : ((c : ℤ) * (2 * r)) ≤ 2 * d * q + r := by exact_mod_cast h1
  have h2z : (2 * d * q + r : ℤ) < (c : ℤ) * (2 * r) + 2 * r := by exact_mod_cast h2
  push_cast
  rcases abs_cases ((r : ℤ) * c - d * q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

theorem round_lt (q r d : ℕ) (hr : 0 < r) (hrq : r < q) (hd : d < r) :
    (2 * d * q + r) / (2 * r) < q := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (d + 1) * q ≤ r * q := Nat.mul_le_mul_right q hd
  nlinarith

/-- Distinct `d` give distinct `c_d`. -/
theorem round_inj (q r d d' c : ℕ) (hrq : r < q)
    (h1 : |((r * c : ℕ) : ℤ) - (d : ℤ) * q| * 2 ≤ r)
    (h2 : |((r * c : ℕ) : ℤ) - (d' : ℤ) * q| * 2 ≤ r) : d = d' := by
  have hq : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have h3 : |((d : ℤ) - d') * q| * 2 ≤ 2 * r := by
    rw [show ((d : ℤ) - d') * q = (((r * c : ℕ) : ℤ) - d' * q) - (((r * c : ℕ) : ℤ) - d * q) by
      ring]
    have := abs_sub (((r * c : ℕ) : ℤ) - d' * q) (((r * c : ℕ) : ℤ) - d * q)
    linarith
  rw [abs_mul, abs_of_pos hq] at h3
  have hrq' : (r : ℤ) < q := by exact_mod_cast hrq
  have : |(d : ℤ) - d'| < 1 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hq.le
    linarith
  have := abs_lt.1 this
  omega

theorem pow_inj (n x b : ℕ) (hxb : x * b ≡ 1 [MOD n]) (k k' : ℕ)
    (hk : k < ord n x) (hk' : k' < ord n x) (h : x ^ k ≡ x ^ k' [MOD n]) : k = k' := by
  rw [pow_modEq_iff _ _ _ _ (Nat.coprime_of_mul_modEq_one b hxb)] at h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h
  exact h

/-- **One run succeeds with probability at least `φ(r)/3r`** (for `n ≥ 32`). -/
theorem successProb_ge (N : Qubits ℓ) (x b : ℕ) (hS : InSetting ℓ L N x b)
    (h32 : 32 ≤ toNat N) :
    (Nat.totient (ord (toNat N) x) : ℝ) / (3 * ord (toNat N) x) ≤ successProb ℓ L N x b := by
  have hS' := hS
  obtain ⟨hN, hxb, hq1, hq2⟩ := hS
  obtain ⟨hr, hrn, -, -⟩ := ord_facts (toNat N) x b hN hxb
  have hrq : ord (toNat N) x < 2 ^ L :=
    lt_of_lt_of_le hrn (le_trans (Nat.le_self_pow (by norm_num) _) hq1)
  set r := ord (toNat N) x with hr_def
  set n := toNat N with hn_def
  set q := 2 ^ L with hq_def
  set cd : ℕ → ℕ := fun d => (2 * d * q + r) / (2 * r) with hcd
  set D := (Finset.range r).filter (fun d => Nat.Coprime d r) with hD
  set S := D ×ˢ Finset.range r with hSdef
  set F : ℕ × ℕ → Qubits L × Qubits ℓ := fun p => (bits L (cd p.1), bits ℓ (x ^ p.2 % n)) with hF
  set g : Qubits L × Qubits ℓ → ℝ := fun p =>
    if cand n q (toNat p.1) = r then outcomeProb ℓ L N x b p.1 p.2 else 0 with hg
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p; simp only [hg]; split_ifs
    · exact outcomeProb_nonneg N x b _ _
    · exact le_rfl
  have hsucc : successProb ℓ L N x b = ∑ p, g p := by
    rw [successProb, ← Fintype.sum_prod_type']
  -- each good outcome
  have hcdq : ∀ d ∈ D, cd d < q := by
    intro d hd
    exact round_lt q r d hr hrq (Finset.mem_range.1 (Finset.mem_filter.1 hd).1)
  have hclose : ∀ d, |((r * cd d : ℕ) : ℤ) - (d : ℤ) * q| * 2 ≤ r := fun d => round_close q r d hr
  have htoNat : ∀ d ∈ D, toNat (bits L (cd d)) = cd d := by
    intro d hd; rw [toNat_bits', Nat.mod_eq_of_lt (hcdq d hd)]
  have hgood : ∀ p ∈ S, 1 / (3 * (r : ℝ) ^ 2) ≤ g (F p) := by
    rintro ⟨d, k⟩ hp
    obtain ⟨hd, hk⟩ := Finset.mem_product.1 hp
    have hk' := Finset.mem_range.1 hk
    have hcop := (Finset.mem_filter.1 hd).2
    simp only [hg, hF]
    rw [htoNat d hd, candidate ℓ L N x b hS' (cd d) d (hclose d) hcop, ite_eq_left rfl]
    have hs : |symRes q ((r * toNat (bits L (cd d)) : ℕ) : ℤ)| * 2 ≤ r := by
      rw [htoNat d hd]
      exact ((closeness q r hr hrq (cd d)).1).2 ⟨d, hclose d⟩
    exact perState_bound ℓ L N x b hS' h32 (bits L (cd d)) k hk' hs
  -- injectivity
  have hinj : Set.InjOn F S := by
    rintro ⟨d, k⟩ hp ⟨d', k'⟩ hp' hFF
    obtain ⟨hd, hk⟩ := Finset.mem_product.1 hp
    obtain ⟨hd', hk2⟩ := Finset.mem_product.1 hp'
    simp only [hF, Prod.mk.injEq] at hFF
    have hc : cd d = cd d' := by
      have := congrArg toNat hFF.1
      rwa [htoNat d hd, htoNat d' hd'] at this
    have hdd : d = d' := round_inj q r d d' (cd d) hrq (hclose d) (by rw [hc]; exact hclose d')
    have hkk : k = k' := by
      have := (bits_pow_eq_iff N x k k' (by omega)).1 hFF.2
      exact pow_inj n x b hxb k k' (Finset.mem_range.1 hk) (Finset.mem_range.1 hk2) this
    rw [hdd, hkk]
  have hcard : (S.card : ℝ) = Nat.totient r * r := by
    rw [hSdef, Finset.card_product, Finset.card_range, hD, Nat.totient]
    have : (Finset.range r).filter (fun d => Nat.Coprime d r) =
        (Finset.range r).filter (Nat.Coprime r) := by
      congr 1; funext d; exact propext Nat.coprime_comm
    rw [this]; push_cast; ring
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  calc (Nat.totient r : ℝ) / (3 * r) = (S.card : ℝ) * (1 / (3 * (r : ℝ) ^ 2)) := by
        rw [hcard]; field_simp
    _ = ∑ p ∈ S, 1 / (3 * (r : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, g (F p) := Finset.sum_le_sum hgood
    _ = ∑ p ∈ S.image F, g p := (Finset.sum_image hinj).symm
    _ ≤ ∑ p, g p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => hg0 p)
    _ = successProb ℓ L N x b := hsucc.symm

/-! ## `K` runs -/

theorem output_eq_of_success (n q x r : ℕ) {K : ℕ} (ω : Fin K → Qubits L × Qubits ℓ)
    (hr : 0 < r) (hxr : x ^ r ≡ 1 [MOD n]) (hdvd : ∀ r', x ^ r' ≡ 1 [MOD n] → r ∣ r')
    (h : ∃ i, cand n q (toNat (ω i).1) = r) : output n q x ω = r := by
  obtain ⟨i, hi⟩ := h
  have hmem : r ∈ checked n q x ω := by
    rw [checked, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨i, Finset.mem_univ _, hi⟩, hr, hxr⟩
  have hne : (checked n q x ω).Nonempty := ⟨r, hmem⟩
  rw [output, dite_eq_left hne]
  apply le_antisymm (Finset.min'_le _ _ hmem)
  apply Finset.le_min'
  intro y hy
  rw [checked, Finset.mem_filter] at hy
  exact Nat.le_of_dvd hy.2.1 (hdvd y hy.2.2)

theorem prod_ite_all {K : ℕ} (A : Fin K → Prop) [DecidablePred A] (f : Fin K → ℝ) :
    (if ∀ i, A i then ∏ i, f i else 0) = ∏ i, (if A i then f i else 0) := by
  by_cases h : ∀ i, A i
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- **`K` independent runs output `r` with probability at least `1 − (1 − φ(r)/3r)^K`.** -/
theorem runsProb_ge (N : Qubits ℓ) (x b : ℕ) (hS : InSetting ℓ L N x b) (h32 : 32 ≤ toNat N)
    (K : ℕ) :
    1 - (1 - (Nat.totient (ord (toNat N) x) : ℝ) / (3 * ord (toNat N) x)) ^ K ≤
      runsProb ℓ L N x b K (fun ω => output (toNat N) (2 ^ L) x ω = ord (toNat N) x) := by
  have hS' := hS
  obtain ⟨hN, hxb, -, -⟩ := hS
  obtain ⟨hr, -, hxr, hdvd⟩ := ord_facts (toNat N) x b hN hxb
  set r := ord (toNat N) x
  set P : Qubits L × Qubits ℓ → ℝ := fun o => outcomeProb ℓ L N x b o.1 o.2 with hP
  set succ : Qubits L × Qubits ℓ → Prop := fun o => cand (toNat N) (2 ^ L) (toNat o.1) = r
  have hP0 : ∀ o, 0 ≤ P o := fun o => outcomeProb_nonneg N x b o.1 o.2
  have htot : ∑ o, P o = 1 := by rw [Fintype.sum_prod_type']; exact sum_outcomeProb N x b
  set p := successProb ℓ L N x b with hp
  have hpsum : ∑ o, (if succ o then P o else 0) = p := by
    rw [hp, successProb, ← Fintype.sum_prod_type']
  have hfail : ∑ o, (if ¬ succ o then P o else 0) = 1 - p := by
    rw [← htot, ← hpsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : succ o <;> simp [h]
  have hp1 : p ≤ 1 := by
    rw [← hpsum, ← htot]
    exact Finset.sum_le_sum fun o _ => by split_ifs <;> simp [hP0 o]
  have hpge := successProb_ge N x b hS' h32
  -- all runs fail
  have hall : runsProb ℓ L N x b K (fun ω => ∀ i, ¬ succ (ω i)) = (1 - p) ^ K := by
    rw [runsProb]
    simp only [prod_ite_all (fun i => ¬ succ _)]
    rw [← Fintype.prod_sum (fun _ o => if ¬ succ o then P o else 0)]
    simp only [hfail, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have htotK : ∑ ω : Fin K → Qubits L × Qubits ℓ, ∏ i, P (ω i) = 1 := by
    rw [← Fintype.prod_sum (fun _ o => P o), htot, Finset.prod_const_one]
  have hsplit : runsProb ℓ L N x b K (fun ω => ∃ i, succ (ω i)) =
      1 - runsProb ℓ L N x b K (fun ω => ∀ i, ¬ succ (ω i)) := by
    rw [runsProb, runsProb, ← htotK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ∃ i, succ (ω i)
    · have h' : ¬ ∀ i, ¬ succ (ω i) := fun ha => by obtain ⟨i, hi⟩ := h; exact ha i hi
      rw [ite_eq_left h, ite_eq_right h', sub_zero]
    · have h' : ∀ i, ¬ succ (ω i) := fun i hi => h ⟨i, hi⟩
      rw [ite_eq_right h, ite_eq_left h', sub_self]
  have hmono : runsProb ℓ L N x b K (fun ω => ∃ i, succ (ω i)) ≤
      runsProb ℓ L N x b K (fun ω => output (toNat N) (2 ^ L) x ω = r) := by
    rw [runsProb, runsProb]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : ∃ i, succ (ω i)
    · rw [ite_eq_left h, ite_eq_left (output_eq_of_success _ _ x r ω hr hxr hdvd h)]
    · rw [ite_eq_right h]
      split_ifs
      · exact Finset.prod_nonneg fun i _ => hP0 (ω i)
      · exact le_rfl
  have hpow : (1 - p) ^ K ≤ (1 - (Nat.totient r : ℝ) / (3 * r)) ^ K :=
    pow_le_pow_left₀ (by linarith) (by linarith) K
  rw [hsplit, hall] at hmono
  linarith

end

end QCertBench.ORDERFIND
