import QCertBench.ORDERFIND.State

/-!
# ORDERFIND: the exact probabilities (5.5)–(5.7)

* Measuring the two registers of (5.4) picks the terms with `|c⟩|y⟩` (`outcomeProb_eq`).
* (5.5): the terms with `x^a ≡ x^k`; (5.6): they are `a = br + k` (the order, Mathlib's
  `pow_eq_pow_iff_modEq`); (5.7): `e^{2πikc/q}` has modulus one and `rc` may be replaced by
  `{rc}_q` (`ePhase_congr`).
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-! ## `e^{2πiv/q}` -/

theorem ePhase_add (q : ℕ) (u v : ℤ) : ePhase q (u + v) = ePhase q u * ePhase q v := by
  rw [ePhase, ePhase, ePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ePhase (q : ℕ) (v : ℤ) : ‖ePhase q v‖ = 1 := by
  rw [ePhase, show 2 * Real.pi * Complex.I * (v : ℂ) / (q : ℂ) =
    ((2 * Real.pi * v / q : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem ePhase_congr {q : ℕ} (hq : 0 < q) {v w : ℤ} (h : v ≡ w [ZMOD q]) :
    ePhase q v = ePhase q w := by
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have hv : v = w + q * m := by linarith
  rw [hv, ePhase_add]
  have : ePhase q (q * m) = 1 := by
    rw [ePhase, show 2 * Real.pi * Complex.I * (((q * m : ℤ)) : ℂ) / (q : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by
        have : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
        push_cast; field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [this, mul_one]

/-! ## The outcome probability of (5.4) -/

theorem append_inj {m n : ℕ} (c c' : Qubits m) (y y' : Qubits n) :
    Fin.append c' y' = Fin.append c y ↔ c' = c ∧ y' = y := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa [Fin.append_left] using congrFun h (Fin.castAdd n i)
    · simpa [Fin.append_right] using congrFun h (Fin.natAdd m i)
  · rintro ⟨rfl, rfl⟩; rfl

variable {ℓ L : ℕ}

/-- Measuring both registers of (5.4) gives `|q^{−1}∑_{a : x^a mod n = y} e^{2πiac/q}|²`. -/
theorem outcomeProb_eq (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N)
    (hxb : x * b ≡ 1 [MOD toNat N]) (c : Qubits L) (y : Qubits ℓ) :
    outcomeProb ℓ L N x b c y =
      ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ a ∈ Finset.univ.filter (fun a : Qubits L =>
        bits ℓ (x ^ toNat a % toNat N) = y), ePhase (2 ^ L) ((toNat a * toNat c : ℕ) : ℤ)‖ ^ 2 := by
  rw [outcomeProb, prob, finalState_eq N x b hN hxb, map_sum]
  have hterm : ∀ a : Qubits L, measProj (outW L ℓ) (Fin.append c y)
      (∑ c' : Qubits L, (((2 ^ L : ℕ) : ℂ)⁻¹ * ePhase (2 ^ L) ((toNat a * toNat c' : ℕ) : ℤ)) •
        ket (label c' (bits ℓ (x ^ toNat a % toNat N)) 0 0 0 0 0)) =
      if bits ℓ (x ^ toNat a % toNat N) = y then
        (((2 ^ L : ℕ) : ℂ)⁻¹ * ePhase (2 ^ L) ((toNat a * toNat c : ℕ) : ℤ)) •
          ket (label c y 0 0 0 0 0) else 0 := by
    intro a
    rw [map_sum]
    simp only [map_smul, measProj_ket, label_comp_outW, append_inj]
    by_cases hy : bits ℓ (x ^ toNat a % toNat N) = y
    · rw [ite_eq_left hy, Finset.sum_eq_single c]
      · rw [ite_eq_left ⟨rfl, hy⟩, hy]
      · intro c' _ hc'
        rw [ite_eq_right (fun h => hc' h.1), smul_zero]
      · simp
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [ite_eq_right (fun h => hy h.2), smul_zero]
  simp only [hterm]
  rw [← Finset.sum_filter, ← Finset.sum_smul, norm_smul, norm_ket, mul_one, ← Finset.mul_sum]

/-- Sums over the labels of the first register are sums over `range q`. -/
theorem sum_qubits_eq_range (F : ℕ → ℂ) :
    ∑ a : Qubits L, F (toNat a) = ∑ a ∈ Finset.range (2 ^ L), F a := by
  rw [← (QFT.labelEquiv L).symm.sum_comp]
  have h : ∀ i : Fin (2 ^ L), toNat ((QFT.labelEquiv L).symm i) = i := fun i => by
    rw [← QFT.labelEquiv_apply, Equiv.apply_symm_apply]
  simp only [h]
  exact Fin.sum_univ_eq_sum_range (fun a => F a) (2 ^ L)

theorem bits_pow_eq_iff (N : Qubits ℓ) (x a k : ℕ) (hN : 1 ≤ toNat N) :
    bits ℓ (x ^ a % toNat N) = bits ℓ (x ^ k % toNat N) ↔ x ^ a ≡ x ^ k [MOD toNat N] := by
  have hlt := toNat_lt N
  rw [bits_inj (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlt.le)
    (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hlt.le)]
  rfl

/-- **(5.5).** -/
theorem prob_55 (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N) (hxb : x * b ≡ 1 [MOD toNat N])
    (c : Qubits L) (k : ℕ) :
    outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
      ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ a ∈ (Finset.range (2 ^ L)).filter
        (fun a => x ^ a ≡ x ^ k [MOD toNat N]), ePhase (2 ^ L) ((a * toNat c : ℕ) : ℤ)‖ ^ 2 := by
  rw [outcomeProb_eq N x b hN hxb, Finset.sum_filter, Finset.sum_filter]
  congr 3
  simp only [bits_pow_eq_iff N x _ k (by omega)]
  exact sum_qubits_eq_range (fun a => if x ^ a ≡ x ^ k [MOD toNat N] then
    ePhase (2 ^ L) ((a * toNat c : ℕ) : ℤ) else 0)

/-- The powers of `x` repeat with the order: `x^a ≡ x^k` exactly when `a ≡ k (mod r)`. -/
theorem pow_modEq_iff (n x a k : ℕ) (hx : Nat.Coprime x n) :
    x ^ a ≡ x ^ k [MOD n] ↔ a ≡ k [MOD ord n x] := by
  have hu : ((ZMod.unitOfCoprime x hx : (ZMod n)ˣ) : ZMod n) = x := ZMod.coe_unitOfCoprime x hx
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, ord, ← hu,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, orderOf_units]
  exact pow_eq_pow_iff_modEq

/-- The `a < q` with `a ≡ k (mod r)`, for `k < r`, are `br + k` for `b ≤ ⌊(q − k − 1)/r⌋`. -/
theorem filter_eq_image (q r k : ℕ) (hr : 0 < r) (hk : k < r) (hkq : k < q) :
    (Finset.range q).filter (fun a => a ≡ k [MOD r]) =
      (Finset.range ((q - k - 1) / r + 1)).image (fun j => j * r + k) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨ha, hmod⟩
    have hak : a % r = k := by rw [Nat.ModEq, Nat.mod_eq_of_lt hk] at hmod; exact hmod
    refine ⟨a / r, ?_, ?_⟩
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
      have := Nat.div_add_mod a r
      have : a / r * r = a - k := by rw [mul_comm]; omega
      omega
    · have := Nat.div_add_mod a r
      rw [mul_comm] at this; omega
  · rintro ⟨j, hj, rfl⟩
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr] at hj
    refine ⟨by omega, ?_⟩
    rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]

/-- **(5.6).** -/
theorem prob_56 (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N) (hxb : x * b ≡ 1 [MOD toNat N])
    (hr : 0 < ord (toNat N) x) (hq : ord (toNat N) x ≤ 2 ^ L) (c : Qubits L) (k : ℕ)
    (hk : k < ord (toNat N) x) :
    outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
      ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range ((2 ^ L - k - 1) / ord (toNat N) x + 1),
        ePhase (2 ^ L) (((j * ord (toNat N) x + k) * toNat c : ℕ) : ℤ)‖ ^ 2 := by
  rw [prob_55 N x b hN hxb]
  simp only [pow_modEq_iff _ _ _ _ (Nat.coprime_of_mul_modEq_one b hxb)]
  rw [filter_eq_image _ _ _ hr hk (by omega), Finset.sum_image]
  intro i _ j _ hij
  have : i * ord (toNat N) x = j * ord (toNat N) x := by simpa using hij
  exact Nat.eq_of_mul_eq_mul_right hr this

/-- `{v}_q ≡ v (mod q)`. -/
theorem symRes_modEq (q : ℕ) (v : ℤ) : symRes q v ≡ v [ZMOD q] := by
  unfold symRes
  split_ifs
  · exact Int.mod_modEq v q
  · have : v % (q : ℤ) - q ≡ v % q [ZMOD q] := by
      rw [Int.ModEq, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]
    exact this.trans (Int.mod_modEq v q)

/-- **(5.7).** -/
theorem prob_57 (N : Qubits ℓ) (x b : ℕ) (hN : 2 ≤ toNat N) (hxb : x * b ≡ 1 [MOD toNat N])
    (hr : 0 < ord (toNat N) x) (hq : ord (toNat N) x ≤ 2 ^ L) (c : Qubits L) (k : ℕ)
    (hk : k < ord (toNat N) x) :
    outcomeProb ℓ L N x b c (bits ℓ (x ^ k % toNat N)) =
      ‖((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range ((2 ^ L - k - 1) / ord (toNat N) x + 1),
        ePhase (2 ^ L) (j * symRes (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ))‖ ^ 2 := by
  rw [prob_56 N x b hN hxb hr hq c k hk]
  congr 1
  have hsplit : ∀ j : ℕ, ePhase (2 ^ L) (((j * ord (toNat N) x + k) * toNat c : ℕ) : ℤ) =
      ePhase (2 ^ L) ((k * toNat c : ℕ) : ℤ) *
        ePhase (2 ^ L) (j * symRes (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ)) := by
    intro j
    rw [← ePhase_add]
    apply ePhase_congr (by positivity)
    have h := (symRes_modEq (2 ^ L) ((ord (toNat N) x * toNat c : ℕ) : ℤ)).mul_left (j : ℤ)
    have h2 := h.add_left ((k * toNat c : ℕ) : ℤ)
    refine (Int.ModEq.trans ?_ h2.symm)
    push_cast
    ring_nf
    rfl
  simp only [hsplit, ← Finset.mul_sum]
  rw [mul_left_comm, norm_mul (ePhase _ _), norm_ePhase, one_mul]

end

end QCertBench.ORDERFIND
