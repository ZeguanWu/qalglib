import QCertBench.AMPTRANS.Transduction

/-!
# AMPTRANS: the amplitudes of Eq. (7), the value, and the oracle

* `sum_walsh`: `∑_x (-1)^{x·y}` is `2^n` for `y = 0` and `0` otherwise.
* `card_lt`: `b` labels have value below `b`, which is why the amplitude is exactly `b/2^n`.
* The claims `Amplitudes`, `Approximation`, `Composite`.
-/

namespace QCertBench.AMPTRANS

open QCertBench.CIRCUIT QCertBench.ARITH QCertBench.AA QCertBench.ADDERS QCertBench.QFT

noncomputable section

variable {k n : ℕ}

/-! ## Sums over labels -/

lemma walsh_zero_right (x : Qubits n) : walsh x 0 = 1 := by
  simp [walsh]

/-- `∑_x (-1)^{x·y}`. -/
lemma sum_walsh (y : Qubits n) :
    ∑ x : Qubits n, walsh x y = if y = 0 then (2 : ℂ) ^ n else 0 := by
  have hprod : ∑ x : Qubits n, walsh x y =
      ∏ i : Fin n, ∑ v : Fin 2, (-1 : ℂ) ^ ((v : ℕ) * (y i : ℕ)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [walsh, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [ite_eq_right hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hc
      exact hy (funext fun j => by_contra fun h => hc ⟨j, h⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have h1 : y i = 1 := by omega
    simp [Fin.sum_univ_two, h1]

/-- Exactly `B` labels have value below `B`, for `B ≤ 2^n`. -/
lemma card_lt {B : ℕ} (hB : B ≤ 2 ^ n) :
    (Finset.univ.filter fun x : Qubits n => toNat x < B).card = B := by
  rw [← Finset.card_range B]
  refine Finset.card_bij (fun x _ => toNat x) ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x _ y _ h
    exact (toNat_bijOn (n := n)).injOn (Set.mem_univ _) (Set.mem_univ _) h
  · intro v hv
    have hv' : v < B := by simpa using hv
    obtain ⟨x, -, hx⟩ := (toNat_bijOn (n := n)).surjOn (show v ∈ Set.Iio (2 ^ n) from by
      show v < 2 ^ n
      omega)
    exact ⟨x, by simp [hx, hv'], hx⟩

/-! ## The amplitudes -/

lemma ampl_zero_zero (b : Qubits n) : ampl b 0 0 = (toNat b : ℂ) / 2 ^ n := by
  have h : ∑ x : Qubits n, (if flagBit x b = 0 then walsh x 0 else 0) = (toNat b : ℂ) := by
    have hf : ∀ x : Qubits n, flagBit x b = 0 ↔ toNat x < toNat b := by
      intro x
      unfold flagBit
      split_ifs with h <;> simp [h]
    simp only [walsh_zero_right, hf]
    rw [Finset.sum_boole, card_lt (toNat_lt b).le]
  rw [ampl, h, div_eq_inv_mul]

/-- The two flag values add up to the whole Walsh sum. -/
lemma ampl_add (b y : Qubits n) :
    ampl b y 0 + ampl b y 1 = ((2 : ℂ) ^ n)⁻¹ * ∑ x : Qubits n, walsh x y := by
  rw [ampl, ampl, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases Fin.exists_fin_two.1 ⟨flagBit x b, rfl⟩ with h | h <;> simp [h]

/-- **Claim `Amplitudes`** (SLSB18 Eq. (7)). -/
theorem amplitudes : Amplitudes := by
  intro n b
  have hne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine ⟨ampl_zero_zero b, ?_, fun y hy => ?_⟩
  · have h := ampl_add b 0
    rw [sum_walsh, ite_eq_left rfl, inv_mul_cancel₀ hne, ampl_zero_zero] at h
    rw [eq_div_iff hne]
    have h2 : ampl b 0 1 = 1 - (toNat b : ℂ) / 2 ^ n := by
      rw [← h]
      ring
    rw [h2]
    field_simp
  · have h := ampl_add b y
    rw [sum_walsh, ite_eq_right hy, mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h

/-! ## The value -/

/-- **Claim `Approximation`.** -/
theorem approximation : Approximation := by
  intro n α h0 h1
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have hnn : 0 ≤ (2 : ℝ) ^ n * α := by positivity
  have hle := Nat.floor_le hnn
  have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ n * α)
  have hf : ⌊(2 : ℝ) ^ n * α⌋₊ < 2 ^ n := by
    rw [Nat.floor_lt hnn]
    push_cast
    nlinarith
  have hf' : ((⌊(2 : ℝ) ^ n * α⌋₊ : ℕ) : ℝ) + 1 ≤ 2 ^ n := by
    exact_mod_cast hf
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_iff₀ hpos]
    linarith
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos]
    linarith
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hpos]
    exact hf'

/-! ## The oracle -/

/-- The state after one use of `amp` on `|0⟩_data`, with the action of Eq. (1). -/
lemma act_oracle {val : Qubits k → Qubits n} {U : Op (k + n)}
    (hU : ∀ (e : Qubits k) (z : Qubits n),
      act U (ket (Fin.append e z)) = ket (Fin.append e (z + val e)))
    (c : Qubits k → ℂ) :
    act U (∑ e, c e • ket (Fin.append e (0 : Qubits n))) =
      ∑ e, c e • ket (Fin.append e (val e)) := by
  simp only [map_sum, map_smul, hU, zero_add]

/-- The amplitudes of `∑_e c_e |e⟩|val e⟩`. -/
lemma written_apply (val : Qubits k → Qubits n) (c : Qubits k → ℂ) (e : Qubits k) (b : Qubits n) :
    (∑ e', c e' • ket (Fin.append e' (val e'))) (Fin.append e b) =
      if b = val e then c e else 0 := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    ket_apply, append_inj]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [he'.symm]
  · simp

/-- The amplitude of the output on a label. -/
lemma outState_label (φ : State (k + n)) (e : Qubits k) (b y : Qubits n) (f : Fin 2)
    (a : Qubits n) :
    outState φ (label e b y f a) =
      if a = 0 then φ (Fin.append e b) * ampl b y f else 0 := by
  simp only [outState, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, ket_apply, label_eq_iff]
  rw [Finset.sum_eq_single e, Finset.sum_eq_single b, Finset.sum_eq_single y,
    Finset.sum_eq_single f]
  · by_cases ha : a = 0 <;> simp [ha]
  · intro f' _ hf
    simp [hf.symm]
  · simp
  · intro y' _ hy
    refine Finset.sum_eq_zero fun f' _ => ?_
    simp [hy.symm]
  · simp
  · intro b' _ hb
    refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun f' _ => ?_
    simp [hb.symm]
  · simp
  · intro e' _ he
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y' _ =>
      Finset.sum_eq_zero fun f' _ => ?_
    simp [he.symm]
  · simp

/-- The good part of the output, on a label with `ref` and `flag` in `|0^n⟩|0⟩`. -/
lemma good_label (val : Qubits k → Qubits n) (c : Qubits k → ℂ) (e : Qubits k) (b a : Qubits n) :
    (∑ e', (c e' * ((toNat (val e') : ℂ) / 2 ^ n)) • ket (label e' (val e') 0 0 0))
        (label e b 0 0 a) =
      if a = 0 ∧ b = val e then c e * ((toNat (val e) : ℂ) / 2 ^ n) else 0 := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    ket_apply, label_eq_iff]
  rw [Finset.sum_eq_single e]
  · by_cases ha : a = 0 <;> by_cases hb : b = val e <;> simp [ha, hb]
  · intro e' _ he'
    simp [he'.symm]
  · simp

/-- **Claim `Composite`** (SLSB18 Eqs. (1), (6), (7)). -/
theorem composite : Composite := by
  intro k n α val U c m hα hval hU
  have hφ := act_oracle hU c
  rw [hφ]
  refine ⟨outState (∑ e, c e • ket (Fin.append e (val e))) -
      ∑ e, (c e * ((toNat (val e) : ℂ) / 2 ^ n)) • ket (label e (val e) 0 0 0), ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact (output_claim k n _).1 m
  · intro e b a
    show (outState _ - _) (label e b 0 0 a) = 0
    rw [PiLp.sub_apply, outState_label, good_label, written_apply, (amplitudes n b).1]
    by_cases ha : a = 0 <;> by_cases hb : b = val e
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha]
    · simp [ha]
  · intro e
    obtain ⟨-, h1, h2, -⟩ := approximation n (α e) (hα e).1 (hα e).2
    rw [hval e]
    exact ⟨h1, h2⟩

end

end QCertBench.AMPTRANS
