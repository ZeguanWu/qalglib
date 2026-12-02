import QCertBench.PWGIBBS.Rotation

/-!
# PWGIBBS: phase estimation of `U = e^{−iHt}` (QPE's program, `QPEMark`, `Ideal`, `Fejer`, `Window`)

* `QPEMark`: `U ⊗ I` is unitary with eigenvectors `|a⟩|φ_a⟩` of phase `1 − E_a/(8E_max)`
  (`Spectral`), so QPE's `coherent` gives the run on `D^{−1/2}∑_a|a⟩|φ_a⟩`. On the grid
  `E_a = 8E_max j_a/2^m`, the phase is `(2^m − j_a)/2^m`, QPE's `geo_exact` makes the amplitude a
  point mass at the label `r_a` with `toNat r_a = 2^m − j_a`, and `enRead r_a = E_a`.
* `Ideal`: `QPEMark` and `Rotation` with `β = 0`, where `Z(0) = D`.
* `Fejer`: QPE's `norm_geo_of_ne` and `norm_ex_sub_one`, `|a_x|² = sin²(2^m π v)/(2^{2m} sin²(πv))`,
  and `v = (E − E_a)/(8E_max)` up to an integer.
* `Window`: QPE's `amplified` with `ε = 1/16` (`⌈log₂ 8.5⌉ = 4` extra qubits) on a one-dimensional
  target, and `window_of_circDist`: a phase error at most `2^{−m} ≤ 1/4` is an energy error at most
  `8E_max 2^{−m}` for the reading of R6.
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT QCertBench.QPE Matrix ComplexConjugate
open scoped InnerProductSpace

noncomputable section

/-! ## `U ⊗ I` -/

section Lift

variable {q s : ℕ}

lemma kron_one_mem {U : Op q} (hU : U ∈ unitaryGroup (Qubits q) ℂ) :
    DENSITY.kron U (1 : Op s) ∈ unitaryGroup (Qubits (q + s)) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, DENSITY.kron_conjTranspose,
    DENSITY.kron_mul_kron, ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hU,
    conjTranspose_one, one_mul, DENSITY.kron_one_one]

variable {H : Op q} {u : OrthonormalBasis (Qubits q) ℂ (State q)} {E : Qubits q → ℝ} {Emax : ℝ}

lemma act_kronU (hS : Spec q H u E Emax) (φ : Qubits q → State s) (a : Qubits q) :
    act (DENSITY.kron (evolU H Emax) (1 : Op s)) (tensor (u a) (φ a)) =
      Complex.exp (2 * Real.pi * Complex.I * (phaseOf Emax (E a) : ℂ)) • tensor (u a) (φ a) := by
  rw [act_kron_tensor, act_one_apply, act_evolU hS.1, tensor_smul_left,
    exp_phaseOf (Emax_pos hS.2).ne']

end Lift

/-! ## `QPEMark` -/

lemma toNat_surj {m k : ℕ} (hk : k < 2 ^ m) : ∃ y : Qubits m, toNat y = k := by
  obtain ⟨y, -, hy⟩ := toNat_bijOn.surjOn (Set.mem_Iio.2 hk)
  exact ⟨y, hy⟩

lemma grid_bounds {Emax e : ℝ} {m j : ℕ} (he : 0 < e) (he' : e < Emax)
    (hj : e = 8 * Emax * j / 2 ^ m) : 0 < j ∧ 8 * j < 2 ^ m := by
  have hE : 0 < Emax := he.trans he'
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  constructor
  · rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hj; linarith
    · exact h
  · have h1 : 8 * Emax * j / 2 ^ m < Emax := hj ▸ he'
    rw [div_lt_iff₀ h2] at h1
    have h3 : (8 * j : ℝ) < 2 ^ m := by nlinarith
    exact_mod_cast h3

/-- The label of a grid energy: `toNat r = 2^m − j`. -/
lemma grid_label {Emax e : ℝ} {m j : ℕ} (he : 0 < e) (he' : e < Emax)
    (hj : e = 8 * Emax * j / 2 ^ m) :
    ∃ y : Qubits m, toNat y = 2 ^ m - j ∧ enRead Emax m y = e ∧
      phaseOf Emax e = (toNat y : ℝ) / 2 ^ m := by
  obtain ⟨hj0, hj8⟩ := grid_bounds he he' hj
  have hjlt : j ≤ 2 ^ m := by omega
  obtain ⟨y, hy⟩ := toNat_surj (m := m) (k := 2 ^ m - j) (by omega)
  have hE : 0 < Emax := he.trans he'
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hcast : (toNat y : ℝ) = 2 ^ m - j := by
    rw [hy, Nat.cast_sub hjlt]
    push_cast
    ring
  refine ⟨y, hy, ?_, ?_⟩
  · have hjr : (j : ℝ) / 2 ^ m < 1 / 2 := by
      have : (8 * j : ℝ) < 2 ^ m := by exact_mod_cast hj8
      rw [div_lt_iff₀ h2]
      linarith
    have hround : round (-(toNat y : ℝ) / 2 ^ m) = -1 := by
      have : -(toNat y : ℝ) / 2 ^ m = (j : ℝ) / 2 ^ m - ((1 : ℤ) : ℝ) := by
        rw [hcast]; push_cast; field_simp; ring
      rw [this, round_sub_intCast, round_eq_zero_iff.2 ⟨?_, hjr⟩]
      · norm_num
      · have : (0 : ℝ) ≤ j / 2 ^ m := by positivity
        linarith
    rw [enRead, hround, hj, hcast]
    push_cast
    field_simp
    ring
  · rw [phaseOf, hcast, hj]
    field_simp

theorem qpeMark : QPEMark := by
  intro q s m H u E Emax φ W hS hW
  have hU := kron_one_mem (s := s) (evolU_mem hS.1 Emax)
  have hcoh := coherent m (q + s) (DENSITY.kron (evolU H Emax) (1 : Op s)) W Finset.univ
    (fun a => tensor (u a) (φ a)) (fun a => phaseOf Emax (E a))
    (fun _ => ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹) hU hW (fun a _ => act_kronU hS φ a)
    (fun a _ => phaseOf_mem (hS.2 a).1 (hS.2 a).2)
  have hrun : (qpeProgram m (q + s)).run W (tensor (ket 0) (maxEnt u φ)) =
      ∑ a, ((Real.sqrt (2 ^ q) : ℝ) : ℂ)⁻¹ •
        tensor (∑ x : Qubits m, amp m (phaseOf Emax (E a)) (toNat x) • ket x)
          (tensor (u a) (φ a)) := hcoh
  refine ⟨hrun, fun hgrid => ?_⟩
  choose j hj using hgrid
  choose r hr using fun a => grid_label (hS.2 a).1 (hS.2 a).2 (hj a)
  refine ⟨r, fun a => (hr a).2.1, ?_⟩
  rw [hrun, marked_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ x : Qubits m, amp m (phaseOf Emax (E a)) (toNat x) = if x = r a then 1 else 0 := by
    intro x
    rw [amp_eq_geo, (hr a).2.2, ← sub_div, geo_exact m (toNat_lt (r a)) (toNat_lt x)]
    by_cases hx : x = r a
    · simp [hx]
    · rw [ite_eq_right (fun h => hx (toNat_injective h)), ite_eq_right hx]
  have hsum : ∑ x : Qubits m, amp m (phaseOf Emax (E a)) (toNat x) • ket x = ket (r a) := by
    simp_rw [hc, ite_smul, one_smul, zero_smul]
    simp
  rw [hsum, mvec, mcoef]
  congr 1
  rw [zero_mul, neg_zero, Real.exp_zero, partZ_zero hS.1, one_div, Real.sqrt_inv,
    Complex.ofReal_inv]

/-! ## `Ideal` -/

theorem ideal : Ideal := by
  intro q s m H u E Emax φ W β hS hφ hβ hgrid hW
  obtain ⟨-, hex⟩ := qpeMark q s m H u E Emax φ W hS hW
  obtain ⟨r, hr, hrun⟩ := hex hgrid
  have hrot := rotation q s m H u E Emax φ r (enRead Emax m) 0 β hS hφ hr le_rfl hβ
  rw [sub_zero] at hrot
  rw [← hrun] at hrot
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hrot.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [zero_mul, neg_zero, Real.exp_zero, partZ_zero hS.1, one_div, Real.sqrt_inv,
      Complex.ofReal_inv]
  · rw [hrot.2.1, partZ_zero hS.1]
  · rw [hrot.2.2, partZ_zero hS.1]

/-! ## `Fejer` -/

lemma sin_sq_add_int (x : ℝ) (n : ℤ) : Real.sin (x + n * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
    Even.neg_one_zpow ⟨n, by push_cast; ring⟩, one_mul]

theorem fejer : Fejer := by
  intro Emax Ea m x hEmax hsin
  set d := (enRead Emax m x - Ea) / Emax with hd
  set R := round (-(toNat x : ℝ) / 2 ^ m) with hR
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  -- the QPE argument `v = φ − x/2^m` is `d/8 + (R + 1)`
  have hv : phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m = d / 8 + ((R + 1 : ℤ) : ℝ) := by
    simp only [hd, enRead, phaseOf, ← hR]
    push_cast
    field_simp
    ring
  have hs1 : Real.sin (Real.pi * (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m)) ^ 2 =
      Real.sin (Real.pi / 8 * d) ^ 2 := by
    rw [hv, mul_add, mul_comm Real.pi ((R + 1 : ℤ) : ℝ), sin_sq_add_int]
    ring_nf
  have hs2 : Real.sin (Real.pi * (2 ^ m * (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m))) ^ 2 =
      Real.sin (Real.pi / 8 * d * 2 ^ m) ^ 2 := by
    rw [hv]
    have : Real.pi * (2 ^ m * (d / 8 + ((R + 1 : ℤ) : ℝ))) =
        Real.pi / 8 * d * 2 ^ m + ((2 ^ m * (R + 1) : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [this, sin_sq_add_int]
  have hne : ex (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m) ≠ 1 := by
    intro h1
    have h0 : ‖ex (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m) - 1‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [norm_ex_sub_one] at h0
    have h3 : Real.sin (Real.pi * (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m)) = 0 := by
      have := abs_eq_zero.1 (by linarith [abs_nonneg (Real.sin (Real.pi *
        (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m)))] : |Real.sin (Real.pi *
        (phaseOf Emax Ea - (toNat x : ℝ) / 2 ^ m))| = 0)
      exact this
    have h4 : Real.sin (Real.pi / 8 * d) ^ 2 = 0 := by rw [← hs1, h3]; ring
    exact hsin (pow_eq_zero_iff two_ne_zero |>.1 h4)
  rw [amp_eq_geo, norm_geo_of_ne hne, norm_ex_sub_one, norm_ex_sub_one, div_pow, mul_pow, mul_pow,
    mul_pow, sq_abs, sq_abs, hs2, hs1]
  field_simp

/-! ## `Window` -/

/-- A phase error at most `w ≤ 1/4` (on the circle) is an energy error at most `8E_max w`. -/
lemma window_of_circDist {Emax Ea w : ℝ} {M : ℕ} (x : Qubits M) (h0 : 0 < Ea) (h1 : Ea < Emax)
    (hw : w ≤ 1 / 4) (hc : circDist ((toNat x : ℝ) / 2 ^ M - phaseOf Emax Ea) ≤ w) :
    |enRead Emax M x - Ea| ≤ 8 * Emax * w := by
  have hE : 0 < Emax := h0.trans h1
  set t := -(toNat x : ℝ) / 2 ^ M with ht
  set c := Ea / (8 * Emax) with hcdef
  set wv := (toNat x : ℝ) / 2 ^ M - phaseOf Emax Ea with hwv
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 / 8 := by
    rw [hcdef, div_lt_iff₀ (by positivity)]
    linarith
  have hρ : -(1 / 2) ≤ t - round t := by
    have := abs_sub_round t
    linarith [neg_abs_le (t - round t)]
  have hρ' : t - round t ≤ 1 / 2 := by
    have := abs_sub_round t
    linarith [le_abs_self (t - round t)]
  -- `ρ − c = −δ − K` with `δ = wv − round wv` and an integer `K`
  set δ := wv - round wv with hδ
  have hδw : |δ| ≤ w := hc
  have hK : (t - round t) - c = -δ - ((round wv + 1 + round t : ℤ) : ℝ) := by
    simp only [hδ, hwv, ht, hcdef, phaseOf]
    push_cast
    ring
  have hK0 : round wv + 1 + round t = 0 := by
    by_contra hne
    have h1' : (1 : ℝ) ≤ |((round wv + 1 + round t : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne
    have h2' : |((round wv + 1 + round t : ℤ) : ℝ)| = |(t - round t) - c + δ| := by
      rw [hK]
      rw [show -δ - ((round wv + 1 + round t : ℤ) : ℝ) + δ =
        -((round wv + 1 + round t : ℤ) : ℝ) by ring, abs_neg]
    have h3' : |(t - round t) - c + δ| ≤ 7 / 8 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.1 hδw]
    linarith
  rw [hK0, Int.cast_zero, sub_zero] at hK
  have hread : enRead Emax M x - Ea = 8 * Emax * ((t - round t) - c) := by
    simp only [enRead, ht, hcdef]
    field_simp
  rw [hread, hK, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * Emax), abs_neg]
  exact mul_le_mul_of_nonneg_left hδw (by positivity)

lemma ceil_log_eq_four : ⌈Real.logb 2 (1 / (2 * (1 / 16 : ℝ)) + 1 / 2)⌉₊ = 4 := by
  have h : (1 / (2 * (1 / 16 : ℝ)) + 1 / 2) = 17 / 2 := by norm_num
  rw [h, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    norm_num
  · rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
    norm_num

/-- The scalar `e^{2πiφ}` as an operator on the zero-qubit register. -/
def scalarOp (φ : ℝ) : Op 0 :=
  Complex.exp (2 * Real.pi * Complex.I * φ) • (1 : Op 0)

lemma scalarOp_mem (φ : ℝ) : scalarOp φ ∈ unitaryGroup (Qubits 0) ℂ := by
  rw [mem_unitaryGroup_iff, scalarOp, star_smul, star_one, smul_mul_smul, mul_one]
  have : Complex.exp (2 * Real.pi * Complex.I * φ) * star (Complex.exp (2 * Real.pi * Complex.I * φ))
      = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    convert Complex.exp_zero
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [this, one_smul]

/-- QPE's amplified bound in terms of the amplitudes: with `m + 4` qubits, the outcomes within
`2^{−m}` of a phase `0 ≤ φ < 1` on the circle have weight at least `15/16`. -/
lemma amp_window (m : ℕ) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    1 - 1 / 16 ≤ ∑ y ∈ Finset.univ.filter
      (fun y : Qubits (m + 4) => circDist (toNat y / 2 ^ (m + 4) - φ) ≤ 1 / 2 ^ m),
        ‖amp (m + 4) φ (toNat y)‖ ^ 2 := by
  have h := amplified 0 m (1 / 16) (by norm_num)
  simp only at h
  generalize hp : ⌈Real.logb 2 (1 / (2 * (1 / 16 : ℝ)) + 1 / 2)⌉₊ = p at h
  rw [ceil_log_eq_four] at hp
  subst hp
  have hψ : ‖(ket 0 : State 0)‖ = 1 := norm_ket 0
  have hS : Setup (m + 4) 0 (scalarOp φ) (fun j => controlled (scalarOp φ ^ 2 ^ (j : ℕ)))
      (ket 0) φ := by
    refine ⟨scalarOp_mem φ, fun _ => rfl, ?_, h0, h1⟩
    rw [scalarOp, act_smul, act_one]
    rfl
  have h' := h (scalarOp φ) _ (ket 0) φ hS hψ
  refine h'.trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
  rw [outcomeProb_eq hS, hψ, one_pow, mul_one]

theorem window : Window := by
  intro Emax Ea m h0 h1 hm
  have hE : 0 < Emax := h0.trans h1
  obtain ⟨hp0, hp1⟩ := phaseOf_mem h0 h1
  have hgood := amp_window m hp0 hp1
  have htot := sum_norm_amp_sq (m := m + 4) (phaseOf Emax Ea)
  have hw : (1 : ℝ) / 2 ^ m ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ 2 ^ m := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  -- the outcomes off the energy window are off the phase window
  have hsub : Finset.univ.filter
      (fun x : Qubits (m + 4) => 8 * Emax / 2 ^ m < |enRead Emax (m + 4) x - Ea|) ⊆
      Finset.univ.filter (fun y : Qubits (m + 4) =>
        ¬ circDist (toNat y / 2 ^ (m + 4) - phaseOf Emax Ea) ≤ 1 / 2 ^ m) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro hc
    have := window_of_circDist x h0 h1 hw hc
    rw [mul_one_div] at this
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun y : Qubits (m + 4) => circDist (toNat y / 2 ^ (m + 4) - phaseOf Emax Ea) ≤ 1 / 2 ^ m)
    (fun y => ‖amp (m + 4) (phaseOf Emax Ea) (toNat y)‖ ^ 2)
  rw [htot] at hsplit
  calc ∑ x ∈ Finset.univ.filter
        (fun x : Qubits (m + 4) => 8 * Emax / 2 ^ m < |enRead Emax (m + 4) x - Ea|),
          ‖amp (m + 4) (phaseOf Emax Ea) (toNat x)‖ ^ 2
      ≤ ∑ y ∈ Finset.univ.filter (fun y : Qubits (m + 4) =>
          ¬ circDist (toNat y / 2 ^ (m + 4) - phaseOf Emax Ea) ≤ 1 / 2 ^ m),
            ‖amp (m + 4) (phaseOf Emax Ea) (toNat y)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ 1 / 16 := by linarith

end

end QCertBench.PWGIBBS
