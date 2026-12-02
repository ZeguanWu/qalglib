import QCertBench.QPE.Run
import QCertBench.QPE.Statement

/-!
# QPE: the claims of the statement

* `Kickback51`, `InverseQFT52`, `Coherent` from the program's state (`QCertBench.QPE.Run`);
* the outcome probabilities `|a_x(φ)|² ‖ψ‖²`, which sum to `1` for a unit vector `ψ`;
* `ExactCase`, `BestEstimate` (CEMM (5.3)–(5.4)), `Tail` (CEMM (C3)–(C9)) and `Amplified` from the
  geometric series of `QCertBench.QPE.Amp`;
* `Cost`, counted from the program's instruction list.
-/

namespace QCertBench.QPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.KICKBACK Matrix
open scoped Kronecker

noncomputable section

variable {m q : ℕ}

/-! ## The state claims -/

theorem kickback51 : Kickback51 := by
  intro m q U W ψ φ ⟨hU, hW, hψ, _, _⟩
  refine ⟨run_hLayer W ψ, ?_, run_hLayer_powers hU hW hψ⟩
  rw [run_hLayer_powers hU hW hψ, prodState_qubitPhase_pow]

theorem inverseQFT52 : InverseQFT52 := by
  intro m q U W ψ φ ⟨hU, hW, hψ, _, _⟩
  exact run_qpe hU hW hψ

theorem coherent : Coherent := by
  intro m q U W ι s u φ β hU hW hu _
  rw [AA.Program.run_eq, tensor_sum_smul_right, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, ← AA.Program.run_eq, run_qpe hU hW (hu i hi)]

/-! ## Outcome probabilities -/

lemma sum_smul_ket_apply (c : Qubits m → ℂ) (y : Qubits m) : (∑ x, c x • ket x) y = c y := by
  simp [ket_apply]

lemma measProj_tensor (χ : State m) (ψ : State q) (y : Qubits m) :
    measProj (Fin.castAddEmb q) y (tensor χ ψ) = tensor (χ y • ket y) ψ := by
  rw [measProj_eq, embed_castAddEmb, act_tensor_reindex_one, AA.act_proj]

lemma outcomeProb_eq {U : Op q} {W : Fin m → Op (1 + q)} {ψ : State q} {φ : ℝ}
    (h : Setup m q U W ψ φ) (y : Qubits m) :
    outcomeProb m q W ψ y = ‖amp m φ (toNat y)‖ ^ 2 * ‖ψ‖ ^ 2 := by
  obtain ⟨hU, hW, hψ, _, _⟩ := h
  rw [outcomeProb, prob, run_qpe hU hW hψ, measProj_tensor, norm_tensor, norm_smul, norm_ket,
    mul_one, mul_pow, sum_smul_ket_apply]

lemma outcomeProb_nonneg (W : Fin m → Op (1 + q)) (ψ : State q) (y : Qubits m) :
    0 ≤ outcomeProb m q W ψ y :=
  sq_nonneg _

/-- The amplitudes have total weight `1`: `F^†` keeps the norm of the unit vector of (5.1). -/
lemma sum_norm_amp_sq (φ : ℝ) : ∑ y : Qubits m, ‖amp m φ (toNat y)‖ ^ 2 = 1 := by
  have hF : (qftOp m)ᴴ ∈ unitaryGroup (Qubits m) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem qftOp_mem_unitaryGroup
  have h := AA.norm_act_unitary hF (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
    ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y)
  rw [act_iqft_phases] at h
  have hl : ‖∑ x : Qubits m, amp m φ (toNat x) • ket x‖ ^ 2 =
      ∑ y : Qubits m, ‖amp m φ (toNat y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun y _ => by rw [sum_smul_ket_apply]
  have hr : ‖((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hy : ∀ y : Qubits m, ‖(((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
        ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y) y‖ ^ 2 =
        (2 ^ m)⁻¹ := by
      intro y
      rw [PiLp.smul_apply, sum_smul_ket_apply, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        show 2 * (Real.pi : ℂ) * Complex.I * ((φ : ℂ) * (toNat y : ℂ)) =
          ((2 * Real.pi * φ * toNat y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  rw [← hl, h, hr]

lemma sum_outcomeProb {U : Op q} {W : Fin m → Op (1 + q)} {ψ : State q} {φ : ℝ}
    (h : Setup m q U W ψ φ) (hψ1 : ‖ψ‖ = 1) : ∑ y : Qubits m, outcomeProb m q W ψ y = 1 := by
  simp_rw [outcomeProb_eq h, hψ1, one_pow, mul_one]
  exact sum_norm_amp_sq φ

/-! ## The exact case -/

lemma toNat_injective : Function.Injective (toNat (n := m)) := fun x y h =>
  toNat_bijOn.injOn (Set.mem_univ x) (Set.mem_univ y) h

theorem exactCase : ExactCase := by
  intro m q U W ψ φ hS y hφ
  obtain ⟨hU, hW, hψ, _, _⟩ := hS
  have hrun : (qpeProgram m q).run W (tensor (ket 0) ψ) = tensor (ket y) ψ := by
    rw [run_qpe hU hW hψ]
    congr 1
    have hc : ∀ x : Qubits m, amp m φ (toNat x) = if x = y then 1 else 0 := by
      intro x
      rw [amp_eq_geo, hφ, ← sub_div, geo_exact m (toNat_lt y) (toNat_lt x)]
      by_cases hx : x = y
      · simp [hx]
      · rw [if_neg (fun h => hx (toNat_injective h)), if_neg hx]
    simp_rw [hc, ite_smul, one_smul, zero_smul]
    simp
  refine ⟨hrun, fun hψ1 => ?_⟩
  rw [outcomeProb, prob, hrun, measProj_tensor_ket, if_pos rfl, norm_tensor, norm_ket, one_mul,
    hψ1, one_pow]

/-! ## The best estimate (CEMM (5.3)–(5.4)) -/

theorem bestEstimate : BestEstimate := by
  intro m q U W ψ φ hS hψ1 a y hclose hne hy
  set δ := φ - a / 2 ^ m with hδ
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  have hδ0 : δ ≠ 0 := fun h => hne (by linarith)
  have hδ1 : 2 ^ m * |δ| ≤ 1 / 2 := by
    rw [pow_succ] at hclose
    calc 2 ^ m * |δ| ≤ 2 ^ m * (1 / (2 ^ m * 2)) := mul_le_mul_of_nonneg_left hclose h2m.le
      _ = 1 / 2 := by field_simp
  have hδ2 : |δ| ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith [abs_nonneg δ]
  have hamp : amp m φ (toNat y) = geo m δ := by
    rw [amp_eq_geo, hy]
    have hdiv : ((a % 2 ^ m : ℕ) : ℝ) / 2 ^ m = a / 2 ^ m - ((a / 2 ^ m : ℕ) : ℤ) := by
      have h' : ((a % 2 ^ m : ℕ) : ℝ) + 2 ^ m * ((a / 2 ^ m : ℕ) : ℝ) = a := by
        exact_mod_cast Nat.mod_add_div a (2 ^ m)
      rw [Int.cast_natCast, eq_sub_iff_add_eq, div_add' _ _ _ h2m.ne', div_left_inj' h2m.ne']
      linarith
    rw [hdiv, show φ - (a / 2 ^ m - (((a / 2 ^ m : ℕ) : ℤ) : ℝ)) = δ + (((a / 2 ^ m : ℕ) : ℤ) : ℝ) by
      rw [hδ]; ring, geo_add_int]
  refine ⟨by rw [hamp]; rfl, by rw [hamp, geo_closed m (ex_ne_one hδ0 hδ2)]; rfl, ?_⟩
  rw [outcomeProb_eq hS, hψ1, one_pow, mul_one, hamp]
  have h := norm_geo_ge hδ0 hδ1
  have hπ : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  calc 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by ring
    _ ≤ ‖geo m δ‖ ^ 2 := pow_le_pow_left₀ hπ.le h 2

/-! ## The tail (CEMM (C3)–(C9)) -/

/-- A phase that is no fraction `a/2^m` with `a ∈ ℕ` is no fraction `z/2^m` with `z ∈ ℤ` either. -/
lemma ne_int_div {φ : ℝ} (h0 : 0 ≤ φ) (hφ : ∀ a : ℕ, φ ≠ a / 2 ^ m) (z : ℤ) : φ ≠ z / 2 ^ m := by
  intro h
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  have hz : 0 ≤ z := by
    have : (0 : ℝ) ≤ z := by
      have := mul_nonneg h0 h2m.le
      rw [h, div_mul_cancel₀ _ h2m.ne'] at this
      exact this
    exact_mod_cast this
  apply hφ z.toNat
  rw [h]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg hz).symm

/-- CEMM (C3): `|α| ≤ 1/(2^{m+1} e)` for the outcome with error `e`. -/
lemma norm_amp_le {φ : ℝ} (h0 : 0 ≤ φ) (hφ : ∀ a : ℕ, φ ≠ a / 2 ^ m) (y : Qubits m) :
    ‖amp m φ (toNat y)‖ ≤ 1 / (2 ^ (m + 1) * circDist (toNat y / 2 ^ m - φ)) := by
  set r := (toNat y : ℝ) / 2 ^ m - φ with hr
  have hw0 : r - round r ≠ 0 := by
    intro h
    apply ne_int_div h0 hφ ((toNat y : ℤ) - 2 ^ m * round r)
    have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
    have hφ' : φ = (toNat y : ℝ) / 2 ^ m - round r := by linarith
    rw [eq_div_iff h2m.ne', hφ']
    push_cast
    field_simp
  have hamp : amp m φ (toNat y) = geo m (-(r - round r)) := by
    rw [amp_eq_geo, ← geo_add_int m _ (round r)]
    congr 1
    push_cast
    rw [hr]
    ring
  rw [hamp, circDist, ← abs_neg (r - round r)]
  exact norm_geo_le (neg_ne_zero.2 hw0) (by rw [abs_neg]; exact abs_sub_round r)

theorem tail : Tail := by
  intro m q U W ψ φ hS hφ
  have h0 := hS.2.2.2.1
  refine ⟨norm_amp_le h0 hφ, fun hψ1 k hk => ?_⟩
  have h2m : (0 : ℝ) < 2 ^ m := pow_pos two_pos m
  -- CEMM's labelling: `2^m e_y = |T_y + c|` with `c = round(2^m φ) - 2^m φ`
  set A := round ((2 : ℝ) ^ m * φ) with hA
  set c : ℝ := A - 2 ^ m * φ with hc
  set R : Qubits m → ℤ := fun y => round ((toNat y : ℝ) / 2 ^ m - φ) with hR
  set T : Qubits m → ℤ := fun y => (toNat y : ℤ) - A - 2 ^ m * R y with hT
  have hc0 : c ≠ 0 := by
    intro h
    apply ne_int_div h0 hφ A
    rw [hc] at h
    field_simp
    linarith
  have hc1 : |c| ≤ 1 / 2 := by
    rw [hc, abs_sub_comm]
    exact abs_sub_round _
  have herr : ∀ y, 2 ^ m * circDist ((toNat y : ℝ) / 2 ^ m - φ) = |(T y : ℝ) + c| := by
    intro y
    have e : (T y : ℝ) + c = 2 ^ m * (((toNat y : ℝ) / 2 ^ m - φ) -
        round ((toNat y : ℝ) / 2 ^ m - φ)) := by
      simp only [hT, hc, hR]
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos h2m, circDist]
  have hTinj : Function.Injective T := by
    intro y y' h
    simp only [hT] at h
    have hy := toNat_lt y
    have hy' := toNat_lt y'
    have hd : (toNat y : ℤ) - toNat y' = 2 ^ m * (R y - R y') := by linarith
    have hN : (0 : ℤ) < 2 ^ m := pow_pos two_pos m
    have hlt : (toNat y : ℤ) < 2 ^ m := by exact_mod_cast hy
    have hlt' : (toNat y' : ℤ) < 2 ^ m := by exact_mod_cast hy'
    have hR0 : R y - R y' = 0 := by
      rcases lt_trichotomy (R y - R y') 0 with h1 | h1 | h1
      · nlinarith
      · exact h1
      · nlinarith
    rw [hR0, mul_zero] at hd
    exact toNat_injective (by omega)
  -- each bad outcome has probability at most `1/(4(T_y + c)²)`
  have hbound : ∀ y, outcomeProb m q W ψ y ≤ 1 / (4 * ((T y : ℝ) + c) ^ 2) := by
    intro y
    rw [outcomeProb_eq hS, hψ1, one_pow, mul_one]
    have h1 := norm_amp_le h0 hφ y
    rw [show (2 : ℝ) ^ (m + 1) * circDist ((toNat y : ℝ) / 2 ^ m - φ) =
      2 * (2 ^ m * circDist ((toNat y : ℝ) / 2 ^ m - φ)) by ring, herr] at h1
    calc ‖amp m φ (toNat y)‖ ^ 2 ≤ (1 / (2 * |(T y : ℝ) + c|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 1 / (4 * ((T y : ℝ) + c) ^ 2) := by
          rw [div_pow, mul_pow, sq_abs]
          norm_num
  have hbad : ∀ y, ((k : ℝ) / 2 ^ m < circDist ((toNat y : ℝ) / 2 ^ m - φ) ↔
      (k : ℝ) < |(T y : ℝ) + c|) := by
    intro y
    rw [← herr, div_lt_iff₀ h2m, mul_comm]
  calc ∑ y ∈ Finset.univ.filter
          (fun y : Qubits m => (k : ℝ) / 2 ^ m < circDist (toNat y / 2 ^ m - φ)),
        outcomeProb m q W ψ y
      ≤ ∑ y ∈ Finset.univ.filter (fun y : Qubits m => (k : ℝ) < |(T y : ℝ) + c|),
          1 / (4 * ((T y : ℝ) + c) ^ 2) := by
        rw [Finset.filter_congr fun y _ => hbad y]
        exact Finset.sum_le_sum fun y _ => hbound y
    _ = ∑ t ∈ (Finset.univ.image T).filter (fun t : ℤ => (k : ℝ) < |(t : ℝ) + c|),
          1 / (4 * ((t : ℝ) + c) ^ 2) := by
        rw [Finset.filter_image, Finset.sum_image fun y _ y' _ h => hTinj h]
    _ < 1 / (2 * k - 1) := tail_sum hc0 hc1 hk _

/-! ## Amplification (CEMM App. C, last sentence) -/

theorem amplified : Amplified := by
  intro q n ε hε
  simp only
  generalize hp : ⌈Real.logb 2 (1 / (2 * ε) + 1 / 2)⌉₊ = p
  intro U W ψ φ hS hψ1
  have h0 := hS.2.2.2.1
  have h1 := hS.2.2.2.2
  by_cases hfrac : ∃ a : ℕ, φ = a / 2 ^ (n + p)
  · -- the exact case
    obtain ⟨a, ha⟩ := hfrac
    have h2m : (0 : ℝ) < 2 ^ (n + p) := pow_pos two_pos _
    have halt : a < 2 ^ (n + p) := by
      have : (a : ℝ) < 2 ^ (n + p) := by
        rw [ha, div_lt_one h2m] at h1
        exact h1
      exact_mod_cast this
    obtain ⟨y, -, hy⟩ := toNat_bijOn.surjOn (Set.mem_Iio.2 halt)
    have hφy : φ = toNat y / 2 ^ (n + p) := by rw [hy, ha]
    have hprob := (exactCase _ q U W ψ φ hS y hφy).2 hψ1
    have hgood : y ∈ Finset.univ.filter (fun y : Qubits (n + p) =>
        circDist (toNat y / 2 ^ (n + p) - φ) ≤ 1 / 2 ^ n) := by
      rw [Finset.mem_filter, hφy, sub_self, circDist]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp
    calc 1 - ε ≤ 1 := by linarith
      _ = outcomeProb (n + p) q W ψ y := hprob.symm
      _ ≤ _ := Finset.single_le_sum (fun y _ => outcomeProb_nonneg W ψ y) hgood
  · -- otherwise, the tail with `k = 2^p`
    push_neg at hfrac
    have hK : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_two_pow
    have htail := (tail _ q U W ψ φ hS hfrac).2 hψ1 (2 ^ p) hK
    have hkm : ((2 ^ p : ℕ) : ℝ) / 2 ^ (n + p) = 1 / 2 ^ n := by
      push_cast
      rw [pow_add]
      field_simp
    rw [hkm] at htail
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Qubits (n + p) => circDist (toNat y / 2 ^ (n + p) - φ) ≤ 1 / 2 ^ n)
      (fun y => outcomeProb (n + p) q W ψ y)
    rw [sum_outcomeProb hS hψ1] at hsplit
    simp only [not_le] at hsplit
    -- `1/(2·2^p - 1) ≤ ε`
    have hX : (0 : ℝ) < 1 / (2 * ε) + 1 / 2 := by positivity
    have hpow : 1 / (2 * ε) + 1 / 2 ≤ ((2 ^ p : ℕ) : ℝ) := by
      have hle : Real.logb 2 (1 / (2 * ε) + 1 / 2) ≤ (p : ℝ) := by
        rw [← hp]
        exact Nat.le_ceil _
      rw [Real.logb_le_iff_le_rpow (by norm_num) hX] at hle
      push_cast
      rwa [Real.rpow_natCast] at hle
    have heps : (1 : ℝ) / (2 * ((2 ^ p : ℕ) : ℝ) - 1) ≤ ε := by
      have hden : 0 < 2 * ((2 ^ p : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hK
        linarith
      rw [div_le_iff₀ hden]
      have : 1 / ε ≤ 2 * ((2 ^ p : ℕ) : ℝ) - 1 := by
        have : 1 / ε = 2 * (1 / (2 * ε) + 1 / 2) - 1 := by field_simp; ring
        linarith
      rw [div_le_iff₀ hε] at this
      linarith
    linarith

/-! ## The cost (CEMM p. 11) -/

lemma count_isLeft_ofCircuit (C : Circuit Gate (m + q)) :
    Circuit.count (fun _ s => s.isLeft) (Program.ofCircuit C : QPEProgram m q) = C.length := by
  unfold Circuit.count Program.ofCircuit
  rw [List.countP_map]
  exact List.countP_eq_length.2 fun i _ => rfl

lemma count_powers_isLeft : Circuit.count (fun _ s => s.isLeft) (powers m q) = 0 := by
  unfold Circuit.count powers
  rw [List.countP_map]
  exact List.countP_eq_zero.2 fun j _ => by simp [devCall]

lemma count_powers_isRight : Circuit.count (fun _ s => s.isRight) (powers m q) = m := by
  unfold Circuit.count powers
  rw [List.countP_map]
  exact (List.countP_eq_length.2 fun j _ => rfl).trans (List.length_finRange)

lemma calls_powers (j : Fin m) :
    Circuit.count (fun _ s => Sum.elim (fun _ => false)
      (fun b => decide (b.1 = j ∧ b.2.call = Call.fwd)) s) (powers m q) = 1 := by
  unfold Circuit.count powers
  rw [List.countP_map]
  have hp : ((fun i : Instr (QSym (Fin m) (devSize m q) (devAccess m)) (m + q) =>
      Sum.elim (fun _ => false) (fun b => decide (b.1 = j ∧ b.2.call = Call.fwd)) i.gate) ∘
        devCall m q) = fun j' => (j' == j) := by
    funext j'
    rcases eq_or_ne j' j with h | h <;> simp [devCall, BoxSym.call, h]
  rw [hp, ← List.count, List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange j)]

/-- The gates of the inverse QFT act on at most two qubits. -/
lemma arity_le_two {k : ℕ} (g : Gate k)
    (h : isH g = true ∨ isSWAP g = true ∨ (ctrlPhaseAngle g).isSome = true) : k ≤ 2 := by
  cases g with
  | ctrl g' => cases g' <;> simp_all [isH, isSWAP, ctrlPhaseAngle, phaseAngle]
  | _ => simp

theorem cost : Cost := by
  refine ⟨fun m q => ⟨?_, fun j => ?_⟩, fun m q i hi hl => ?_, ⟨2, fun m q => ?_⟩⟩
  · rw [Program.queries, qpeProgram, AA.count_append, AA.count_append, hLayer, iqft,
      AA.count_ofCircuit _ (fun _ _ => rfl), AA.count_ofCircuit _ (fun _ _ => rfl),
      count_powers_isRight]
    simp
  · rw [Program.calls, qpeProgram, AA.count_append, AA.count_append, hLayer, iqft,
      AA.count_ofCircuit _ (fun _ _ => rfl), AA.count_ofCircuit _ (fun _ _ => rfl), calls_powers]
  · simp only [qpeProgram, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · simp only [hLayer, Program.ofCircuit, Circuit.mapWires, hadamards, List.map_map,
        List.mem_map] at hi
      obtain ⟨t, -, rfl⟩ := hi
      simp [hInstr]
    · simp only [powers, List.mem_map] at hi
      obtain ⟨j, -, rfl⟩ := hi
      simp [devCall] at hl
    · simp only [iqft, Program.ofCircuit, Circuit.mapWires, List.map_map, List.mem_map] at hi
      obtain ⟨i', hi', rfl⟩ := hi
      obtain ⟨-, -, hcls, -⟩ := inverseCircuit m
      rcases hcls i' hi' with h | h | ⟨s, -, -, hs⟩
      · exact arity_le_two i'.gate (Or.inl h)
      · exact arity_le_two i'.gate (Or.inr (Or.inl h))
      · exact arity_le_two i'.gate (Or.inr (Or.inr (by rw [hs]; rfl)))
  · rw [qpeProgram, AA.count_append, AA.count_append, hLayer, iqft, count_isLeft_ofCircuit,
      count_isLeft_ofCircuit, count_powers_isLeft]
    obtain ⟨-, -, -, -, -, -, -, -, hsize⟩ := circuitClaim m
    obtain ⟨-, -, -, -, -, -, hinv⟩ := inverseCircuit m
    have h1 : (Circuit.mapWires (Fin.castAddEmb q) (hadamards m)).length = m := by
      simp [Circuit.mapWires, hadamards]
    have h2 : (Circuit.mapWires (Fin.castAddEmb q)
        ((qftCircuit m).inverse fun _ g => g.adjoint)).length ≤ m ^ 2 := by
      simp only [Circuit.mapWires, List.length_map]
      have := hinv ▸ hsize
      exact this
    rw [h1]
    nlinarith

end

end QCertBench.QPE
