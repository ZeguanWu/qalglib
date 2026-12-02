import QCertBench.LCUCW.Layers

/-!
# LCUCW: sums by repeated addition

* `block_protocol`: one addition (LCU2's `protocol`) has block `(κU_a + U_b)/(κ + 1)`;
* `sums : Sums`: the chain of additions is unitary, has `|L| − 1` ancillas and block
  `∑ c_i U_i / ∑ c_i` (CW12 (7)–(8));
* `convex_bound`: for a unit `ψ`, `1 − ‖(∑ c_i U_i / ∑ c_i) ψ‖² ≤ (|L| − 1)Δ²/4` when the `U_i` are
  unitary and pairwise within `Δ`: one addition at a time, from the identity
  `‖Ws + cu‖² + Wc‖s − u‖² = (W + c)(W‖s‖² + c‖u‖²)` and `‖S − U_t‖ ≤ Δ` for the convex combination
  `S` of the earlier terms (CW12 (5) with Lemma 2's (4)).
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

noncomputable section

/-! ## One addition -/

lemma block_protocol {s : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {Ua Ub : Op s}
    (ha : Ua ∈ unitaryGroup (Qubits s) ℂ) (hb : Ub ∈ unitaryGroup (Qubits s) ℂ) :
    BLOCKENC.block (a := 1) (protocol κ Ua Ub) =
      ((κ / (κ + 1) : ℝ) : ℂ) • Ua + ((1 / (κ + 1) : ℝ) : ℂ) • Ub := by
  refine op_eq_of_act fun y => ?_
  have h := measProj_act_tensor_zero (protocol κ Ua Ub) y
  rw [LCU2.transform s κ Ua Ub y hκ ha hb, map_add, qubit1_zero, qubit1_one, LCU2.measProj_tensor_ket,
    LCU2.measProj_tensor_ket, if_pos rfl, if_neg (by simp [vec1_inj]), add_zero] at h
  exact (tensor_ket_zero_inj h).symm

/-! ## Lists of terms -/

section Lists

variable {m : ℕ}

lemma wsum_nil : wsum ([] : List (ℝ × Op m)) = 0 := by simp [wsum]

lemma lcomb_nil : lcomb ([] : List (ℝ × Op m)) = 0 := by simp [lcomb]

lemma wsum_cons (t : ℝ × Op m) (L : List (ℝ × Op m)) : wsum (t :: L) = t.1 + wsum L := by
  simp [wsum]

lemma lcomb_cons (t : ℝ × Op m) (L : List (ℝ × Op m)) :
    lcomb (t :: L) = ((t.1 : ℝ) : ℂ) • t.2 + lcomb L := by
  simp [lcomb]

lemma wsum_reverse (L : List (ℝ × Op m)) : wsum L.reverse = wsum L := by
  simp [wsum, List.map_reverse, List.sum_reverse]

lemma lcomb_reverse (L : List (ℝ × Op m)) : lcomb L.reverse = lcomb L := by
  simp [lcomb, List.map_reverse, List.sum_reverse]

lemma nAdd_cons_add_one : ∀ (t : ℝ × Op m) (L : List (ℝ × Op m)), nAdd (t :: L) + 1 = (t :: L).length
  | _, [] => rfl
  | _, y :: L => by
    have h := nAdd_cons_add_one y L
    show nAdd (y :: L) + 1 + 1 = (y :: L).length + 1
    rw [h]

lemma wsum_nonneg (L : List (ℝ × Op m)) (h : ∀ t ∈ L, 0 < t.1) : 0 ≤ wsum L := by
  induction L with
  | nil => simp [wsum]
  | cons t L ih =>
    rw [wsum_cons]
    exact add_nonneg (h t (by simp)).le (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

lemma wsum_pos (t : ℝ × Op m) (L : List (ℝ × Op m)) (h : ∀ u ∈ t :: L, 0 < u.1) :
    0 < wsum (t :: L) := by
  rw [wsum_cons]
  exact add_pos_of_pos_of_nonneg (h t (by simp))
    (wsum_nonneg L fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- `‖∑ c_i U_i − (∑ c_i) U‖ ≤ (∑ c_i) Δ` when every `‖U_i − U‖ ≤ Δ`. -/
lemma norm_lcomb_sub_le (L : List (ℝ × Op m)) (U : Op m) (Δ : ℝ) (hp : ∀ t ∈ L, 0 ≤ t.1)
    (hΔ : ∀ t ∈ L, ‖t.2 - U‖ ≤ Δ) : ‖lcomb L - ((wsum L : ℝ) : ℂ) • U‖ ≤ wsum L * Δ := by
  induction L with
  | nil => simp [lcomb, wsum]
  | cons t L ih =>
    have ht := hp t (by simp)
    have ih' := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
      (fun u hu => hΔ u (List.mem_cons_of_mem _ hu))
    have e : lcomb (t :: L) - ((wsum (t :: L) : ℝ) : ℂ) • U =
        ((t.1 : ℝ) : ℂ) • (t.2 - U) + (lcomb L - ((wsum L : ℝ) : ℂ) • U) := by
      rw [lcomb_cons, wsum_cons, Complex.ofReal_add, add_smul, smul_sub]
      abel
    rw [e, wsum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih')
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (hΔ t (by simp)) ht

/-- The normalized combination is within `Δ` of `U`. -/
lemma norm_block_sub_le (L : List (ℝ × Op m)) (U : Op m) (Δ : ℝ) (hW : 0 < wsum L)
    (hp : ∀ t ∈ L, 0 ≤ t.1) (hΔ : ∀ t ∈ L, ‖t.2 - U‖ ≤ Δ) :
    ‖((wsum L : ℝ) : ℂ)⁻¹ • lcomb L - U‖ ≤ Δ := by
  have hW' : ((wsum L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have e : ((wsum L : ℝ) : ℂ)⁻¹ • lcomb L - U =
      ((wsum L : ℝ) : ℂ)⁻¹ • (lcomb L - ((wsum L : ℝ) : ℂ) • U) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hW', one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hW.le, inv_mul_le_iff₀ hW]
  exact norm_lcomb_sub_le L U Δ hp hΔ

/-- The normalized combination of unitaries has norm at most `1`. -/
lemma norm_block_le_one (L : List (ℝ × Op m)) (hW : 0 < wsum L) (hp : ∀ t ∈ L, 0 ≤ t.1)
    (hu : ∀ t ∈ L, t.2 ∈ unitaryGroup (Qubits m) ℂ) : ‖((wsum L : ℝ) : ℂ)⁻¹ • lcomb L‖ ≤ 1 := by
  have h := norm_block_sub_le L 0 1 hW hp fun t ht => by
    rw [sub_zero]
    exact HYBRID.norm_le_one_of_mem_unitaryGroup (hu t ht)
  rwa [sub_zero] at h

end Lists

/-! ## `Sums` -/

lemma coeff_one {c W : ℝ} (hc : 0 < c) (hW : 0 < W) :
    ((W / c / (W / c + 1) : ℝ) : ℂ) * ((W : ℝ) : ℂ)⁻¹ = ((c + W : ℝ) : ℂ)⁻¹ := by
  have h : W / c / (W / c + 1) * W⁻¹ = (c + W)⁻¹ := by
    have hc' : c ≠ 0 := hc.ne'
    have hW' : W ≠ 0 := hW.ne'
    have hcW : c + W ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast h

lemma coeff_two {c W : ℝ} (hc : 0 < c) (hW : 0 < W) :
    ((1 / (W / c + 1) : ℝ) : ℂ) = ((c + W : ℝ) : ℂ)⁻¹ * ((c : ℝ) : ℂ) := by
  have h : 1 / (W / c + 1) = (c + W)⁻¹ * c := by
    have hc' : c ≠ 0 := hc.ne'
    have hcW : c + W ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast h

theorem sums_cons (m : ℕ) : ∀ (t : ℝ × Op m) (L : List (ℝ × Op m)), (∀ u ∈ t :: L, 0 < u.1) →
    (∀ u ∈ t :: L, u.2 ∈ unitaryGroup (Qubits m) ℂ) →
    chain m (t :: L) ∈ unitaryGroup (Qubits (layers m (nAdd (t :: L)))) ℂ ∧
    nAdd (t :: L) + 1 = (t :: L).length ∧
    blockAll m (nAdd (t :: L)) (chain m (t :: L)) = ((wsum (t :: L) : ℝ) : ℂ)⁻¹ • lcomb (t :: L)
  | t, [], hp, hu => by
    have ht : ((t.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp t (by simp)).ne'
    refine ⟨hu t (by simp), rfl, ?_⟩
    show t.2 = _
    rw [wsum_cons, lcomb_cons, wsum_nil, lcomb_nil, add_zero, add_zero, smul_smul, inv_mul_cancel₀ ht,
      one_smul]
  | t, y :: L, hp, hu => by
    obtain ⟨h1, -, h3⟩ := sums_cons m y L (fun u hu' => hp u (List.mem_cons_of_mem _ hu'))
      (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
    have hc : 0 < t.1 := hp t (by simp)
    have hW : 0 < wsum (y :: L) := wsum_pos y L fun u hu' => hp u (List.mem_cons_of_mem _ hu')
    have hκ : 0 ≤ wsum (y :: L) / t.1 := (div_pos hW hc).le
    have hb := lift_mem_unitaryGroup (nAdd (y :: L)) (hu t (by simp))
    have hU : protocol (wsum (y :: L) / t.1) (chain m (y :: L)) (lift m (nAdd (y :: L)) t.2) ∈
        unitaryGroup (Qubits (1 + layers m (nAdd (y :: L)))) ℂ :=
      protocol_mem_unitaryGroup hκ h1 hb
    refine ⟨hU, nAdd_cons_add_one t (y :: L), ?_⟩
    show blockAll m (nAdd (y :: L)) (BLOCKENC.block (a := 1)
      (protocol (wsum (y :: L) / t.1) (chain m (y :: L)) (lift m (nAdd (y :: L)) t.2))) = _
    rw [block_protocol hκ h1 hb, blockAll_add, blockAll_smul, blockAll_smul, h3, blockAll_lift,
      smul_smul, coeff_one hc hW, coeff_two hc hW, wsum_cons t (y :: L), lcomb_cons t (y :: L),
      smul_add, smul_smul]
    abel

theorem sums : Sums := by
  intro m L hL hp hu
  obtain ⟨t, L, rfl⟩ := List.exists_cons_of_ne_nil hL
  exact sums_cons m t L hp hu

/-! ## The norm bound -/

lemma norm_comb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (a b : ℝ) (s u : E) :
    ‖(a : ℂ) • s + (b : ℂ) • u‖ ^ 2 + a * b * ‖s - u‖ ^ 2 = (a + b) * (a * ‖s‖ ^ 2 + b * ‖u‖ ^ 2) := by
  rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← mul_assoc, ← Complex.ofReal_mul, RCLike.re_to_complex, RCLike.re_to_complex,
    Complex.re_ofReal_mul, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **The bound of one chain**: `1 − ‖(∑ c_i U_i / ∑ c_i) ψ‖² ≤ (|L| − 1)Δ²/4`. -/
theorem convex_bound {m : ℕ} (Δ : ℝ) (ψ : State m) (hψ : ‖ψ‖ = 1) :
    ∀ (t : ℝ × Op m) (L : List (ℝ × Op m)), (∀ u ∈ t :: L, 0 < u.1) →
    (∀ u ∈ t :: L, u.2 ∈ unitaryGroup (Qubits m) ℂ) →
    (∀ u ∈ t :: L, ∀ u' ∈ t :: L, ‖u.2 - u'.2‖ ≤ Δ) →
    1 - ‖act (((wsum (t :: L) : ℝ) : ℂ)⁻¹ • lcomb (t :: L)) ψ‖ ^ 2 ≤ nAdd (t :: L) * Δ ^ 2 / 4
  | t, [], hp, hu, _ => by
    have ht : ((t.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp t (by simp)).ne'
    have e : ((wsum [t] : ℝ) : ℂ)⁻¹ • lcomb [t] = t.2 := by
      rw [wsum_cons, lcomb_cons, wsum_nil, lcomb_nil, add_zero, add_zero, smul_smul,
        inv_mul_cancel₀ ht, one_smul]
    rw [e, norm_act_of_mem (hu t (by simp)), hψ]
    simp [nAdd]
  | t, y :: L, hp, hu, hΔ => by
    have ih := convex_bound Δ ψ hψ y L (fun u hu' => hp u (List.mem_cons_of_mem _ hu'))
      (fun u hu' => hu u (List.mem_cons_of_mem _ hu'))
      (fun u hu' u' hu'' => hΔ u (List.mem_cons_of_mem _ hu') u' (List.mem_cons_of_mem _ hu''))
    have hc : 0 < t.1 := hp t (by simp)
    have hW : 0 < wsum (y :: L) := wsum_pos y L fun u hu' => hp u (List.mem_cons_of_mem _ hu')
    have hW' : ((wsum (y :: L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    -- `S`, the normalized earlier terms, and `U_t`
    set S : Op m := ((wsum (y :: L) : ℝ) : ℂ)⁻¹ • lcomb (y :: L) with hS
    have hSU : ‖S - t.2‖ ≤ Δ := norm_block_sub_le (y :: L) t.2 Δ hW
      (fun u hu' => (hp u (List.mem_cons_of_mem _ hu')).le)
      (fun u hu' => hΔ u (List.mem_cons_of_mem _ hu') t (by simp))
    have hu1 : ‖act t.2 ψ‖ = 1 := by rw [norm_act_of_mem (hu t (by simp)), hψ]
    have hd : ‖act S ψ - act t.2 ψ‖ ≤ Δ := by
      calc ‖act S ψ - act t.2 ψ‖ = ‖act (S - t.2) ψ‖ := by
            rw [act_sub', ContinuousLinearMap.sub_apply]
        _ ≤ ‖S - t.2‖ * ‖ψ‖ := norm_act_le _ _
        _ ≤ Δ := by rw [hψ, mul_one]; exact hSU
    -- the new state
    have hx : act (((wsum (t :: y :: L) : ℝ) : ℂ)⁻¹ • lcomb (t :: y :: L)) ψ =
        ((t.1 + wsum (y :: L) : ℝ) : ℂ)⁻¹ •
          (((wsum (y :: L) : ℝ) : ℂ) • act S ψ + ((t.1 : ℝ) : ℂ) • act t.2 ψ) := by
      rw [wsum_cons, lcomb_cons, hS]
      simp only [act_smul, act_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        smul_smul, mul_inv_cancel₀ hW', one_smul]
      rw [add_comm (((t.1 : ℝ) : ℂ) • act t.2 ψ)]
    have hp' : 0 < t.1 + wsum (y :: L) := by linarith
    have hid := norm_comb_sq (wsum (y :: L)) t.1 (act S ψ) (act t.2 ψ)
    rw [hu1] at hid
    have hX : ‖act (((wsum (t :: y :: L) : ℝ) : ℂ)⁻¹ • lcomb (t :: y :: L)) ψ‖ ^ 2 =
        ((wsum (y :: L) + t.1) * (wsum (y :: L) * ‖act S ψ‖ ^ 2 + t.1 * 1 ^ 2) -
          wsum (y :: L) * t.1 * ‖act S ψ - act t.2 ψ‖ ^ 2) / (t.1 + wsum (y :: L)) ^ 2 := by
      rw [hx, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp'.le, mul_pow, ← hid]
      field_simp
      ring
    rw [hX]
    show _ ≤ ((nAdd (y :: L) + 1 : ℕ) : ℝ) * Δ ^ 2 / 4
    push_cast
    set c := t.1
    set W := wsum (y :: L)
    set a := ‖act S ψ‖ ^ 2
    set d := ‖act S ψ - act t.2 ψ‖ ^ 2
    set j : ℝ := (nAdd (y :: L) : ℝ)
    have hj : 0 ≤ j := Nat.cast_nonneg _
    have hdd : d ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have ih' : 1 - a ≤ j * Δ ^ 2 / 4 := ih
    have hD : 0 ≤ j * Δ ^ 2 / 4 := by positivity
    have f1 : (c + W) * W * (1 - a) ≤ (c + W) * W * (j * Δ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left ih' (by positivity)
    have f2 : (c + W) * W * (j * Δ ^ 2 / 4) ≤ (c + W) ^ 2 * (j * Δ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hD
    have f3 : W * c * d ≤ W * c * Δ ^ 2 := mul_le_mul_of_nonneg_left hdd (by positivity)
    have f4 : W * c * Δ ^ 2 ≤ (c + W) ^ 2 * (Δ ^ 2 / 4) := by
      nlinarith [mul_nonneg (sq_nonneg (c - W)) (sq_nonneg Δ)]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [f1, f2, f3, f4]

end

end QCertBench.LCUCW
