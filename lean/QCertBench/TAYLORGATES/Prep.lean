import QCertBench.TAYLORGATES.Statement
import QCertBench.MCGATE.Basic
import QCertBench.EXACTUNIV.Fib
import QCertBench.FPAA.Program
import QCertBench.AE.Program

/-!
# TAYLORGATES: the circuit `B_t` (proof of `Prep`)

BCCKS15 p. 3: `B` maps `|0^K⟩` on the unary register to the normalized `∑_k √(x^k/k!)|1^k0^{K−k}⟩` "using a
rotation on the first qubit, followed by rotations on qubits `k = 2` to `K` controlled by qubit `k − 1`".

* `act_fib_ket`: a gate `fib t F` (item EXACTUNIV) on a basis state.
* `act_unary_pre`: after the first `i` gates of the unary circuit the register is
  `∑_{k<i} √(c_k/s)|1^k0^{K−k}⟩ + √(T_i/s)|1^i0^{K−i}⟩`, `c_k = x^k/k!`, `T_i = ∑_{j=i}^K c_j`, `s = T_0`. The
  gate `i` acts only on `|1^i0^{K−i}⟩` and splits it by `cos(θ_i/2) = 1/√(1+ρ_i)`, `sin(θ_i/2) = √ρ_i/√(1+ρ_i)`
  with `c_i(1 + ρ_i) = T_i` and `c_i ρ_i = T_{i+1}`.
* `act_prep_split`: `B_t|0⟩` is the tensor product of the rotation qubit, the unary register and the label
  registers (QPE's `act_hadamards_zero`).
* `prep`: the claim `Prep`.
-/

namespace QCertBench.TAYLORGATES

open Matrix QCertBench.CIRCUIT QCertBench.TAYLORSIM QCertBench.EXACTUNIV
open scoped Nat

noncomputable section

/-! ## A gate `fib t F` on a basis state -/

lemma act_fib_ket {N : ℕ} (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) (y : Qubits N) :
    act (fib t F) (ket y) =
      F (Function.update y t 0) 0 (y t) • ket (Function.update y t 0) +
        F (Function.update y t 0) 1 (y t) • ket (Function.update y t 1) := by
  have hne : Function.update y t (0 : Fin 2) ≠ Function.update y t 1 := fun e => by
    simpa using congrFun e t
  rw [act_ket]
  ext x
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, fib_apply]
  show (if AgreeOff t x y then F (Function.update y t 0) (x t) (y t) else 0) = _
  by_cases h : AgreeOff t x y
  · rw [ite_eq_left h]
    have hx := eq_update_of_agree h
    rcases fin2_cases (x t) with h0 | h1
    · rw [h0] at hx
      subst hx
      rw [ite_eq_left rfl, ite_eq_right hne, Function.update_self]
      ring
    · rw [h1] at hx
      subst hx
      rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl, Function.update_self]
      ring
  · have h0 : x ≠ Function.update y t 0 := fun e => h (by rw [e]; exact agreeOff_update t y 0)
    have h1 : x ≠ Function.update y t 1 := fun e => h (by rw [e]; exact agreeOff_update t y 1)
    rw [ite_eq_right h, ite_eq_right h0, ite_eq_right h1]
    ring

/-! ## Weights of the unary register -/

/-- `T_i = ∑_{j=i}^K x^j/j!`. -/
def tailS (x : ℝ) (K i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc i K, coef x j

lemma tailS_succ {x : ℝ} {K i : ℕ} (hi : i ≤ K) : tailS x K i = coef x i + tailS x K (i + 1) := by
  rw [tailS, tailS, ← Finset.insert_Icc_add_one_left_eq_Icc hi, Finset.sum_insert (by simp)]

lemma tailS_zero (x : ℝ) (K : ℕ) : tailS x K 0 = sTrunc x K := by
  rw [tailS, sTrunc, Finset.range_eq_Ico]
  rfl

lemma tailS_self (x : ℝ) (K : ℕ) : tailS x K K = coef x K := by
  simp [tailS]

lemma tailS_nonneg {x : ℝ} (hx : 0 ≤ x) (K i : ℕ) : 0 ≤ tailS x K i :=
  Finset.sum_nonneg fun j _ => coef_nonneg hx j

lemma unaryRatio_nonneg {x : ℝ} (hx : 0 ≤ x) (K i : ℕ) : 0 ≤ unaryRatio x K i :=
  Finset.sum_nonneg fun j _ => by positivity

/-- `c_i ρ_i = T_{i+1}`. -/
lemma coef_mul_unaryRatio (x : ℝ) (K i : ℕ) : coef x i * unaryRatio x K i = tailS x K (i + 1) := by
  rw [unaryRatio, Finset.mul_sum, tailS, ← Finset.Icc_add_one_left_eq_Ioc]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≤ j := by
    have := (Finset.mem_Icc.1 hj).1
    omega
  have hf : (i ! : ℝ) ≠ 0 := by positivity
  rw [coef, coef]
  have hp : x ^ i * x ^ (j - i) = x ^ j := by rw [← pow_add, Nat.add_sub_cancel' hij]
  rw [← hp]
  field_simp

/-- `c_i (1 + ρ_i) = T_i`. -/
lemma coef_mul_one_add {x : ℝ} {K i : ℕ} (hi : i ≤ K) :
    coef x i * (1 + unaryRatio x K i) = tailS x K i := by
  rw [mul_add, mul_one, coef_mul_unaryRatio, tailS_succ hi]

/-! ## The amplitudes -/

/-- `√(c_k/s)`. -/
def amp (x : ℝ) (K k : ℕ) : ℂ :=
  ((Real.sqrt (coef x k / sTrunc x K) : ℝ) : ℂ)

/-- `√(T_i/s)`. -/
def tamp (x : ℝ) (K i : ℕ) : ℂ :=
  ((Real.sqrt (tailS x K i / sTrunc x K) : ℝ) : ℂ)

lemma half_unaryAngle (x : ℝ) (K i : ℕ) :
    unaryAngle x K i / 2 = Real.arctan (Real.sqrt (unaryRatio x K i)) := by
  rw [unaryAngle]
  ring

lemma cos_half_unaryAngle {x : ℝ} (hx : 0 ≤ x) (K i : ℕ) :
    Real.cos (unaryAngle x K i / 2) = 1 / Real.sqrt (1 + unaryRatio x K i) := by
  rw [half_unaryAngle, Real.cos_arctan, Real.sq_sqrt (unaryRatio_nonneg hx K i)]

lemma sin_half_unaryAngle {x : ℝ} (hx : 0 ≤ x) (K i : ℕ) :
    Real.sin (unaryAngle x K i / 2) =
      Real.sqrt (unaryRatio x K i) / Real.sqrt (1 + unaryRatio x K i) := by
  rw [half_unaryAngle, Real.sin_arctan, Real.sq_sqrt (unaryRatio_nonneg hx K i)]

/-- `√(T_i/s) cos(θ_i/2) = √(c_i/s)`. -/
lemma tamp_mul_cos {x : ℝ} (hx : 0 ≤ x) {K i : ℕ} (hi : i ≤ K) :
    tamp x K i * ((Real.cos (unaryAngle x K i / 2) : ℝ) : ℂ) = amp x K i := by
  rw [tamp, amp, ← Complex.ofReal_mul, cos_half_unaryAngle hx]
  congr 1
  have hρ := unaryRatio_nonneg hx K i
  have h1 : 0 < Real.sqrt (1 + unaryRatio x K i) := Real.sqrt_pos.2 (by linarith)
  rw [← coef_mul_one_add hi, mul_div_right_comm, Real.sqrt_mul (div_nonneg (coef_nonneg hx i)
    (by linarith [one_le_sTrunc hx K]))]
  field_simp

/-- `√(T_i/s) sin(θ_i/2) = √(T_{i+1}/s)`. -/
lemma tamp_mul_sin {x : ℝ} (hx : 0 ≤ x) {K i : ℕ} (hi : i ≤ K) :
    tamp x K i * ((Real.sin (unaryAngle x K i / 2) : ℝ) : ℂ) = tamp x K (i + 1) := by
  rw [tamp, tamp, ← Complex.ofReal_mul, sin_half_unaryAngle hx]
  congr 1
  have hρ := unaryRatio_nonneg hx K i
  have hs : 0 ≤ coef x i / sTrunc x K :=
    div_nonneg (coef_nonneg hx i) (by linarith [one_le_sTrunc hx K])
  have h1 : 0 < Real.sqrt (1 + unaryRatio x K i) := Real.sqrt_pos.2 (by linarith)
  rw [← coef_mul_one_add hi, ← coef_mul_unaryRatio, mul_div_right_comm, mul_div_right_comm,
    Real.sqrt_mul hs, Real.sqrt_mul hs]
  field_simp

/-! ## The unary register -/

lemma unary_zero (K : ℕ) : unary K 0 = 0 := by
  funext j
  simp [unary]

lemma unary_apply_lt {K k : ℕ} (j : Fin K) (h : (j : ℕ) < k) : unary K k j = 1 := by
  simp [unary, h]

lemma unary_apply_ge {K k : ℕ} (j : Fin K) (h : k ≤ (j : ℕ)) : unary K k j = 0 := by
  simp [unary, not_lt.2 h]

lemma update_unary_zero (K : ℕ) (i : Fin K) : Function.update (unary K i) i 0 = unary K i := by
  rw [Function.update_eq_self_iff, unary_apply_ge i le_rfl]

lemma update_unary_one (K : ℕ) (i : Fin K) : Function.update (unary K i) i 1 = unary K (i + 1) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, unary_apply_lt j (by omega)]
  · rw [Function.update_of_ne hj]
    have hj' : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    unfold unary
    by_cases h : (j : ℕ) < i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

lemma unary_inj {K k k' : ℕ} (hk : k ≤ K) (hk' : k' ≤ K) (h : unary K k = unary K k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := congrFun h ⟨k, by omega⟩
    rw [unary_apply_ge _ (le_refl k), unary_apply_lt _ hlt] at this
    exact absurd this (by decide)
  · have := congrFun h ⟨k', by omega⟩
    rw [unary_apply_lt _ hlt, unary_apply_ge _ (le_refl k')] at this
    exact absurd this (by decide)

/-- The matrix of gate `i` as `fib`. -/
def unaryF (x : ℝ) (K : ℕ) (i : Fin K) : Qubits K → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
  if h : (i : ℕ) = 0 then ryMat (unaryAngle x K i)
  else if y ⟨i - 1, by omega⟩ = 1 then ryMat (unaryAngle x K i) else 1

lemma gateOp_unaryInstr (x : ℝ) (K : ℕ) (i : Fin K) :
    MBU.gateOp [unaryInstr x K i] = fib i (unaryF x K i) := by
  rw [MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, unaryInstr]
  by_cases hi : (i : ℕ) = 0
  · rw [dite_eq_left hi]
    show embed (w1 i) (op1 (ryMat (unaryAngle x K i))) = _
    rw [embed_w1]
    congr 1
    funext y
    rw [unaryF, dite_eq_left hi]
  · rw [dite_eq_right hi]
    have hne : (⟨i - 1, by omega⟩ : Fin K) ≠ i := fun h => hi (by
      have := congrArg Fin.val h
      simp only at this
      omega)
    show embed (w2 ⟨i - 1, by omega⟩ i hne) (controlled (op1 (ryMat (unaryAngle x K i)))) = _
    rw [embed_w2_controlled]
    congr 1
    funext y
    rw [unaryF, dite_eq_right hi]

lemma ryMat_zero_zero (θ : ℝ) : ryMat θ 0 0 = ((Real.cos (θ / 2) : ℝ) : ℂ) := by
  simp [ryMat]

lemma ryMat_one_zero (θ : ℝ) : ryMat θ 1 0 = ((Real.sin (θ / 2) : ℝ) : ℂ) := by
  simp [ryMat]

/-- Gate `i` fixes `|1^k0^{K−k}⟩` for `k < i`. -/
lemma act_gate_lower (x : ℝ) {K k : ℕ} (i : Fin K) (hk : k < i) :
    act (MBU.gateOp [unaryInstr x K i]) (ket (unary K k)) = ket (unary K k) := by
  have hi : (i : ℕ) ≠ 0 := by omega
  have hne : (⟨i - 1, by omega⟩ : Fin K) ≠ i := fun h => hi (by
    have := congrArg Fin.val h
    simp only at this
    omega)
  have hF : unaryF x K i (Function.update (unary K k) i 0) = 1 := by
    rw [unaryF, dite_eq_right hi, Function.update_of_ne hne, unary_apply_ge _ (by simp only; omega)]
    simp
  rw [gateOp_unaryInstr, act_fib_ket, hF, unary_apply_ge i hk.le]
  have hu : Function.update (unary K k) i 0 = unary K k := by
    rw [Function.update_eq_self_iff, unary_apply_ge i hk.le]
  rw [hu]
  simp

/-- Gate `i` splits `|1^i0^{K−i}⟩`. -/
lemma act_gate_top (x : ℝ) {K : ℕ} (i : Fin K) :
    act (MBU.gateOp [unaryInstr x K i]) (ket (unary K i)) =
      ((Real.cos (unaryAngle x K i / 2) : ℝ) : ℂ) • ket (unary K i) +
        ((Real.sin (unaryAngle x K i / 2) : ℝ) : ℂ) • ket (unary K (i + 1)) := by
  have hF : unaryF x K i (Function.update (unary K i) i 0) = ryMat (unaryAngle x K i) := by
    rw [update_unary_zero, unaryF]
    by_cases hi : (i : ℕ) = 0
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi, ite_eq_left (unary_apply_lt _ (by simp only; omega))]
  rw [gateOp_unaryInstr, act_fib_ket, hF, unary_apply_ge i le_rfl, update_unary_zero,
    update_unary_one, ryMat_zero_zero, ryMat_one_zero]

/-- The first `i` gates of the unary circuit. -/
def unaryPre (x : ℝ) (K i : ℕ) : Circuit Gate K :=
  ((List.finRange K).take i).map (unaryInstr x K)

lemma unaryPre_succ (x : ℝ) {K i : ℕ} (hi : i < K) :
    unaryPre x K (i + 1) = unaryPre x K i ++ [unaryInstr x K ⟨i, hi⟩] := by
  rw [unaryPre, unaryPre, List.take_add_one, List.map_append]
  congr 1
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

lemma gateOp_append {N : ℕ} (C₁ C₂ : Circuit Gate N) :
    MBU.gateOp (C₁ ++ C₂) = MBU.gateOp C₂ * MBU.gateOp C₁ :=
  Circuit.eval_append _ _ _

/-- **The unary register after `i` gates.** -/
theorem act_unary_pre {x : ℝ} (hx : 0 ≤ x) {K : ℕ} :
    ∀ i ≤ K, act (MBU.gateOp (unaryPre x K i)) (ket 0) =
      ∑ k ∈ Finset.range i, amp x K k • ket (unary K k) + tamp x K i • ket (unary K i)
  | 0, _ => by
    have hs : 0 < sTrunc x K := by linarith [one_le_sTrunc hx K]
    rw [unaryPre, List.take_zero, List.map_nil, MBU.gateOp, Circuit.eval_nil, act_one,
      Finset.sum_range_zero, zero_add, tamp, tailS_zero, div_self hs.ne', Real.sqrt_one,
      Complex.ofReal_one, one_smul, unary_zero]
    rfl
  | i + 1, hi => by
    rw [unaryPre_succ x (by omega), gateOp_append, AA.act_mul_apply, act_unary_pre hx i (by omega),
      map_add, map_sum, map_smul]
    have hlow : ∀ k ∈ Finset.range i,
        act (MBU.gateOp [unaryInstr x K ⟨i, by omega⟩]) (amp x K k • ket (unary K k)) =
          amp x K k • ket (unary K k) := by
      intro k hk
      rw [map_smul, act_gate_lower x ⟨i, by omega⟩ (Finset.mem_range.1 hk)]
    rw [Finset.sum_congr rfl hlow, act_gate_top, smul_add, smul_smul, smul_smul,
      tamp_mul_cos hx (by omega), tamp_mul_sin hx (by omega), Finset.sum_range_succ, add_assoc]

lemma unaryCirc_eq (x : ℝ) (K : ℕ) : unaryCirc x K = unaryPre x K K := by
  rw [unaryCirc, unaryPre, List.take_of_length_le (by simp), List.ofFn_eq_map]

/-- **The unary register**: `∑_{k≤K} √(c_k/s)|1^k0^{K−k}⟩`. -/
theorem act_unaryCirc {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    act (MBU.gateOp (unaryCirc x K)) (ket 0) =
      ∑ k ∈ Finset.range (K + 1), amp x K k • ket (unary K k) := by
  rw [unaryCirc_eq, act_unary_pre hx K le_rfl, Finset.sum_range_succ]
  congr 2
  rw [tamp, amp, tailS_self]

/-- The amplitude of the unary register on a label is `√pU`. -/
lemma act_unaryCirc_apply {x : ℝ} (hx : 0 ≤ x) (K : ℕ) (u : Fin K → Fin 2) :
    act (MBU.gateOp (unaryCirc x K)) (ket 0) u = ((Real.sqrt (pU x K u) : ℝ) : ℂ) := by
  rw [act_unaryCirc hx]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  show ∑ k ∈ Finset.range (K + 1), amp x K k * (ket (unary K k)) u = _
  simp only [ket_apply]
  rw [pU]
  by_cases h : ∃ k ∈ Finset.range (K + 1), u = unary K k
  · obtain ⟨k, hk, rfl⟩ := h
    have hk' := Finset.mem_range.1 hk
    have huniq : ∀ k' ∈ Finset.range (K + 1), k' ≠ k → unary K k ≠ unary K k' := fun k' hk'' hne e =>
      hne (unary_inj (by omega) (by have := Finset.mem_range.1 hk''; omega) e).symm
    rw [Finset.sum_eq_single k (fun k' hk'' hne => by rw [ite_eq_right (huniq k' hk'' hne), mul_zero])
      (fun h => absurd hk h), Finset.sum_eq_single k (fun k' hk'' hne => by rw [ite_eq_right (huniq k' hk'' hne)])
      (fun h => absurd hk h), ite_eq_left rfl, ite_eq_left rfl, mul_one, amp]
  · simp only [not_exists, not_and] at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [ite_eq_right (h k hk), mul_zero]),
      Finset.sum_eq_zero (fun k hk => by rw [ite_eq_right (h k hk)]), Real.sqrt_zero, Complex.ofReal_zero]

/-! ## The rotation qubit -/

/-- The rotation qubit's circuit. -/
abbrev rotC (c : ℝ) : Circuit Gate 1 :=
  [⟨Gate.Ry (compAngle c), AA.wire 0⟩]

lemma act_rotC_apply (c : ℝ) (v : Qubits 1) :
    act (MBU.gateOp (rotC c)) (ket 0) v = ryMat (compAngle c) (v 0) 0 := by
  rw [MBU.gateOp, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul]
  show act (embed (w1 0) (op1 (ryMat (compAngle c)))) (ket 0) v = _
  rw [embed_w1, act_ket]
  show fib 0 (fun _ => ryMat (compAngle c)) v 0 = _
  have hA : AgreeOff (0 : Fin 1) v 0 := fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [fib_apply, ite_eq_left hA]
  rfl

lemma cos_half_compAngle {c : ℝ} (hc : |c| ≤ 1) :
    Real.cos (compAngle c / 2) = Real.sqrt ((1 + c) / 2) := by
  have h := abs_le.1 hc
  rw [compAngle, Real.cos_half (by linarith [Real.arccos_nonneg c, Real.pi_pos]) (Real.arccos_le_pi c),
    Real.cos_arccos h.1 h.2]

lemma sin_half_compAngle {c : ℝ} (hc : |c| ≤ 1) :
    Real.sin (compAngle c / 2) = Real.sqrt ((1 - c) / 2) := by
  have h := abs_le.1 hc
  rw [compAngle, Real.sin_half_eq_sqrt (Real.arccos_nonneg c)
    (by linarith [Real.arccos_le_pi c, Real.pi_pos]), Real.cos_arccos h.1 h.2]

lemma ryMat_compAngle {c : ℝ} (hc : |c| ≤ 1) (r : Fin 2) :
    ryMat (compAngle c) r 0 = ((Real.sqrt (pR c r) : ℝ) : ℂ) := by
  rcases fin2_cases r with rfl | rfl
  · rw [ryMat_zero_zero, cos_half_compAngle hc]
    simp [pR]
  · rw [ryMat_one_zero, sin_half_compAngle hc]
    simp [pR]

/-! ## The label registers -/

lemma act_hadamards_apply (m : ℕ) (v : Qubits m) :
    act (MBU.gateOp (QPE.hadamards m)) (ket 0) v = ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ := by
  rw [show MBU.gateOp (QPE.hadamards m) = Circuit.eval (fun _ g => Gate.mat g) (QPE.hadamards m) from rfl,
    QPE.act_hadamards_zero]
  simp [ket_apply]

lemma pL_const {d : ℕ} {α : ℝ} (hα : 0 < α) (ℓ : Qubits d) :
    pL (fun _ : Fin (2 ^ d) => α) ℓ = 1 / 2 ^ d := by
  rw [pL, dite_eq_left (toNat_lt ℓ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-! ## `B_t|0⟩` -/

lemma mapWires_trans {G : ℕ → Type} {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c)
    (C : Circuit G a) :
    Circuit.mapWires (e.trans f) C = Circuit.mapWires f (Circuit.mapWires e C) := by
  simp only [Circuit.mapWires, List.map_map]
  rfl

lemma gateOp_mapWires {a b : ℕ} (e : Fin a ↪ Fin b) (C : Circuit Gate a) :
    MBU.gateOp (Circuit.mapWires e C) = embed e (MBU.gateOp C) :=
  AE.eval_mapWires _ e C

lemma ket_zero_append (a b : ℕ) : ket (0 : Qubits (a + b)) = tensor (ket 0) (ket 0) := by
  rw [tensor_ket]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- `B_t|0⟩` is the tensor product of the rotation qubit, the unary register and the label registers. -/
theorem act_prep_split (x c : ℝ) (K d : ℕ) :
    act (MBU.gateOp (prepCirc x c K d)) (ket 0) =
      tensor (act (MBU.gateOp (rotC c)) (ket 0))
        (tensor (act (MBU.gateOp (unaryCirc x K)) (ket 0))
          (act (MBU.gateOp (QPE.hadamards (K * d))) (ket 0))) := by
  rw [prepCirc, gateOp_append, gateOp_append, mapWires_trans, mapWires_trans, gateOp_mapWires,
    gateOp_mapWires, gateOp_mapWires, gateOp_mapWires, gateOp_mapWires, AA.act_mul_apply,
    AA.act_mul_apply, ket_zero_append 1 (K + K * d), ket_zero_append K (K * d),
    FPAA.act_embed_castAdd, FPAA.act_embed_natAdd, FPAA.act_embed_castAdd, FPAA.act_embed_natAdd,
    FPAA.act_embed_natAdd]

lemma rb_eq {K d : ℕ} (z : Qubits (anc K d)) : rb z = z (Fin.castAdd (K + K * d) 0) := by
  simp [rb, pe]

lemma ub_eq {K d : ℕ} (z : Qubits (anc K d)) :
    ub z = fun j => z (Fin.natAdd 1 (Fin.castAdd (K * d) j)) := by
  funext j
  simp [ub, pe]

/-- **`Prep`**, the state. -/
theorem act_prep {K d : ℕ} {α x c : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hc : |c| ≤ 1) :
    act (MBU.gateOp (prepCirc x c K d)) (ket 0) = vB (fun _ : Fin (2 ^ d) => α) x c K d := by
  rw [act_prep_split]
  ext z
  rw [tensor_apply, tensor_apply, act_rotC_apply, act_unaryCirc_apply hx, act_hadamards_apply]
  show _ = ((Real.sqrt (prob (fun _ : Fin (2 ^ d) => α) x c K d z) : ℝ) : ℂ)
  have hpR := pR_nonneg hc (rb z)
  have hpU := pU_nonneg hx K (ub z)
  rw [TAYLORSIM.prob, Real.sqrt_mul (mul_nonneg hpR hpU), Real.sqrt_mul hpR]
  simp only [pL_const hα, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← rb_eq z, ryMat_compAngle hc, ← ub_eq z]
  have hL : Real.sqrt ((1 / 2 ^ d : ℝ) ^ K) = (Real.sqrt (2 ^ (K * d)))⁻¹ := by
    rw [← Real.sqrt_inv, one_div, inv_pow, ← pow_mul, mul_comm d K]
  rw [hL]
  push_cast
  ring

/-- `B_t` has `1 + K + K d` gates. -/
lemma size_prepCirc (x c : ℝ) (K d : ℕ) : Circuit.size (prepCirc x c K d) = anc K d := by
  simp [prepCirc, Circuit.size, Circuit.mapWires, unaryCirc, QPE.hadamards, anc]
  omega

lemma twoQubit_prepCirc (x c : ℝ) (K d : ℕ) : MCGATE.TwoQubit (prepCirc x c K d) := by
  refine MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨?_, ?_⟩, ?_⟩
  · refine MCGATE.twoQubit_mapWires _ fun i hi => ?_
    rw [List.mem_singleton] at hi
    subst hi
    show 1 ≤ 2
    omega
  · refine MCGATE.twoQubit_mapWires _ fun i hi => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
    unfold unaryInstr
    split_ifs
    · show 1 ≤ 2
      omega
    · show 1 + 1 ≤ 2
      omega
  · refine MCGATE.twoQubit_mapWires _ fun i hi => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hi
    show 1 ≤ 2
    omega

/-- **`Prep`.** -/
theorem prep : Prep := fun _ _ _ _ _ hα hx hc =>
  ⟨act_prep hα hx hc, size_prepCirc _ _ _ _, twoQubit_prepCirc _ _ _ _⟩

end

end QCertBench.TAYLORGATES
