import QCertBench.MBU.Statement
import QCertBench.UNCOMPUTE.Basic

/-!
# MBU: one-wire gates, `CZ`, measurement and the ideal AND on basis states

Basis-state actions of the gates of Figure 3 on wires of a larger register. The permutation and
diagonal lemmas `act_embed_ket_of_diag`, `act_X_wire`, `act_phasePi`, `act_controlled_allOnes` come
from `AA`, and `act_cnotC`, `act_toffC` from `ARITH`.
-/

namespace QCertBench.MBU

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH Matrix

noncomputable section

variable {n : ℕ}

/-! ## Scalars -/

/-- `1/√2`. -/
def κ : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- `(-1)^b`. -/
def sgn (b : Fin 2) : ℂ := if b = 1 then -1 else 1

/-- The phase that `R_θ` gives the bit `b`. -/
def pv (θ : ℝ) (b : Fin 2) : ℂ := if b = 1 then Complex.exp ((θ : ℂ) * Complex.I) else 1

lemma κ_mul_κ : κ * κ = 1 / 2 :=
  inv_sqrt_two_mul_self

lemma κ_ne : κ ≠ 0 :=
  inv_ne_zero (by exact_mod_cast (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)))

lemma norm_κ : ‖κ‖ = (Real.sqrt 2)⁻¹ := by
  rw [κ, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]

lemma norm_κ_cast : ((‖κ‖ : ℝ) : ℂ) = κ := by
  rw [norm_κ, κ, Complex.ofReal_inv]

lemma norm_κ_sq : ‖κ‖ ^ 2 = 1 / 2 := by
  rw [norm_κ, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sgn_mul_self (b : Fin 2) : sgn b * sgn b = 1 := by
  by_cases h : b = 1 <;> simp [sgn, h]

/-! ## Circuits -/

lemma act_app (C₁ C₂ : Circuit Gate n) (φ : State n) :
    act (gateOp (C₁ ++ C₂)) φ = act (gateOp C₂) (act (gateOp C₁) φ) := by
  rw [gateOp, Circuit.eval_append, act_mul_apply]

lemma act_oneC (g : Gate 1) (a : Fin n) (φ : State n) :
    act (gateOp (oneC g a)) φ = act (embed (wire a) g.mat) φ := by
  rw [oneC, gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  rfl

lemma gateOp_mem (C : Circuit Gate n) : gateOp C ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun k g => (gates_unitary k g).1) C

lemma xOp_mem (a : Fin n) : xOp a ∈ unitaryGroup (Qubits n) ℂ :=
  embed_mem_unitaryGroup _ (gates_unitary 1 Gate.X).1

/-- Two continuous linear maps that agree on the basis states where `ψ` has a nonzero amplitude
agree on `ψ`. -/
lemma clm_eq_of_ket (L M : State n →L[ℂ] State n) (ψ : State n)
    (h : ∀ y, ψ y ≠ 0 → L (ket y) = M (ket y)) : L ψ = M ψ := by
  have hs := UNCOMPUTE.sum_smul_ket ψ
  calc L ψ = L (∑ y, ψ y • ket y) := by rw [hs]
    _ = M (∑ y, ψ y • ket y) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ψ y = 0
      · simp [hy]
      · rw [h y hy]
    _ = M ψ := by rw [hs]

/-- An amplitude of `U φ`, from the images of the basis states. -/
lemma act_eq_sum_ket (U : Op n) (φ : State n) (z : Qubits n) :
    act U φ z = ∑ y, (act U (ket y)) z * φ y := by
  rw [act_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [act_ket]

/-! ## One-wire gates -/

lemma act_phase_ket1 (θ : ℝ) (v : Qubits 1) :
    act (Gate.phase θ).mat (ket v) = pv θ (v 0) • ket v := by
  have hv : v = ![v 0] := qubits1_eq v
  generalize v 0 = b at hv
  subst hv
  show act (op1 (phaseMat θ)) (ket ![b]) = _
  rw [act_op1_ket]
  fin_cases b <;> simp [phaseMat, pv]

/-- `R_θ` on the wire `a`. -/
lemma act_phase_wire (θ : ℝ) (a : Fin n) (y : Qubits n) :
    act (gateOp (oneC (Gate.phase θ) a)) (ket y) = pv θ (y a) • ket y := by
  rw [act_oneC, act_embed_ket_of_diag (wire a) (fun v => pv θ (v 0)) (act_phase_ket1 θ)]
  rfl

lemma act_T_wire (a : Fin n) (y : Qubits n) :
    act (gateOp (oneC T a)) (ket y) = pv (Real.pi / 4) (y a) • ket y :=
  act_phase_wire _ a y

lemma act_Tdg_wire (a : Fin n) (y : Qubits n) :
    act (gateOp (oneC Tdg a)) (ket y) = pv (-(Real.pi / 4)) (y a) • ket y :=
  act_phase_wire _ a y

lemma act_S_wire (a : Fin n) (y : Qubits n) :
    act (gateOp (oneC S a)) (ket y) = pv (Real.pi / 2) (y a) • ket y :=
  act_phase_wire _ a y

/-- A one-qubit gate on the wire `a` of a basis state. -/
lemma act_op1_wire (A : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin n) (y : Qubits n) :
    act (embed (wire a) (op1 A)) (ket y) =
      A 0 (y a) • ket (Function.update y a 0) + A 1 (y a) • ket (Function.update y a 1) := by
  ext x
  rw [act_ket, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ket_apply, ket_apply, smul_eq_mul,
    smul_eq_mul]
  show embed (wire a) (op1 A) x y = _
  rw [embed_apply]
  have hup : ∀ v : Fin 2, x = Function.update y a v ↔ Agree (wire a) x y ∧ x a = v := by
    intro v
    constructor
    · rintro rfl
      refine ⟨fun j hj => Function.update_of_ne (fun h => hj 0 h.symm) _ _, Function.update_self ..⟩
    · rintro ⟨hA, rfl⟩
      funext j
      by_cases hj : j = a
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hA j fun _ h => hj h.symm
  by_cases hA : Agree (wire a) x y
  · rw [ite_eq_left hA]
    show A (x a) (y a) = _
    have hx : x a = 0 ∨ x a = 1 := by
      generalize x a = b
      fin_cases b <;> simp
    rcases hx with hx | hx
    · rw [ite_eq_left ((hup 0).2 ⟨hA, hx⟩),
        ite_eq_right (fun h => absurd ((hup 1).1 h).2 (by rw [hx]; decide)), hx]
      ring
    · rw [ite_eq_right (fun h => absurd ((hup 0).1 h).2 (by rw [hx]; decide)),
        ite_eq_left ((hup 1).2 ⟨hA, hx⟩), hx]
      ring
  · rw [ite_eq_right hA, ite_eq_right (fun h => hA ((hup 0).1 h).1),
      ite_eq_right (fun h => hA ((hup 1).1 h).1)]
    ring

/-- `H` on the wire `a`. -/
lemma act_H_wire (a : Fin n) (y : Qubits n) :
    act (gateOp (oneC Gate.H a)) (ket y) =
      κ • (ket (Function.update y a 0) + sgn (y a) • ket (Function.update y a 1)) := by
  rw [act_oneC]
  show act (embed (wire a) (op1 hadamardMat)) (ket y) = _
  rw [act_op1_wire]
  have hy : y a = 0 ∨ y a = 1 := by
    generalize y a = b
    fin_cases b <;> simp
  rcases hy with hy | hy <;> simp [hy, hadamardMat, sgn, κ, smul_add]

/-! ## Measuring a wire -/

/-- Measuring the wire `a` of a basis state. -/
lemma measProj_ket (a : Fin n) (b : Fin 2) (y : Qubits n) :
    measProj (wire a) ![b] (ket y) = if y a = b then ket y else 0 := by
  ext x
  rw [measProj_apply]
  have hw : x ∘ wire a = ![b] ↔ x a = b := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext i
      fin_cases i
      exact h
  by_cases hx : x = y
  · subst hx
    by_cases h : x a = b
    · rw [ite_eq_left (hw.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hw.1 h), ite_eq_right h]
      rfl
  · have h0 : ket y x = 0 := by rw [ket_apply, ite_eq_right hx]
    by_cases h : y a = b
    · rw [ite_eq_left h, h0, ite_self]
    · rw [ite_eq_right h, h0, ite_self]
      rfl

/-! ## `CZ` -/

lemma allOnesSign_two (v : Qubits 2) : allOnesSign v = sgn (v 0 * v 1) := by
  simp only [allOnesSign, sgn, Fin.forall_fin_two]
  generalize v 0 = p
  generalize v 1 = q
  fin_cases p <;> fin_cases q <;> simp

lemma act_CZ_ket (v : Qubits 2) : act CZ.mat (ket v) = sgn (v 0 * v 1) • ket v := by
  rw [← allOnesSign_two]
  exact act_controlled_allOnes _ act_phasePi v

/-- `CZ` on the wires `s`, `t` of a basis state. -/
lemma act_czC {s t : Fin n} (h : s ≠ t) (y : Qubits n) :
    act (gateOp (czC s t)) (ket y) = sgn (y s * y t) • ket y := by
  rw [czC, dite_eq_right h, gateOp, Circuit.eval_cons, Circuit.eval_nil, one_mul]
  show act (embed ⟨![s, t], injective_vec2 h⟩ CZ.mat) (ket y) = _
  rw [act_embed_ket_of_diag ⟨![s, t], injective_vec2 h⟩ (fun v => sgn (v 0 * v 1)) act_CZ_ket]
  rfl

/-- `CZ` is its own inverse. -/
lemma act_czC_czC {s t : Fin n} (h : s ≠ t) (χ : State n) :
    act (gateOp (czC s t)) (act (gateOp (czC s t)) χ) = χ := by
  have := clm_eq_of_ket ((act (gateOp (czC s t))).comp (act (gateOp (czC s t))))
    (ContinuousLinearMap.id ℂ _) χ fun y _ => by
      rw [ContinuousLinearMap.comp_apply, act_czC h, map_smul, act_czC h, smul_smul, sgn_mul_self,
        one_smul]
      rfl
  simpa using this

/-! ## The ideal AND -/

/-- The label map of the ideal AND. -/
def sig (W : AndWires n) (y : Qubits n) : Qubits n :=
  Function.update y W.a (y W.a + y W.x * y W.y)

lemma act_andOp_ket (W : AndWires n) (y : Qubits n) :
    act (andOp W) (ket y) = ket (sig W y) :=
  act_toffC W.hxy W.hxa W.hya y

lemma add_add_self' : ∀ p a : Fin 2, p + a + a = p := by decide

lemma sig_sig (W : AndWires n) (y : Qubits n) : sig W (sig W y) = y := by
  have hx : sig W y W.x = y W.x := Function.update_of_ne W.hxa _ _
  have hy : sig W y W.y = y W.y := Function.update_of_ne W.hya _ _
  have ha : sig W y W.a = y W.a + y W.x * y W.y := Function.update_self ..
  rw [sig, hx, hy, ha, add_add_self', sig, Function.update_idem, Function.update_eq_self]

/-- The amplitudes of the ideal AND's output. -/
lemma act_andOp_apply (W : AndWires n) (φ : State n) (z : Qubits n) :
    act (andOp W) φ z = φ (sig W z) := by
  rw [act_eq_sum_ket, Finset.sum_eq_single (sig W z)]
  · rw [act_andOp_ket, sig_sig, ket_apply, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [act_andOp_ket, ket_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hy (sig_sig W y).symm
  · simp

lemma act_andOp_andOp (W : AndWires n) (φ : State n) :
    act (andOp W) (act (andOp W) φ) = φ := by
  ext z
  rw [act_andOp_apply, act_andOp_apply, sig_sig]

lemma bit_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- The second clause of `AndComputeCorrect`. -/
lemma act_andOp_entry (W : AndWires n) {φ : State n} (hφ : AncillaZero W.a φ) (z : Qubits n) :
    act (andOp W) φ z = if z W.a = z W.x * z W.y then φ (Function.update z W.a 0) else 0 := by
  rw [act_andOp_apply, sig]
  have key : ∀ p q : Fin 2, p + q = 0 ↔ p = q := by decide
  by_cases h : z W.a = z W.x * z W.y
  · rw [ite_eq_left h, (key _ _).2 h]
  · rw [ite_eq_right h]
    exact hφ _ (by rw [Function.update_self]; exact fun h' => h ((key _ _).1 h'))

lemma andHolds_of_ancillaZero (W : AndWires n) {φ : State n} (hφ : AncillaZero W.a φ) :
    AndHolds W (act (andOp W) φ) := by
  intro z hz
  rw [act_andOp_entry W hφ, ite_eq_right hz]

lemma ancillaZero_of_andHolds (W : AndWires n) {ψ : State n} (hψ : AndHolds W ψ) :
    AncillaZero W.a (act (andOp W) ψ) := by
  intro z hz
  rw [act_andOp_apply]
  refine hψ _ ?_
  have hx : sig W z W.x = z W.x := Function.update_of_ne W.hxa _ _
  have hy : sig W z W.y = z W.y := Function.update_of_ne W.hya _ _
  have ha : sig W z W.a = z W.a + z W.x * z W.y := Function.update_self ..
  rw [hx, hy, ha]
  have key : ∀ p q : Fin 2, p ≠ 0 → p + q ≠ q := by decide
  exact key _ _ hz

end

end QCertBench.MBU
