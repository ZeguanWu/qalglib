import QCertBench.GFLOW.Stab

/-!
# GFLOW: the state during the run, and one factor of the pattern

`braSt κ S w` is `(∏_{a∉S} ⟨κ_a|_a) w` on the register of the live qubits `S`, written as a sum over
the full assignments `z` of `V` that agree with `x` on `S`; for the gflow pattern `κ_a` is
`|+_{λ(a),α_a}⟩`. The run of BKMP07's pattern keeps this form:
* `star_ketPlane_YZ`: BKMP07's Eq. (4) with its phase, `⟨b_{(Y,Z),β}| = i^b ⟨+_{(Y,Z),β}| X^b`;
* `step_M_braSt_YZ`: a measurement of `i` in the `(Y, Z)` plane with outcome `b` gives
  `i^b (∏_{a∉S∖{i}} ⟨κ_a|_a) X_i^b w`;
* `run_Zs_braSt`, `run_Xs_braSt`: the `Z` and `X` corrections of a factor act on `w`;
* `corr_cancel_YZ`: with (G5) and Eq. (1) on `g(i)` (`entPrep_flipSet`), the corrections of `i`
  undo `X_i^b` up to a phase.
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.GRAPHSTATE QCertBench.PAULI QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Eq. (4) with its phase -/

/-- **BKMP07's Eq. (4) with its phase**: `conj ⟨c|b_{(Y,Z),β}⟩ = i^b conj ⟨c + b|+_{(Y,Z),β}⟩`, that is
`⟨−_{(Y,Z),β}| = i ⟨+_{(Y,Z),β}| X` (the printed Eq. (4) holds up to this phase, issue GFLOW-1). -/
lemma star_ketPlane_YZ (β : ℝ) (b c : Fin 2) :
    starRingEnd ℂ (ketPlane .YZ β b ![c]) =
      Complex.I ^ (b : ℕ) * starRingEnd ℂ (ketPlane .YZ β 0 ![c + b]) := by
  have hI : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) / 2 by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  simp only [ketPlane, ketTP_apply, hI]
  fin_cases b <;> fin_cases c <;> simp
  all_goals (ring_nf; simp [Complex.I_sq])

/-! ### The state during the run -/

/-- **The state after measuring the qubits outside `S`** with the bras `⟨κ_a|`:
`(∏_{a∉S} ⟨κ_a|_a) w` on the register of `S`, as a sum over the full assignments that agree with `x`
on `S`. -/
def braSt (κ : V → State 1) (S : Finset V) (w : VState V) : Reg S :=
  WithLp.toLp 2 fun x => ∑ z : VQubits V,
    if ∀ a : {a // a ∈ S}, z a.1 = x a then
      (∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a])) * w z
    else 0

lemma braSt_apply (κ : V → State 1) (S : Finset V) (w : VState V) (x : VQubits {a // a ∈ S}) :
    braSt κ S w x = ∑ z : VQubits V,
      if ∀ a : {a // a ∈ S}, z a.1 = x a then
        (∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a])) * w z
      else 0 :=
  rfl

/-- `X_i^b` on the full register. -/
def px (i : V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => w (Function.update z i (z i + b))

omit [Fintype V] in
lemma px_apply (i : V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    px i b w z = w (Function.update z i (z i + b)) :=
  rfl

omit [Fintype V] in
lemma update_add_involutive (i : V) (b : Fin 2) (z : VQubits V) :
    Function.update (Function.update z i (z i + b)) i
      (Function.update z i (z i + b) i + b) = z := by
  funext a
  by_cases ha : a = i
  · subst ha
    simp [fin2_add_add]
  · simp [Function.update_of_ne ha]

omit [Fintype V] in
/-- The agreement of `z` with `x ⊕ c` on `S` splits into agreement on `S ∖ {i}` and `z_i = c`. -/
lemma agree_erase_iff {S : Finset V} {i : V} (hi : i ∈ S) (x : VQubits {a // a ∈ S.erase i})
    (c : Fin 2) (z : VQubits V) :
    (∀ a : {a // a ∈ S}, z a.1 =
        (fun a : {a // a ∈ S} => if h : a.1 ∈ S.erase i then x ⟨a.1, h⟩ else c) a) ↔
      (∀ a : {a // a ∈ S.erase i}, z a.1 = x a) ∧ z i = c := by
  constructor
  · intro h
    refine ⟨fun a => ?_, ?_⟩
    · have := h ⟨a.1, Finset.mem_of_mem_erase a.2⟩
      simpa [a.2] using this
    · have := h ⟨i, hi⟩
      simpa using this
  · rintro ⟨h, hc⟩ a
    by_cases ha : a.1 ∈ S.erase i
    · simpa [ha] using h ⟨a.1, ha⟩
    · have : a.1 = i := by
        by_contra hne
        exact ha (Finset.mem_erase.2 ⟨hne, a.2⟩)
      simp [this, hc]

/-- **A measurement in the `(Y, Z)` plane** of the live qubit `i` at the angle `β`, with no signals,
outcome `b = σ i`, where `κ_i = |+_{(Y,Z),β}⟩`: `⟨b_{(Y,Z),β}|_i (∏_{a∉S} ⟨κ_a|_a) w =
i^b (∏_{a∉S∖{i}} ⟨κ_a|_a) X_i^b w` (Eq. (4) with its phase). -/
lemma step_M_braSt_YZ (σ : V → Fin 2) (κ : V → State 1) (β : ℝ) {S : Finset V} {i : V}
    (hi : i ∈ S) (hκ : κ i = ketPlane .YZ β 0) (w : VState V) :
    step σ (Cmd.M i .YZ β Signal.zero Signal.zero) S (braSt κ S w) =
      Complex.I ^ (σ i : ℕ) • braSt κ (S.erase i) (px i (σ i) w) := by
  ext x
  rw [step_M_apply σ .YZ β _ _ hi]
  simp only [eval_zero, planeAngle_zero_zero, braSt_apply, PiLp.smul_apply, smul_eq_mul, px_apply]
  -- the left side as one sum over `z`
  have hL : (∑ c : Fin 2, starRingEnd ℂ (ketPlane .YZ β (σ i) ![c]) *
      ∑ z : VQubits V, if (∀ a : {a // a ∈ S}, z a.1 =
          (fun a : {a // a ∈ S} => if h : a.1 ∈ S.erase i then x ⟨a.1, h⟩ else c) a) then
        (∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a])) * w z else 0) =
      ∑ z : VQubits V, if ∀ a : {a // a ∈ S.erase i}, z a.1 = x a then
        Complex.I ^ (σ i : ℕ) * (starRingEnd ℂ (κ i ![z i + σ i]) *
          ((∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a])) * w z)) else 0 := by
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hQ : ∀ a : {a // a ∈ S.erase i}, z a.1 = x a
    · rw [ite_eq_left hQ, Finset.sum_eq_single (z i)]
      · rw [ite_eq_left ((agree_erase_iff hi x (z i) z).2 ⟨hQ, rfl⟩), star_ketPlane_YZ, hκ]
        ring
      · intro c _ hc
        rw [ite_eq_right]
        intro h
        exact hc ((agree_erase_iff hi x c z).1 h).2.symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hQ]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ite_eq_right]
      intro h
      exact hQ ((agree_erase_iff hi x c z).1 h).1
  rw [hL, Finset.mul_sum]
  -- reindex the right side by `z ↦ z ⊕ b e_i`
  let e : VQubits V → VQubits V := fun z => Function.update z i (z i + σ i)
  have he : ∀ z, e (e z) = z := fun z => update_add_involutive i (σ i) z
  have hcompl : (S.erase i)ᶜ = insert i Sᶜ := by
    ext a
    by_cases ha : a = i <;> simp [ha]
  have hi' : i ∉ Sᶜ := by simpa using hi
  refine Fintype.sum_equiv ⟨e, e, he, he⟩ _ _ fun z => ?_
  simp only [Equiv.coe_fn_mk]
  have hagree : (∀ a : {a // a ∈ S.erase i}, e z a.1 = x a) ↔
      (∀ a : {a // a ∈ S.erase i}, z a.1 = x a) := by
    refine forall_congr' fun a => ?_
    have hne : a.1 ≠ i := (Finset.mem_erase.1 a.2).1
    simp [e, Function.update_of_ne hne]
  have hprod : (∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![e z a])) =
      ∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a]) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ i := by
      rintro rfl
      exact hi' ha
    simp [e, Function.update_of_ne hne]
  have hw : w (Function.update (e z) i (e z i + σ i)) = w z := by
    show w (e (e z)) = w z
    rw [he z]
  rw [if_congr hagree rfl rfl, hcompl, Finset.prod_insert hi', hprod, hw]
  by_cases hQ : ∀ a : {a // a ∈ S.erase i}, z a.1 = x a
  · rw [ite_eq_left hQ, ite_eq_left hQ]
    simp only [e, Function.update_self]
    ring
  · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero]

/-- **A `Z` correction** on a live qubit: `Z_j^v (∏_{a∉S} ⟨κ_a|_a) w = (∏_{a∉S} ⟨κ_a|_a) Z_j^v w`. -/
lemma step_Z_braSt (σ : V → Fin 2) (κ : V → State 1) {S : Finset V} {j : V} (hj : j ∈ S)
    (s : Signal V) (w : VState V) :
    step σ (Cmd.Z j s) S (braSt κ S w) =
      braSt κ S (WithLp.toLp 2 fun z => (-1 : ℂ) ^ ((s.eval σ : ℕ) * (z j : ℕ)) * w z) := by
  ext x
  rw [step_Z_apply σ s hj]
  simp only [braSt_apply, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∀ a : {a // a ∈ S}, z a.1 = x a
  · rw [ite_eq_left h, ite_eq_left h, ← h ⟨j, hj⟩]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

/-- **An `X` correction** on a live qubit: `X_j^v (∏_{a∉S} ⟨κ_a|_a) w = (∏_{a∉S} ⟨κ_a|_a) X_j^v w`. -/
lemma step_X_braSt (σ : V → Fin 2) (κ : V → State 1) {S : Finset V} {j : V} (hj : j ∈ S)
    (s : Signal V) (w : VState V) :
    step σ (Cmd.X j s) S (braSt κ S w) = braSt κ S (px j (s.eval σ) w) := by
  ext x
  rw [step_X_apply σ s hj]
  simp only [braSt_apply, px_apply]
  generalize s.eval σ = v
  let e : VQubits V → VQubits V := fun z => Function.update z j (z j + v)
  have he : ∀ z, e (e z) = z := fun z => update_add_involutive j v z
  have hC : ∀ z : VQubits V,
      (∀ a : {a // a ∈ S}, z a.1 = Function.update x ⟨j, hj⟩ (x ⟨j, hj⟩ + v) a) ↔
        (∀ a : {a // a ∈ S}, e z a.1 = x a) := by
    intro z
    refine forall_congr' fun a => ?_
    by_cases ha : a.1 = j
    · have ha' : a = ⟨j, hj⟩ := Subtype.ext ha
      rw [ha']
      simp only [Function.update_self, e]
      constructor
      · intro h
        rw [h, fin2_add_add]
      · intro h
        rw [← h, fin2_add_add]
    · have ha' : a ≠ ⟨j, hj⟩ := fun h => ha (congrArg Subtype.val h)
      simp only [e, Function.update_of_ne ha, Function.update_of_ne ha']
  have hP : ∀ z : VQubits V, (∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![e z a])) =
      ∏ a ∈ Sᶜ, starRingEnd ℂ (κ a ![z a]) := by
    intro z
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ j := by
      rintro rfl
      exact (Finset.mem_compl.1 ha) hj
    simp [e, Function.update_of_ne hne]
  refine Fintype.sum_equiv ⟨e, e, he, he⟩ _ _ fun z => ?_
  have hee : Function.update (e z) j (e z j + v) = z := he z
  simp only [Equiv.coe_fn_mk]
  rw [hee, hP, if_congr (hC z) rfl rfl]

end

end QCertBench.GFLOW
