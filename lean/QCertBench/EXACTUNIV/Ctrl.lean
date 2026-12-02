import QCertBench.EXACTUNIV.Fib

/-!
# EXACTUNIV: controlled one-qubit gates and the Toffoli gate (proof)

NC §4.3 with the gate set `UnivGate` (`R_φ`, `R_y`, CNOT), on any wires of an `N`-wire register.

* A one-qubit unitary `A = e^{iφ} R_β R_y(γ) R_δ` (`zy_phase`) is the circuit `R_δ, R_y(γ), R_β`
  followed by the global phase `R_φ X R_φ X = e^{iφ} I`, with `X = R_y(π) R_π` (`one_circ`).
* **Fig. 4.6** (`ctrl_circ`): `C`, CNOT, `B`, CNOT, `A` on the target and `diag(1, e^{iα})` on the
  control (Fig. 4.5), with `A = R_β R_y(γ/2)`, `B = R_y(−γ/2) R_{−(δ+β)/2}`, `C = R_{(δ−β)/2}`
  (`phase_abc`): on control `0` the target gets `ABC = I`, on control `1` it gets
  `e^{iα} AXBXC = U`.
* **Fig. 4.8** (`toffoli_circ`, NC Exercise 4.21 as a local derivation): with
  `V = (1 − i)(I + iX)/2`, `V² = X`, `VV† = I`, the circuit controlled-`V` (`c₂ → t`),
  CNOT (`c₁ → c₂`), controlled-`V†` (`c₂ → t`), CNOT (`c₁ → c₂`), controlled-`V` (`c₁ → t`) applies
  `V^{c₁} V†^{c₁ ⊕ c₂} V^{c₂}` to the target, which is `X` exactly when `c₁ = c₂ = 1`.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

variable {N : ℕ}

/-! ## Instructions -/

/-- `R_φ` on wire `t`. -/
def gPhase (φ : ℝ) (t : Fin N) : Instr UnivGate N := ⟨UnivGate.phase φ, w1 t⟩
/-- `R_y(θ)` on wire `t`. -/
def gRy (θ : ℝ) (t : Fin N) : Instr UnivGate N := ⟨UnivGate.Ry θ, w1 t⟩
/-- CNOT with control `c` and target `t`. -/
def gCnot (c t : Fin N) (h : c ≠ t) : Instr UnivGate N := ⟨UnivGate.CNOT, w2 c t h⟩

lemma eval_gPhase (φ : ℝ) (t : Fin N) :
    (gPhase φ t).eval univMat = fib t (fun _ => phaseMat φ) := embed_w1 t _

lemma eval_gRy (θ : ℝ) (t : Fin N) : (gRy θ t).eval univMat = fib t (fun _ => ryMat θ) :=
  embed_w1 t _

lemma eval_gCnot (c t : Fin N) (h : c ≠ t) :
    (gCnot c t h).eval univMat = fib t (fun y => if y c = 1 then pauliXMat else 1) :=
  embed_w2_controlled h _

lemma eval_gPhase_diag (φ : ℝ) (c : Fin N) :
    (gPhase φ c).eval univMat = diagonal fun y => if y c = 1 then ph φ else 1 :=
  embed_w1_phase c φ

/-! ## One-qubit gates -/

lemma ph_pi : ph Real.pi = -1 := by
  rw [ph_eq_cos_sin, Real.cos_pi, Real.sin_pi]
  simp

/-- `X = R_y(π) R_π`. -/
lemma ry_pi_phase_pi : ryMat Real.pi * phaseMat Real.pi = pauliXMat := by
  have hc : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hs : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  apply ext2 <;> simp only [mul2, ryMat, phaseMat_eq_ph, m00, m01, m10, m11, hc, hs, ph_pi,
    pauliXMat] <;> push_cast <;> ring

/-- The `X` gate as a circuit. -/
def xCirc (t : Fin N) : Circuit UnivGate N := [gPhase Real.pi t, gRy Real.pi t]

lemma eval_xCirc (t : Fin N) : Circuit.eval univMat (xCirc t) = fib t (fun _ => pauliXMat) := by
  simp only [xCirc, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, eval_gPhase, eval_gRy,
    fib_mul, ry_pi_phase_pi]

/-- Concatenating two circuits that act on wire `t` only. -/
lemma eval_append_fib {C1 C2 : Circuit UnivGate N} {t : Fin N}
    {F G : Qubits N → Matrix (Fin 2) (Fin 2) ℂ} (h1 : Circuit.eval univMat C1 = fib t F)
    (h2 : Circuit.eval univMat C2 = fib t G) :
    Circuit.eval univMat (C1 ++ C2) = fib t (fun y => G y * F y) := by
  rw [Circuit.eval_append, h1, h2, fib_mul]

/-- **Any one-qubit unitary on wire `t`**, global phase included. -/
theorem one_circ (t : Fin N) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ C : Circuit UnivGate N, Circuit.eval univMat C = fib t (fun _ => A) := by
  obtain ⟨φ, β, γ, δ, h⟩ := zy_phase hA
  have hz : Circuit.eval univMat [gPhase δ t, gRy γ t, gPhase β t] =
      fib t (fun _ => phaseMat β * ryMat γ * phaseMat δ) := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, eval_gPhase, eval_gRy, fib_mul,
      Matrix.mul_assoc]
  have hp : Circuit.eval univMat [gPhase φ t] = fib t (fun _ => phaseMat φ) := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, eval_gPhase]
  have hg := eval_append_fib (eval_append_fib (eval_append_fib (eval_xCirc t) hp) (eval_xCirc t)) hp
  refine ⟨[gPhase δ t, gRy γ t, gPhase β t] ++
    (xCirc t ++ [gPhase φ t] ++ xCirc t ++ [gPhase φ t]), ?_⟩
  rw [eval_append_fib hz hg]
  refine congrArg (fib t) (funext fun _ => ?_)
  have hx : phaseMat φ * (pauliXMat * (phaseMat φ * pauliXMat)) = ph φ • 1 := by
    have := x_phase_x φ
    rw [← Matrix.mul_assoc pauliXMat, this, Matrix.mul_smul, phaseMat_add, add_neg_cancel,
      phaseMat_zero]
  rw [hx, Matrix.smul_mul, Matrix.one_mul, h]

/-! ## Fig. 4.6: the controlled-`U` gate -/

/-- **NC Figs. 4.5–4.6**: a controlled one-qubit unitary with control `c` and target `t`. -/
theorem ctrl_circ {c t : Fin N} (h : c ≠ t) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ C : Circuit UnivGate N,
      Circuit.eval univMat C = fib t (fun y => if y c = 1 then U else 1) := by
  obtain ⟨φ, β, γ, δ, hφ⟩ := zy_phase hU
  obtain ⟨habc, haxbxc⟩ := phase_abc β γ δ
  refine ⟨[gPhase ((δ - β) / 2) t, gCnot c t h, gPhase (-((δ + β) / 2)) t, gRy (-(γ / 2)) t,
    gCnot c t h, gRy (γ / 2) t, gPhase β t, gPhase (φ + (β + δ) / 2) c], ?_⟩
  simp only [Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, eval_gPhase, eval_gRy,
    eval_gCnot, Matrix.mul_assoc, fib_mul]
  rw [← embed_w1 c, embed_w1_phase, diagonal_mul_fib t _ (fun y b => by
    rw [Function.update_of_ne h])]
  congr 1
  funext y
  rcases fin2_cases (y c) with hy | hy
  · simp only [hy, show (0 : Fin 2) ≠ 1 by decide, ite_false, one_smul, Matrix.one_mul]
    rw [← habc]
    simp only [Matrix.mul_assoc]
  · simp only [hy, ite_true]
    have hP : phaseMat β * ryMat γ * phaseMat δ = ph ((β + δ) / 2) •
        (phaseMat β * ryMat (γ / 2) * pauliXMat * (ryMat (-(γ / 2)) *
          phaseMat (-((δ + β) / 2))) * pauliXMat * phaseMat ((δ - β) / 2)) := by
      rw [haxbxc, smul_smul, ← ph_add, add_neg_cancel, ph_zero, one_smul]
    rw [hφ, hP, smul_smul, ← ph_add]
    simp only [Matrix.mul_assoc]

/-- **`ControlledGate`** (NC Figs. 4.5–4.6, on two wires). -/
theorem controlledGate : ControlledGate := by
  intro U hU
  obtain ⟨C, hC⟩ := ctrl_circ (N := 2) (c := 0) (t := 1) (by decide) hU
  refine ⟨C, ?_⟩
  rw [hC, ← embed_w2_controlled (show (0 : Fin 2) ≠ 1 by decide)]
  have hw : w2 (0 : Fin 2) 1 (by decide) = Function.Embedding.refl (Fin 2) := by
    ext i
    fin_cases i <;> rfl
  rw [hw, embed_refl]

/-! ## Fig. 4.8: the Toffoli gate -/

/-- `V = (1 − i)(I + iX)/2`. -/
def vMat : Matrix (Fin 2) (Fin 2) ℂ := ((1 - Complex.I) / 2) • (1 + Complex.I • pauliXMat)

lemma vMat_sq : vMat * vMat = pauliXMat := by
  apply ext2 <;> simp [mul2, vMat, pauliXMat] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma vMat_mul_star : vMat * star vMat = 1 := by
  apply ext2 <;> simp [mul2, vMat, pauliXMat, star_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

lemma star_vMat_mul : star vMat * vMat = 1 := by
  apply ext2 <;> simp [mul2, vMat, pauliXMat, star_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

lemma vMat_mem : vMat ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff.2 vMat_mul_star

lemma star_vMat_mem : star vMat ∈ unitaryGroup (Fin 2) ℂ := Unitary.star_mem vMat_mem

/-- The basis map of a CNOT with control `c` and target `t'`. -/
def cnotMap (c t' : Fin N) (y : Qubits N) : Qubits N :=
  if y c = 1 then Function.update y t' (y t' + 1) else y

lemma fin2_add_one_add_one (b : Fin 2) : b + 1 + 1 = b := by
  rcases fin2_cases b with h | h <;> subst h <;> decide

lemma cnotMap_invol {c t' : Fin N} (h : c ≠ t') (y : Qubits N) : cnotMap c t' (cnotMap c t' y) = y := by
  unfold cnotMap
  by_cases hy : y c = 1
  · rw [ite_eq_left hy, ite_eq_left (by rw [Function.update_of_ne h]; exact hy), Function.update_idem,
      Function.update_self, fin2_add_one_add_one, Function.update_eq_self]
  · rw [ite_eq_right hy, ite_eq_right hy]

lemma eval_gCnot_perm (c t' : Fin N) (h : c ≠ t') :
    (gCnot c t' h).eval univMat = perm (cnotMap c t') := by
  rw [eval_gCnot, fib_X_eq_perm t' (fun y => y c = 1) (fun y b => by
    rw [Function.update_of_ne h])]
  rfl

/-- **NC Fig. 4.8** with `V = (1 − i)(I + iX)/2`: the Toffoli gate on distinct wires `c₁, c₂, t`. -/
theorem toffoli_circ {c₁ c₂ t : Fin N} (h12 : c₁ ≠ c₂) (h1 : c₁ ≠ t) (h2 : c₂ ≠ t) :
    ∃ C : Circuit UnivGate N, Circuit.eval univMat C =
      fib t (fun y => if y c₁ = 1 ∧ y c₂ = 1 then pauliXMat else 1) := by
  obtain ⟨C1, hC1⟩ := ctrl_circ (N := N) h2 vMat_mem
  obtain ⟨C2, hC2⟩ := ctrl_circ (N := N) h2 star_vMat_mem
  obtain ⟨C3, hC3⟩ := ctrl_circ (N := N) h1 vMat_mem
  refine ⟨C1 ++ [gCnot c₁ c₂ h12] ++ C2 ++ [gCnot c₁ c₂ h12] ++ C3, ?_⟩
  simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil, Matrix.one_mul, hC1, hC2,
    hC3, eval_gCnot_perm]
  have hfix : Fixes t (cnotMap c₁ c₂) := by
    intro y b
    unfold cnotMap
    by_cases hy : y c₁ = 1
    · rw [ite_eq_left (by rw [Function.update_of_ne h1]; exact hy), ite_eq_left hy,
        Function.update_of_ne h2, Function.update_comm h2]
    · rw [ite_eq_right (by rw [Function.update_of_ne h1]; exact hy), ite_eq_right hy]
  have e : ∀ A B P Q : Op N, A * (P * (B * (P * Q))) = A * (P * B * P) * Q := by
    intros
    simp only [Matrix.mul_assoc]
  rw [e, perm_fib_perm (cnotMap_invol h12) hfix, fib_mul, fib_mul]
  congr 1
  funext y
  unfold cnotMap
  rcases fin2_cases (y c₁) with ha | ha <;> rcases fin2_cases (y c₂) with hb | hb <;>
    simp [ha, hb, vMat_mul_star, star_vMat_mul, vMat_sq]

end

end QCertBench.EXACTUNIV
