import QAlgLib.TANUCU.Perm
import QAlgLib.EXACTUNIV.Euler

/-!
# TANUCU: splitting off the phases

Tan25 (arXiv:2509.25702v1), proof of Lemma 4.3 (p. 10). A multi-controlled `U(2)` gate
`U_i = ∑_x |x⟩⟨x| ⊗ [e^{iθ_x} R_x]_t` with `R_x ∈ SU(2)` is turned into two multi-controlled `SU(2)`
gates on one more qubit, which starts in `|0⟩`:

* `rGate` is `R_i ⊗ I₂ = ∑_x |x⟩⟨x| ⊗ [R_x]_t`;
* `dGate` is `D_i = ∑_x |x⟩⟨x| ⊗ diag(e^{iθ_x}, e^{−iθ_x})`, whose target is the new qubit;
* `rGate_mul_dGate`: `(U_i ψ) ⊗ |0⟩ = (R_i ⊗ I₂) · D_i · (ψ ⊗ |0⟩)`;
* `exists_list`: the same for a product `U_1 U_2 ⋯ U_r`, with `2r` gates in the printed order.
-/

namespace QAlgLib.TANUCU

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.EXACTUNIV (ph ph_add ph_neg_mul star_ph polar)
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

variable {n : ℕ}

/-! ## Phases -/

/-- **A matrix in `U(2)` is `e^{iθ}` times a matrix in `SU(2)`**, with `θ` half the argument of the
determinant. -/
lemma exists_phase {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ θ : ℝ, ∃ R ∈ specialUnitaryGroup (Fin 2) ℂ, A = ph θ • R := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, A.det = ph θ * ph θ := by
    refine ⟨A.det.arg / 2, ?_⟩
    have h := polar A.det
    rw [(EXACTUNIV.unitary_entries hA).2.2.2, Complex.ofReal_one, one_mul] at h
    rw [← ph_add, add_halves, h]
  refine ⟨θ, ph (-θ) • A, mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hA, star_ph,
      ← ph_add, add_neg_cancel, EXACTUNIV.ph_zero, one_smul]
  · rw [det_smul, Fintype.card_fin, hθ, pow_two, mul_mul_mul_comm, ph_neg_mul, one_mul]
  · rw [smul_smul, mul_comm, ph_neg_mul, one_smul]

/-- **`diag(e^{iθ}, e^{−iθ})`**, the block `D_{i,x}` of p. 10. -/
def dMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ph θ, 0; 0, ph (-θ)]

lemma dMat_mem (θ : ℝ) : dMat θ ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h : ph θ * ph (-θ) = 1 := by rw [mul_comm, ph_neg_mul]
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    refine EXACTUNIV.ext2 ?_ ?_ ?_ ?_ <;>
      simp [EXACTUNIV.mul2, dMat, star_apply, star_ph, h, ph_neg_mul]
  · rw [dMat, det_fin_two_of, h, zero_mul, sub_zero]

/-! ## The two gates on `n + 1` qubits -/

/-- **`R_i ⊗ I₂`** (p. 10): the block `R x` on wire `t`, `x` read on the other old wires. -/
def rGate (t : Fin n) (R : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    MC (n + 1) where
  t := Fin.castAdd 1 t
  V x := R fun j => x ⟨Fin.castAdd 1 j.1, fun h => j.2 (Fin.castAdd_injective n 1 h)⟩

/-- **`D_i`** (p. 10): the block `diag(e^{iθ_x}, e^{−iθ_x})` on the new wire, `x` read on the old wires
other than `t`. -/
def dGate (t : Fin n) (θ : ({j : Fin n // j ≠ t} → Fin 2) → ℝ) : MC (n + 1) where
  t := Fin.natAdd n 0
  V x := dMat (θ fun j => x ⟨Fin.castAdd 1 j.1, castAdd_ne_natAdd j.1 0⟩)

/-- `D_i (|x⟩ ⊗ |0⟩) = e^{iθ_x} |x⟩ ⊗ |0⟩`. -/
lemma act_dGate_ket (t : Fin n) (θ : ({j : Fin n // j ≠ t} → Fin 2) → ℝ) (x : Qubits n) :
    act (dGate t θ).op (ket (Fin.append x 0)) = ph (θ fun j => x j.1) • ket (Fin.append x 0) := by
  have hV : (dGate t θ).V (fun j => Fin.append x (0 : Qubits 1) j.1) = dMat (θ fun j => x j.1) :=
    congrArg (fun y => dMat (θ y)) (funext fun j => Fin.append_left x (0 : Qubits 1) j.1)
  have h0 : Fin.append x (0 : Qubits 1) (dGate t θ).t = 0 := Fin.append_right x (0 : Qubits 1) 0
  have hu : Function.update (Fin.append x (0 : Qubits 1)) (dGate t θ).t 0 = Fin.append x 0 := by
    rw [Function.update_eq_self_iff, h0]
  rw [MC.op, TANPROD.act_mcOne_ket, hV, h0, Fin.sum_univ_two, hu]
  simp [dMat]

/-- **`(U_i ψ) ⊗ |0⟩ = (R_i ⊗ I₂) · D_i · (ψ ⊗ |0⟩)`** (p. 10) for
`U_i = ∑_x |x⟩⟨x| ⊗ [e^{iθ_x} R_x]_t`. -/
theorem rGate_mul_dGate (t : Fin n) (θ : ({j : Fin n // j ≠ t} → Fin 2) → ℝ)
    (R : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    (rGate t R).op * (dGate t θ).op * J n 1 =
      J n 1 * TANPROD.mcOne t fun x => ph (θ x) • R x := by
  refine TANPROD.mul_J_of_ket fun x => ?_
  have hV : (rGate t R).V (fun j => Fin.append x (0 : Qubits 1) j.1) = R fun j => x j.1 :=
    congrArg R (funext fun j => Fin.append_left x (0 : Qubits 1) j.1)
  have ht : Fin.append x (0 : Qubits 1) (rGate t R).t = x t := Fin.append_left x (0 : Qubits 1) t
  rw [AA.act_mul_apply, act_dGate_ket, map_smul, MC.op, TANPROD.act_mcOne_ket, hV, ht,
    TANPROD.act_mcOne_ket, TANPROD.tensor_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensor_ket, TANPROD.append_update_left, smul_smul]
  rfl

/-! ## The product -/

/-- One multi-controlled `U(2)` gate with target `t ≥ c` gives two multi-controlled `SU(2)` gates on
one more wire, with targets `≥ c`. -/
lemma exists_pair {c : ℕ} {t : Fin n} (ht : c ≤ (t : ℕ))
    {V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hV : ∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ g₁ g₂ : MC (n + 1), (c ≤ (g₁.t : ℕ) ∧ g₁.IsSU) ∧ (c ≤ (g₂.t : ℕ) ∧ g₂.IsSU) ∧
      g₁.op * g₂.op * J n 1 = J n 1 * TANPROD.mcOne t V := by
  choose θ R hR hVR using fun x => exists_phase (hV x)
  refine ⟨rGate t R, dGate t θ, ⟨ht, fun x => hR _⟩, ⟨?_, fun x => dMat_mem _⟩, ?_⟩
  · exact ht.trans t.2.le
  · rw [rGate_mul_dGate, funext hVR]

/-- **The product** (p. 10): if `U_1, …, U_r` are multi-controlled `U(2)` gates with targets `≥ c`,
then `(U_1 ⋯ U_r ψ) ⊗ |0⟩ = ∏_i ((R_i ⊗ I₂) · D_i) · (ψ ⊗ |0⟩)`, a product of `2r` multi-controlled
`SU(2)` gates with targets `≥ c`. -/
theorem exists_list {c : ℕ} (L : List (Op n))
    (hL : ∀ U ∈ L, ∃ t : Fin n, c ≤ (t : ℕ) ∧
      ∃ V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ x, V x ∈ unitaryGroup (Fin 2) ℂ) ∧ U = TANPROD.mcOne t V) :
    ∃ l : List (MC (n + 1)), l.length = 2 * L.length ∧ (∀ g ∈ l, c ≤ (g.t : ℕ) ∧ g.IsSU) ∧
      (l.map MC.op).prod * J n 1 = J n 1 * L.prod := by
  induction L with
  | nil =>
    refine ⟨[], rfl, fun g hg => absurd hg List.not_mem_nil, ?_⟩
    rw [List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  | cons U L ih =>
    obtain ⟨l, hlen, hl, hprod⟩ := ih fun U' h => hL U' (List.mem_cons_of_mem _ h)
    obtain ⟨t, ht, V, hV, rfl⟩ := hL U List.mem_cons_self
    obtain ⟨g₁, g₂, h₁, h₂, h⟩ := exists_pair ht hV
    refine ⟨g₁ :: g₂ :: l, ?_, ?_, ?_⟩
    · rw [List.length_cons, List.length_cons, List.length_cons, hlen]
      ring
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h₁
      rcases List.mem_cons.1 hg with rfl | hg
      · exact h₂
      exact hl g hg
    · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons]
      calc g₁.op * (g₂.op * (l.map MC.op).prod) * J n 1
          = g₁.op * g₂.op * ((l.map MC.op).prod * J n 1) := by simp only [Matrix.mul_assoc]
        _ = g₁.op * g₂.op * J n 1 * L.prod := by rw [hprod, ← Matrix.mul_assoc]
        _ = J n 1 * (TANPROD.mcOne t V * L.prod) := by rw [h, Matrix.mul_assoc]

end

end QAlgLib.TANUCU
