import QCertBench.PWGIBBS.Partition
import QCertBench.CROT.Rotation
import QCertBench.QPE.Main

/-!
# PWGIBBS: the purified marked Gibbs state and the rotation (Eqs. (3)–(5), (7))

* Register facts: `act (A ⊗ B)(v ⊗ w) = Av ⊗ Bw` (CIRCUIT's `act_reindex_kronecker`), inner products
  of tensors, norms of orthonormal sums, partial traces of outer products.
* `marked`: a combination of the orthonormal vectors `|r_a⟩|a⟩|φ_a⟩`; its norm is
  `∑_a e^{−βE_a}/Z(β) = 1`, and tracing out the energy register and the scratchpad leaves
  `∑_a (e^{−βE_a}/Z(β)) |a⟩⟨a| = ρ(β)` (`Marked`).
* The rotation (`rotOp`, KICKBACK's `act_condOp_tensor` and CROT's `act_ryMat_ket_zero`) maps
  `|x⟩|0⟩|w⟩` to `|x⟩|θ(E(x), β)⟩|w⟩`; `Π₀` keeps `sin θ = e^{−βE/2}` of it (`Rotation`).
-/

namespace QCertBench.PWGIBBS

open QCertBench.CIRCUIT Matrix ComplexConjugate
open scoped InnerProductSpace

noncomputable section

/-! ## Registers -/

section Registers

variable {m n : ℕ}

lemma act_kron_tensor (A : Op m) (B : Op n) (v : State m) (w : State n) :
    act (DENSITY.kron A B) (tensor v w) = tensor (act A v) (act B w) :=
  act_reindex_kronecker A B v w

lemma act_one_apply (w : State n) : act (1 : Op n) w = w := by
  rw [act_one]
  rfl

lemma inner_tensor (u u' : State m) (v v' : State n) :
    ⟪tensor u v, tensor u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv m n).symm _ _ fun z => ?_
  rw [tensor_apply, tensor_apply, Fin.appendEquiv_symm_apply, map_mul]
  ring

lemma inner_ket_state (x : Qubits m) (w : State m) : ⟪ket x, w⟫_ℂ = w x := by
  rw [ket, EuclideanSpace.inner_single_left, map_one, one_mul]

lemma inner_ket_ket (x y : Qubits m) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_ket_state, ket_apply]

lemma eq_sum_ket (w : State n) : w = ∑ y, w y • ket y := by
  ext z
  rw [QPE.sum_smul_ket_apply]

lemma tensor_sum_right {ι : Type*} (s : Finset ι) (v : State m) (f : ι → State n) :
    tensor v (∑ i ∈ s, f i) = ∑ i ∈ s, tensor v (f i) := by
  have h := QPE.tensor_sum_smul_right s v (fun _ => (1 : ℂ)) f
  simpa only [one_smul] using h

lemma addAnc_tensor (x : Qubits m) (w : State n) :
    addAnc m n (tensor (ket x) w) = tensor (ket x) (tensor (ket ![0]) w) := by
  unfold addAnc
  rw [Finset.sum_eq_single x]
  · conv_rhs => rw [eq_sum_ket w, QPE.tensor_sum_smul_right, QPE.tensor_sum_smul_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [QPE.tensor_apply_append, ket_apply, ite_eq_left rfl, one_mul]
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [QPE.tensor_apply_append, ket_apply, ite_eq_right hx', zero_mul, zero_smul]
  · simp

/-- `addAnc` as a linear map. -/
def addAncL (m n : ℕ) : State (m + n) →ₗ[ℂ] State (m + (1 + n)) where
  toFun := addAnc m n
  map_add' ψ ψ' := by
    simp only [addAnc, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k ψ := by
    simp only [addAnc, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

lemma addAnc_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ψ : ι → State (m + n)) :
    addAnc m n (∑ i ∈ s, c i • ψ i) = ∑ i ∈ s, c i • addAnc m n (ψ i) := by
  have h := map_sum (addAncL m n) (fun i => c i • ψ i) s
  simp only [map_smul] at h
  exact h

lemma act_proj_state (a : Qubits m) (v : State m) : act (proj a) v = v a • ket a := by
  ext x
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  simp only [proj, Matrix.single_apply]
  by_cases h : x = a
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  · simp [h, Ne.symm h]

/-- `‖∑_a c_a v_a‖² = ∑_a |c_a|²` for an orthonormal family. -/
lemma norm_sq_sum_orth {ι : Type*} [DecidableEq ι] {N : ℕ} (s : Finset ι) (v : ι → State N)
    (hv : ∀ a ∈ s, ∀ b ∈ s, ⟪v a, v b⟫_ℂ = if a = b then 1 else 0) (c : ι → ℂ) :
    ‖∑ a ∈ s, c a • v a‖ ^ 2 = ∑ a ∈ s, ‖c a‖ ^ 2 := by
  have h : ⟪∑ a ∈ s, c a • v a, ∑ a ∈ s, c a • v a⟫_ℂ = ((∑ a ∈ s, ‖c a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, hv a ha a ha, ite_eq_left rfl, mul_one,
        Complex.conj_mul']
    · intro b hb hba
      rw [inner_smul_left, inner_smul_right, hv a ha b hb, ite_eq_right (Ne.symm hba)]
      simp
    · intro h
      exact absurd ha h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
  exact Complex.ofReal_re _

/-- The outer product `|v⟩⟨w|`. -/
def outer {N : ℕ} (v w : State N) : Op N :=
  Matrix.of fun x y => v x * star (w y)

lemma ketbra_eq_outer {N : ℕ} (v : State N) : DENSITY.ketbra v = outer v v :=
  rfl

lemma outer_sum {ι : Type*} (s : Finset ι) {N : ℕ} (c : ι → ℂ) (v : ι → State N) :
    outer (∑ a ∈ s, c a • v a) (∑ b ∈ s, c b • v b) =
      ∑ a ∈ s, ∑ b ∈ s, (c a * star (c b)) • outer (v a) (v b) := by
  ext x y
  simp only [outer, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma trA_sum {ι : Type*} (s : Finset ι) (f : ι → Op (m + n)) :
    DENSITY.trA (∑ i ∈ s, f i) = ∑ i ∈ s, DENSITY.trA (f i) := by
  simpa only [DENSITY.trAₗ_apply] using map_sum (DENSITY.trAₗ (m := m) (n := n)) f s

lemma trA_smul (k : ℂ) (M : Op (m + n)) : DENSITY.trA (k • M) = k • DENSITY.trA M := by
  simpa only [DENSITY.trAₗ_apply] using map_smul (DENSITY.trAₗ (m := m) (n := n)) k M

lemma trB_sum {ι : Type*} (s : Finset ι) (f : ι → Op (m + n)) :
    DENSITY.trB (∑ i ∈ s, f i) = ∑ i ∈ s, DENSITY.trB (f i) := by
  simpa only [DENSITY.trBₗ_apply] using map_sum (DENSITY.trBₗ (m := m) (n := n)) f s

lemma trB_smul (k : ℂ) (M : Op (m + n)) : DENSITY.trB (k • M) = k • DENSITY.trB M := by
  simpa only [DENSITY.trBₗ_apply] using map_smul (DENSITY.trBₗ (m := m) (n := n)) k M

lemma trA_outer (x y : State m) (v w : State n) :
    DENSITY.trA (outer (tensor x v) (tensor y w)) = ⟪y, x⟫_ℂ • outer v w := by
  ext i j
  rw [DENSITY.trA_apply, Matrix.smul_apply, inner_eq_sum, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [outer, of_apply, QPE.tensor_apply_append, star_mul']
  ring

lemma trB_outer (v w : State m) (x y : State n) :
    DENSITY.trB (outer (tensor v x) (tensor w y)) = ⟪y, x⟫_ℂ • outer v w := by
  ext i j
  rw [DENSITY.trB_apply, Matrix.smul_apply, inner_eq_sum, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [outer, of_apply, QPE.tensor_apply_append, star_mul']
  ring

end Registers

/-! ## The marked state -/

section Marked

variable {q s m : ℕ} {H : Op q} {u : OrthonormalBasis (Qubits q) ℂ (State q)} {E : Qubits q → ℝ}
  {φ : Qubits q → State s} {r : Qubits q → Qubits m}

/-- The orthonormal vectors `|r_a⟩|a⟩|φ_a⟩`. -/
def mvec (u : OrthonormalBasis (Qubits q) ℂ (State q)) (φ : Qubits q → State s)
    (r : Qubits q → Qubits m) (a : Qubits q) : State (m + (q + s)) :=
  tensor (ket (r a)) (tensor (u a) (φ a))

lemma inner_mvec (hφ : Orthonormal ℂ φ) (a b : Qubits q) :
    ⟪mvec u φ r a, mvec u φ r b⟫_ℂ = if a = b then 1 else 0 := by
  rw [mvec, mvec, inner_tensor, inner_tensor, inner_u, orthonormal_iff_ite.1 hφ]
  split_ifs with h
  · subst h; rw [inner_ket_ket, ite_eq_left rfl]; ring
  · ring

/-- The coefficient `√(e^{−βE_a}/Z(β))` of PW09 (3). -/
def mcoef (H : Op q) (E : Qubits q → ℝ) (β : ℝ) (a : Qubits q) : ℂ :=
  ((Real.sqrt (Real.exp (-(β * E a)) / partZ H β) : ℝ) : ℂ)

lemma marked_eq : marked m H u E φ r β = ∑ a, mcoef H E β a • mvec u φ r a :=
  rfl

lemma norm_mcoef_sq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) (a : Qubits q) :
    ‖mcoef H E β a‖ ^ 2 = Real.exp (-(β * E a)) / partZ H β := by
  rw [mcoef, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt]
  exact div_nonneg (Real.exp_pos _).le (partZ_pos hE β).le

lemma sum_norm_mcoef_sq (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (β : ℝ) :
    ∑ a, ‖mcoef H E β a‖ ^ 2 = 1 := by
  simp only [norm_mcoef_sq hE]
  rw [← Finset.sum_div, ← partZ_eq hE, div_self (partZ_pos hE β).ne']

lemma norm_marked (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) (hφ : Orthonormal ℂ φ) (β : ℝ) :
    ‖marked m H u E φ r β‖ = 1 := by
  have h : ‖marked m H u E φ r β‖ ^ 2 = 1 := by
    rw [marked_eq, norm_sq_sum_orth _ _ (fun a _ b _ => inner_mvec hφ a b),
      sum_norm_mcoef_sq hE]
  have h0 := norm_nonneg (marked m H u E φ r β)
  nlinarith

lemma mcoef_mul_star (a : Qubits q) (β : ℝ) (hE : ∀ a, act H (u a) = (E a : ℂ) • u a) :
    mcoef H E β a * star (mcoef H E β a) = ((Real.exp (-(β * E a)) / partZ H β : ℝ) : ℂ) := by
  rw [mcoef, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (Real.exp_pos _).le (partZ_pos hE β).le)]

theorem marked_spec : Marked := by
  intro q s m H u E Emax φ r β hS hφ _
  have hE := hS.1
  refine ⟨norm_marked hE hφ β, ?_⟩
  rw [ketbra_eq_outer, marked_eq, outer_sum, trA_sum, trB_sum, gibbs_eq hE]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [trA_sum, trB_sum, Finset.sum_eq_single a]
  · rw [trA_smul, trB_smul, mvec, trA_outer, trB_smul, trB_outer, inner_ket_ket, ite_eq_left rfl,
      orthonormal_iff_ite.1 hφ, ite_eq_left rfl, mcoef_mul_star a β hE, ← ketbra_eq_outer]
    simp
  · intro b _ hba
    rw [trA_smul, trB_smul, mvec, mvec, trA_outer, trB_smul, trB_outer,
      orthonormal_iff_ite.1 hφ, ite_eq_right hba]
    simp
  · simp

end Marked

end

end QCertBench.PWGIBBS
