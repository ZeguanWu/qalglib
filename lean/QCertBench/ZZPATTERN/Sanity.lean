import QCertBench.ZZPATTERN.Statement
import QCertBench.JORDANWIGNER.Rot

/-!
# ZZPATTERN: sanity checks

Not part of the proof. They check the definitions against LQRSS22 SM §I and Fig. S1:

* **The drawings.** Fig. S1(a) has 13 lattice edges (rows `1` and `3`, the edge `(2,2)–(3,2)` and the
  columns `2`, `3`); Fig. S1(b) has 40 (rows `1, 3, 5`: 6 each; rows `2, 4`: 3 each; columns `2–5`:
  4 each). The star `(2,2)` of Fig. S1(a) has the neighbours `(2,1), (3,2), (2,3)`; the star `(3,3)` of
  Fig. S1(b) has `(2,3), (4,3), (3,2), (3,4)`; the sites `(4,1)` and `(4,3)` are not adjacent.
* **The gate clusters**: inputs and outputs as (S14) and (S23) number them.
* **Adaptivity**: only the central direction depends on a parameter, and the adaptive angles (S15),
  (S24) read only first-round outcomes, so the central basis is known before the central qubit is
  measured.
* **Main text p. 2**: "in the absence of the central measurement (star), the measurement pattern
  swaps information on qubits 1 and 2": with `φ̄ = 0` (a `σ_x` measurement) `U_g = U_swap`.
* **Signs**: `P_φ̄ = ±1`; on the all-zero branch the angles are `φ̄ = −θ` and `U_g = R_zz(θ) U_swap`.
* **The claims are not empty**: the realized operators are unitary, so `Realizes` asks for a nonzero
  output on every nonzero input.
-/

namespace QCertBench.ZZPATTERN.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.CLUSTERGATES QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.ZZPATTERN

noncomputable section

/-! ## The drawings (Fig. S1) -/

theorem edges₂ : (latticePairs sites₂).card = 13 := by
  decide +kernel

theorem edges₃ : (latticePairs sites₃).card = 40 := by
  decide +kernel

theorem star₂_neighbours (a : sites₂) :
    (clusterGraph sites₂).Adj center₂ a ↔ a = q2 2 1 ∨ a = q2 3 2 ∨ a = q2 2 3 := by
  revert a
  decide +kernel

theorem star₃_neighbours (a : sites₃) :
    (clusterGraph sites₃).Adj center₃ a ↔ a = q3 2 3 ∨ a = q3 4 3 ∨ a = q3 3 2 ∨ a = q3 3 4 := by
  revert a
  decide +kernel

theorem not_adj_41_43 : ¬ (clusterGraph sites₂).Adj (q2 4 1) (q2 4 3) := by
  decide +kernel

/-! ## The gate clusters -/

theorem g₂_inp_out :
    g₂.inp 0 = q2 1 1 ∧ g₂.inp 1 = q2 1 3 ∧ g₂.out 0 = q2 5 1 ∧ g₂.out 1 = q2 5 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem g₃_inp_out :
    g₃.inp 0 = q3 1 1 ∧ g₃.inp 1 = q3 1 3 ∧ g₃.inp 2 = q3 1 5 ∧
      g₃.out 0 = q3 7 1 ∧ g₃.out 1 = q3 7 3 ∧ g₃.out 2 = q3 7 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem round1₂_sub : round1₂ ⊆ g₂.CM := by
  decide +kernel

/-! ## Adaptivity -/

theorem dir₂_off_center (φ : ℝ) (a : sites₂) (h : a ≠ center₂) : dir₂ φ a = xDir := by
  simp [dir₂, h]

theorem dir₃_off_center (φ : ℝ) (a : sites₃) (h : a ≠ center₃) : dir₃ φ a = xDir := by
  simp [dir₃, h]

theorem angle₂_first_round (θ : ℝ) (s s' : sites₂ → Fin 2) (h : ∀ a ∈ round1₂, s a = s' a) :
    angle₂ θ s = angle₂ θ s' := by
  have h1 := h (q2 2 1) (by decide)
  have h2 := h (q2 2 3) (by decide)
  have h3 := h (q2 3 2) (by decide)
  simp only [angle₂, h1, h2, h3]

theorem angle₃_first_round (θ : ℝ) (s s' : sites₃ → Fin 2) (h : ∀ a ∈ round1₃, s a = s' a) :
    angle₃ θ s = angle₃ θ s' := by
  have h1 := h (q3 2 1) (by decide +kernel)
  have h2 := h (q3 2 3) (by decide +kernel)
  have h3 := h (q3 2 5) (by decide +kernel)
  have h4 := h (q3 4 1) (by decide +kernel)
  have h5 := h (q3 4 5) (by decide +kernel)
  have h6 := h (q3 5 2) (by decide +kernel)
  have h7 := h (q3 5 4) (by decide +kernel)
  simp only [angle₃, h1, h2, h3, h4, h5, h6, h7]

/-! ## Signs, the swap without the star, the all-zero branch -/

lemma neg_one_pow_fin2 (k : Fin 2) : (-1 : ℝ) ^ (k : ℕ) = 1 ∨ (-1 : ℝ) ^ (k : ℕ) = -1 := by
  fin_cases k <;> simp

theorem pSign₂_cases (s : sites₂ → Fin 2) : pSign₂ s = 1 ∨ pSign₂ s = -1 :=
  neg_one_pow_fin2 _

theorem pSign₃_cases (s : sites₃ → Fin 2) : pSign₃ s = 1 ∨ pSign₃ s = -1 :=
  neg_one_pow_fin2 _

/-- Main text p. 2: without the star's rotation (`φ̄ = 0`, a `σ_x` measurement), `U_g` is the swap. -/
theorem gate₂_zero (s : sites₂ → Fin 2) : gate₂ 0 s = swapMat := by
  rw [gate₂, mul_zero, neg_zero, rzz, pauliRot_zero, Matrix.one_mul]

theorem gate₃_zero (s : sites₃ → Fin 2) : gate₃ 0 s = swap13 := by
  rw [gate₃, mul_zero, neg_zero, rzzz, pauliRot_zero, Matrix.one_mul]

theorem xyDir_zero_is_x : xyDir 0 = xDir := by
  ext i
  fin_cases i <;> simp [xyDir, xDir]

theorem angle₂_zero (θ : ℝ) : angle₂ θ (fun _ => 0) = -θ := by
  simp [angle₂]

theorem angle₃_zero (θ : ℝ) : angle₃ θ (fun _ => 0) = -θ := by
  simp [angle₃]

theorem gate₂_angle_zero (θ : ℝ) : gate₂ (angle₂ θ (fun _ => 0)) (fun _ => 0) = rzz θ * swapMat := by
  rw [angle₂_zero, gate₂]
  simp [pSign₂]

theorem gate₃_angle_zero (θ : ℝ) :
    gate₃ (angle₃ θ (fun _ => 0)) (fun _ => 0) = rzzz θ * swap13 := by
  rw [angle₃_zero, gate₃]
  simp [pSign₃]

/-! ## The realized operators are unitary -/

lemma swapMat_mem : swapMat ∈ unitaryGroup (Qubits 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, swapMat_conjTranspose, swapMat_mul_self]

/-- The bit reversal of three bits, which `swap13` applies. -/
def rev3 (y : Qubits 3) : Qubits 3 :=
  ![y 2, y 1, y 0]

lemma rev3_rev3 (y : Qubits 3) : rev3 (rev3 y) = y := by
  funext i
  fin_cases i <;> rfl

lemma swap13_apply (x y : Qubits 3) : swap13 x y = if x = rev3 y then 1 else 0 :=
  rfl

lemma swap13_mul_self : swap13 * swap13 = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (rev3 y)]
  · rw [swap13_apply, swap13_apply, rev3_rev3, Matrix.one_apply]
    simp
  · intro b _ hb
    rw [swap13_apply b y]
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma swap13_conjTranspose : swap13ᴴ = swap13 := by
  ext x y
  rw [Matrix.conjTranspose_apply, swap13_apply, swap13_apply]
  by_cases h : x = rev3 y
  · subst h
    simp [rev3_rev3]
  · have h' : ¬ y = rev3 x := fun h' => h (by rw [h', rev3_rev3])
    simp [h, h']

lemma swap13_mem : swap13 ∈ unitaryGroup (Qubits 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, swap13_conjTranspose, swap13_mul_self]

theorem gate₂_mem (φ : ℝ) (s : sites₂ → Fin 2) : gate₂ φ s ∈ unitaryGroup (Qubits 2) ℂ :=
  Submonoid.mul_mem _ (pauliRot_mem _ _) swapMat_mem

theorem gate₃_mem (φ : ℝ) (s : sites₃ → Fin 2) : gate₃ φ s ∈ unitaryGroup (Qubits 3) ℂ :=
  Submonoid.mul_mem _ (pauliRot_mem _ _) swap13_mem

end

end QCertBench.ZZPATTERN.Sanity
