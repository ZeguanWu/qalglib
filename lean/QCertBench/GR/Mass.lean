import QCertBench.GR.Statement
import QCertBench.CROT.Main
import QCertBench.DENSITY.Basic
import QCertBench.AA.PhaseFromBit

/-!
# GR: the masses, the angle and the exact recursion

Proofs of `MassLaw`, `DensityDiscretization`, `AngleIdentity` and `ExactRecursion`: the local steps
behind Grover–Rudolph (2)–(4), (6). A region is the union of its two halves (`mass_add`); downward
induction on the level gives the dyadic intervals and the integrals; `sqrt_split` is the identity
`√(p_i^(m)) cos θ_i = √α_i`, `√(p_i^(m)) sin θ_i = √β_i`, with every angle allowed where the mass is
`0`.
-/

namespace QCertBench.GR

open QCertBench.CIRCUIT QCertBench.FIXEDPOINT QCertBench.Query QCertBench.CROT Matrix

noncomputable section

variable {n m : ℕ}

/-! ## Labels and sums -/

lemma sum_qubits_one {M : Type*} [AddCommMonoid M] (f : Qubits 1 → M) :
    ∑ x, f x = f ![0] + f ![1] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
  congr 2 <;> (funext j; fin_cases j; rfl)

lemma sum_succ {M : Type*} [AddCommMonoid M] (f : Qubits (m + 1) → M) :
    ∑ x, f x = ∑ i : Qubits m, (f (push i 0) + f (push i 1)) := by
  rw [DENSITY.sum_qubits_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_qubits_one]
  rfl

lemma push_addr_target (x : Qubits (m + 1)) : push (addr x) (target x) = x := by
  rw [push, ← AA.target_eq]
  exact DENSITY.append_split x

lemma addr_push (i : Qubits m) (b : Fin 2) : addr (push i b) = i :=
  AA.addr_append i b

lemma target_push (i : Qubits m) (b : Fin 2) : target (push i b) = b :=
  AA.target_append i b

lemma push_apply_lt (i : Qubits m) (b : Fin 2) (j : ℕ) (h : j < m) :
    push i b ⟨j, by omega⟩ = i ⟨j, h⟩ :=
  Fin.append_left i ![b] ⟨j, h⟩

lemma push_apply_last (i : Qubits m) (b : Fin 2) : push i b ⟨m, by omega⟩ = b :=
  Fin.append_right i ![b] 0

lemma toNat_push (i : Qubits m) (b : Fin 2) : toNat (push i b) = 2 * toNat i + (b : ℕ) := by
  rw [push, toNat_append]
  simp [CIRCUIT.toNat, mul_comm]

/-! ## Regions -/

lemma inRegion_push_iff (hm : m < n) (i : Qubits m) (b : Fin 2) (x : Qubits n) :
    InRegion (push i b) x ↔ InRegion i x ∧ x ⟨m, hm⟩ = b := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [h j (by omega), push_apply_lt i b j hj]
    · rw [h ⟨m, hm⟩ (by simp), push_apply_last i b]
  · rintro ⟨h, hb⟩ j hj
    by_cases hjm : (j : ℕ) < m
    · rw [h j hjm]
      exact (push_apply_lt i b j hjm).symm
    · have e : j = ⟨m, hm⟩ := Fin.ext (by simp; omega)
      subst e
      rw [hb]
      exact (push_apply_last i b).symm

/-- A region is the union of its halves: `α_i + β_i = p_i^(m)`. -/
lemma mass_add (p : Qubits n → ℝ) (hm : m < n) (i : Qubits m) :
    mass p (push i 0) + mass p (push i 1) = mass p i := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [inRegion_push_iff hm]
  by_cases h : InRegion i x
  · have hb : x ⟨m, hm⟩ = 0 ∨ x ⟨m, hm⟩ = 1 := by omega
    rcases hb with hb | hb <;> simp [h, hb]
  · simp [h]

lemma mass_nonneg {p : Qubits n → ℝ} (hp : ∀ x, 0 ≤ p x) (i : Qubits m) : 0 ≤ mass p i := by
  classical
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs
  · exact hp x
  · exact le_rfl

lemma inRegion_top (i x : Qubits n) : InRegion i x ↔ x = i :=
  ⟨fun h => funext fun j => h j j.isLt, fun h j _ => by rw [h]⟩

lemma mass_top (p : Qubits n → ℝ) (i : Qubits n) : mass p i = p i := by
  classical
  unfold mass
  simp only [inRegion_top]
  simp

lemma mass_empty (p : Qubits n → ℝ) (i : Qubits 0) : mass p i = ∑ x, p x := by
  classical
  have h : ∀ x : Qubits n, InRegion i x := fun _ _ hj => (Nat.not_lt_zero _ hj).elim
  simp [mass, h]

lemma sum_mass {p : Qubits n → ℝ} (h1 : ∑ x, p x = 1) :
    ∀ m, m ≤ n → ∑ i : Qubits m, mass p i = 1
  | 0, _ => by
    rw [Fintype.sum_unique, mass_empty, h1]
  | m + 1, hm => by
    rw [sum_succ]
    simp only [mass_add p (Nat.lt_of_succ_le hm)]
    exact sum_mass h1 m (Nat.le_of_succ_le hm)

/-! ## Dyadic intervals -/

lemma ite_split (a l c r : ℕ) (h1 : l ≤ c) (h2 : c ≤ r) (v : ℝ) :
    (if l ≤ a ∧ a < c then v else 0) + (if c ≤ a ∧ a < r then v else 0) =
      if l ≤ a ∧ a < r then v else 0 := by
  split_ifs <;> first | omega | simp

lemma mass_dyadic_aux (p : Qubits n → ℝ) :
    ∀ (k m : ℕ), m + k = n → ∀ i : Qubits m, mass p i =
      ∑ x, if toNat i * 2 ^ k ≤ toNat x ∧ toNat x < (toNat i + 1) * 2 ^ k then p x else 0
  | 0, m, h, i => by
    obtain rfl : m = n := by omega
    rw [mass_top]
    simp only [pow_zero, mul_one, Nat.lt_succ_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      rw [ite_eq_right]
      intro hc
      exact (hx (toNat_injective (le_antisymm hc.2 hc.1))).elim
    · simp
  | k + 1, m, h, i => by
    have hm : m < n := by omega
    rw [← mass_add p hm, mass_dyadic_aux p k (m + 1) (by omega) (push i 0),
      mass_dyadic_aux p k (m + 1) (by omega) (push i 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [toNat_push]
    have e0 : (2 * toNat i + ((0 : Fin 2) : ℕ)) * 2 ^ k = toNat i * 2 ^ (k + 1) := by
      simp [pow_succ]; ring
    have e1 : (2 * toNat i + ((0 : Fin 2) : ℕ) + 1) * 2 ^ k =
        (2 * toNat i + ((1 : Fin 2) : ℕ)) * 2 ^ k := by simp
    have e2 : (2 * toNat i + ((1 : Fin 2) : ℕ) + 1) * 2 ^ k = (toNat i + 1) * 2 ^ (k + 1) := by
      simp [pow_succ]; ring
    rw [e0, e1, e2]
    refine ite_split _ _ _ _ ?_ ?_ _ <;> simp [pow_succ] <;> nlinarith [Nat.two_pow_pos k]

/-- **Claim `MassLaw`**. -/
theorem mass_law : MassLaw := by
  intro n p hp
  refine ⟨fun i => by rw [mass_empty, hp.2], fun m i => mass_nonneg hp.1 i,
    fun m hm i => mass_add p hm i, sum_mass hp.2, mass_top p, fun m hm i => ?_,
    fun m i b => toNat_push i b⟩
  exact mass_dyadic_aux p (n - m) m (by omega) i

/-! ## The discretization of a density -/

section Density

variable {a b : ℝ}

lemma regionPt_double (a b : ℝ) (m k : ℕ) : regionPt a b (m + 1) (2 * k) = regionPt a b m k := by
  unfold regionPt
  push_cast
  field_simp
  ring

lemma regionPt_mid (a b : ℝ) (m k : ℕ) :
    regionPt a b (m + 1) (2 * k + 1) = (regionPt a b m k + regionPt a b m (k + 1)) / 2 := by
  unfold regionPt
  push_cast
  field_simp
  ring

lemma regionPt_mem (hab : a < b) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    regionPt a b m k ∈ Set.Icc a b := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ m := by positivity
  have h1 : (k : ℝ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hk
  unfold regionPt
  constructor <;> nlinarith [sub_pos.2 hab]

lemma regionPt_mono (hab : a < b) (m k : ℕ) : regionPt a b m k ≤ regionPt a b m (k + 1) := by
  unfold regionPt
  have : (k : ℝ) / 2 ^ m ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ m := by
    push_cast
    gcongr
    linarith
  nlinarith [sub_pos.2 hab]

lemma integrable_sub {ρ : ℝ → ℝ} (hab : a < b)
    (hρ : IntervalIntegrable ρ MeasureTheory.volume a b) {c d : ℝ} (hc : c ∈ Set.Icc a b)
    (hd : d ∈ Set.Icc a b) : IntervalIntegrable ρ MeasureTheory.volume c d :=
  hρ.mono_set (by
    rw [Set.uIcc_of_le hab.le]
    exact Set.uIcc_subset_Icc hc hd)

lemma mass_density_aux {ρ : ℝ → ℝ} (hab : a < b)
    (hρ : IntervalIntegrable ρ MeasureTheory.volume a b) :
    ∀ (k m : ℕ), m + k = n → ∀ i : Qubits m, mass (densityDist ρ a b n) i =
      ∫ t in regionPt a b m (toNat i)..regionPt a b m (toNat i + 1), ρ t
  | 0, m, h, i => by
    obtain rfl : m = n := by omega
    rw [mass_top]
    rfl
  | k + 1, m, h, i => by
    have hm : m < n := by omega
    have hi : toNat i + 1 ≤ 2 ^ m := CIRCUIT.toNat_lt i
    have hle : ∀ j, j ≤ 2 ^ (m + 1) → regionPt a b (m + 1) j ∈ Set.Icc a b :=
      fun j hj => regionPt_mem hab hj
    rw [← mass_add _ hm, mass_density_aux hab hρ k (m + 1) (by omega) (push i 0),
      mass_density_aux hab hρ k (m + 1) (by omega) (push i 1)]
    simp only [toNat_push, Fin.val_zero, Fin.val_one, add_zero]
    rw [regionPt_double, show 2 * toNat i + 1 + 1 = 2 * (toNat i + 1) by ring, regionPt_double,
      intervalIntegral.integral_add_adjacent_intervals]
    · exact integrable_sub hab hρ (regionPt_mem hab (by omega))
        (hle _ (by rw [pow_succ]; omega))
    · exact integrable_sub hab hρ (hle _ (by rw [pow_succ]; omega)) (regionPt_mem hab hi)

/-- **Claim `DensityDiscretization`**. -/
theorem density_discretization : DensityDiscretization := by
  intro ρ a b hab hρ hpos hone n
  have hmass : ∀ m, m ≤ n → ∀ i : Qubits m, mass (densityDist ρ a b n) i =
      ∫ t in regionPt a b m (toNat i)..regionPt a b m (toNat i + 1), ρ t :=
    fun m hm i => mass_density_aux hab hρ (n - m) m (by omega) i
  refine ⟨⟨fun x => ?_, ?_⟩, hmass, fun m hm i => ?_⟩
  · have hx : toNat x + 1 ≤ 2 ^ n := CIRCUIT.toNat_lt x
    refine intervalIntegral.integral_nonneg (regionPt_mono hab n _) fun t ht => hpos t ?_
    have h1 := regionPt_mem hab (m := n) (k := toNat x) (by omega)
    have h2 := regionPt_mem hab hx
    exact ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩
  · have h0 := hmass 0 (Nat.zero_le n) (0 : Qubits 0)
    rw [mass_empty] at h0
    rw [h0, show toNat (0 : Qubits 0) = 0 by simp [CIRCUIT.toNat]]
    simpa [regionPt] using hone
  · rw [condProb, hmass (m + 1) hm, hmass m hm.le]
    simp only [toNat_push, Fin.val_zero, add_zero]
    rw [regionPt_double, regionPt_mid]

end Density

/-! ## The angle -/

section Angle

variable {p : Qubits n → ℝ}

lemma mass_children_zero (hp : IsDist p) (hm : m < n) {i : Qubits m} (h : mass p i = 0) (b : Fin 2) :
    mass p (push i b) = 0 := by
  have hadd := mass_add p hm i
  have h0 := mass_nonneg hp.1 (push i 0)
  have h1 := mass_nonneg hp.1 (push i 1)
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> linarith

lemma angle_identity_pos (hp : IsDist p) (hm : m < n) {i : Qubits m} (h : mass p i ≠ 0) :
    0 ≤ condProb p i ∧ condProb p i ≤ 1 ∧ 0 ≤ grAngle p i ∧ grAngle p i ≤ Real.pi / 2 ∧
      Real.cos (grAngle p i) = Real.sqrt (condProb p i) ∧
      Real.sin (grAngle p i) = Real.sqrt (1 - condProb p i) ∧
      Real.sqrt (mass p i) * Real.cos (grAngle p i) = Real.sqrt (mass p (push i 0)) ∧
      Real.sqrt (mass p i) * Real.sin (grAngle p i) = Real.sqrt (mass p (push i 1)) := by
  have hadd := mass_add p hm i
  have h0 := mass_nonneg hp.1 (push i 0)
  have h1 := mass_nonneg hp.1 (push i 1)
  have hM : 0 < mass p i := lt_of_le_of_ne (mass_nonneg hp.1 i) (Ne.symm h)
  have hf0 : 0 ≤ condProb p i := div_nonneg h0 hM.le
  have hf1 : condProb p i ≤ 1 := by
    rw [condProb, div_le_one hM]
    linarith
  have hs0 := Real.sqrt_nonneg (condProb p i)
  have hs1 : Real.sqrt (condProb p i) ≤ 1 := Real.sqrt_le_one.2 hf1
  have hcos : Real.cos (grAngle p i) = Real.sqrt (condProb p i) :=
    Real.cos_arccos (by linarith) hs1
  have hsin : Real.sin (grAngle p i) = Real.sqrt (1 - condProb p i) := by
    rw [grAngle, Real.sin_arccos, Real.sq_sqrt hf0]
  refine ⟨hf0, hf1, Real.arccos_nonneg _, Real.arccos_le_pi_div_two.2 hs0, hcos, hsin, ?_, ?_⟩
  · rw [hcos, ← Real.sqrt_mul hM.le, condProb, mul_div_cancel₀ _ h]
  · rw [hsin, ← Real.sqrt_mul hM.le]
    congr 1
    rw [condProb]
    field_simp
    linarith

/-- **Claim `AngleIdentity`**. -/
theorem angle_identity : AngleIdentity := by
  intro n p hp m hm i
  refine ⟨fun h => angle_identity_pos hp hm h, fun h t => ?_⟩
  rw [h, mass_children_zero hp hm h, mass_children_zero hp hm h]
  simp

lemma rotAmp_zero (t : ℝ) : rotAmp t 0 = Real.cos t :=
  rfl

lemma rotAmp_one (t : ℝ) : rotAmp t 1 = Real.sin t :=
  rfl

/-- The amplitude splits as in Grover–Rudolph (3), for every family of angles that is `θ_i` on the
regions with mass. -/
lemma sqrt_split (hp : IsDist p) {θ : ∀ m, Qubits m → ℝ} (hθ : IsGRAngle p θ) (hm : m < n)
    (i : Qubits m) (b : Fin 2) :
    Real.sqrt (mass p i) * rotAmp (θ m i) b = Real.sqrt (mass p (push i b)) := by
  by_cases h : mass p i = 0
  · rw [h, mass_children_zero hp hm h]
    simp
  · obtain ⟨-, -, -, -, -, -, h0, h1⟩ := angle_identity_pos hp hm h
    rw [hθ m hm i h]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl
    · rw [rotAmp_zero, h0]
    · rw [rotAmp_one, h1]

/-- The amplitudes of a family of angles that is `θ_i` on the regions with mass are `√(p_i^(m))`. -/
lemma treeAmp_eq (hp : IsDist p) {θ : ∀ m, Qubits m → ℝ} (hθ : IsGRAngle p θ) :
    ∀ m, m ≤ n → ∀ x : Qubits m, treeAmp θ m x = Real.sqrt (mass p x)
  | 0, _, x => by
    rw [mass_empty, hp.2]
    simp [treeAmp]
  | m + 1, hm, x => by
    rw [treeAmp, treeAmp_eq hp hθ m (Nat.le_of_succ_le hm), sqrt_split hp hθ (Nat.lt_of_succ_le hm),
      push_addr_target]

lemma treeState_eq (hp : IsDist p) {θ : ∀ m, Qubits m → ℝ} (hθ : IsGRAngle p θ) {m : ℕ}
    (hm : m ≤ n) : treeState θ m = psi p m := by
  unfold treeState psi
  simp only [treeAmp_eq hp hθ m hm]

lemma psi_top (p : Qubits n → ℝ) : psi p n = grState p := by
  unfold psi grState
  simp only [mass_top]

lemma psi_zero (hp : IsDist p) : psi p 0 = ket 0 := by
  rw [psi, Fintype.sum_unique, mass_empty, hp.2, Real.sqrt_one]
  simp only [Complex.ofReal_one, one_smul]
  congr 1
  exact Subsingleton.elim _ _

lemma rotState_eq (t : ℝ) (i : Qubits m) :
    tensor (ket i) (rotState t) =
      (Real.cos t : ℂ) • ket (push i 0) + (Real.sin t : ℂ) • ket (push i 1) := by
  rw [rotState, KICKBACK.tensor_add_right, tensor_smul_right, tensor_smul_right, tensor_ket, tensor_ket]
  rfl

/-- `∑_i a_i |i⟩ ⊗ |0⟩`, mapped by the multiplexed rotation, is the state of the next level. -/
lemma act_condOp_psi (hp : IsDist p) {θ : ∀ m, Qubits m → ℝ} (hθ : IsGRAngle p θ) (hm : m < n) :
    act (KICKBACK.condOp (fun i : Qubits m => op1 (ryMat (2 * θ m i))))
        (tensor (psi p m) (ket ![0])) = psi p (m + 1) := by
  have h1 : tensor (psi p m) (ket ![0]) =
      ∑ i : Qubits m, (Real.sqrt (mass p i) : ℂ) • tensor (ket i) (ket ![0]) := by
    rw [psi]
    simp only [UNCOMPUTE.tensor_sum_left, tensor_smul_left]
  rw [h1, map_sum]
  conv_rhs => rw [psi, sum_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, (multiplexed_rotation m (θ m)).2 i, rotState_eq, ← sqrt_split hp hθ hm i 0,
    ← sqrt_split hp hθ hm i 1, smul_add, rotAmp_zero, rotAmp_one, smul_smul, smul_smul]
  push_cast
  rfl

/-- **Claim `ExactRecursion`**. -/
theorem exact_recursion : ExactRecursion := by
  intro n p hp
  refine ⟨psi_zero hp, psi_top p, fun θ hθ => ⟨fun m hm => ?_, fun m hm => treeState_eq hp hθ hm⟩⟩
  exact ⟨(multiplexed_rotation m (θ m)).1, act_condOp_psi hp hθ hm⟩

end Angle

end

end QCertBench.GR
