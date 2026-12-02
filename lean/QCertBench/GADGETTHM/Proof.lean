import QCertBench.GADGETTHM.Unique

/-!
# GADGETTHM: the proof of RBB03 Theorem 1

Proof module, following RBB03 pp. 14–15, in the frame `T = U U_Σ`:

* **Eq. (88)** (`gadgetOut_ket`, `gadgetOut_ones`): the output for the input `|z⟩` is
  `2^{n/2} P_X P_{Z,z} |ψ⟩`, and for the input `∑_z |z⟩` it is `2^{n/2} P_X |ψ⟩`, with
  `|ψ⟩ = P^{(C_M)} |φ⟩`.
* **Case 1, Eqs. (89), (93)** (`caseZ`): the output for `|z⟩` obeys
  `(T σ_z^{(i)} T†)^{(C_O)} = (−1)^{z_i}`; so each slice is a multiple of `T|z⟩`.
* **Case 2, Eqs. (97)–(98)** (`caseX`): the output for `∑_z |z⟩` obeys `(T σ_x^{(i)} T†)^{(C_O)} = 1`;
  so each slice is `δ(r) T ∑_z |z⟩`.
* **The phases, Eqs. (100)–(103)** (`slice_ket`): by linearity the slices of the `∑_z |z⟩` case are the
  sums of those of the `|z⟩` cases, so every multiple equals `δ(r)` (comparing coefficients).
* **The general input** by linearity, and **Eq. (91)**: `δ ≠ 0` because `|ψ⟩ ≠ 0`, since
  `∑_z P_{Z,z} = 1` and `P_{Z,z} P_X P_{Z,z} = 2^{−n} P_{Z,z}`.
-/

namespace QCertBench.GADGETTHM

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.CLUSTER

noncomputable section

lemma pauliZMat_mul_self' : pauliZMat * pauliZMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliXMat_mul_self' : pauliXMat * pauliXMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma act_conjTranspose_act {n : ℕ} {T : Op n} (hT : T ∈ unitaryGroup (Qubits n) ℂ)
    (φ : State n) : act Tᴴ (act T φ) = φ := by
  have h1 : Tᴴ * T = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hT
  rw [← act_mul_apply', h1, act_one_apply']

lemma act_ket_apply {n : ℕ} (A : Op n) (z w : Qubits n) : act A (ket z) w = A w z := by
  rw [act_apply, Finset.sum_eq_single z]
  · rw [ket_apply, ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [ket_apply, ite_eq_right hy, mul_zero]
  · simp

section Proof

variable {d n : ℕ} {C : Finset (Site d)} (g : GateCluster C n) (U : Op n)
  (r : C → EuclideanSpace ℝ (Fin 3)) (s : C → Fin 2) (lx lz : Fin n → Fin 2)

/-- `|ψ⟩ = P^{(C_M)}_{{s}}(M) |φ⟩_C`. -/
abbrev psiM : VState C :=
  vact (measProj g.CM r s) (clusterState C)

/-- `P^{(C_I)}_{{s}}(X)`. -/
abbrev PX : VOp C :=
  measProj g.CI (fun _ => xDir) s

/-- The gate with its byproduct, `T = U U_Σ`. -/
abbrev Tg : Op n :=
  U * byproduct g s lx lz

/-! ## Eq. (88) -/

lemma gadgetOut_ket (z : Qubits n) :
    gadgetOut C g r s (ket z) =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ n • vact (PX g s * g.zProj z) (psiM g r s) := by
  rw [gadgetOut, GateCluster.readIn_ket, map_smul]
  congr 1
  have hE : Commute (g.zProj z) (entangler C) :=
    g.commute_zProj z fun _ _ h => by rw [GateCluster.entangler_eq_of_ne_zero h]
  have hM : Commute (g.zProj z) (measProj g.CM r s) :=
    g.commute_zProj z fun _ _ h => g.inpLab_eq_of_measProj_CM_ne_zero r s h
  have hprod : PX g s * measProj g.CM r s * entangler C * g.zProj z =
      (PX g s * g.zProj z) * (measProj g.CM r s * entangler C) := by
    calc PX g s * measProj g.CM r s * entangler C * g.zProj z
        = PX g s * measProj g.CM r s * (entangler C * g.zProj z) := by rw [mul_assoc]
      _ = PX g s * measProj g.CM r s * (g.zProj z * entangler C) := by rw [hE.eq]
      _ = PX g s * (measProj g.CM r s * g.zProj z) * entangler C := by simp only [mul_assoc]
      _ = PX g s * (g.zProj z * measProj g.CM r s) * entangler C := by rw [hM.eq]
      _ = (PX g s * g.zProj z) * (measProj g.CM r s * entangler C) := by simp only [mul_assoc]
  rw [← vact_mul_apply, hprod, vact_mul_apply (PX g s * g.zProj z) (measProj g.CM r s * entangler C),
    vact_mul_apply (measProj g.CM r s) (entangler C)]
  show _ = vact (PX g s * g.zProj z) (vact (measProj g.CM r s) (clusterState C))
  rw [← entangler_plus]

lemma gadgetOut_ones :
    gadgetOut C g r s GateCluster.ones =
      ((Real.sqrt 2 : ℝ) : ℂ) ^ n • vact (PX g s) (psiM g r s) := by
  rw [gadgetOut, GateCluster.readIn_ones, map_smul, vact_mul_apply, vact_mul_apply, entangler_plus]

lemma gadgetOut_sum (ψ : State n) :
    gadgetOut C g r s ψ = ∑ z, ψ z • gadgetOut C g r s (ket z) := by
  simp only [gadgetOut]
  rw [GateCluster.readIn_eq_sum, map_sum]
  simp only [map_smul]

/-! ## From the eigenvalue equations (82) -/

lemma place_Z_psi (i : Fin n)
    (hz : vact (corrZ g U i) (psiM g r s) = (-1 : ℂ) ^ (lz i : ℕ) • psiM g r s) :
    vact (place g.out (U * onSite i pauliZMat * Uᴴ)) (psiM g r s) =
      (-1 : ℂ) ^ (lz i : ℕ) • vact (onSite (g.inp i) pauliZMat) (psiM g r s) := by
  have h := congrArg (vact (onSite (g.inp i) pauliZMat)) hz
  rw [corrZ, ← vact_mul_apply, ← mul_assoc, ← onSite_mul, pauliZMat_mul_self', onSite_one, one_mul,
    map_smul] at h
  exact h

lemma place_X_psi (i : Fin n)
    (hx : vact (corrX g U i) (psiM g r s) = (-1 : ℂ) ^ (lx i : ℕ) • psiM g r s) :
    vact (place g.out (U * onSite i pauliXMat * Uᴴ)) (psiM g r s) =
      (-1 : ℂ) ^ (lx i : ℕ) • vact (onSite (g.inp i) pauliXMat) (psiM g r s) := by
  have h := congrArg (vact (onSite (g.inp i) pauliXMat)) hx
  rw [corrX, ← vact_mul_apply, ← mul_assoc, ← onSite_mul, pauliXMat_mul_self', onSite_one, one_mul,
    map_smul] at h
  exact h

lemma Tg_conj_Z (i : Fin n) :
    Tg g U s lx lz * onSite i pauliZMat * (Tg g U s lx lz)ᴴ =
      (-1 : ℂ) ^ (lz i : ℕ) • (U * onSite i pauliZMat * Uᴴ) := by
  rw [Tg, conjTranspose_mul]
  calc U * byproduct g s lx lz * onSite i pauliZMat * ((byproduct g s lx lz)ᴴ * Uᴴ)
      = U * (byproduct g s lx lz * onSite i pauliZMat * (byproduct g s lx lz)ᴴ) * Uᴴ := by
        simp only [mul_assoc]
    _ = _ := by rw [byproduct_conj_Z, Matrix.mul_smul, Matrix.smul_mul]

lemma Tg_conj_X (i : Fin n) :
    Tg g U s lx lz * onSite i pauliXMat * (Tg g U s lx lz)ᴴ =
      (-1 : ℂ) ^ ((s (g.inp i) + lx i : Fin 2) : ℕ) • (U * onSite i pauliXMat * Uᴴ) := by
  rw [Tg, conjTranspose_mul]
  calc U * byproduct g s lx lz * onSite i pauliXMat * ((byproduct g s lx lz)ᴴ * Uᴴ)
      = U * (byproduct g s lx lz * onSite i pauliXMat * (byproduct g s lx lz)ᴴ) * Uᴴ := by
        simp only [mul_assoc]
    _ = _ := by rw [byproduct_conj_X, Matrix.mul_smul, Matrix.smul_mul]

lemma commute_place_PX_zProj (A : Op n) (z : Qubits n) :
    Commute (place g.out A) (PX g s * g.zProj z) :=
  (g.commute_place_out_PX A s).mul_right
    (g.commute_zProj z fun _ _ h => g.inpLab_eq_of_place_ne_zero h).symm

/-! ## Case 1 (Eqs. (89), (93)) -/

/-- **Case 1, Eq. (89)** in the frame `T`: the output for `|z⟩` obeys
`(T σ_z^{(i)} T†)^{(C_O)} = (−1)^{z_i}`. -/
lemma caseZ (hz : ∀ i, vact (corrZ g U i) (psiM g r s) = (-1 : ℂ) ^ (lz i : ℕ) • psiM g r s)
    (z : Qubits n) (i : Fin n) :
    vact (place g.out (Tg g U s lx lz * onSite i pauliZMat * (Tg g U s lx lz)ᴴ))
        (gadgetOut C g r s (ket z)) =
      (-1 : ℂ) ^ (z i : ℕ) • gadgetOut C g r s (ket z) := by
  have key : vact (place g.out (U * onSite i pauliZMat * Uᴴ)) (vact (PX g s * g.zProj z) (psiM g r s)) =
      ((-1 : ℂ) ^ (lz i : ℕ) * (-1 : ℂ) ^ (z i : ℕ)) • vact (PX g s * g.zProj z) (psiM g r s) := by
    rw [← vact_mul_apply, (commute_place_PX_zProj g s _ z).eq, vact_mul_apply,
      place_Z_psi g U r s lz i (hz i), map_smul, ← vact_mul_apply, mul_assoc, g.zProj_mul_onSite_Z,
      Matrix.mul_smul, vact_smul, _root_.smul_apply, smul_smul]
  rw [Tg_conj_Z, place_smul, vact_smul, gadgetOut_ket, _root_.smul_apply, map_smul, key,
    smul_smul, smul_smul, smul_smul]
  congr 1
  have ha := neg_one_pow_mul_self (lz i)
  linear_combination (((-1 : ℂ) ^ (z i : ℕ)) * ((Real.sqrt 2 : ℝ) : ℂ) ^ n) * ha

/-- **Case 1, Eq. (93)**: each slice of the output for `|z⟩` is a multiple of `T|z⟩`. -/
lemma slice_ket_eq (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hz : ∀ i, vact (corrZ g U i) (psiM g r s) = (-1 : ℂ) ^ (lz i : ℕ) • psiM g r s)
    (z : Qubits n) (q : g.RestLab) :
    g.slice (gadgetOut C g r s (ket z)) q =
      (act (Tg g U s lx lz)ᴴ (g.slice (gadgetOut C g r s (ket z)) q)) z •
        act (Tg g U s lx lz) (ket z) := by
  have hT : Tg g U s lx lz ∈ unitaryGroup (Qubits n) ℂ :=
    Submonoid.mul_mem _ hU (byproduct_mem_unitaryGroup g s lx lz)
  refine eq_of_eigen_Z hT z fun i => ?_
  rw [← g.slice_place, caseZ g U r s lx lz hz z i, g.slice_smul]

/-! ## Case 2 (Eqs. (97)–(98)) -/

/-- **Case 2, Eq. (97)** in the frame `T`: the output for `∑_z |z⟩` obeys
`(T σ_x^{(i)} T†)^{(C_O)} = 1`. -/
lemma caseX (hx : ∀ i, vact (corrX g U i) (psiM g r s) = (-1 : ℂ) ^ (lx i : ℕ) • psiM g r s)
    (i : Fin n) :
    vact (place g.out (Tg g U s lx lz * onSite i pauliXMat * (Tg g U s lx lz)ᴴ))
        (gadgetOut C g r s GateCluster.ones) = gadgetOut C g r s GateCluster.ones := by
  have key : vact (place g.out (U * onSite i pauliXMat * Uᴴ)) (vact (PX g s) (psiM g r s)) =
      ((-1 : ℂ) ^ (lx i : ℕ) * (-1 : ℂ) ^ (s (g.inp i) : ℕ)) • vact (PX g s) (psiM g r s) := by
    rw [← vact_mul_apply, (g.commute_place_out_PX _ s).eq, vact_mul_apply,
      place_X_psi g U r s lx i (hx i), map_smul, ← vact_mul_apply, g.PX_mul_onSite_X, vact_smul,
      _root_.smul_apply, smul_smul]
  rw [Tg_conj_X, place_smul, vact_smul, gadgetOut_ones, _root_.smul_apply, map_smul, key,
    smul_smul, smul_smul, neg_one_pow_add]
  conv_rhs => rw [← one_smul ℂ (((Real.sqrt 2 : ℝ) : ℂ) ^ n • vact (PX g s) (psiM g r s)), smul_smul]
  congr 1
  have hA := neg_one_pow_mul_self (s (g.inp i))
  have hB := neg_one_pow_mul_self (lx i)
  linear_combination (((Real.sqrt 2 : ℝ) : ℂ) ^ n * ((-1 : ℂ) ^ (lx i : ℕ) * (-1 : ℂ) ^ (lx i : ℕ))) * hA +
    ((Real.sqrt 2 : ℝ) : ℂ) ^ n * hB

/-- **Case 2, Eq. (98)**: each slice of the output for `∑_z |z⟩` is `δ(q) T ∑_z |z⟩`. -/
lemma slice_ones_eq (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : ∀ i, vact (corrX g U i) (psiM g r s) = (-1 : ℂ) ^ (lx i : ℕ) • psiM g r s)
    (q : g.RestLab) :
    g.slice (gadgetOut C g r s GateCluster.ones) q =
      (act (Tg g U s lx lz)ᴴ (g.slice (gadgetOut C g r s GateCluster.ones) q)) 0 •
        act (Tg g U s lx lz) GateCluster.ones := by
  have hT : Tg g U s lx lz ∈ unitaryGroup (Qubits n) ℂ :=
    Submonoid.mul_mem _ hU (byproduct_mem_unitaryGroup g s lx lz)
  refine eq_of_eigen_X hT fun i => ?_
  rw [← g.slice_place, caseX g U r s lx lz hx i]

/-! ## The phases (Eqs. (100)–(103)) -/

/-- The common factor of the slices at `q`. -/
def delta (q : g.RestLab) : ℂ :=
  (act (Tg g U s lx lz)ᴴ (g.slice (gadgetOut C g r s GateCluster.ones) q)) 0

/-- **Eqs. (100)–(103)**: the factor of every `|z⟩` case is that of the `∑_z |z⟩` case. -/
lemma slice_ket (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : ∀ i, vact (corrX g U i) (psiM g r s) = (-1 : ℂ) ^ (lx i : ℕ) • psiM g r s)
    (hz : ∀ i, vact (corrZ g U i) (psiM g r s) = (-1 : ℂ) ^ (lz i : ℕ) • psiM g r s)
    (z : Qubits n) (q : g.RestLab) :
    g.slice (gadgetOut C g r s (ket z)) q = delta g U r s lx lz q • act (Tg g U s lx lz) (ket z) := by
  have hT : Tg g U s lx lz ∈ unitaryGroup (Qubits n) ℂ :=
    Submonoid.mul_mem _ hU (byproduct_mem_unitaryGroup g s lx lz)
  set κ : Qubits n → ℂ := fun z =>
    (act (Tg g U s lx lz)ᴴ (g.slice (gadgetOut C g r s (ket z)) q)) z with hκ
  have hsum : g.slice (gadgetOut C g r s GateCluster.ones) q =
      ∑ z, κ z • act (Tg g U s lx lz) (ket z) := by
    rw [gadgetOut_sum, g.slice_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [g.slice_smul, show (GateCluster.ones : State n) z = 1 from rfl, one_smul]
    exact slice_ket_eq g U r s lx lz hU hz z q
  have hcoef : delta g U r s lx lz q • GateCluster.ones = ∑ z, κ z • ket z := by
    have h := congrArg (act (Tg g U s lx lz)ᴴ) ((slice_ones_eq g U r s lx lz hU hx q).symm.trans hsum)
    rw [map_smul, act_conjTranspose_act hT, map_sum] at h
    simp only [map_smul, act_conjTranspose_act hT] at h
    exact h
  have hz' : delta g U r s lx lz q = κ z := by
    have h := congrFun (congrArg WithLp.ofLp hcoef) z
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul] at h
    rw [Finset.sum_eq_single z (fun y _ hy => by rw [show (ket y : State n) z = 0 from by
      rw [ket_apply, ite_eq_right (Ne.symm hy)], mul_zero]) (by simp)] at h
    rw [show (ket z : State n) z = 1 from by rw [ket_apply, ite_eq_left rfl]] at h
    simpa [GateCluster.ones] using h
  rw [hz']
  exact slice_ket_eq g U r s lx lz hU hz z q

/-! ## The theorem -/

/-- **RBB03 Theorem 1.** -/
theorem theorem1 : Theorem1 := by
  intro d n C g U r s lx lz hU _ hψ hx hz
  have hT : Tg g U s lx lz ∈ unitaryGroup (Qubits n) ℂ :=
    Submonoid.mul_mem _ hU (byproduct_mem_unitaryGroup g s lx lz)
  -- the output for every input, by linearity
  have hout : ∀ (ψ : State n) (x : VQubits C), gadgetOut C g r s ψ x =
      delta g U r s lx lz (g.restLab x) * act (Tg g U s lx lz) ψ (g.outLab x) := by
    intro ψ x
    rw [gadgetOut_sum, act_apply, Finset.mul_sum]
    conv_lhs => rw [← g.combine_outLab_restLab x]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← g.slice_apply, slice_ket g U r s lx lz hU hx hz, PiLp.smul_apply, smul_eq_mul,
      act_ket_apply]
    ring
  -- Eq. (91): the factor is not zero
  have hδ : delta g U r s lx lz ≠ 0 := by
    intro h0
    apply hψ
    have hket : ∀ z, gadgetOut C g r s (ket z) = 0 := fun z => by
      ext x
      rw [hout, h0]
      simp
    have hZ : ∀ z, vact (g.zProj z) (psiM g r s) = 0 := fun z => by
      have h1 := hket z
      rw [gadgetOut_ket] at h1
      have h2 : vact (PX g s * g.zProj z) (psiM g r s) = 0 := by
        have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ n ≠ 0 := by
          have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
          exact pow_ne_zero _ (by exact_mod_cast this)
        exact (smul_eq_zero.1 h1).resolve_left hs
      have h3 := congrArg (vact (g.zProj z)) h2
      rw [← vact_mul_apply, ← mul_assoc, g.zProj_mul_PX_mul_zProj, vact_smul,
        _root_.smul_apply, map_zero] at h3
      exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
    show psiM g r s = 0
    rw [← vact_one_apply (psiM g r s), ← g.sum_zProj, vact_sum, _root_.sum_apply]
    exact Finset.sum_eq_zero fun z _ => hZ z
  refine ⟨delta g U r s lx lz, hδ, fun ψ x => hout ψ x, fun ψ hψ0 h0 => ?_⟩
  -- a nonzero input gives a nonzero output
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hδ
  have hTψ : act (Tg g U s lx lz) ψ ≠ 0 := fun h =>
    hψ0 (by rw [← act_conjTranspose_act hT ψ, h, map_zero])
  obtain ⟨w, hw⟩ : ∃ w, act (Tg g U s lx lz) ψ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hTψ (by ext w; exact hc w)
  have := hout ψ (g.combine w q)
  rw [h0, g.restLab_combine, g.outLab_combine] at this
  exact mul_ne_zero hq hw (by simpa using this.symm)

end Proof

end

end QCertBench.GADGETTHM
