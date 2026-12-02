import QCertBench.ZZPATTERN.Steps

/-!
# ZZPATTERN: the two-site pattern (LQRSS22 SM §I.A, Fig. S1(a))

* **(S9)–(S11)** by item CLUSTERGATES' `corr_eigen`: each printed operator times a product of
  stabilizers `K_a` is a product of measured `σ_x`'s. The lists (found by elimination over GF(2), checked
  here by `decide`): (S9) `K_{(4,1)}K_{(3,2)}K_{(4,3)}`; (S10) `K_{(1,1)}K_{(2,2)}K_{(5,3)}K_{(3,3)}` and
  `K_{(5,1)}K_{(2,2)}K_{(1,3)}K_{(3,1)}`; (S11) `K_{(2,1)}K_{(3,2)}K_{(4,3)}` and `K_{(4,1)}K_{(3,2)}K_{(2,3)}`.
* **`|G_proj⟩ ≠ 0`**: one flipping stabilizer list per first-round qubit (`flip₂`).
* **(S12), (S13), the gadget, (S15)** from the generic steps.
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.LOCALCOMP QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## Common facts -/

lemma rsgn_add (a b : Fin 2) :
    (-1 : ℝ) ^ ((a + b : Fin 2) : ℕ) = (-1 : ℝ) ^ (a : ℕ) * (-1 : ℝ) ^ (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> simp

lemma norm_xyDir' (φ : ℝ) : ‖xyDir φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [xyDir, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

lemma norm_xDir' : ‖xDir‖ = 1 := by
  simp [xDir]

lemma swapMat_mem' : swapMat ∈ unitaryGroup (Qubits 2) ℂ := by
  rw [swapMat_eq]
  exact permMat_mem _

lemma swapMat_conj_onSite (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    swapMat * onSite i A * swapMatᴴ = onSite (Equiv.swap (0 : Fin 2) 1 i) A := by
  rw [swapMat_eq, permMat_conj_onSite, Equiv.symm_swap]

lemma pauliString_zz : pauliString (str2 (0 : Fin 2) 1 3 3) = onSite 0 pauliZMat * onSite 1 pauliZMat := by
  rw [← vPauli_fin, ← pauliMat_three, onSite_pauliMat, onSite_pauliMat, vPauli_mul_of _ _ (by decide)]
  congr 1
  funext x
  fin_cases x <;> rfl

lemma place_zz {V : Type*} [Fintype V] [DecidableEq V] (w : Fin 2 ↪ V) :
    place w (pauliString (str2 (0 : Fin 2) 1 3 3)) = zAt (w 0) * zAt (w 1) := by
  rw [pauliString_zz, place_mul, place_onSite, place_onSite]

/-! ## The first round -/

lemma hco₂ : ∀ i, g₂.out i ≠ center₂ := by
  decide

lemma center₂_notMem : center₂ ∉ round1₂ := by
  decide

lemma CM₂ : g₂.CM = insert center₂ round1₂ := by
  decide +kernel

/-- One flipping stabilizer list per first-round qubit. -/
def flip₂ (a : sites₂) : List sites₂ :=
  if a = q2 2 1 then [q2 1 1] else if a = q2 3 1 then [q2 2 1] else if a = q2 4 1 then [q2 5 1]
  else if a = q2 3 2 then [q2 1 1, q2 3 1, q2 5 1] else if a = q2 2 3 then [q2 3 1, q2 5 1, q2 2 2]
  else if a = q2 3 3 then [q2 2 1, q2 3 2] else [q2 1 1, q2 2 2, q2 3 3]

theorem gproj₂_ne_zero (s : sites₂ → Fin 2) : gproj₂ s ≠ 0 :=
  xRound_ne_zero (clusterGraph sites₂) round1₂ flip₂ (by decide +kernel) s

theorem s9 (s : sites₂ → Fin 2) :
    vact (zAt (q2 2 2) * zAt (q2 5 1) * zAt (q2 5 3)) (gproj₂ s) =
      sgn (s (q2 3 2) + s (q2 4 1) + s (q2 4 3)) • gproj₂ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₂) round1₂ s _ [q2 4 1, q2 3 2, q2 4 3] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) {q2 3 2, q2 4 1, q2 4 3} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s10a (s : sites₂ → Fin 2) :
    vact (xAt (q2 1 1) * xAt (q2 2 2) * xAt (q2 5 3)) (gproj₂ s) = sgn (s (q2 3 3)) • gproj₂ s := by
  simp only [xAt, ← pauliMat_one, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₂) round1₂ s _ [q2 1 1, q2 2 2, q2 5 3, q2 3 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) {q2 3 3} (by decide +kernel) _
    (by rw [Finset.sum_singleton])

theorem s10b (s : sites₂ → Fin 2) :
    vact (xAt (q2 1 3) * xAt (q2 2 2) * xAt (q2 5 1)) (gproj₂ s) = sgn (s (q2 3 1)) • gproj₂ s := by
  simp only [xAt, ← pauliMat_one, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₂) round1₂ s _ [q2 5 1, q2 2 2, q2 1 3, q2 3 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) {q2 3 1} (by decide +kernel) _
    (by rw [Finset.sum_singleton])

theorem s11a (s : sites₂ → Fin 2) :
    vact (zAt (q2 1 1) * zAt (q2 5 3)) (gproj₂ s) =
      sgn (s (q2 2 1) + s (q2 3 2) + s (q2 4 3)) • gproj₂ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₂) round1₂ s _ [q2 2 1, q2 3 2, q2 4 3] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) {q2 2 1, q2 3 2, q2 4 3} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s11b (s : sites₂ → Fin 2) :
    vact (zAt (q2 1 3) * zAt (q2 5 1)) (gproj₂ s) =
      sgn (s (q2 2 3) + s (q2 3 2) + s (q2 4 1)) • gproj₂ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₂) round1₂ s _ [q2 4 1, q2 3 2, q2 2 3] (by decide +kernel)
    (by decide +kernel) (by decide +kernel) {q2 2 3, q2 3 2, q2 4 1} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem firstRound₂ : FirstRound₂ :=
  fun s => ⟨s9 s, s10a s, s10b s, s11a s, s11b s⟩

/-! ## (S12), (S13) -/

lemma pSign₂_cases (s : sites₂ → Fin 2) : pSign₂ s = 1 ∨ pSign₂ s = -1 :=
  neg_one_pow_cases _

lemma h9₂ (s : sites₂ → Fin 2) :
    vact (zAt center₂ * place g₂.out (pauliString (str2 (0 : Fin 2) 1 3 3))) (gproj₂ s) =
      ((pSign₂ s : ℝ) : ℂ) • gproj₂ s := by
  rw [place_zz, ← mul_assoc, pSign₂, cast_neg_one_pow]
  exact s9 s

theorem combined₂ : Combined₂ := by
  intro φ s
  exact ⟨combined_step g₂ (str2 0 1 3 3) center₂ (q2 1 1) 1 (by decide) hco₂ (pSign₂ s)
      (pSign₂_cases s) (gproj₂ s) (s (q2 3 3)) (h9₂ s) (s10a s) φ,
    combined_step g₂ (str2 0 1 3 3) center₂ (q2 1 3) 0 (by decide) hco₂ (pSign₂ s)
      (pSign₂_cases s) (gproj₂ s) (s (q2 3 1)) (h9₂ s) (s10b s) φ⟩

theorem rounds₂ (φ : ℝ) (s : sites₂ → Fin 2) :
    gproj₂' φ s = vact (onSite center₂ (blochProj (xyDir φ) (s center₂))) (gproj₂ s) := by
  rw [gproj₂', CM₂, measProj_insert _ _ center₂_notMem, vact_mul_apply, gproj₂]
  have hd : dir₂ φ center₂ = xyDir φ := by simp [dir₂]
  rw [hd, CLUSTER2DUNIV.measProj_congr round1₂ (r' := fun _ => xDir) (s' := s)
    (fun a ha => by simp [dir₂, show a ≠ center₂ from fun h => center₂_notMem (h ▸ ha)])
    (fun _ _ => rfl)]

theorem secondRound₂ : SecondRound₂ := by
  intro φ s
  have h12 := combined₂ φ s
  rw [rounds₂]
  exact ⟨second_X g₂ center₂ (q2 1 1) 1 (by decide) hco₂ _ _ (gproj₂ s) (s (q2 3 3)) (s center₂) φ
      h12.1,
    second_Z g₂ center₂ (q2 1 1) 1 (by decide) hco₂ _ _
      (rot_conj_Z (str2 0 1 3 3) 1 (by decide) (pSign₂ s * φ)) (gproj₂ s) _ (s center₂) φ (s11a s),
    second_X g₂ center₂ (q2 1 3) 0 (by decide) hco₂ _ _ (gproj₂ s) (s (q2 3 1)) (s center₂) φ
      h12.2,
    second_Z g₂ center₂ (q2 1 3) 0 (by decide) hco₂ _ _
      (rot_conj_Z (str2 0 1 3 3) 0 (by decide) (pSign₂ s * φ)) (gproj₂ s) _ (s center₂) φ (s11b s)⟩

/-! ## The gadget (RBB03 Theorem 1) -/

/-- The eigenvalue bits `λ_x`, `λ_z` of (S13), in the order of the logical qubits. -/
def lx₂ (s : sites₂ → Fin 2) : Fin 2 → Fin 2 :=
  ![s (q2 2 2) + s (q2 3 3), s (q2 2 2) + s (q2 3 1)]

def lz₂ (s : sites₂ → Fin 2) : Fin 2 → Fin 2 :=
  ![s (q2 2 1) + s (q2 3 2) + s (q2 4 3), s (q2 2 3) + s (q2 3 2) + s (q2 4 1)]

lemma byproduct₂ (s : sites₂ → Fin 2) : byproduct g₂ s (lx₂ s) (lz₂ s) = byprod₂ s := by
  rw [GADGETTHM.byproduct, byprod₂]
  refine siteProd_congr fun i => ?_
  fin_cases i <;> simp [lx₂, lz₂, g₂, add_assoc]

lemma gate₂_mem (φ : ℝ) (s : sites₂ → Fin 2) : gate₂ φ s ∈ unitaryGroup (Qubits 2) ℂ :=
  Submonoid.mul_mem _ (pauliRot_mem _ _) swapMat_mem'

lemma dir₂_norm (φ : ℝ) (a : sites₂) : ‖dir₂ φ a‖ = 1 := by
  unfold dir₂
  split_ifs
  · exact norm_xyDir' φ
  · exact norm_xDir'

lemma rzz_conjTranspose (a : ℝ) : (rzz a)ᴴ = rzz (-a) :=
  pauliRot_conjTranspose _ _

theorem gadget₂ : Gadget₂ := by
  intro φ s
  have hψ : gproj₂' φ s ≠ 0 := by
    rw [rounds₂]
    exact central_ne_zero g₂ (str2 0 1 3 3) center₂ hco₂ _ (gproj₂ s) (gproj₂_ne_zero s) (h9₂ s) φ
      (s center₂)
  have h13 := secondRound₂ φ s
  have hx : ∀ i, vact (corrX g₂ (gate₂ φ s) i) (vact (measProj g₂.CM (dir₂ φ) s)
      (clusterState sites₂)) = (-1 : ℂ) ^ (lx₂ s i : ℕ) •
        vact (measProj g₂.CM (dir₂ φ) s) (clusterState sites₂) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [gate₂, corrX_eq g₂ _ _ 0 1 (by rw [swapMat_conj_onSite]; rfl), rzz_conjTranspose, neg_neg]
      exact h13.1
    · rw [gate₂, corrX_eq g₂ _ _ 1 0 (by rw [swapMat_conj_onSite]; rfl), rzz_conjTranspose, neg_neg]
      exact h13.2.2.1
  have hz : ∀ i, vact (corrZ g₂ (gate₂ φ s) i) (vact (measProj g₂.CM (dir₂ φ) s)
      (clusterState sites₂)) = (-1 : ℂ) ^ (lz₂ s i : ℕ) •
        vact (measProj g₂.CM (dir₂ φ) s) (clusterState sites₂) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [gate₂, corrZ_eq g₂ _ _ 0 1 (by rw [swapMat_conj_onSite]; rfl), rzz_conjTranspose, neg_neg]
      exact h13.2.1
    · rw [gate₂, corrZ_eq g₂ _ _ 1 0 (by rw [swapMat_conj_onSite]; rfl), rzz_conjTranspose, neg_neg]
      exact h13.2.2.2
  obtain ⟨μ, hμ, hout, hne⟩ := gadget_of_theorem1 g₂ (gate₂ φ s) (dir₂ φ) s (lx₂ s) (lz₂ s)
    (gate₂ φ s * byprod₂ s) 1 (gate₂_mem φ s) (fun a _ => dir₂_norm φ a) hψ hx hz one_ne_zero
    (by rw [one_smul, byproduct₂])
  exact ⟨hψ, ⟨μ, hμ, hout⟩, hne⟩

/-! ## The adaptive angle (S15) -/

lemma swapMat_byprod₂ (s : sites₂ → Fin 2) : swapMat * byprod₂ s = byprodOut₂ s * swapMat := by
  have h : swapMat * byprod₂ s * swapMatᴴ = byprodOut₂ s := by
    rw [swapMat_eq, byprod₂, permMat_conj_siteProd, byprodOut₂]
    refine siteProd_congr fun i => ?_
    fin_cases i <;> rfl
  calc swapMat * byprod₂ s = swapMat * byprod₂ s * (swapMatᴴ * swapMat) := by
        rw [swapMat_eq, permMat_conjTranspose_mul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h]

lemma angle₂_sign (θ : ℝ) (s : sites₂ → Fin 2) :
    (∏ i, (-1 : ℝ) ^ ((![s (q2 2 3) + s (q2 3 2) + s (q2 4 1),
        s (q2 2 1) + s (q2 3 2) + s (q2 4 3)] i : Fin 2) : ℕ)) * -(pSign₂ s * angle₂ θ s) = θ := by
  have key : ∀ a b c d e : Fin 2,
      (b + c + d) + (a + c + e) + (c + d + e) + (a + b + c) = 0 := by decide
  have h := key (s (q2 2 1)) (s (q2 2 3)) (s (q2 3 2)) (s (q2 4 1)) (s (q2 4 3))
  rw [Fin.prod_univ_two, pSign₂, angle₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsign := congrArg (fun k : Fin 2 => (-1 : ℝ) ^ (k : ℕ)) h
  simp only [rsgn_add, Fin.val_zero, pow_zero] at hsign
  simp only [rsgn_add]
  linear_combination θ * hsign

theorem rzzGate : RzzGate := by
  intro θ s
  have hid : gate₂ (angle₂ θ s) s * byprod₂ s = byprodOut₂ s * rzz θ * swapMat := by
    rw [gate₂, Matrix.mul_assoc, swapMat_byprod₂, ← Matrix.mul_assoc, rzz,
      show byprodOut₂ s = zxProd ![s (q2 1 3) + s (q2 2 2) + s (q2 3 1),
        s (q2 1 1) + s (q2 2 2) + s (q2 3 3)]
        ![s (q2 2 3) + s (q2 3 2) + s (q2 4 1), s (q2 2 1) + s (q2 3 2) + s (q2 4 3)] from rfl,
      rot_mul_zx _ (by decide), angle₂_sign]
    rfl
  refine ⟨hid, ?_⟩
  rw [← hid]
  exact (gadget₂ (angle₂ θ s) s).2.1

theorem twoSite : TwoSite :=
  ⟨firstRound₂, combined₂, secondRound₂, gadget₂, rzzGate⟩

end

end QCertBench.ZZPATTERN
