import QCertBench.ZZPATTERN.Two

/-!
# ZZPATTERN: the three-site pattern (LQRSS22 SM §I.B, Fig. S1(b))

* **(S16)–(S20)** by item CLUSTERGATES' `corr_eigen`, with the stabilizer lists (found by elimination
  over GF(2), checked here by `decide`): (S16) `K_{(6,1)}K_{(4,3)}K_{(6,3)}K_{(6,5)}K_{(5,2)}K_{(5,4)}`;
  (S17) `K_{(1,1)}K_{(3,3)}K_{(7,5)}K_{(5,5)}K_{(2,2)}K_{(4,4)}` and
  `K_{(7,1)}K_{(3,3)}K_{(1,5)}K_{(5,1)}K_{(4,2)}K_{(2,4)}`; (S18) ten factors; (S19) five factors each;
  (S20) nine factors (the lists below).
* **`|G_proj⟩ ≠ 0`**: one flipping stabilizer list per first-round qubit (`flip₃`, 22 qubits).
* **(S21), (S22), the gadget, (S24)** from the generic steps.
-/

namespace QCertBench.ZZPATTERN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE
  QCertBench.GRAPHBASIS QCertBench.CLUSTER QCertBench.GADGETTHM QCertBench.CLUSTERGATES
  QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.LOCALCOMP QCertBench.CLUSTER2DUNIV

noncomputable section

/-! ## Common facts -/

lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

lemma swap13_mem' : swap13 ∈ unitaryGroup (Qubits 3) ℂ := by
  rw [swap13_eq]
  exact permMat_mem _

lemma swap13_conj_onSite (i : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    swap13 * onSite i A * swap13ᴴ = onSite (Equiv.swap (0 : Fin 3) 2 i) A := by
  rw [swap13_eq, permMat_conj_onSite, Equiv.symm_swap]

lemma pauliString_zzz :
    pauliString (str3 (0 : Fin 3) 1 2 3 3 3) = onSite 0 pauliZMat * onSite 1 pauliZMat * onSite 2 pauliZMat := by
  rw [← vPauli_fin, ← pauliMat_three, onSite_pauliMat, onSite_pauliMat, onSite_pauliMat,
    vPauli_mul_of _ _ (by decide), vPauli_mul_of _ _ (by decide)]
  congr 1
  funext x
  fin_cases x <;> rfl

lemma place_zzz {V : Type*} [Fintype V] [DecidableEq V] (w : Fin 3 ↪ V) :
    place w (pauliString (str3 (0 : Fin 3) 1 2 3 3 3)) = zAt (w 0) * zAt (w 1) * zAt (w 2) := by
  rw [pauliString_zzz, place_mul, place_mul, place_onSite, place_onSite, place_onSite]

/-! ## The first round -/

lemma hco₃ : ∀ i, g₃.out i ≠ center₃ := by
  decide

lemma center₃_mem : center₃ ∈ g₃.CM := by
  decide +kernel

lemma center₃_notMem : center₃ ∉ round1₃ :=
  Finset.notMem_erase center₃ g₃.CM

lemma CM₃ : g₃.CM = insert center₃ round1₃ :=
  (Finset.insert_erase center₃_mem).symm

/-- One flipping stabilizer list per first-round qubit. -/
def flip₃ (a : sites₃) : List sites₃ :=
  if a = q3 2 1 then [q3 1 1]
  else if a = q3 3 1 then [q3 2 1, q3 4 1, q3 6 1, q3 3 2]
  else if a = q3 4 1 then [q3 3 1, q3 1 3, q3 2 2]
  else if a = q3 5 1 then [q3 6 1]
  else if a = q3 6 1 then [q3 7 1]
  else if a = q3 2 3 then [q3 1 3]
  else if a = q3 4 3 then [q3 1 1, q3 5 1, q3 7 1, q3 1 3, q3 2 2, q3 4 2]
  else if a = q3 5 3 then [q3 6 3]
  else if a = q3 6 3 then [q3 7 3]
  else if a = q3 2 5 then [q3 1 5]
  else if a = q3 3 5 then [q3 4 1, q3 6 1, q3 2 3, q3 2 5, q3 3 2]
  else if a = q3 4 5 then [q3 5 1, q3 7 1, q3 1 3, q3 3 3, q3 1 5, q3 3 5, q3 4 2]
  else if a = q3 5 5 then [q3 2 1, q3 4 1, q3 6 1, q3 2 3, q3 4 3, q3 6 3, q3 2 5, q3 4 5]
  else if a = q3 6 5 then
    [q3 1 1, q3 3 1, q3 5 1, q3 7 1, q3 1 3, q3 3 3, q3 5 3, q3 7 3, q3 1 5, q3 3 5, q3 5 5]
  else if a = q3 2 2 then [q3 4 1, q3 6 1, q3 3 2]
  else if a = q3 3 2 then [q3 1 1, q3 1 3, q3 2 2]
  else if a = q3 4 2 then [q3 2 1, q3 3 2]
  else if a = q3 5 2 then [q3 3 1, q3 5 1, q3 7 1, q3 1 3, q3 2 2]
  else if a = q3 2 4 then [q3 4 1, q3 6 1, q3 2 3, q3 3 2]
  else if a = q3 3 4 then [q3 5 1, q3 7 1, q3 1 3, q3 3 3, q3 4 2]
  else if a = q3 4 4 then [q3 2 1, q3 4 3, q3 6 3, q3 3 2]
  else [q3 1 1, q3 3 1, q3 5 3, q3 7 3, q3 4 2]

theorem gproj₃_ne_zero (s : sites₃ → Fin 2) : gproj₃ s ≠ 0 :=
  xRound_ne_zero (clusterGraph sites₃) round1₃ flip₃ (by decide +kernel) s

theorem s16 (s : sites₃ → Fin 2) :
    vact (zAt (q3 3 3) * zAt (q3 7 1) * zAt (q3 7 3) * zAt (q3 7 5)) (gproj₃ s) =
      sgn (s (q3 4 3) + s (q3 5 2) + s (q3 5 4) + s (q3 6 1) + s (q3 6 3) + s (q3 6 5)) •
        gproj₃ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel),
    vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 6 1, q3 4 3, q3 6 3, q3 6 5, q3 5 2, q3 5 4] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {q3 4 3, q3 5 2, q3 5 4, q3 6 1, q3 6 3, q3 6 5} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s17a (s : sites₃ → Fin 2) :
    vact (xAt (q3 1 1) * xAt (q3 3 3) * xAt (q3 7 5)) (gproj₃ s) =
      sgn (s (q3 2 2) + s (q3 4 4) + s (q3 5 5)) • gproj₃ s := by
  simp only [xAt, ← pauliMat_one, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 1 1, q3 3 3, q3 7 5, q3 5 5, q3 2 2, q3 4 4] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {q3 2 2, q3 4 4, q3 5 5} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s17b (s : sites₃ → Fin 2) :
    vact (xAt (q3 1 5) * xAt (q3 3 3) * xAt (q3 7 1)) (gproj₃ s) =
      sgn (s (q3 2 4) + s (q3 4 2) + s (q3 5 1)) • gproj₃ s := by
  simp only [xAt, ← pauliMat_one, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 7 1, q3 3 3, q3 1 5, q3 5 1, q3 4 2, q3 2 4] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {q3 2 4, q3 4 2, q3 5 1} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s18 (s : sites₃ → Fin 2) :
    vact (xAt (q3 1 3) * xAt (q3 3 3) * xAt (q3 7 3)) (gproj₃ s) =
      sgn (s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 5) + s (q3 4 2) + s (q3 4 4) +
        s (q3 5 3)) • gproj₃ s := by
  simp only [xAt, ← pauliMat_one, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel), vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 1 3, q3 3 3, q3 7 3, q3 3 1, q3 5 3, q3 3 5, q3 2 2, q3 4 2, q3 2 4, q3 4 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    {q3 2 2, q3 2 4, q3 3 1, q3 3 5, q3 4 2, q3 4 4, q3 5 3} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s19a (s : sites₃ → Fin 2) :
    vact (zAt (q3 1 1) * zAt (q3 7 5)) (gproj₃ s) =
      sgn (s (q3 2 1) + s (q3 3 2) + s (q3 4 3) + s (q3 5 4) + s (q3 6 5)) • gproj₃ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 2 1, q3 4 3, q3 6 5, q3 3 2, q3 5 4] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {q3 2 1, q3 3 2, q3 4 3, q3 5 4, q3 6 5} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s19b (s : sites₃ → Fin 2) :
    vact (zAt (q3 1 5) * zAt (q3 7 1)) (gproj₃ s) =
      sgn (s (q3 2 5) + s (q3 3 4) + s (q3 4 3) + s (q3 5 2) + s (q3 6 1)) • gproj₃ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 6 1, q3 4 3, q3 2 5, q3 5 2, q3 3 4] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) {q3 2 5, q3 3 4, q3 4 3, q3 5 2, q3 6 1} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem s20 (s : sites₃ → Fin 2) :
    vact (zAt (q3 1 3) * zAt (q3 7 3)) (gproj₃ s) =
      sgn (s (q3 2 3) + s (q3 3 2) + s (q3 3 4) + s (q3 4 1) + s (q3 4 3) + s (q3 4 5) +
        s (q3 5 2) + s (q3 5 4) + s (q3 6 3)) • gproj₃ s := by
  simp only [zAt, ← pauliMat_three, onSite_pauliMat]
  rw [vPauli_mul_of _ _ (by decide +kernel)]
  exact eigen_X (clusterGraph sites₃) round1₃ s _
    [q3 4 1, q3 2 3, q3 4 3, q3 6 3, q3 4 5, q3 3 2, q3 5 2, q3 3 4, q3 5 4] (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    {q3 2 3, q3 3 2, q3 3 4, q3 4 1, q3 4 3, q3 4 5, q3 5 2, q3 5 4, q3 6 3} (by decide +kernel) _
    (by simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]; simp only [add_assoc])

theorem firstRound₃ : FirstRound₃ :=
  fun s => ⟨s16 s, s17a s, s17b s, s18 s, s19a s, s19b s, s20 s⟩

/-! ## (S21), (S22) -/

lemma pSign₃_cases (s : sites₃ → Fin 2) : pSign₃ s = 1 ∨ pSign₃ s = -1 :=
  neg_one_pow_cases _

lemma h9₃ (s : sites₃ → Fin 2) :
    vact (zAt center₃ * place g₃.out (pauliString (str3 (0 : Fin 3) 1 2 3 3 3))) (gproj₃ s) =
      ((pSign₃ s : ℝ) : ℂ) • gproj₃ s := by
  rw [place_zzz, ← mul_assoc, ← mul_assoc, pSign₃, cast_neg_one_pow]
  exact s16 s

theorem combined₃ : Combined₃ := by
  intro φ s
  exact ⟨combined_step g₃ (str3 0 1 2 3 3 3) center₃ (q3 1 1) 2 (by decide) hco₃ (pSign₃ s)
      (pSign₃_cases s) (gproj₃ s) _ (h9₃ s) (s17a s) φ,
    combined_step g₃ (str3 0 1 2 3 3 3) center₃ (q3 1 5) 0 (by decide) hco₃ (pSign₃ s)
      (pSign₃_cases s) (gproj₃ s) _ (h9₃ s) (s17b s) φ,
    combined_step g₃ (str3 0 1 2 3 3 3) center₃ (q3 1 3) 1 (by decide) hco₃ (pSign₃ s)
      (pSign₃_cases s) (gproj₃ s) _ (h9₃ s) (s18 s) φ⟩

theorem rounds₃ (φ : ℝ) (s : sites₃ → Fin 2) :
    gproj₃' φ s = vact (onSite center₃ (blochProj (xyDir φ) (s center₃))) (gproj₃ s) := by
  rw [gproj₃', CM₃, measProj_insert _ _ center₃_notMem, vact_mul_apply, gproj₃]
  have hd : dir₃ φ center₃ = xyDir φ := by simp [dir₃]
  rw [hd, CLUSTER2DUNIV.measProj_congr round1₃ (r' := fun _ => xDir) (s' := s)
    (fun a ha => by simp [dir₃, show a ≠ center₃ from fun h => center₃_notMem (h ▸ ha)])
    (fun _ _ => rfl)]

lemma sum4_swap (a b c d : Fin 2) : a + (b + c + d) = b + a + c + d := by
  revert a b c d
  decide

lemma sum8_swap (a b c d e f g h : Fin 2) :
    a + (b + c + d + e + f + g + h) = b + c + d + a + e + f + g + h := by
  revert a b c d e f g h
  decide

theorem secondRound₃ : SecondRound₃ := by
  intro φ s
  have h21 := combined₃ φ s
  rw [rounds₃]
  have x1 := second_X g₃ center₃ (q3 1 1) 2 (by decide) hco₃ _ _ (gproj₃ s) _ (s center₃) φ h21.1
  have x5 := second_X g₃ center₃ (q3 1 5) 0 (by decide) hco₃ _ _ (gproj₃ s) _ (s center₃) φ h21.2.1
  have x3 := second_X g₃ center₃ (q3 1 3) 1 (by decide) hco₃ _ _ (gproj₃ s) _ (s center₃) φ
    h21.2.2
  rw [center₃, sum4_swap] at x1 x5
  rw [center₃, sum8_swap] at x3
  exact ⟨x1,
    second_Z g₃ center₃ (q3 1 1) 2 (by decide) hco₃ _ _
      (rot_conj_Z (str3 0 1 2 3 3 3) 2 (by decide) (pSign₃ s * φ)) (gproj₃ s) _ (s center₃) φ
      (s19a s),
    x5,
    second_Z g₃ center₃ (q3 1 5) 0 (by decide) hco₃ _ _
      (rot_conj_Z (str3 0 1 2 3 3 3) 0 (by decide) (pSign₃ s * φ)) (gproj₃ s) _ (s center₃) φ
      (s19b s),
    x3,
    second_Z g₃ center₃ (q3 1 3) 1 (by decide) hco₃ _ _
      (rot_conj_Z (str3 0 1 2 3 3 3) 1 (by decide) (pSign₃ s * φ)) (gproj₃ s) _ (s center₃) φ
      (s20 s)⟩

/-! ## The gadget (RBB03 Theorem 1) -/

/-- The eigenvalue bits `λ_x`, `λ_z` of (S22), in the order of the logical qubits. -/
def lx₃ (s : sites₃ → Fin 2) : Fin 3 → Fin 2 :=
  ![s (q3 2 2) + s (q3 3 3) + s (q3 4 4) + s (q3 5 5),
    s (q3 2 2) + s (q3 2 4) + s (q3 3 1) + s (q3 3 3) + s (q3 3 5) + s (q3 4 2) + s (q3 4 4) +
      s (q3 5 3),
    s (q3 2 4) + s (q3 3 3) + s (q3 4 2) + s (q3 5 1)]

def lz₃ (s : sites₃ → Fin 2) : Fin 3 → Fin 2 :=
  ![s (q3 2 1) + s (q3 3 2) + s (q3 4 3) + s (q3 5 4) + s (q3 6 5),
    s (q3 2 3) + s (q3 3 2) + s (q3 3 4) + s (q3 4 1) + s (q3 4 3) + s (q3 4 5) + s (q3 5 2) +
      s (q3 5 4) + s (q3 6 3),
    s (q3 2 5) + s (q3 3 4) + s (q3 4 3) + s (q3 5 2) + s (q3 6 1)]

lemma byproduct₃ (s : sites₃ → Fin 2) : GADGETTHM.byproduct g₃ s (lx₃ s) (lz₃ s) = byprod₃ s := by
  rw [GADGETTHM.byproduct, byprod₃]
  refine siteProd_congr fun i => ?_
  fin_cases i <;> simp [lx₃, lz₃, g₃, e31, f31, e32, f32, e33, f33, add_assoc]

lemma gate₃_mem (φ : ℝ) (s : sites₃ → Fin 2) : gate₃ φ s ∈ unitaryGroup (Qubits 3) ℂ :=
  Submonoid.mul_mem _ (pauliRot_mem _ _) swap13_mem'

lemma dir₃_norm (φ : ℝ) (a : sites₃) : ‖dir₃ φ a‖ = 1 := by
  unfold dir₃
  split_ifs
  · exact norm_xyDir' φ
  · exact norm_xDir'

lemma rzzz_conjTranspose (a : ℝ) : (rzzz a)ᴴ = rzzz (-a) :=
  pauliRot_conjTranspose _ _

theorem gadget₃ : Gadget₃ := by
  intro φ s
  have hψ : gproj₃' φ s ≠ 0 := by
    rw [rounds₃]
    exact central_ne_zero g₃ (str3 0 1 2 3 3 3) center₃ hco₃ _ (gproj₃ s) (gproj₃_ne_zero s)
      (h9₃ s) φ (s center₃)
  have h22 := secondRound₃ φ s
  have hx : ∀ i, vact (corrX g₃ (gate₃ φ s) i) (vact (measProj g₃.CM (dir₃ φ) s)
      (clusterState sites₃)) = (-1 : ℂ) ^ (lx₃ s i : ℕ) •
        vact (measProj g₃.CM (dir₃ φ) s) (clusterState sites₃) := by
    refine forall_fin3.2 ⟨?_, ?_, ?_⟩
    · rw [gate₃, corrX_eq g₃ _ _ 0 2 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.1
    · rw [gate₃, corrX_eq g₃ _ _ 1 1 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.2.2.2.2.1
    · rw [gate₃, corrX_eq g₃ _ _ 2 0 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.2.2.1
  have hz : ∀ i, vact (corrZ g₃ (gate₃ φ s) i) (vact (measProj g₃.CM (dir₃ φ) s)
      (clusterState sites₃)) = (-1 : ℂ) ^ (lz₃ s i : ℕ) •
        vact (measProj g₃.CM (dir₃ φ) s) (clusterState sites₃) := by
    refine forall_fin3.2 ⟨?_, ?_, ?_⟩
    · rw [gate₃, corrZ_eq g₃ _ _ 0 2 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.2.1
    · rw [gate₃, corrZ_eq g₃ _ _ 1 1 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.2.2.2.2.2
    · rw [gate₃, corrZ_eq g₃ _ _ 2 0 (by rw [swap13_conj_onSite]; rfl), rzzz_conjTranspose, neg_neg]
      exact h22.2.2.2.1
  obtain ⟨μ, hμ, hout, hne⟩ := gadget_of_theorem1 g₃ (gate₃ φ s) (dir₃ φ) s (lx₃ s) (lz₃ s)
    (gate₃ φ s * byprod₃ s) 1 (gate₃_mem φ s) (fun a _ => dir₃_norm φ a) hψ hx hz one_ne_zero
    (by rw [one_smul, byproduct₃])
  exact ⟨hψ, ⟨μ, hμ, hout⟩, hne⟩

/-! ## The adaptive angle (S24) -/

lemma swap13_byprod₃ (s : sites₃ → Fin 2) : swap13 * byprod₃ s = byprodOut₃ s * swap13 := by
  have h : swap13 * byprod₃ s * swap13ᴴ = byprodOut₃ s := by
    rw [swap13_eq, byprod₃, permMat_conj_siteProd, byprodOut₃]
    refine siteProd_congr fun i => ?_
    fin_cases i <;> rfl
  calc swap13 * byprod₃ s = swap13 * byprod₃ s * (swap13ᴴ * swap13) := by
        rw [swap13_eq, permMat_conjTranspose_mul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h]

lemma angle₃_sign (θ : ℝ) (s : sites₃ → Fin 2) :
    (∏ i, (-1 : ℝ) ^ ((![f33 s, f32 s, f31 s] i : Fin 2) : ℕ)) * -(pSign₃ s * angle₃ θ s) = θ := by
  have key : ∀ a21 a23 a25 a32 a34 a41 a43 a45 a52 a54 a61 a63 a65 : Fin 2,
      (a25 + a34 + a43 + a52 + a61) + (a23 + a32 + a34 + a41 + a43 + a45 + a52 + a54 + a63) +
        (a21 + a32 + a43 + a54 + a65) + (a43 + a52 + a54 + a61 + a63 + a65) +
        (a21 + a23 + a25 + a41 + a45 + a52 + a54) = 0 := by decide +kernel
  have h := key (s (q3 2 1)) (s (q3 2 3)) (s (q3 2 5)) (s (q3 3 2)) (s (q3 3 4)) (s (q3 4 1))
    (s (q3 4 3)) (s (q3 4 5)) (s (q3 5 2)) (s (q3 5 4)) (s (q3 6 1)) (s (q3 6 3)) (s (q3 6 5))
  rw [Fin.prod_univ_three, pSign₃, angle₃]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, f31, f32, f33]
  have hsign := congrArg (fun k : Fin 2 => (-1 : ℝ) ^ (k : ℕ)) h
  simp only [rsgn_add, Fin.val_zero, pow_zero] at hsign
  simp only [rsgn_add]
  linear_combination θ * hsign

theorem rzzzGate : RzzzGate := by
  intro θ s
  have hid : gate₃ (angle₃ θ s) s * byprod₃ s = byprodOut₃ s * rzzz θ * swap13 := by
    rw [gate₃, Matrix.mul_assoc, swap13_byprod₃, ← Matrix.mul_assoc, rzzz,
      show byprodOut₃ s = zxProd ![e33 s, e32 s, e31 s] ![f33 s, f32 s, f31 s] from rfl,
      rot_mul_zx _ (by decide), angle₃_sign]
    rfl
  refine ⟨hid, ?_⟩
  rw [← hid]
  exact (gadget₃ (angle₃ θ s) s).2.1

theorem threeSite : ThreeSite :=
  ⟨firstRound₃, combined₃, secondRound₃, gadget₃, rzzzGate⟩

end

end QCertBench.ZZPATTERN
