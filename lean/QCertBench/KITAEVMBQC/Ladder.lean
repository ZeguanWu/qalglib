import QCertBench.KITAEVMBQC.Step

/-!
# KITAEVMBQC: `M` steps (the claim `Ladder`)

Step `m` is Fig. S3(a) placed by `stepMap m` (a translation, reflected in row `2` for odd `m`), a
lattice isomorphism, so it realizes the step of `Step` with the byproduct of the first `m` steps
coming in (`stepAt_realizes`). The cluster of `m + 1` steps is the cluster of `m` steps and step `m`,
which share exactly the outputs of the first (`ladder_le`, `stepAt_ge`), with no lattice edge between
the rest; item CLUSTER2DUNIV's `ConcatOutput` joins them (`ladder_realizes`). Each step's directions are
`ladderDir`, read in the step's own coordinates (`stepIdx_stepMap`, `stepUnmap_stepMap`); the shared
sites are measured along `x̂` as inputs of the later step, which `ladderDir` also gives them.
-/

namespace QCertBench.KITAEVMBQC

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.CLUSTER2DUNIV QCertBench.CLUSTERLAYOUT
open QCertBench.CLUSTERGATES (xyDir)

noncomputable section

/-! ## Placing a step -/

lemma stepMap_zero' (m : ℕ) (p : Site 2) : stepMap m p 0 = p 0 + 12 * m :=
  rfl

lemma stepMap_one' (m : ℕ) (p : Site 2) :
    stepMap m p 1 = if m % 2 = 1 then 4 - p 1 else p 1 :=
  rfl

lemma stepMap_adj (m : ℕ) (a b : Site 2) :
    (lattice 2).Adj (stepMap m a) (stepMap m b) ↔ (lattice 2).Adj a b := by
  rw [adj2_iff, adj2_iff, stepMap_zero', stepMap_zero', stepMap_one', stepMap_one']
  split_ifs <;> omega

/-- The sites of step `m`. -/
abbrev stepAt (m : ℕ) : Finset (Site 2) :=
  kSites.map ⟨stepMap m, stepMap_injective m⟩

/-- Step `m` as a lattice isomorphism. -/
def stepIso (m : ℕ) : LatIso kSites (stepAt m) :=
  LatIso.ofMap (stepMap m) (stepMap_injective m) (stepMap_adj m) kSites

/-- The gate cluster of step `m`. -/
abbrev stepGate (m : ℕ) : GateCluster (stepAt m) 2 :=
  mapGC (stepIso m).e kGate

lemma kSites_col : ∀ p ∈ kSites, 1 ≤ p 0 ∧ p 0 ≤ 13 ∧ (p 0 = 1 → p = sq 1 1 ∨ p = sq 1 3) ∧
    (p 0 = 13 → p = sq 13 1 ∨ p = sq 13 3) := by
  decide

lemma kGate_CM_col : ∀ p ∈ kGate.CM, 2 ≤ (p : Site 2) 0 ∧ (p : Site 2) 0 ≤ 12 := by
  decide

lemma kSymbols_col : ∀ p ∈ kSymbols, p 0 ≤ 12 := by
  decide

lemma stepIdx_stepMap (m : ℕ) (p : Site 2) (h2 : 2 ≤ p 0) (h13 : p 0 ≤ 13) :
    stepIdx (stepMap m p) = m := by
  rw [stepIdx, stepMap_zero']
  omega

lemma stepUnmap_stepMap (m : ℕ) (p : Site 2) : stepUnmap m (stepMap m p) = p := by
  refine site2_ext ?_ ?_
  · simp [stepUnmap, stepMap, ZZPATTERN.sq]
  · simp only [stepUnmap, stepMap, ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> ring

/-- `ladderDir` at a site of step `m` (column `2`–`13` of the step) is the step's direction. -/
lemma ladderDir_stepMap (φ g : ℝ) (s : Site 2 → Fin 2) (m : ℕ) (p : Site 2) (h2 : 2 ≤ p 0)
    (h13 : p 0 ≤ 13) :
    ladderDir φ g s (stepMap m p) = kDir φ g (kExps s m) (fun q => s (stepMap m q)) p := by
  rw [ladderDir, stepIdx_stepMap m p h2 h13, stepUnmap_stepMap]

/-! ## Steps with any direction function (for reuse)

For reuse (item ANGLEERROR), the `M`-step induction is proved for any step: a direction function `D`
(the step's pattern, given the incoming byproduct and the step's outcomes in its own coordinates)
whose pattern realizes `U'_Σ V U_Σ†` on Fig. S3(a), and which measures the outputs `(13,1)`, `(13,3)`
along `x̂` (they are the next step's inputs). `ladderDir` is `ladderDirG (kDir φ g)`. -/

/-- A step's direction function: incoming byproduct, the step's outcomes, a site of Fig. S3(a). -/
abbrev StepDir : Type :=
  Exps → (Site 2 → Fin 2) → Site 2 → EuclideanSpace ℝ (Fin 3)

/-- **The directions of the `M`-step pattern built from `D`**, read as `ladderDir` reads `kDir`. -/
def ladderDirG (D : StepDir) (s : Site 2 → Fin 2) (a : Site 2) : EuclideanSpace ℝ (Fin 3) :=
  D (kExps s (stepIdx a)) (fun p => s (stepMap (stepIdx a) p)) (stepUnmap (stepIdx a) a)

lemma ladderDir_eq_G (φ g : ℝ) (s : Site 2 → Fin 2) : ladderDir φ g s = ladderDirG (kDir φ g) s :=
  rfl

lemma ladderDirG_stepMap (D : StepDir) (s : Site 2 → Fin 2) (m : ℕ) (p : Site 2) (h2 : 2 ≤ p 0)
    (h13 : p 0 ≤ 13) : ladderDirG D s (stepMap m p) = D (kExps s m) (fun q => s (stepMap m q)) p := by
  rw [ladderDirG, stepIdx_stepMap m p h2 h13, stepUnmap_stepMap]

/-- **Step `m` on its sites**, with the byproduct of the first `m` steps coming in. -/
theorem stepAt_realizes_gen (D : StepDir) (V : Op 2)
    (hD : ∀ e s, Realizes kSites kGate (fun a => D e s a) (fun a => s a)
      (uSigma (stepOut e s) * V * (uSigma e)ᴴ)) (s : Site 2 → Fin 2) (m : ℕ) :
    Realizes (stepAt m) (stepGate m) (fun b => ladderDirG D s b) (fun b => s b)
      (uSigma (kExps s (m + 1)) * V * (uSigma (kExps s m))ᴴ) := by
  have h := hD (kExps s m) (fun q => s (stepMap m q))
  have h' : Realizes kSites kGate (fun a => ladderDirG D s (stepMap m a))
      (fun a => s (stepMap m a)) (uSigma (kExps s (m + 1)) * V * (uSigma (kExps s m))ᴴ) := by
    refine realizes_congr_r (fun a ha => ?_) h
    obtain ⟨h2, h12⟩ := kGate_CM_col a ha
    rw [ladderDirG_stepMap D s m a h2 (by omega)]
  have := realizes_transport (stepIso m) (stepMap m) (fun _ => rfl) (fun b => ladderDirG D s b)
    s h'
  exact this

/-! ## The geometry of the joins -/

lemma mem_ladder {M : ℕ} {a : Site 2} : a ∈ ladder M ↔ ∃ m < M, ∃ p ∈ kSites, stepMap m p = a := by
  simp [ladder, Finset.mem_biUnion]

lemma ladderOut_eq (k : ℕ) (i : Fin 2) : ladderOut (k + 1) i = stepMap k (sq 13 (3 - 2 * ((i : ℕ) : ℤ))) := by
  rw [ladderOut, Nat.add_sub_cancel]

/-- The outputs of `k + 1` steps are the inputs of step `k + 1`. -/
lemma ladderOut_eq_inp (k : ℕ) (i : Fin 2) :
    ladderOut (k + 1) i = stepMap (k + 1) (sq 1 (2 * ((i : ℕ) : ℤ) + 1)) := by
  rw [ladderOut_eq]
  refine site2_ext ?_ ?_
  · simp only [stepMap_zero']
    simp only [ZZPATTERN.sq, Matrix.cons_val_zero]
    push_cast
    ring
  · simp only [stepMap_one', ZZPATTERN.sq, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> omega

/-- Every site of `k + 1` steps lies in columns `1, …, 12k + 13`, and those in the last column are the
outputs. -/
lemma ladder_le (k : ℕ) (a : Site 2) (ha : a ∈ ladder (k + 1)) :
    1 ≤ a 0 ∧ a 0 ≤ 12 * (k : ℤ) + 13 ∧
      (a 0 = 12 * (k : ℤ) + 13 → a = ladderOut (k + 1) 0 ∨ a = ladderOut (k + 1) 1) := by
  obtain ⟨m, hm, p, hp, rfl⟩ := mem_ladder.1 ha
  obtain ⟨h1, h13, -, hp13⟩ := kSites_col p hp
  rw [stepMap_zero']
  refine ⟨by omega, by omega, fun h => ?_⟩
  have hmk : m = k := by omega
  have hp0 : p 0 = 13 := by subst hmk; omega
  subst hmk
  rcases hp13 hp0 with rfl | rfl
  · right
    rw [ladderOut_eq]
    norm_num
  · left
    rw [ladderOut_eq]
    norm_num

/-- Every site of step `k + 1` lies in columns `12k + 13` and after, and those in the first column are
its inputs. -/
lemma stepAt_ge (k : ℕ) (b : Site 2) (hb : b ∈ stepAt (k + 1)) :
    12 * (k : ℤ) + 13 ≤ b 0 ∧ (b 0 = 12 * (k : ℤ) + 13 → b = ladderOut (k + 1) 0 ∨ b = ladderOut (k + 1) 1) := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hb
  obtain ⟨h1, -, hp1, -⟩ := kSites_col p hp
  simp only [Function.Embedding.coeFn_mk, stepMap_zero']
  refine ⟨by push_cast; omega, fun h => ?_⟩
  have hp0 : p 0 = 1 := by push_cast at h; omega
  rcases hp1 hp0 with rfl | rfl
  · left
    rw [ladderOut_eq_inp]
    norm_num
  · right
    rw [ladderOut_eq_inp]
    norm_num

lemma not_mem_gamma_of_col {v : Site 2} (h : v 0 ≠ 0 ∧ v 0 ≠ 1) : v ∉ gamma 2 := by
  rw [mem_gamma2]
  omega

lemma ladderOut_mem_stepAt (k : ℕ) (i : Fin 2) : ladderOut (k + 1) i ∈ stepAt (k + 1) := by
  rw [ladderOut_eq_inp]
  exact Finset.mem_map_of_mem _ (by fin_cases i <;> decide)

lemma ladder_succ (k : ℕ) : ladder (k + 2) = ladder (k + 1) ∪ stepAt (k + 1) := by
  rw [ladder, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  rfl

/-- The directions at the inputs of step `k + 1` (the outputs `(13,1)`, `(13,3)` of step `k`) are `x̂`. -/
lemma ladderDirG_inp (D : StepDir) (hx : ∀ e s, D e s (sq 13 1) = xDir ∧ D e s (sq 13 3) = xDir)
    (s : Site 2 → Fin 2) (k : ℕ) (i : Fin 2) : ladderDirG D s (ladderOut (k + 1) i) = xDir := by
  rw [ladderOut_eq, ladderDirG_stepMap D s k _ (by simp [ZZPATTERN.sq]) (by simp [ZZPATTERN.sq])]
  fin_cases i
  · exact (hx _ _).2
  · exact (hx _ _).1

/-! ## The induction -/

lemma kExps_zero (s : Site 2 → Fin 2) : kExps s 0 = 0 :=
  rfl

theorem ladder_gen_aux (D : StepDir) (V : Op 2)
    (hD : ∀ e s, Realizes kSites kGate (fun a => D e s a) (fun a => s a)
      (uSigma (stepOut e s) * V * (uSigma e)ᴴ))
    (hx : ∀ e s, D e s (sq 13 1) = xDir ∧ D e s (sq 13 3) = xDir) (s : Site 2 → Fin 2) :
    ∀ (k : ℕ), Realizes (ladder (k + 1)) (ladderGate (k + 1) (by omega)) (fun a => ladderDirG D s a)
      (fun a => s a) (uSigma (kExps s (k + 1)) * V ^ (k + 1)) := by
  obtain ⟨-, hCO, -⟩ := CLUSTER2DUNIV.statement
  intro k
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    have h1 : stepAt 0 = ladder 1 := by
      rw [ladder, Finset.range_one, Finset.singleton_biUnion]
    have h := realizes_eqSet h1 (fun b => ladderDirG D s b) s (stepAt_realizes_gen D V hD s 0)
    rw [kExps_zero, uSigma_zero, Matrix.conjTranspose_one, Matrix.mul_one] at h
    convert h using 1
    refine gc_ext (fun i => Subtype.ext ?_) (fun i => Subtype.ext ?_)
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
  | succ k ih =>
    have hov : ∀ a ∈ ladder (k + 1), a ∈ stepAt (k + 1) →
        ∃ i, (((ladderGate (k + 1) (by omega)).out i : ladder (k + 1)) : Site 2) = a := by
      intro a ha hb
      obtain ⟨-, hle, hout⟩ := ladder_le k a ha
      obtain ⟨hge, -⟩ := stepAt_ge k a hb
      rcases hout (le_antisymm hle hge) with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
    have hio : ∀ i, (((ladderGate (k + 1) (by omega)).out i : ladder (k + 1)) : Site 2) =
        ((stepGate (k + 1)).inp i : stepAt (k + 1)) := by
      intro i
      change ladderOut (k + 1) i = stepMap (k + 1) (kGate.inp i)
      rw [ladderOut_eq_inp]
      fin_cases i <;> rfl
    have houts : ∀ i j, (((ladderGate (k + 1) (by omega)).out j : ladder (k + 1)) : Site 2) -
        ((ladderGate (k + 1) (by omega)).out i : ladder (k + 1)) ∉ gamma 2 := by
      intro i j
      change ladderOut (k + 1) j - ladderOut (k + 1) i ∉ gamma 2
      rw [mem_gamma2, ladderOut_eq, ladderOut_eq]
      simp only [Pi.sub_apply, stepMap_zero', stepMap_one', ZZPATTERN.sq, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      fin_cases i <;> fin_cases j <;> simp <;> split_ifs <;> omega
    have hcross : ∀ a ∈ ladder (k + 1), a ∉ stepAt (k + 1) → ∀ b ∈ stepAt (k + 1),
        b ∉ ladder (k + 1) → b - a ∉ gamma 2 ∧ a - b ∉ gamma 2 := by
      intro a ha ha' b hb hb'
      obtain ⟨-, hle, hout⟩ := ladder_le k a ha
      obtain ⟨hge, hinp⟩ := stepAt_ge k b hb
      have ha2 : a 0 ≤ 12 * (k : ℤ) + 12 := by
        by_contra hc
        rcases hout (by omega) with h | h <;> exact ha' (h ▸ ladderOut_mem_stepAt k _)
      have hb2 : 12 * (k : ℤ) + 14 ≤ b 0 := by
        by_contra hc
        rcases hinp (by omega) with h | h <;> exact hb' (h ▸ ladderOut_mem (by omega : 1 ≤ k + 1) _)
      exact ⟨not_mem_gamma_of_col (by simp only [Pi.sub_apply]; omega),
        not_mem_gamma_of_col (by simp only [Pi.sub_apply]; omega)⟩
    have hst := stepAt_realizes_gen D V hD s (k + 1)
    have hcat := hCO 2 2 _ _ _ _ hov _ _ _ _ _ _ hio houts hcross ih hst
    rw [seqDir_val _ _ (fun b hb => ?_), glue_val] at hcat
    · have h := realizes_eqSet (ladder_succ k).symm (fun b => ladderDirG D s b) s hcat
      have hU : uSigma (kExps s (k + 1 + 1)) * V * (uSigma (kExps s (k + 1)))ᴴ *
          (uSigma (kExps s (k + 1)) * V ^ (k + 1)) =
          uSigma (kExps s (k + 1 + 1)) * V ^ (k + 1 + 1) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (uSigma _)ᴴ, uSigma_conjTranspose_mul,
          Matrix.one_mul, Matrix.mul_assoc, ← pow_succ']
      rw [hU] at h
      convert h using 1
      refine gc_ext (fun i => Subtype.ext ?_) (fun i => Subtype.ext ?_)
      · rfl
      · change ladderOut (k + 2) i = stepMap (k + 1) (kGate.out i)
        rw [show k + 2 = k + 1 + 1 by ring, ladderOut_eq]
        fin_cases i <;> rfl
    · obtain ⟨i, hi⟩ : ∃ i, (stepGate (k + 1)).inp i = b := by
        simpa [GateCluster.CI] using hb
      rw [← hi]
      change ladderDirG D s (stepMap (k + 1) (kGate.inp i)) = xDir
      rw [← ladderDirG_inp D hx s k i, ladderOut_eq_inp]
      fin_cases i <;> rfl

/-- **`M` steps of any step** (for reuse by item ANGLEERROR): if a step's pattern `D` realizes
`U'_Σ V U_Σ†` on Fig. S3(a) for every incoming byproduct and outcome string, and measures the outputs
along `x̂`, then the `M`-step pattern built from `D` realizes `U_Σ V^M` (`U_Σ` of the last step). -/
theorem ladder_generic (D : StepDir) (V : Op 2)
    (hD : ∀ e s, Realizes kSites kGate (fun a => D e s a) (fun a => s a)
      (uSigma (stepOut e s) * V * (uSigma e)ᴴ))
    (hx : ∀ e s, D e s (sq 13 1) = xDir ∧ D e s (sq 13 3) = xDir) (s : Site 2 → Fin 2) (M : ℕ)
    (hM : 1 ≤ M) :
    Realizes (ladder M) (ladderGate M hM) (fun a => ladderDirG D s a) (fun a => s a)
      (uSigma (kExps s M) * V ^ M) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  exact ladder_gen_aux D V hD hx s k

/-- **`M` steps of Fig. S3(a)** (the Kitaev chain). -/
theorem ladder_realizes (φ g : ℝ) (s : Site 2 → Fin 2) (k : ℕ) :
    Realizes (ladder (k + 1)) (ladderGate (k + 1) (by omega)) (fun a => ladderDir φ g s a)
      (fun a => s a) (uSigma (kExps s (k + 1)) * ug φ g ^ (k + 1)) :=
  ladder_gen_aux (kDir φ g) (ug φ g) (step_realizes φ g)
    (fun e s => ⟨kDir_x _ _ _ _ (by decide), kDir_x _ _ _ _ (by decide)⟩) s k

/-! ## Unitarity and nonzero outputs (MBS-9) -/

lemma trotterStep_mem (N : ℕ) (w μ t : ℝ) (M : ℕ) :
    trotterStep N w μ t M ∈ unitaryGroup (Qubits N) ℂ := by
  refine Submonoid.mul_mem _ (Submonoid.list_prod_mem _ ?_) (Submonoid.list_prod_mem _ ?_)
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact pauliRot_mem _ _
    · exact Submonoid.one_mem _
  · intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact pauliRot_mem _ _

lemma uSigma_mem (e : Exps) : uSigma e ∈ unitaryGroup (Qubits 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact uSigma_mul_conjTranspose e

/-- **A gate simulation of a unitary gives a nonzero output for every nonzero input** (the factor `μ`
of `Realizes` is nonzero). -/
theorem gadgetOut_ne_zero {d n : ℕ} {C : Finset (Site d)} {g : GateCluster C n}
    {r : C → EuclideanSpace ℝ (Fin 3)} {s : C → Fin 2} {U : Op n}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (h : Realizes C g r s U) (ψ : State n) (hψ : ψ ≠ 0) :
    gadgetOut C g r s ψ ≠ 0 := by
  classical
  obtain ⟨μ, hμ, hout⟩ := h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hμ
  have hUψ : act U ψ ≠ 0 := by
    intro h0
    apply hψ
    have h1 : act (star U * U) ψ = ψ := by
      rw [(mem_unitaryGroup_iff'.1 hU), act_one, one_apply_eq_self]
    rw [act_mul, mul_apply_eq_comp, h0, map_zero] at h1
    exact h1.symm
  obtain ⟨z, hz⟩ : ∃ z, act U ψ z ≠ 0 := by
    by_contra hc
    apply hUψ
    ext z
    by_contra hz
    exact hc ⟨z, by simpa using hz⟩
  let x : VQubits C := fun a =>
    if h : ∃ i, g.out i = a then z (Classical.choose h) else y ⟨a, fun ha => h (by
      simpa [GateCluster.CO] using ha)⟩
  have hxo : (fun i => x (g.out i)) = z := by
    funext i
    have hex : ∃ j, g.out j = g.out i := ⟨i, rfl⟩
    simp only [x, dite_eq_left hex]
    rw [g.out.injective (Classical.choose_spec hex)]
  have hxy : (fun a : {a // a ∉ g.CO} => x a.1) = y := by
    funext a
    have hne : ¬ ∃ i, g.out i = a.1 := fun ⟨i, hi⟩ => a.2 (by
      rw [← hi]
      simp [GateCluster.CO])
    simp only [x, dite_eq_right hne]
  intro h0
  have := hout ψ x
  rw [h0, hxo, hxy] at this
  exact mul_ne_zero hy hz (by simpa using this.symm)

theorem ladderThm : Ladder := by
  intro w μ t M hM _ _ s
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := ladder_realizes (phiM w t (k + 1)) (gMu w μ) s k
  rw [← trotterStep_two'] at h
  refine ⟨h, fun ψ hψ => gadgetOut_ne_zero ?_ h ψ hψ⟩
  exact Submonoid.mul_mem _ (uSigma_mem _) (Submonoid.pow_mem _ (trotterStep_mem 2 w μ t _) _)

end

end QCertBench.KITAEVMBQC
