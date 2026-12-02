import QCertBench.KITAEVGEN.Place

/-!
# KITAEVGEN: the `M`-step pattern (the claim `Chain`)

The pattern is built panel by panel, step by step, from idle wires on the inputs of step 0 (item
KITAEVCHAIN's `Idle`): panel `(m, j)`, placed in the glued graph (`placed_panel`), is glued (`Gluing`)
on the wires `j − 1, j`. After the panels `(m', j') ≤ (m, J)` (`pref`), the pattern has the qubits `accC`
and edges `accE`, its wire `k` ends at `front N m J k`, and it realizes
`frm (fz m J) (fx m J) · pgate J ⋯ pgate 1 · U_g^m`, the frame `fz`, `fx` holding the byproducts met so
far (`stage`). A panel changes the frame only on its two wires (`frame_step`); after the last panel of
step `m` the frame is (S52), the incoming byproduct of step `m + 1` (`kExpsN`), and the product of the
panels' gates is `U_g` (item KITAEVCHAIN's `decomposition`). After the last step the pattern is `kPat`.
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.CLUSTER QCertBench.GADGETTHM
  QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

/-! ## The panels glued so far -/

/-- The panels of the steps before `m`, and panels `1, …, J` of step `m`. -/
def pref (N m J : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range m ×ˢ Finset.Icc 1 (N - 1) ∪ {m} ×ˢ Finset.Icc 1 J

/-- The inputs of step 0, the idle wires the pattern starts from. -/
def kIn0 (N : ℕ) : Fin N ↪ KQ :=
  ⟨fun k => kInAt N 0 k, fun _ _ h => Fin.ext (kInAt_zero_injective N h)⟩

/-- The qubits after the panels `pref N m J`. -/
def accC (N m J : ℕ) : Finset KQ :=
  Finset.univ.map (kIn0 N) ∪ (pref N m J).biUnion fun i => (kPanel N i.1 i.2).verts

/-- The edges after the panels `pref N m J`. -/
def accE (N m J : ℕ) : Finset (Sym2 KQ) :=
  ∅ ∪ (pref N m J).biUnion fun i => (kPanel N i.1 i.2).edges

lemma pref_succ (N m J : ℕ) : pref N m (J + 1) = pref N m J ∪ {(m, J + 1)} := by
  ext ⟨a, b⟩
  simp only [pref, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_singleton, Prod.mk.injEq]
  omega

lemma pref_next (N m : ℕ) : pref N m (N - 1) = pref N (m + 1) 0 := by
  ext ⟨a, b⟩
  simp only [pref, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_singleton]
  omega

lemma pref_last (N M : ℕ) (hM : 1 ≤ M) : pref N (M - 1) (N - 1) = kIdx N M := by
  ext ⟨a, b⟩
  simp only [pref, kIdx, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Finset.mem_singleton]
  omega

lemma accC_succ (N m J : ℕ) : accC N m (J + 1) = accC N m J ∪ (kPanel N m (J + 1)).verts := by
  rw [accC, accC, pref_succ, Finset.union_biUnion, Finset.singleton_biUnion, Finset.union_assoc]

lemma accE_succ (N m J : ℕ) : accE N m (J + 1) = accE N m J ∪ (kPanel N m (J + 1)).edges := by
  rw [accE, accE, pref_succ, Finset.union_biUnion, Finset.singleton_biUnion, Finset.union_assoc]

/-! ## Where the wires end, and the byproducts met so far -/

/-- The qubit at the end of wire `k` after the panels `pref N m J`. -/
def front (N m J k : ℕ) : KQ :=
  if k < J then (m, k + 1, sq 13 3)
  else if k = J ∧ 1 ≤ J then (if J = N - 1 then (m, J, sq 13 1) else (m, J, sq 9 1))
  else kInAt N m k

/-- The `Z` exponent on wire `k` after the panels `pref N m J`: (S52) for the wires done in step `m`, the
byproduct carried out of panel `J`, and the incoming byproduct of step `m` on the others. -/
def fz (N : ℕ) (s : KQ → Fin 2) (m J k : ℕ) : Fin 2 :=
  if k < J then sZUp N (k + 1) (kExpsN N s m) (kOutcomes N m s (k + 1)) (kOutcomes N m s k)
  else if k = J ∧ 1 ≤ J then sZLo N J (kExpsN N s m) (kOutcomes N m s J)
  else (kExpsN N s m).z k

/-- The `X` exponent on wire `k` after the panels `pref N m J`. -/
def fx (N : ℕ) (s : KQ → Fin 2) (m J k : ℕ) : Fin 2 :=
  if k < J then sXUp N (k + 1) (kExpsN N s m) (kOutcomes N m s (k + 1)) (kOutcomes N m s k)
  else if k = J ∧ 1 ≤ J then sXLo N J (kExpsN N s m) (kOutcomes N m s J)
  else (kExpsN N s m).x k

section Front

variable (N m J : ℕ)

lemma front_zero (k : ℕ) : front N m 0 k = kInAt N m k := by
  simp [front]

lemma front_last (hN : 2 ≤ N) (k : ℕ) (hk : k < N) : front N m (N - 1) k = kOutAt N m k := by
  rw [kOutAt_eq]
  unfold front
  by_cases h1 : k < N - 1
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl, ite_eq_right (by omega)]

lemma kInAt_succ (hN : 2 ≤ N) (k : ℕ) (hk : k < N) : kInAt N (m + 1) k = kOutAt N m k := by
  rw [kOutAt_eq]
  unfold kInAt
  by_cases h0 : k = 0
  · subst h0
    have h : 0 + 1 < N := by omega
    simp [kPlace, h]
  · by_cases h1 : k + 1 < N
    · simp [kPlace, sq_eq_sq, h0, h1]
    · obtain rfl : N = k + 1 := by omega
      simp [kPlace, sq_eq_sq, h0]

lemma front_in (hJ : J + 1 ≤ N - 1) (i : Fin 2) :
    front N m J ((pairW N (J + 1) (by omega) (by omega) i : Fin N) : ℕ) = kPlace N m (J + 1) (pIn (J + 1) i) := by
  fin_cases i
  · show front N m J (J + 1 - 1) = kPlace N m (J + 1) (pIn (J + 1) 0)
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos J with rfl | hJ0
    · simp [front, pIn, kInAt]
    · have h2 : 2 ≤ J + 1 := by omega
      rw [front, ite_eq_right (lt_irrefl J), ite_eq_left ⟨rfl, hJ0⟩, ite_eq_right (show J ≠ N - 1 by omega)]
      show _ = kPlace N m (J + 1) (if J + 1 = 1 then sq 1 1 else sq 5 1)
      rw [ite_eq_right (show J + 1 ≠ 1 by omega)]
      simp [kPlace, h2]
  · show front N m J (J + 1) = kPlace N m (J + 1) (pIn (J + 1) 1)
    simp [front, pIn, kInAt]

lemma front_out (hJ : J + 1 ≤ N - 1) (i : Fin 2) :
    front N m (J + 1) ((pairW N (J + 1) (by omega) (by omega) i : Fin N) : ℕ) =
      kPlace N m (J + 1) (pOut N (J + 1) i) := by
  fin_cases i
  · show front N m (J + 1) (J + 1 - 1) = kPlace N m (J + 1) (pOut N (J + 1) 0)
    have h0 : pOut N (J + 1) 0 = sq 13 3 := rfl
    rw [Nat.add_sub_cancel, h0, kPlace_own _ _ _ _ (by decide) (by decide) (by decide)]
    simp [front]
  · show front N m (J + 1) (J + 1) = kPlace N m (J + 1) (pOut N (J + 1) 1)
    rw [front, ite_eq_right (lt_irrefl _), ite_eq_left ⟨rfl, by omega⟩]
    by_cases h : J + 1 = N - 1
    · have h1 : pOut N (J + 1) 1 = sq 13 1 := by simp [pOut, h]
      rw [h1, kPlace_own _ _ _ _ (by decide) (by decide) (by decide), ite_eq_left h]
    · have h1 : pOut N (J + 1) 1 = sq 9 1 := by simp [pOut, h]
      rw [h1, kPlace_own _ _ _ _ (by decide) (by decide) (by decide), ite_eq_right h]

lemma front_off (k : ℕ) (h0 : k ≠ J) (h1 : k ≠ J + 1) : front N m (J + 1) k = front N m J k := by
  unfold front
  by_cases hk : k < J
  · rw [ite_eq_left (by omega), ite_eq_left hk]
  · rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_right (by omega), ite_eq_right (by omega)]

end Front

section Exps

variable (N : ℕ) (s : KQ → Fin 2) (m J : ℕ)

lemma fz_zero (k : ℕ) : fz N s m 0 k = (kExpsN N s m).z k := by
  simp [fz]

lemma fx_zero (k : ℕ) : fx N s m 0 k = (kExpsN N s m).x k := by
  simp [fx]

lemma fz_last (hN : 2 ≤ N) (k : ℕ) (hk : k < N) : fz N s m (N - 1) k = (kExpsN N s (m + 1)).z k := by
  show _ = (stepOutN N (kExpsN N s m) (kOutcomes N m s)).z k
  simp only [stepOutN, fz]
  by_cases h1 : k < N - 1
  · rw [ite_eq_left h1, ite_eq_left (show k + 1 < N by omega)]
  · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (show ¬ k + 1 < N by omega)]

lemma fx_last (hN : 2 ≤ N) (k : ℕ) (hk : k < N) : fx N s m (N - 1) k = (kExpsN N s (m + 1)).x k := by
  show _ = (stepOutN N (kExpsN N s m) (kOutcomes N m s)).x k
  simp only [stepOutN, fx]
  by_cases h1 : k < N - 1
  · rw [ite_eq_left h1, ite_eq_left (show k + 1 < N by omega)]
  · rw [ite_eq_right h1, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right (show ¬ k + 1 < N by omega)]

lemma fzx_off (k : ℕ) (h0 : k ≠ J + 1 - 1) (h1 : k ≠ J + 1) :
    fz N s m (J + 1) k = fz N s m J k ∧ fx N s m (J + 1) k = fx N s m J k := by
  rw [Nat.add_sub_cancel] at h0
  unfold fz fx
  by_cases hk : k < J
  · rw [ite_eq_left (by omega), ite_eq_left hk, ite_eq_left (by omega), ite_eq_left hk]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_right hk, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right hk, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

lemma pout_eq :
    poutF N (J + 1) (kExpsN N s m) (kOutcomes N m s (J + 1)) (kOutcomes N m s (J + 1 - 1)) =
      pp (pz (fz N s m (J + 1) (J + 1 - 1)) (fx N s m (J + 1) (J + 1 - 1)))
        (pz (fz N s m (J + 1) (J + 1)) (fx N s m (J + 1) (J + 1))) := by
  simp [poutF, fz, fx]

lemma pin_eq :
    pinF N (J + 1) (kExpsN N s m) (kOutcomes N m s (J + 1 - 1)) =
      pp (pz (fz N s m J (J + 1 - 1)) (fx N s m J (J + 1 - 1)))
        (pz (fz N s m J (J + 1)) (fx N s m J (J + 1))) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [pinF, fz, fx]
  · simp [pinF, fz, fx, show J ≠ 0 by omega, show 1 ≤ J by omega]

end Exps

/-! ## One more panel -/

/-- **Panel `(m, J + 1)` shares with the pattern so far only its inputs**: every other site of it is a
fresh qubit `(m, J + 1, p)`, and the pattern so far has only qubits named after earlier panels or the
inputs of step 0. -/
lemma hov_panel (N m J : ℕ) :
    ∀ a ∈ accC N m J, a ∈ (kPanel N m (J + 1)).verts → ∃ i, kPlace N m (J + 1) (pIn (J + 1) i) = a := by
  intro a ha hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
  change p ∈ panelSites N (J + 1) at hp
  change kPlace N m (J + 1) p ∈ accC N m J at ha
  show ∃ i, kPlace N m (J + 1) (pIn (J + 1) i) = kPlace N m (J + 1) p
  by_cases h0 : p = pIn (J + 1) 0
  · exact ⟨0, by rw [h0]⟩
  by_cases h1 : p = sq 1 3
  · exact ⟨1, by rw [h1]; rfl⟩
  exfalso
  rw [kPlace_own' N m (J + 1) p hp h0 h1] at ha
  rcases Finset.mem_union.1 ha with hi | hi
  · obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hi
    simp only [kIn0, Function.Embedding.coeFn_mk, kInAt_zero] at hk
    split_ifs at hk
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨-, hJ1, hp1⟩ := hk
      exact h0 (by rw [← hp1]; simp [pIn, ← hJ1])
    · simp only [Prod.mk.injEq] at hk
      exact h1 hk.2.2.symm
  · obtain ⟨⟨m', j'⟩, hi', hm⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hm
    have hle := kPlace_le N m' j' q
    change kPlace N m' j' q = (m, J + 1, p) at hq
    rw [hq] at hle
    simp only [pref, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_singleton] at hi'
    dsimp only at hle
    omega

/-- **Gluing panel `(m, J + 1)`** on the wires `J, J + 1`: the frame changes on these two wires, and the
panel's gate `pgate N (J + 1)` is applied. -/
theorem glue_step (N : ℕ) (φ g : ℝ) (s : KQ → Fin 2) (m J : ℕ) (hJ : J + 1 ≤ N - 1) {X : Op N}
    (h : ∃ A : OPat KQ N, OSpec A (accC N m J) (accE N m J) (fun k => kInAt N 0 k)
        (fun k => front N m J k) ∧
      A.Realizes (chainDir N φ g s) s (frm N (fz N s m J) (fx N s m J) * X)) :
    ∃ A : OPat KQ N, OSpec A (accC N m (J + 1)) (accE N m (J + 1)) (fun k => kInAt N 0 k)
        (fun k => front N m (J + 1) k) ∧
      A.Realizes (chainDir N φ g s) s
        (frm N (fz N s m (J + 1)) (fx N s m (J + 1)) * (pgate N (J + 1) φ g * X)) := by
  obtain ⟨A, hA, hRA⟩ := h
  obtain ⟨B, hB, hRB⟩ := placed_panel N m (J + 1) (by omega) φ g s
  have hj1 : 1 ≤ J + 1 := by omega
  have hjN : J + 1 < N := by omega
  obtain ⟨P, hP, hRP⟩ := glue_spec (pairW N (J + 1) hj1 hjN) hA hB
    (fun i => front_in N m J hJ i) (hov_panel N m J) (placed_noEdge N m (J + 1))
    (fun k => front N m (J + 1) k) (fun i => front_out N m J hJ i)
    (fun k hk => front_off N m J k (fun h => hk ⟨0, Fin.ext (by rw [pairW_zero]; omega)⟩)
      (fun h => hk ⟨1, Fin.ext (by rw [pairW_one]; omega)⟩)) hRA hRB
  refine ⟨P, by rwa [accC_succ, accE_succ], realizes_congr ?_ hRP⟩
  rw [pout_eq, pin_eq, ← Matrix.mul_assoc,
    frame_step (J + 1) hj1 hjN φ g _ _ _ _ (fun k h0 h1 => fzx_off N s m J k h0 h1), Matrix.mul_assoc]

/-! ## The stages -/

/-- **The pattern after the panels `pref N m J`**: its data, and the gate it realizes. -/
def Stage (N : ℕ) (w μ t : ℝ) (M : ℕ) (s : KQ → Fin 2) (m J : ℕ) : Prop :=
  ∃ A : OPat KQ N, OSpec A (accC N m J) (accE N m J) (fun k => kInAt N 0 k) (fun k => front N m J k) ∧
    A.Realizes (chainDir N (phiM w t M) (gMu w μ) s) s
      (frm N (fz N s m J) (fx N s m J) * (stepProd N (phiM w t M) (gMu w μ) J * trotterStep N w μ t M ^ m))

section Stages

variable (N : ℕ) (hN : 2 ≤ N) (w μ t : ℝ) (M : ℕ) (s : KQ → Fin 2)

lemma stage_all (m : ℕ) (h0 : Stage N w μ t M s m 0) : ∀ J, J ≤ N - 1 → Stage N w μ t M s m J := by
  intro J
  induction J with
  | zero => exact fun _ => h0
  | succ J ih =>
    intro hJ
    obtain ⟨A, hA, hR⟩ := glue_step N _ _ s m J hJ (ih (by omega))
    refine ⟨A, hA, realizes_congr ?_ hR⟩
    simp only [stepProd, Matrix.mul_assoc]

lemma stage_base : Stage N w μ t M s 0 0 := by
  have hp : pref N 0 0 = ∅ := by
    ext ⟨a, b⟩
    simp [pref]
  refine ⟨OPat.idle (kIn0 N), ⟨?_, ?_, fun _ => rfl, fun i => ?_⟩, realizes_congr ?_
    (idleWires KQ N (kIn0 N) (chainDir N (phiM w t M) (gMu w μ) s) s)⟩
  · rw [accC, hp, Finset.biUnion_empty, Finset.union_empty]
    rfl
  · rw [accE, hp, Finset.biUnion_empty, Finset.union_empty]
    rfl
  · show kInAt N 0 i = front N 0 0 i
    rw [front_zero]
  · have hf : frm N (fz N s 0 0) (fx N s 0 0) = frm N (fun _ => 0) (fun _ => 0) :=
      pw_congr fun k _ => by rw [fz_zero, fx_zero]; rfl
    rw [hf, frm_zero, stepProd, pow_zero, Matrix.one_mul, Matrix.one_mul]

include hN in
lemma stage_next (m : ℕ) (h : Stage N w μ t M s m (N - 1)) : Stage N w μ t M s (m + 1) 0 := by
  obtain ⟨A, ⟨hC, hE, hi, ho⟩, hR⟩ := h
  refine ⟨A, ⟨by rw [hC, accC, accC, pref_next], by rw [hE, accE, accE, pref_next], hi,
    fun k => by
      rw [ho]
      show front N m (N - 1) k = front N (m + 1) 0 k
      rw [front_last N m hN k k.2, front_zero, kInAt_succ N m hN k k.2]⟩,
    realizes_congr ?_ hR⟩
  have hf : frm N (fz N s m (N - 1)) (fx N s m (N - 1)) = frm N (fz N s (m + 1) 0) (fx N s (m + 1) 0) :=
    pw_congr fun k hk => by rw [fz_last N s m hN k hk, fx_last N s m hN k hk, fz_zero, fx_zero]
  rw [hf, stepProd_eq N hN w μ t M, pow_succ', stepProd, Matrix.one_mul]

include hN in
lemma stage_zero (m : ℕ) : Stage N w μ t M s m 0 := by
  induction m with
  | zero => exact stage_base N w μ t M s
  | succ m ih => exact stage_next N hN w μ t M s m (stage_all N w μ t M s m ih (N - 1) le_rfl)

end Stages

/-! ## The claim `Chain` -/

lemma uSigmaN_mem (N : ℕ) (e : ExpsN) : uSigmaN N e ∈ unitaryGroup (Qubits N) ℂ := by
  rw [uSigmaN_eq]
  exact frm_mem _ _

/-- **The claim `Chain`**: the `M`-step pattern on the glued graph realizes `U_Σ U_g^M`, with nonzero
outputs (issue MBS-9). -/
theorem chain : Chain := by
  intro N M hN hM w μ t _ _ s
  obtain ⟨A, hA, hR⟩ := stage_all N w μ t M s (M - 1) (stage_zero N hN w μ t M s (M - 1)) (N - 1) le_rfl
  have hsub : Finset.univ.map (kIn0 N) ⊆ kVerts N M := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 ha
    exact kInAt_mem hN (by omega) k
  have hspec : OSpec (kPat N M hN hM) (accC N (M - 1) (N - 1)) (accE N (M - 1) (N - 1))
      (fun k => kInAt N 0 k) (fun k => front N (M - 1) (N - 1) k) := by
    refine ⟨?_, ?_, fun _ => rfl, fun k => ?_⟩
    · rw [accC, pref_last N M hM]
      exact (Finset.union_eq_right.2 hsub).symm
    · rw [accE, pref_last N M hM, Finset.empty_union]
      rfl
    · show kOutAt N (M - 1) k = front N (M - 1) (N - 1) k
      rw [front_last N (M - 1) hN k k.2]
  have hRk := realizes_of_spec hA hspec hR
  have hU : uSigmaN N (kExpsN N s M) * trotterStep N w μ t M ^ M =
      frm N (fz N s (M - 1) (N - 1)) (fx N s (M - 1) (N - 1)) *
        (stepProd N (phiM w t M) (gMu w μ) (N - 1) * trotterStep N w μ t M ^ (M - 1)) := by
    have hf : frm N (fz N s (M - 1) (N - 1)) (fx N s (M - 1) (N - 1)) = uSigmaN N (kExpsN N s M) := by
      rw [uSigmaN_eq]
      refine pw_congr fun k hk => ?_
      rw [fz_last N s (M - 1) hN k hk, fx_last N s (M - 1) hN k hk, Nat.sub_add_cancel hM]
    rw [hf, stepProd_eq N hN w μ t M, ← pow_succ', Nat.sub_add_cancel hM]
  rw [← hU] at hRk
  refine ⟨hRk, fun ψ hψ => nonzeroOutput KQ N (kPat N M hN hM) _ s _ ?_ hRk ψ hψ⟩
  exact Submonoid.mul_mem _ (uSigmaN_mem N _) (Submonoid.pow_mem _ (trotterStep_mem N w μ t M) M)

end

end QCertBench.KITAEVGEN
