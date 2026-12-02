import QCertBench.LOCALCOMP.Rot
import QCertBench.LOCALCOMP.Graph
import QCertBench.GRAPHSTATE.Main

/-!
# LOCALCOMP: the LC unitary and its conjugation of the `K_c` (proof)

`U^τ_a` is the site product of `lcFactor G a v` (`e^{−iπ/4 σ_x}` at `a`, `e^{iπ/4 σ_z}` on `N_a`,
`1` elsewhere), so conjugating the vertex Pauli string `K_c` is done site by site, with the table

* `e^{−iπ/4 σ_x}`: `σ_x ↦ σ_x`, `1 ↦ 1`, `σ_z ↦ −i σ_x σ_z`;
* `e^{iπ/4 σ_z}`: `σ_z ↦ σ_z`, `1 ↦ 1`, `σ_x ↦ i σ_z σ_x`

(HEB04 p. 15: "`(iσ_z^{(b)}) σ_x^{(b)} (−iσ_x^{(a)}) σ_z^{(a)}`"). For `c ∉ N_a` every site is fixed
(HDERVB06 Eq. (44)). For `b ∈ N_a` the sites `a` and `b` give `−iσ_xσ_z` and `iσ_zσ_x`, whose phases
cancel, and every other site agrees with `K'_a K'_b` (HEB04 Eq. (95), with the index set
`(N_b Δ N_a) ∖ {b}`, issue GS-3).
-/

namespace QCertBench.LOCALCOMP

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.GRAPHSTATE

noncomputable section

universe u

/-! ## The one-site table -/

lemma Bx_conj_X : expPauli (-(Real.pi / 4)) 1 * pauliMat 1 * (expPauli (-(Real.pi / 4)) 1)ᴴ =
    pauliMat 1 :=
  conj_expPauli_of_comm (by decide) _

lemma Bx_conj_I : expPauli (-(Real.pi / 4)) 1 * pauliMat 0 * (expPauli (-(Real.pi / 4)) 1)ᴴ =
    pauliMat 0 :=
  conj_expPauli_of_comm (by decide) _

lemma Bx_conj_Z : expPauli (-(Real.pi / 4)) 1 * pauliMat 3 * (expPauli (-(Real.pi / 4)) 1)ᴴ =
    (-Complex.I) • (pauliMat 1 * pauliMat 3) := by
  rw [conj_expPauli_of_anticomm (by decide) (by decide),
    show 2 * -(Real.pi / 4) = -(Real.pi / 2) by ring, expPauli_neg_pi_div_two (by decide),
    Matrix.smul_mul]

lemma Dz_conj_Z : expPauli (Real.pi / 4) 3 * pauliMat 3 * (expPauli (Real.pi / 4) 3)ᴴ =
    pauliMat 3 :=
  conj_expPauli_of_comm (by decide) _

lemma Dz_conj_I : expPauli (Real.pi / 4) 3 * pauliMat 0 * (expPauli (Real.pi / 4) 3)ᴴ =
    pauliMat 0 :=
  conj_expPauli_of_comm (by decide) _

lemma Dz_conj_X : expPauli (Real.pi / 4) 3 * pauliMat 1 * (expPauli (Real.pi / 4) 3)ᴴ =
    Complex.I • (pauliMat 3 * pauliMat 1) := by
  rw [conj_expPauli_of_anticomm (by decide) (by decide),
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, expPauli_pi_div_two (by decide), Matrix.smul_mul]

lemma one_conj (k : Fin 4) : (1 : Matrix (Fin 2) (Fin 2) ℂ) * pauliMat k * 1ᴴ = pauliMat k := by
  simp

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)

/-! ## `U^τ_a` as a site product -/

/-- The one-site factors of `U^τ_a`: `e^{−iπ/4 σ_x}` at `a`, `e^{iπ/4 σ_z}` on `N_a`, `1` elsewhere. -/
def lcFactor (v : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  if v = a then expPauli (-(Real.pi / 4)) 1 else if G.Adj a v then expPauli (Real.pi / 4) 3 else 1

omit [Fintype V] in
lemma lcFactor_self : lcFactor G a a = expPauli (-(Real.pi / 4)) 1 := by
  simp [lcFactor]

omit [Fintype V] in
lemma lcFactor_of_adj {v : V} (h : G.Adj a v) : lcFactor G a v = expPauli (Real.pi / 4) 3 := by
  simp [lcFactor, h, (G.ne_of_adj h).symm]

omit [Fintype V] in
lemma lcFactor_of_not {v : V} (hv : v ≠ a) (h : ¬ G.Adj a v) : lcFactor G a v = 1 := by
  simp [lcFactor, h, hv]

/-- **`U^τ_a` is the tensor product of its one-site factors.** -/
theorem lcOp_eq_siteProd : lcOp G a = siteProd (lcFactor G a) := by
  rw [lcOp, onSite_eq_siteProd, onSet, siteProd_mul]
  apply siteProd_congr
  intro v
  by_cases hv : v = a
  · rw [hv]
    simp [lcFactor]
  · simp [lcFactor, hv, SimpleGraph.mem_neighborFinset]

omit [Fintype V] in
lemma isLocalCliff_lcFactor (v : V) : IsLocalCliff (lcFactor G a v) := by
  unfold lcFactor
  split_ifs
  · exact isLocalCliff_expPauli (by decide) (Or.inr rfl)
  · exact isLocalCliff_expPauli (by decide) (Or.inl rfl)
  · exact isLocalCliff_one

theorem lcOp_mem_unitaryGroup : lcOp G a ∈ unitaryGroup (VQubits V) ℂ := by
  rw [lcOp_eq_siteProd]
  exact siteProd_mem_unitaryGroup fun v => (isLocalCliff_lcFactor G a v).1

lemma lcOp_conjTranspose_mul : (lcOp G a)ᴴ * lcOp G a = 1 :=
  mem_unitaryGroup_iff'.1 (lcOp_mem_unitaryGroup G a)

lemma lcOp_mul_conjTranspose : lcOp G a * (lcOp G a)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (lcOp_mem_unitaryGroup G a)

/-- **`U^τ_a ∝ √K_a`**: `(U^τ_a)² = c K_a` with `|c| = 1` (here `c = −i · i^{|N_a|}`). -/
theorem lcOp_sq : ∃ c : ℂ, ‖c‖ = 1 ∧ lcOp G a * lcOp G a = c • corrOp G a := by
  let c : V → ℂ := fun v => if v = a then -Complex.I else if G.Adj a v then Complex.I else 1
  have hv : ∀ v, lcFactor G a v * lcFactor G a v = c v • pauliMat (corrLabel G a v) := by
    intro v
    simp only [lcFactor, c, corrLabel]
    split_ifs
    · exact expPauli_neg_quarter_sq (by decide)
    · exact expPauli_quarter_sq (by decide)
    · simp [pauliMat_zero]
  refine ⟨∏ v, c v, ?_, ?_⟩
  · rw [norm_prod]
    refine Finset.prod_eq_one fun v _ => ?_
    simp only [c]
    split_ifs <;> simp
  · rw [lcOp_eq_siteProd, siteProd_mul, siteProd_congr hv, siteProd_smul_factor', corrOp, vPauli]

/-! ## Conjugating the correlation operators (HDERVB06 Eq. (44); HEB04 Eqs. (94)–(95)) -/

/-- **`U^τ_a K_c (U^τ_a)† = K_c = K'_c` for `c ∉ N_a`** (HDERVB06 Eq. (44), HEB04 Eq. (94)). -/
theorem conj_corrOp_of_not_adj {c : V} (hc : ¬ G.Adj a c) :
    lcOp G a * corrOp G c * (lcOp G a)ᴴ = corrOp (localComp G a) c := by
  rw [lcOp_eq_siteProd, corrOp, corrOp, vPauli, vPauli, siteProd_conjTranspose, siteProd_mul,
    siteProd_mul]
  apply siteProd_congr
  intro v
  have hlab : corrLabel (localComp G a) c v = corrLabel G c v := by
    simp only [corrLabel, localComp_adj_of_not G a (fun h => hc h.1)]
  rw [hlab]
  by_cases hva : v = a
  · rw [hva, lcFactor_self]
    by_cases hac : a = c
    · have : corrLabel G c a = 1 := by simp [corrLabel, hac]
      rw [this]
      exact Bx_conj_X
    · have hca : ¬ G.Adj c a := fun h => hc h.symm
      have : corrLabel G c a = 0 := by
        simp [corrLabel, hac, hca]
      rw [this]
      exact Bx_conj_I
  · by_cases hav : G.Adj a v
    · rw [lcFactor_of_adj G a hav]
      have hvc : v ≠ c := fun h => hc (h ▸ hav)
      by_cases hcv : G.Adj c v
      · have : corrLabel G c v = 3 := by simp [corrLabel, hvc, hcv]
        rw [this]
        exact Dz_conj_Z
      · have : corrLabel G c v = 0 := by simp [corrLabel, hvc, hcv]
        rw [this]
        exact Dz_conj_I
    · rw [lcFactor_of_not G a hva hav]
      exact one_conj _

/-- **`U^τ_a K_b (U^τ_a)† = K'_a K'_b` for `b ∈ N_a`** (HDERVB06 p. 21; HEB04 Eq. (95)). -/
theorem conj_corrOp_of_adj {b : V} (hb : G.Adj a b) :
    lcOp G a * corrOp G b * (lcOp G a)ᴴ =
      corrOp (localComp G a) a * corrOp (localComp G a) b := by
  have hab : a ≠ b := G.ne_of_adj hb
  have hba : G.Adj b a := hb.symm
  let c : V → ℂ := fun v => if v = a then -Complex.I else if v = b then Complex.I else 1
  have key : ∀ v, lcFactor G a v * pauliMat (corrLabel G b v) * (lcFactor G a v)ᴴ =
      c v • (pauliMat (corrLabel (localComp G a) a v) *
        pauliMat (corrLabel (localComp G a) b v)) := by
    intro v
    by_cases hva : v = a
    · rw [hva, lcFactor_self]
      have h1 : corrLabel G b a = 3 := by simp [corrLabel, hab, hba]
      have h2 : corrLabel (localComp G a) a a = 1 := by simp [corrLabel]
      have h3 : corrLabel (localComp G a) b a = 3 := by
        simp [corrLabel, hab, localComp_adj_right, hba]
      have h4 : c a = -Complex.I := by simp [c]
      rw [h1, h2, h3, h4]
      exact Bx_conj_Z
    · by_cases hvb : v = b
      · rw [hvb, lcFactor_of_adj G a hb]
        have h1 : corrLabel G b b = 1 := by simp [corrLabel]
        have h2 : corrLabel (localComp G a) a b = 3 := by
          simp [corrLabel, hab.symm, localComp_adj_left, hb]
        have h3 : corrLabel (localComp G a) b b = 1 := by simp [corrLabel]
        have h4 : c b = Complex.I := by simp [c, hab.symm]
        rw [h1, h2, h3, h4]
        exact Dz_conj_X
      · have hc : c v = 1 := by simp [c, hva, hvb]
        rw [hc, one_smul]
        by_cases hav : G.Adj a v
        · rw [lcFactor_of_adj G a hav]
          have h2 : corrLabel (localComp G a) a v = 3 := by
            simp [corrLabel, hva, localComp_adj_left, hav]
          have hτ : (localComp G a).Adj b v ↔ ¬ G.Adj b v := by
            rw [localComp_adj_of_mem G a hb hav]
            exact ⟨fun h => h.2, fun h => ⟨Ne.symm hvb, h⟩⟩
          by_cases hbv : G.Adj b v
          · have h1 : corrLabel G b v = 3 := by simp [corrLabel, hvb, hbv]
            have h3 : corrLabel (localComp G a) b v = 0 := by simp [corrLabel, hvb, hτ, hbv]
            rw [h1, h2, h3, pauliMat_zero, Matrix.mul_one]
            exact Dz_conj_Z
          · have h1 : corrLabel G b v = 0 := by simp [corrLabel, hvb, hbv]
            have h3 : corrLabel (localComp G a) b v = 3 := by simp [corrLabel, hvb, hτ, hbv]
            rw [h1, h2, h3, pauliMat_mul_self]
            exact Dz_conj_I
        · rw [lcFactor_of_not G a hva hav, one_conj]
          have h2 : corrLabel (localComp G a) a v = 0 := by
            simp [corrLabel, hva, localComp_adj_left, hav]
          have h3 : corrLabel (localComp G a) b v = corrLabel G b v := by
            simp only [corrLabel, localComp_adj_of_not G a (fun h => hav h.2)]
          rw [h2, h3, pauliMat_zero, Matrix.one_mul]
  rw [lcOp_eq_siteProd, corrOp, corrOp, corrOp, vPauli, vPauli, vPauli, siteProd_conjTranspose,
    siteProd_mul, siteProd_mul, siteProd_mul, siteProd_congr key, siteProd_smul_factor']
  have hprod : ∏ v, c v = 1 := by
    rw [Finset.prod_eq_mul a b hab (fun v _ h => by simp [c, h.1, h.2]) (by simp) (by simp)]
    simp [c, hab.symm]
  rw [hprod, one_smul]

end

end QCertBench.LOCALCOMP
