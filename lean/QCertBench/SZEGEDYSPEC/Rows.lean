import QCertBench.SZEGEDYSPEC.Basic

/-!
# SZEGEDYSPEC: the eigenvectors of the table (Sze04 (36)–(41)) and their converse

* `walk_pair`: Sze04 (36)–(41) for `μ`: if `C a = a`, `R b = b`, `C b = λa`, `R a = λb` and
  `λ(β² + 2λβ + 1) = 0`, then `μ(a + βb) = −(1 + 2βλ)(a + βb)`.
* `tauPlus_eq`, `tauMinus_eq`, `beta_plus`, `beta_minus`: `τ±` is `ã + βb̃` with `β = −λ ± i√(1 − λ²)`,
  a root of `β² + 2λβ + 1`, and `−(1 + 2βλ)` is the row-2 (row-3) eigenvalue.
* `relations`: for `μy = zy`, with `p = Cy`, `q = Ry`: `(z − 1)y = 4Rp − 2q − 2p`,
  `Rp = ((z + 1)/2) q` and `(z + 1)p = 2z Cq`; these are (34)–(35) up to scaling, the local
  derivation that replaces the count on p. 24 (reading choice R11).
* `reverse_row`: so `y = ã + βb̃` for some `(a, b) ∈ S_λ`.
* `eig_one_iff`, `eig_neg_one_iff`: the rows for `1` and `−1`.
-/

namespace QCertBench.SZEGEDYSPEC

open scoped InnerProductSpace ComplexConjugate
open Matrix
open QCertBench.JORDANROT (refl reflProd)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {v : ι → H} {w : κ → H}

/-- **Sze04 (36)–(41)**, for `μ = (2R − I)(2C − I)`. -/
theorem walk_pair {a b : H} {l β : ℂ} (hCa : proj v a = a) (hRb : proj w b = b)
    (hCb : proj v b = l • a) (hRa : proj w a = l • b) (hβ : l * (β ^ 2 + 2 * l * β + 1) = 0) :
    walkOp v w (a + β • b) = (-(1 + 2 * β * l)) • (a + β • b) := by
  have key : walkOp v w (a + β • b) =
      (-(1 + 2 * β * l)) • a + (2 * l + 4 * β * l ^ 2 - β) • b := by
    rw [walkOp_eq]
    simp only [map_add, map_smul, hCa, hCb, hRa, hRb, smul_smul]
    module
  rw [key, show (2 * l + 4 * β * l ^ 2 - β) = (-(1 + 2 * β * l)) * β by
    linear_combination 2 * hβ]
  rw [smul_add, smul_smul]

theorem tauPlus_eq (v : ι → H) (w : κ → H) (l : ℝ) (c : ι ⊕ κ → ℂ) :
    tauPlus v w l c =
      tildeA v w c + (-(l : ℂ) + Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c := by
  simp only [tauPlus, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

theorem tauMinus_eq (v : ι → H) (w : κ → H) (l : ℝ) (c : ι ⊕ κ → ℂ) :
    tauMinus v w l c =
      tildeA v w c + (-(l : ℂ) - Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)) • tildeB v w c := by
  simp only [tauMinus, LinearMap.sub_apply, LinearMap.smul_apply]
  module

theorem sqrt_sq_complex {l : ℝ} (hl : l ^ 2 ≤ 1) :
    (Real.sqrt (1 - l ^ 2) : ℂ) ^ 2 = 1 - (l : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  push_cast
  ring

theorem beta_plus {l : ℝ} (hl : l ^ 2 ≤ 1) :
    let β : ℂ := -(l : ℂ) + Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)
    β ^ 2 + 2 * l * β + 1 = 0 ∧ -(1 + 2 * β * l) = eigRow2 l := by
  intro β
  have hs := sqrt_sq_complex hl
  refine ⟨?_, ?_⟩
  · simp only [β]
    linear_combination (-1 : ℂ) * hs + (Real.sqrt (1 - l ^ 2) : ℂ) ^ 2 * Complex.I_sq
  · simp only [β, eigRow2]
    ring

theorem beta_minus {l : ℝ} (hl : l ^ 2 ≤ 1) :
    let β : ℂ := -(l : ℂ) - Complex.I * (Real.sqrt (1 - l ^ 2) : ℂ)
    β ^ 2 + 2 * l * β + 1 = 0 ∧ -(1 + 2 * β * l) = eigRow3 l := by
  intro β
  have hs := sqrt_sq_complex hl
  refine ⟨?_, ?_⟩
  · simp only [β]
    linear_combination (-1 : ℂ) * hs + (Real.sqrt (1 - l ^ 2) : ℂ) ^ 2 * Complex.I_sq
  · simp only [β, eigRow3]
    ring

variable [DecidableEq ι] [DecidableEq κ]

/-- An eigenvector `c ∈ S_λ` gives `μ(ã + βb̃) = −(1 + 2βλ)(ã + βb̃)` when `λ(β² + 2λβ + 1) = 0`. -/
theorem walk_tilde (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l β : ℂ} {c : ι ⊕ κ → ℂ}
    (hc : c ∈ eigM v w l) (hβ : l * (β ^ 2 + 2 * l * β + 1) = 0) :
    walkOp v w (tildeA v w c + β • tildeB v w c) =
      (-(1 + 2 * β * l)) • (tildeA v w c + β • tildeB v w c) := by
  obtain ⟨h1, h2⟩ := (mem_eigM_iff hv hw).1 hc
  exact walk_pair (proj_v_tildeA hv c) (proj_w_tildeB hw c) h1 h2 hβ

omit [DecidableEq ι] [DecidableEq κ] in
theorem tildeA_add_mem (v : ι → H) (w : κ → H) (β : ℂ) (c : ι ⊕ κ → ℂ) :
    tildeA v w c + β • tildeB v w c ∈ spanOf v ⊔ spanOf w :=
  Submodule.add_mem_sup (tildeA_mem v w c) (Submodule.smul_mem _ _ (tildeB_mem v w c))

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The relations** for an eigenvector `y` of `μ` with eigenvalue `z`, `p = Cy`, `q = Ry`. -/
theorem relations (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {y : H} {z : ℂ}
    (hy : walkOp v w y = z • y) :
    (z - 1) • y = (4 : ℂ) • proj w (proj v y) - (2 : ℂ) • proj w y - (2 : ℂ) • proj v y ∧
      (2 : ℂ) • proj w (proj v y) = (z + 1) • proj w y ∧
      (z + 1) • proj v y = (2 * z) • proj v (proj w y) := by
  have e1 : (z - 1) • y =
      (4 : ℂ) • proj w (proj v y) - (2 : ℂ) • proj w y - (2 : ℂ) • proj v y := by
    rw [sub_smul, one_smul, ← hy, walkOp_eq]
    abel
  have e2 : (2 : ℂ) • proj w (proj v y) = (z + 1) • proj w y := by
    have h := congrArg (proj w) e1
    simp only [map_smul, map_sub, proj_proj hw] at h
    linear_combination (norm := module) -h
  have e3 : (z + 1) • proj v y = (2 * z) • proj v (proj w y) := by
    have h := congrArg (proj v) e1
    simp only [map_smul, map_sub, proj_proj hv] at h
    have h2 := congrArg (proj v) e2
    simp only [map_smul] at h2
    linear_combination (norm := module) h + (2 : ℂ) • h2
  exact ⟨e1, e2, e3⟩

/-- **The converse of (36)–(41)**: an eigenvector `y` of `μ` with eigenvalue `−(1 + 2βλ)`, where
`β² + 2λβ + 1 = 0`, `1 + βλ ≠ 0` and `β ≠ 0`, is `ã + βb̃` for some `(a, b) ∈ S_λ`. -/
theorem reverse_row (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) {l β : ℂ}
    (hβ : β ^ 2 + 2 * l * β + 1 = 0) (h1 : 1 + β * l ≠ 0) (hβ0 : β ≠ 0) {y : H}
    (hy : walkOp v w y = (-(1 + 2 * β * l)) • y) :
    ∃ c ∈ eigM v w l, tildeA v w c + β • tildeB v w c = y := by
  obtain ⟨e1, e2, e3⟩ := relations hv hw hy
  set p := proj v y with hp
  set q := proj w y with hq
  -- `Rp = −βλ q`, `Cq = −(λ/β) p`, `(1 + βλ) y = p − β² q`
  have hRp : proj w p = (-(β * l)) • q := by
    have : (2 : ℂ) • proj w p = (2 : ℂ) • ((-(β * l)) • q) := by
      rw [e2, smul_smul]
      congr 1
      ring
    exact smul_right_injective H two_ne_zero this
  have hCq : proj v q = (-(l / β)) • p := by
    have h2 : (2 * β ^ 2) • proj v q = (2 * β ^ 2) • ((-(l / β)) • p) := by
      have e3' : (-(2 * β * l)) • p = (2 * (-(1 + 2 * β * l))) • proj v q := by
        rw [← e3]
        congr 1
        ring
      rw [smul_smul, show 2 * β ^ 2 * -(l / β) = -(2 * β * l) by field_simp, e3']
      congr 1
      linear_combination 2 * hβ
    exact smul_right_injective H (by simpa using hβ0) h2
  have hy' : (1 + β * l) • y = p - β ^ 2 • q := by
    have h := e1
    rw [hRp] at h
    linear_combination (norm := module) (-1 / 2 : ℂ) • h + hβ • q
  set a : H := (1 + β * l)⁻¹ • p with ha
  set b : H := (-(β * (1 + β * l)⁻¹)) • q with hb
  have haA : a ∈ spanOf v := Submodule.smul_mem _ _ (proj_mem v y)
  have hbB : b ∈ spanOf w := Submodule.smul_mem _ _ (proj_mem w y)
  have hCb : proj v b = (l : ℂ) • a := by
    rw [hb, ha, map_smul, hCq, smul_smul, smul_smul]
    congr 1
    field_simp
  have hRa : proj w a = (l : ℂ) • b := by
    rw [ha, hb, map_smul, hRp, smul_smul, smul_smul]
    congr 1
    ring
  obtain ⟨c, hc, hcA, hcB⟩ := exists_eigM hv hw haA hbB hCb hRa
  refine ⟨c, hc, ?_⟩
  rw [hcA, hcB]
  have hab : a + β • b = (1 + β * l)⁻¹ • (p - β ^ 2 • q) := by
    rw [ha, hb]
    module
  rw [hab, ← hy', smul_smul, inv_mul_cancel₀ h1, one_smul]

end QCertBench.SZEGEDYSPEC
