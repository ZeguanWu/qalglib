import QCertBench.ABHSP.Statement
import QCertBench.DFT.Quantum

/-!
# ABHSP: sanity checks

The hypotheses of the statement are that `f` separates the cosets of `H` (Theorem 3.13,
`FourierSampling`, `AlgorithmBound`, `LomontAlgorithm`), that `T` is a transversal
(`FourierSampling`), that `U`, `V` are invertible with `D = UAV` (`SmithSampling`) and that
`|K| ≤ 2^r` (`LemmaD3`). This file shows they hold together in the smallest case the brief asks for,
`G = ℤ₂` with `H` trivial and with `H = G`, and checks the conventions of the definitions there:
`χ_g(h) = (−1)^{gh}`, `F_G` is the Hadamard matrix, `H^⊥`, `d`, `α`, the solutions of (70), the
query count, and that the success event is not trivial.
-/

namespace QCertBench.ABHSP.Sanity

open Matrix Finset QCertBench.DFT QCertBench.ABHSP QCertBench.ADVPOS

noncomputable section

/-! ## `G = ℤ₂` -/

/-- `G = ℤ₂`: one factor, `N₁ = 2`. -/
abbrev N2 : Fin 1 → ℕ := fun _ => 2

instance (j : Fin 1) : NeZero (N2 j) := ⟨(two_ne_zero : (2 : ℕ) ≠ 0)⟩

lemma card_two : Fintype.card (Grp N2) = 2 := by
  simp [Grp, Fintype.card_pi]

/-- The element `1 ∈ ℤ₂`. -/
def one2 : Grp N2 := fun _ => 1

/-- `χ_g(h) = (−1)^{gh}` on `ℤ₂`. -/
lemma chi_two (g h : Grp N2) : chi N2 g h = (-1) ^ ((g 0 : ℕ) * (h 0 : ℕ)) := by
  simp [chi, root_two]

/-- `F_G` on `ℤ₂` is DFT's `F₂`, the Hadamard matrix of item `CIRCUIT` (DFT's `dft_two`). -/
lemma fourier_two (g h : Grp N2) :
    fourier N2 g h = CIRCUIT.hadamardMat (g 0) (h 0) := by
  rw [← dft_two, dft_apply]
  simp only [fourier, of_apply, chi, Fin.prod_univ_one, card_two]

/-! ## The hypotheses hold: `H` trivial -/

/-- For `H = {0}`: `f(g) = g`, read in the register `Y = ℤ₂`. -/
def fBot : Grp N2 → Fin 2 := fun g => g 0

lemma sep_bot : SeparatesCosets N2 fBot ⊥ := by
  intro g₁ g₂
  rw [QuotientAddGroup.eq, AddSubgroup.mem_bot, neg_add_eq_zero]
  constructor
  · intro h
    funext j
    rw [Subsingleton.elim j 0]
    exact h
  · intro h
    rw [h]

lemma transversal_bot : IsTransversal N2 ⊥ Finset.univ := by
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H g =>
    refine ⟨g, ⟨Finset.mem_univ _, rfl⟩, fun t ht => ?_⟩
    have h := ht.2
    rw [QuotientAddGroup.eq, AddSubgroup.mem_bot, neg_add_eq_zero] at h
    exact h

/-- `{0}^⊥ = G`. -/
lemma orth_bot_two : orth N2 ((⊥ : AddSubgroup (Grp N2)) : Set (Grp N2)) = Set.univ := by
  ext g
  simp only [orth, AddSubgroup.coe_bot, Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true, chi_two]
  simp

/-! ## The hypotheses hold: `H = G` -/

/-- For `H = G`: `f` constant. -/
def fTop : Grp N2 → Fin 2 := fun _ => 0

lemma sep_top : SeparatesCosets N2 fTop ⊤ := by
  intro g₁ g₂
  simp only [fTop, true_iff]
  exact QuotientAddGroup.eq.2 (AddSubgroup.mem_top _)

lemma transversal_top : IsTransversal N2 ⊤ {0} := by
  intro c
  refine ⟨0, ⟨Finset.mem_singleton_self _, ?_⟩, fun t ht => Finset.mem_singleton.1 ht.1⟩
  induction c using QuotientAddGroup.induction_on with
  | H g => exact QuotientAddGroup.eq.2 (AddSubgroup.mem_top _)

/-- `G^⊥ = {0}` for `G = ℤ₂`: `χ_g(1) = (−1)^g` is `1` only for `g = 0`. -/
lemma orth_top_two : orth N2 ((⊤ : AddSubgroup (Grp N2)) : Set (Grp N2)) = {0} := by
  ext g
  simp only [orth, AddSubgroup.coe_top, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 : chi N2 g one2 = 1 := h one2
    have hlt : (g 0 : ℕ) < 2 := (g 0).isLt
    funext j
    rw [Subsingleton.elim j 0]
    apply Fin.ext
    simp only [Pi.zero_apply, Fin.val_zero]
    by_contra hne
    have hg : (g 0 : ℕ) = 1 := by omega
    rw [chi_two, hg] at h1
    norm_num [one2] at h1
  · rintro rfl h
    simp [chi_two]

/-! ## Both cases together: `ℤ₂` with each subgroup -/

/-- The hypotheses of `LomontAlgorithm` and `FourierSampling` hold for both subgroups of `ℤ₂`, each
with a transversal. -/
lemma hypotheses_two :
    (SeparatesCosets N2 fBot ⊥ ∧ IsTransversal N2 ⊥ Finset.univ) ∧
      (SeparatesCosets N2 fTop ⊤ ∧ IsTransversal N2 ⊤ {0}) :=
  ⟨⟨sep_bot, transversal_bot⟩, ⟨sep_top, transversal_top⟩⟩

/-- The success event is not trivial: the empty output generates `{0}` but not `ℤ₂`. -/
lemma generates_nontrivial :
    (∅ : Finset (Grp N2)) ∈ Generates N2 ⊥ ∧ (∅ : Finset (Grp N2)) ∉ Generates N2 ⊤ := by
  refine ⟨⟨by simp, by simp⟩, fun h => ?_⟩
  have h2 := h.2
  simp only [Finset.coe_empty, AddSubgroup.closure_empty] at h2
  have : one2 ∈ (⊥ : AddSubgroup (Grp N2)) := h2 ▸ AddSubgroup.mem_top one2
  rw [AddSubgroup.mem_bot] at this
  have h0 := congrFun this 0
  simp [one2] at h0

/-! ## Constants of the algorithm on `ℤ₂` -/

lemma logG_two : logG N2 = 1 := by
  rw [logG, card_two]
  exact Nat.clog_pow 2 1 (by norm_num)

/-- Lomont's algorithm on `ℤ₂` makes `T = t₁ + ⌈log₂ 2⌉ = 2 + 1 = 3` runs of one query each. -/
lemma queries_two (Y : Type) [AddCommGroup Y] [Fintype Y] [DecidableEq Y] :
    (lomontAlg N2 Y).queries = 3 := by
  simp [SamplingAlg.queries, lomontAlg, hspAlg, run, Algorithm.queries, logG_two]

lemma lcmN_two : lcmN N2 = 2 := by
  simp [lcmN]

lemma alpha_two : alpha N2 0 = 1 := by
  simp [alpha, lcmN_two]

/-- (70) on `ℤ₂` with the one sample `g¹ = 1`: only `x = 0` solves `x ≡ 0 (mod 2)`. -/
lemma sol_two : sol N2 (fun _ : Fin 1 => one2) = {0} := by
  ext x
  simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.sum_univ_one, alpha_two, lcmN_two, one2, Fin.val_one, one_mul, forall_const]
  have hlt : (x 0 : ℕ) < 2 := (x 0).isLt
  constructor
  · intro h
    funext j
    rw [Subsingleton.elim j 0]
    apply Fin.ext
    simp only [Pi.zero_apply, Fin.val_zero]
    omega
  · rintro rfl
    simp

/-- The hypotheses of `SmithSampling` hold: `U = V = I`, `D = A`. -/
lemma smith_hypotheses {T : ℕ} (ω : Fin T → Grp N2) :
    IsUnit (1 : Matrix (Fin T) (Fin T) (ZMod (lcmN N2))).det ∧
      IsUnit (1 : Matrix (Fin 1) (Fin 1) (ZMod (lcmN N2))).det ∧
      sysMatrix N2 ω = (1 : Matrix (Fin T) (Fin T) (ZMod (lcmN N2))) * sysMatrix N2 ω *
        (1 : Matrix (Fin 1) (Fin 1) (ZMod (lcmN N2))) := by
  simp

/-- The hypotheses of `LemmaD3` hold: `K = ℤ₂`, `r = 1`. -/
lemma lemmaD3_hypotheses : 1 ≤ 1 ∧ Fintype.card (ZMod 2) ≤ 2 ^ 1 := by
  simp

end

end QCertBench.ABHSP.Sanity
