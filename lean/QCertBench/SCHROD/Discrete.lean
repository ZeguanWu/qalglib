import QCertBench.SCHROD.Fourier

/-!
# SCHROD: the discretisation in `p` (Eq. (6), Appendix B)

* `H ⊗ D` is Hermitian (`D` is a real diagonal matrix), so `e^{−iH_total t}` is unitary (item
  DUHAMEL) and keeps norms (item ADVPOS's `norm_opAct`); `𝟏 ⊗ F_pᴴ` is unitary (item DFT).
* `‖H ⊗ D‖_max = ‖H‖_max‖D‖_max`: every entry is a product `H_{ij}D_{ab}`, and the largest one is the
  product of the largest ones.
* `‖D‖_max = πN/2`: `|μ_j| = π|j − N/2| ≤ πN/2` for `j = 1, …, N`, with equality at `j = N`.
* In row `(i, a)` of `H ⊗ D` the nonzero entries are in columns `(j, a)` with `H_{ij} ≠ 0`.
-/

namespace QCertBench.SCHROD

open Matrix
open scoped Kronecker InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Dmat_isHermitian (N : ℕ) : (Dmat N).IsHermitian := by
  rw [IsHermitian, Dmat, diagonal_conjTranspose]
  congr 1
  funext j
  simp

theorem Htot_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (N : ℕ) :
    (Htot H N).IsHermitian := by
  rw [IsHermitian, Htot, conjTranspose_kronecker, hH.eq, (Dmat_isHermitian N).eq]

theorem Dmat_apply (N : ℕ) (a b : Fin N) :
    Dmat N a b = if a = b then ((mu N a : ℝ) : ℂ) else 0 := by
  rw [Dmat, diagonal_apply]

/-! ## The evolution -/

theorem wTilde_zero (H : Matrix ι ι ℂ) (N : ℕ) (w₀ : EuclideanSpace ℂ (ι × Fin N)) :
    wTilde H N w₀ 0 = w₀ := by
  rw [wTilde, DUHAMEL.evol_zero, mv_one]

theorem hasDerivAt_wTilde (H : Matrix ι ι ℂ) (N : ℕ) (w₀ : EuclideanSpace ℂ (ι × Fin N)) (t : ℝ) :
    HasDerivAt (wTilde H N w₀) (-(Complex.I • mv (Htot H N) (wTilde H N w₀ t))) t := by
  have h := hasDerivAt_mv (DUHAMEL.hasDerivAt_evol (Htot H N) t) w₀
  refine h.congr_deriv ?_
  rw [mv_mul, mv_neg, mv_smul_mat]
  rfl

theorem norm_wTilde {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (N : ℕ)
    (w₀ : EuclideanSpace ℂ (ι × Fin N)) (t : ℝ) : ‖wTilde H N w₀ t‖ = ‖w₀‖ :=
  ADVPOS.norm_opAct (DUHAMEL.evol_mem_unitaryGroup (Htot_isHermitian hH N) t) w₀

theorem backP_mem_unitaryGroup (N : ℕ) : backP ι N ∈ unitaryGroup (ι × Fin N) ℂ := by
  rw [backP, ← star_eq_conjTranspose]
  exact kronecker_mem_unitary (one_mem _) (Unitary.star_mem (DFT.dft_mem_unitaryGroup N))

theorem norm_backP (N : ℕ) (x : EuclideanSpace ℂ (ι × Fin N)) : ‖mv (backP ι N) x‖ = ‖x‖ :=
  ADVPOS.norm_opAct (backP_mem_unitaryGroup N) x

/-! ## Max-norms -/

section EntryMax

variable {α β : Type*} [Fintype α] [Fintype β]

theorem entryMax_nonneg (A : Matrix α β ℂ) : 0 ≤ entryMax A :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_le_entryMax (A : Matrix α β ℂ) (i : α) (j : β) : ‖A i j‖ ≤ entryMax A :=
  le_ciSup (f := fun q : α × β => ‖A q.1 q.2‖) (Set.finite_range _).bddAbove (i, j)

theorem entryMax_of_isEmpty (A : Matrix α β ℂ) [IsEmpty (α × β)] : entryMax A = 0 :=
  Real.iSup_of_isEmpty _

theorem exists_entryMax (A : Matrix α β ℂ) [Nonempty (α × β)] :
    ∃ i j, ‖A i j‖ = entryMax A := by
  obtain ⟨q, hq⟩ := exists_eq_ciSup_of_finite (f := fun q : α × β => ‖A q.1 q.2‖)
  exact ⟨q.1, q.2, hq⟩

end EntryMax

theorem entryMax_Htot (H : Matrix ι ι ℂ) (N : ℕ) :
    entryMax (Htot H N) = entryMax H * entryMax (Dmat N) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [entryMax_of_isEmpty (Htot H N), entryMax_of_isEmpty H, zero_mul]
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · rw [entryMax_of_isEmpty (Htot H N), entryMax_of_isEmpty (Dmat N), mul_zero]
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    simp only [Htot, kroneckerMap_apply, norm_mul]
    exact mul_le_mul (norm_le_entryMax H _ _) (norm_le_entryMax (Dmat N) _ _) (norm_nonneg _)
      (entryMax_nonneg H)
  · obtain ⟨i, j, hij⟩ := exists_entryMax H
    obtain ⟨a, b, hab⟩ := exists_entryMax (Dmat N)
    rw [← hij, ← hab, ← norm_mul]
    exact norm_le_entryMax (Htot H N) (i, a) (j, b)

theorem abs_mu_le (N : ℕ) (j : Fin N) : |mu N j| ≤ Real.pi * N / 2 := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rw [mu, abs_mul, abs_of_pos Real.pi_pos, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [abs_le]
  constructor <;> linarith

theorem entryMax_Dmat {N : ℕ} (hN : 1 ≤ N) : entryMax (Dmat N) = Real.pi * N / 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    rw [Dmat_apply]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_mu_le N q.1
    · rw [norm_zero]
      positivity
  · have hlast : mu N ⟨N - 1, by omega⟩ = Real.pi * N / 2 := by
      rw [mu]
      push_cast [Nat.cast_sub hN]
      ring
    have h := norm_le_entryMax (Dmat N) ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩
    rw [Dmat_apply, if_pos rfl, Complex.norm_real, Real.norm_eq_abs, hlast,
      abs_of_nonneg (by positivity)] at h
    exact h

/-! ## Sparsity -/

theorem isRowSparse_Htot {H : Matrix ι ι ℂ} {s : ℕ} (hs : Sparse.IsRowSparse s H) (N : ℕ) :
    Sparse.IsRowSparse s (Htot H N) := by
  intro r
  refine le_trans ?_ (hs r.1)
  have key : ∀ k ∈ (Finset.univ.filter fun k => Htot H N r k ≠ 0), H r.1 k.1 ≠ 0 ∧ k.2 = r.2 := by
    intro k hk
    have h := (Finset.mem_filter.1 hk).2
    rw [Htot, kroneckerMap_apply] at h
    refine ⟨left_ne_zero_of_mul h, ?_⟩
    by_contra hne
    exact h (by rw [Dmat_apply, if_neg (Ne.symm hne), mul_zero])
  refine Finset.card_le_card_of_injOn Prod.fst (fun k hk => ?_) (fun k hk k' hk' hkk' => ?_)
  · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (key k (Finset.mem_coe.1 hk)).1⟩)
  · exact Prod.ext hkk'
      ((key k (Finset.mem_coe.1 hk)).2.trans (key k' (Finset.mem_coe.1 hk')).2.symm)

theorem discrete_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Discrete ι := by
  intro H N hH
  refine ⟨Htot_isHermitian hH N, fun w₀ t => ⟨wTilde_zero H N w₀, hasDerivAt_wTilde H N w₀ t,
    norm_wTilde hH N w₀ t, norm_backP N _⟩, entryMax_Htot H N, fun hN => entryMax_Dmat hN,
    fun s hs => isRowSparse_Htot hs N⟩

end

end QCertBench.SCHROD
