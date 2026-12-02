import QCertBench.LINDGIBBS.Statement
import QCertBench.DFT.Basic
import QCertBench.DUHAMEL.Basic

/-!
# LINDGIBBS: basic facts

* `lift e M = (M ⊗ I).submatrix e e`: its entries, its products with any matrix
  (`lift_mul_apply`), and unitarity (`lift_mem_unitaryGroup`).
* The components are unitary: `ctrlEvolve` (item DUHAMEL's `evol_mem_unitaryGroup`), `wGate` for
  `0 ≤ γ ≤ 1`, and the run of any instruction list.
* `sgn N k ≡ k (mod N)` (`sgn_eq`).
-/

namespace QCertBench.LINDGIBBS

open Matrix
open scoped Kronecker

noncomputable section

/-! ## `lift` -/

section Lift

variable {S F R : Type*} [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F] [Fintype R]
  [DecidableEq R]

omit [Fintype S] [DecidableEq S] [DecidableEq F] [Fintype R] in
theorem lift_apply (e : S ≃ F × R) (M : Matrix F F ℂ) (r c : S) :
    lift e M r c = M (e r).1 (e c).1 * (1 : Matrix R R ℂ) (e r).2 (e c).2 := by
  simp [lift, kroneckerMap_apply]

omit [DecidableEq S] [DecidableEq F] in
/-- A product with `lift e M` sums over `M`'s own registers only. -/
theorem lift_mul_apply {T : Type*} (e : S ≃ F × R) (M : Matrix F F ℂ) (K : Matrix S T ℂ)
    (r : S) (c : T) :
    (lift e M * K) r c = ∑ f, M (e r).1 f * K (e.symm (f, (e r).2)) c := by
  rw [mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [lift_apply, Equiv.apply_symm_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem lift_mem_unitaryGroup (e : S ≃ F × R) {M : Matrix F F ℂ} (hM : M ∈ unitaryGroup F ℂ) :
    lift e M ∈ unitaryGroup S ℂ := by
  rw [mem_unitaryGroup_iff'] at hM ⊢
  rw [star_eq_conjTranspose] at hM ⊢
  unfold lift
  rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, hM,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one, submatrix_one_equiv]

end Lift

/-! ## The components are unitary -/

section Unitary

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem evolve_eq_evol (H : Matrix X X ℂ) (r : ℝ) : evolve H r = DUHAMEL.evol H r := rfl

theorem evolve_mem_unitaryGroup {H : Matrix X X ℂ} (hH : H.IsHermitian) (r : ℝ) :
    evolve H r ∈ unitaryGroup X ℂ :=
  DUHAMEL.evol_mem_unitaryGroup hH r

/-- A block-diagonal matrix with unitary blocks is unitary (block index first). -/
theorem blockDiag_mem_unitaryGroup {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    [DecidableEq Y] (G : I → Matrix Y Y ℂ) (hG : ∀ i, G i ∈ unitaryGroup Y ℂ) :
    (Matrix.of fun r c : I × Y => if r.1 = c.1 then G r.1 r.2 c.2 else 0) ∈
      unitaryGroup (I × Y) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨i, y⟩ ⟨i', y'⟩
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [star_apply, of_apply]
  by_cases hi : i = i'
  · subst hi
    have := congrFun (congrFun (mem_unitaryGroup_iff'.1 (hG i)) y) y'
    rw [mul_apply] at this
    rw [Finset.sum_eq_single i]
    · simpa [one_apply] using this
    · intro j _ hj
      simp [hj]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [one_apply, hi]
    · intro j _
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : j = i
      · subst h1; simp [hi]
      · simp [h1]

theorem ctrlEvolve_mem_unitaryGroup (N : ℕ) (t₀ : ℝ) {H : Matrix X X ℂ} (hH : H.IsHermitian)
    (plus : Bool) : ctrlEvolve N t₀ H plus ∈ unitaryGroup (Fin N × X) ℂ :=
  blockDiag_mem_unitaryGroup (fun k => evolve H (if plus then -tbar N t₀ k else tbar N t₀ k))
    fun _ => evolve_mem_unitaryGroup hH _

theorem yRot_mem_unitaryGroup {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) :
    yRot g ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  have ha : ((Real.sqrt g : ℝ) : ℂ) * ((Real.sqrt g : ℝ) : ℂ) = (g : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hb : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yRot, mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, ha, hb] <;> ring

/-- `W` is unitary for `0 ≤ γ ≤ 1` (p. 25: "The constraint `0 ≤ γ(ω̄) ≤ 1` ensures the matrix
`Y_{1−γ(ω̄)}` is unitary"). -/
theorem wGate_mem_unitaryGroup {N : ℕ} {γ : Fin N → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) :
    wGate γ ∈ unitaryGroup (Fin 2 × Fin N) ℂ := by
  have h := blockDiag_mem_unitaryGroup (fun k => yRot (γ k))
    fun k => yRot_mem_unitaryGroup (hγ k).1 (hγ k).2
  have he : wGate γ = (Matrix.of fun r c : Fin N × Fin 2 =>
      if r.1 = c.1 then yRot (γ r.1) r.2 c.2 else 0).submatrix (Equiv.prodComm (Fin 2) (Fin N))
        (Equiv.prodComm (Fin 2) (Fin N)) := by
    ext r c
    simp [wGate]
  rw [he, mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 h, submatrix_one_equiv]

end Unitary

/-! ## The signed labels -/

/-- `sgn N k = k − N c` with `c ∈ {0, 1}`. -/
theorem sgn_eq (N : ℕ) (k : Fin N) : ∃ c : ℤ, sgn N k = (k : ℤ) - N * c := by
  unfold sgn
  split_ifs
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩

end

end QCertBench.LINDGIBBS
