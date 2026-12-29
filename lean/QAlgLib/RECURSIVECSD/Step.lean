import QAlgLib.RECURSIVECSD.Blocks
import QAlgLib.CSD.Main
import QAlgLib.CSD.Sanity

/-!
# RECURSIVECSD: one step of the recursion (Theorem 3.2 applied under the controls)

`csd_step`: on `n` wires, let `U` be unitary with `Supp {j ≥ c}` (a multi-controlled unitary on
the wires `c, …, n − 1`, controlled by the wires `0, …, c − 1`), with `c + 1 < n`. Then
`U = A · D · B` with `A`, `D`, `B` unitary, `A` and `B` with `Supp {j ≥ c + 1}` (the first target
wire `c` becomes one more control, Tan25's "with the first qubit acting as an additional
control") and `D` with `Supp {c}` (a multi-controlled single-qubit unitary on wire `c`). For each
setting `p` of the controls, the block of `U` is split by its first wire `c` into `ι ⊕ ι` (`c` in
`|0⟩`, then `|1⟩`) and item `CSD`'s `equalBlocks` (Tan25 Theorem 3.2 over any finite index) gives
`diag(V₁, V₂) · (C S; S −C) · diag(W₁, W₂)`.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT

noncomputable section

variable {n c : ℕ}

/-- The control bits: wires `0, …, c − 1`. -/
abbrev Ctl (n c : ℕ) : Type := {j : Fin n // (j : ℕ) < c} → Fin 2

/-- The bits on the wires after `c`. -/
abbrev Rst (n c : ℕ) : Type := {j : Fin n // c < (j : ℕ)} → Fin 2

/-- Split a bit string on `n` wires into (bit on wire `c` and the bits after it, as `Rst ⊕ Rst`)
and the bits before `c`. -/
def splitCtl (hc : c < n) : Qubits n ≃ (Rst n c ⊕ Rst n c) × Ctl n c where
  toFun x := (if x ⟨c, hc⟩ = 0 then Sum.inl (fun j => x j.1) else Sum.inr (fun j => x j.1),
    fun j => x j.1)
  invFun p j :=
    if h : (j : ℕ) < c then p.2 ⟨j, h⟩
    else if h' : c < (j : ℕ) then Sum.elim id id p.1 ⟨j, h'⟩
    else Sum.elim (fun _ => 0) (fun _ => 1) p.1
  left_inv x := by
    funext j
    by_cases h : (j : ℕ) < c
    · simp [h]
    · by_cases h' : c < (j : ℕ)
      · simp only [h, h', dite_false, dite_true]
        split_ifs <;> rfl
      · have hj : j = ⟨c, hc⟩ := Fin.ext (show (j : ℕ) = c by omega)
        subst hj
        simp only [lt_irrefl, dite_false]
        split_ifs with h0
        · simp [h0]
        · simp only [Sum.elim_inr]
          omega
  right_inv p := by
    obtain ⟨s, q⟩ := p
    have hw : ¬ (c < c) := lt_irrefl c
    ext1
    · cases s with
      | inl a =>
        simp only [lt_irrefl, dite_false, Sum.elim_inl, ite_true]
        congr 1
        funext j
        simp [j.2, show ¬ ((j.1 : ℕ) < c) by have := j.2; omega]
      | inr a =>
        simp only [lt_irrefl, dite_false, Sum.elim_inr, one_ne_zero, ite_false]
        congr 1
        funext j
        simp [j.2, show ¬ ((j.1 : ℕ) < c) by have := j.2; omega]
    · funext j
      simp [j.2]

lemma splitCtl_snd (hc : c < n) (x : Qubits n) (j : {j : Fin n // (j : ℕ) < c}) :
    (splitCtl hc x).2 j = x j.1 := rfl

lemma splitCtl_fst (hc : c < n) (x : Qubits n) :
    (splitCtl hc x).1 =
      if x ⟨c, hc⟩ = 0 then Sum.inl (fun j => x j.1) else Sum.inr (fun j => x j.1) := rfl

/-- If `x` and `y` differ on a wire `j < c`, their control parts differ. -/
lemma splitCtl_snd_ne (hc : c < n) {x y : Qubits n} {j : Fin n} (hj : (j : ℕ) < c)
    (hxy : x j ≠ y j) : (splitCtl hc x).2 ≠ (splitCtl hc y).2 :=
  fun he => hxy (congrFun he ⟨j, hj⟩)

/-- **One step of Tan25's recursion.** -/
theorem csd_step (hc : c + 1 < n) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hS : Supp (fun j => c ≤ (j : ℕ)) U) :
    ∃ A D B : Op n, A ∈ unitaryGroup (Qubits n) ℂ ∧ D ∈ unitaryGroup (Qubits n) ℂ ∧
      B ∈ unitaryGroup (Qubits n) ℂ ∧ Supp (fun j => c + 1 ≤ (j : ℕ)) A ∧
      Supp (fun j => (j : ℕ) = c) D ∧ Supp (fun j => c + 1 ≤ (j : ℕ)) B ∧ U = A * D * B := by
  have hc' : c < n := by omega
  set e := splitCtl hc'
  have hz : ∀ x y, (e x).2 ≠ (e y).2 → U x y = 0 := by
    intro x y hxy
    have : ∃ j : {j : Fin n // (j : ℕ) < c}, x j.1 ≠ y j.1 := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j, hj⟩ := this
    exact hS x y j.1 (by have := j.2; omega) hj
  have hblk := blk_mem_unitaryGroup e hU hz
  choose V₁ hV₁ V₂ hV₂ W₁ hW₁ W₂ hW₂ θ _ hEq using
    fun p => QAlgLib.CSD.equalBlocks (Rst n c) (blk e U p) (hblk p)
  -- the three factors, block by block
  set A' : Ctl n c → Matrix (Rst n c ⊕ Rst n c) (Rst n c ⊕ Rst n c) ℂ :=
    fun p => fromBlocks (V₁ p) 0 0 (V₂ p)
  set D' : Ctl n c → Matrix (Rst n c ⊕ Rst n c) (Rst n c ⊕ Rst n c) ℂ :=
    fun p => QAlgLib.CSD.cosSinForm (θ p)
  set B' : Ctl n c → Matrix (Rst n c ⊕ Rst n c) (Rst n c ⊕ Rst n c) ℂ :=
    fun p => fromBlocks (W₁ p) 0 0 (W₂ p)
  have hdiag : ∀ {V W : Matrix (Rst n c) (Rst n c) ℂ}, V ∈ unitaryGroup _ ℂ →
      W ∈ unitaryGroup _ ℂ → fromBlocks V 0 0 W ∈ unitaryGroup (Rst n c ⊕ Rst n c) ℂ := by
    intro V W hV hW
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hV hW ⊢
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hV, hW, fromBlocks_one]
  refine ⟨(blockDiagonal A').submatrix e e, (blockDiagonal D').submatrix e e,
    (blockDiagonal B').submatrix e e,
    submatrix_mem_unitaryGroup (blockDiagonal_mem_unitaryGroup _ fun p => hdiag (hV₁ p) (hV₂ p)) e,
    submatrix_mem_unitaryGroup (blockDiagonal_mem_unitaryGroup _ fun p =>
      QAlgLib.CSD.cosSinForm_mem_unitaryGroup (θ p)) e,
    submatrix_mem_unitaryGroup (blockDiagonal_mem_unitaryGroup _ fun p => hdiag (hW₁ p) (hW₂ p)) e,
    ?_, ?_, ?_, ?_⟩
  · -- `A`: zero unless the controls and the bit on wire `c` agree
    intro x y j hj hxy
    rw [submatrix_apply, blockDiagonal_apply]
    split_ifs with hp
    · have hjc : (j : ℕ) = c := by
        by_contra hne
        exact splitCtl_snd_ne hc' (by omega) hxy hp
      have hjw : j = ⟨c, hc'⟩ := Fin.ext hjc
      subst hjw
      simp only [A', splitCtl_fst, e]
      rcases Fin.exists_fin_two.mp ⟨x ⟨c, hc'⟩, rfl⟩ with hx | hx <;>
      rcases Fin.exists_fin_two.mp ⟨y ⟨c, hc'⟩, rfl⟩ with hy | hy <;>
        simp_all
    · rfl
  · -- `D`: zero unless the controls and the bits after `c` agree
    intro x y j hj hxy
    rw [submatrix_apply, blockDiagonal_apply]
    split_ifs with hp
    · have hjc : c < (j : ℕ) := by
        by_contra hne
        exact splitCtl_snd_ne hc' (by omega) hxy hp
      have hr : (fun i : {i : Fin n // c < (i : ℕ)} => x i.1) ≠ fun i => y i.1 :=
        fun he => hxy (congrFun he ⟨j, hjc⟩)
      simp only [D', splitCtl_fst, e, QAlgLib.CSD.cosSinForm]
      split_ifs <;> simp [diagonal_apply_ne _ hr]
    · rfl
  · -- `B`: as `A`
    intro x y j hj hxy
    rw [submatrix_apply, blockDiagonal_apply]
    split_ifs with hp
    · have hjc : (j : ℕ) = c := by
        by_contra hne
        exact splitCtl_snd_ne hc' (by omega) hxy hp
      have hjw : j = ⟨c, hc'⟩ := Fin.ext hjc
      subst hjw
      simp only [B', splitCtl_fst, e]
      rcases Fin.exists_fin_two.mp ⟨x ⟨c, hc'⟩, rfl⟩ with hx | hx <;>
      rcases Fin.exists_fin_two.mp ⟨y ⟨c, hc'⟩, rfl⟩ with hy | hy <;>
        simp_all
    · rfl
  · -- the product
    rw [submatrix_mul_equiv, submatrix_mul_equiv, ← blockDiagonal_mul, ← blockDiagonal_mul]
    conv_lhs => rw [eq_blockDiagonal e U hz]
    congr 2
    funext p
    exact hEq p

end

end QAlgLib.RECURSIVECSD
