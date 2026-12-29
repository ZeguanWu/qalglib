import QAlgLib.RECURSIVECSD.Sanity

/-!
# RECURSIVECSD: block-diagonal operators

The proof works with a zero pattern instead of the sums `∑_x |x⟩⟨x| ⊗ V_x`:
`Supp S U` says that `U x y = 0` whenever `x` and `y` differ on a wire outside `S`. A unitary `U`
with `Supp S U` is exactly a multi-controlled unitary with targets `S` (Definition 3.1):
* `blk`, `eq_blockDiagonal`, `blk_mem_unitaryGroup`: for any relabelling `e : X ≃ Q × P` with `U`
  zero between labels with different `P`-parts, `U` is `blockDiagonal (blk e U)` read through `e`,
  and each block is unitary;
* `isMCSingle_of_supp`: a unitary with `Supp {t} U` is `mcOne t V` with every `V c ∈ U(2)`;
* `isMCLast_of_supp`, `supp_ucOp`, `ucOp_mem_unitaryGroup`: on `c + k` wires, a unitary with
  `Supp {j ≥ c}` is `ucOp V` with every `V x` unitary, and conversely.
-/

namespace QAlgLib.RECURSIVECSD

open Matrix QAlgLib.CIRCUIT
open scoped Kronecker

noncomputable section

/-! ## Unitaries under relabelling -/

section Relabel

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma submatrix_mem_unitaryGroup {U : Matrix Y Y ℂ} (hU : U ∈ unitaryGroup Y ℂ) (e : X ≃ Y) :
    U.submatrix e e ∈ unitaryGroup X ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hU ⊢
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hU, submatrix_one_equiv]

end Relabel

/-! ## Block-diagonal matrices -/

section Block

variable {X P Q : Type*} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Q]
  [DecidableEq Q]

/-- The block of `U` at the label `p`, read through `e : X ≃ Q × P`. -/
def blk (e : X ≃ Q × P) (U : Matrix X X ℂ) (p : P) : Matrix Q Q ℂ :=
  Matrix.of fun a b => U (e.symm (a, p)) (e.symm (b, p))

omit [Fintype X] [DecidableEq X] [Fintype P] [Fintype Q] [DecidableEq Q] in
lemma eq_blockDiagonal (e : X ≃ Q × P) (U : Matrix X X ℂ)
    (h : ∀ x y, (e x).2 ≠ (e y).2 → U x y = 0) :
    U = (blockDiagonal (blk e U)).submatrix e e := by
  ext x y
  rw [submatrix_apply, blockDiagonal_apply]
  split_ifs with hxy
  · have hy : ((e y).1, (e x).2) = e y := by rw [hxy]
    have hx : ((e x).1, (e x).2) = e x := rfl
    simp only [blk, of_apply, hx, hy, Equiv.symm_apply_apply]
  · exact h x y hxy

lemma blockDiagonal_mem_unitaryGroup (M : P → Matrix Q Q ℂ)
    (hM : ∀ p, M p ∈ unitaryGroup Q ℂ) : blockDiagonal M ∈ unitaryGroup (Q × P) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_one]
  congr 1
  funext p
  have := hM p
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at this
  exact this

lemma blk_mem_unitaryGroup (e : X ≃ Q × P) {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ)
    (h : ∀ x y, (e x).2 ≠ (e y).2 → U x y = 0) (p : P) : blk e U p ∈ unitaryGroup Q ℂ := by
  have hU' := submatrix_mem_unitaryGroup hU e.symm
  have hB : U.submatrix e.symm e.symm = blockDiagonal (blk e U) := by
    conv_lhs => rw [eq_blockDiagonal e U h]
    simp [submatrix_submatrix]
  rw [hB, mem_unitaryGroup_iff', star_eq_conjTranspose, blockDiagonal_conjTranspose,
    ← blockDiagonal_mul, ← blockDiagonal_one] at hU'
  have := congrFun (blockDiagonal_injective hU') p
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact this

end Block

/-! ## The zero pattern `Supp` -/

/-- `U x y = 0` whenever `x` and `y` differ on a wire outside `S`. -/
def Supp {n : ℕ} (S : Fin n → Prop) (U : Op n) : Prop :=
  ∀ x y : Qubits n, ∀ j, ¬ S j → x j ≠ y j → U x y = 0

lemma Supp.mono {n : ℕ} {S S' : Fin n → Prop} {U : Op n} (h : Supp S U) (hS : ∀ j, S j → S' j) :
    Supp S' U :=
  fun x y j hj hxy => h x y j (fun hS' => hj (hS j hS')) hxy

lemma supp_one {n : ℕ} (S : Fin n → Prop) : Supp S (1 : Op n) := by
  intro x y j _ hxy
  rw [one_apply, ite_eq_right]
  rintro rfl
  exact hxy rfl

lemma Supp.mul {n : ℕ} {S : Fin n → Prop} {A B : Op n} (hA : Supp S A) (hB : Supp S B) :
    Supp S (A * B) := by
  intro x y j hj hxy
  rw [mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : x j = z j
  · rw [hB z y j hj (hz ▸ hxy), mul_zero]
  · rw [hA x z j hj hz, zero_mul]

/-! ## Single targets -/

/-- Split a bit string into its bit on wire `t` and its bits on the other wires. -/
def splitAt {n : ℕ} (t : Fin n) : Qubits n ≃ Fin 2 × ({j : Fin n // j ≠ t} → Fin 2) where
  toFun x := (x t, fun j => x j.1)
  invFun p j := if h : j = t then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = t
    · subst h; simp
    · simp [h]
  right_inv p := by
    obtain ⟨a, c⟩ := p
    simp only [dite_true, Prod.mk.injEq, true_and]
    funext j
    simp [j.2]

/-- **A unitary with `Supp {t}` is a multi-controlled single-qubit unitary on wire `t`.** -/
lemma exists_mcOne_of_supp {n : ℕ} (t : Fin n) {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (h : Supp (fun j => j = t) U) :
    ∃ V : ({j : Fin n // j ≠ t} → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c, V c ∈ unitaryGroup (Fin 2) ℂ) ∧ U = mcOne t V := by
  have h' : ∀ x y, (splitAt t x).2 ≠ (splitAt t y).2 → U x y = 0 := by
    intro x y hxy
    have : ∃ j : {j : Fin n // j ≠ t}, x j.1 ≠ y j.1 := by
      by_contra hc
      push Not at hc
      exact hxy (funext hc)
    obtain ⟨j, hj⟩ := this
    exact h x y j.1 j.2 hj
  refine ⟨blk (splitAt t) U, blk_mem_unitaryGroup _ hU h', ?_⟩
  ext x y
  conv_lhs => rw [eq_blockDiagonal (splitAt t) U h']
  rw [submatrix_apply, blockDiagonal_apply]
  by_cases hxy : ∀ j, j ≠ t → x j = y j
  · rw [mcOne_apply_of_agree _ _ hxy, ite_eq_left]
    · rfl
    · funext j; exact hxy j.1 j.2
  · rw [mcOne_apply_of_not_agree _ _ hxy, ite_eq_right]
    intro he
    exact hxy fun j hj => congrFun he ⟨j, hj⟩

/-- `IsMCSingle q U` from `Supp {q − 1} U` and unitarity. -/
lemma isMCSingle_of_supp {n : ℕ} {q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) {U : Op n}
    (hU : U ∈ unitaryGroup (Qubits n) ℂ) (h : Supp (fun j => (j : ℕ) = q - 1) U) :
    IsMCSingle q U := by
  obtain ⟨V, hV, hUV⟩ := exists_mcOne_of_supp ⟨q - 1, by omega⟩ hU
    (h.mono fun j hj => Fin.ext hj)
  exact ⟨⟨q - 1, by omega⟩, by simp; omega, V, hV, hUV⟩

/-! ## The last `k` wires -/

/-- `Qubits (c + k) ≃ Qubits k × Qubits c`: the target bits, then the control bits. -/
def splitLast (c k : ℕ) : Qubits (c + k) ≃ Qubits k × Qubits c :=
  (Fin.appendEquiv c k).symm.trans (Equiv.prodComm _ _)

lemma splitLast_apply_snd {c k : ℕ} (x : Qubits (c + k)) (i : Fin c) :
    (splitLast c k x).2 i = x (Fin.castAdd k i) := by
  simp [splitLast, Fin.appendEquiv_symm_apply]

lemma ucOp_eq_blockDiagonal {c k : ℕ} (V : Qubits c → Op k) :
    ucOp V = (blockDiagonal V).submatrix (splitLast c k) (splitLast c k) := by
  ext x y
  obtain ⟨⟨p, a⟩, rfl⟩ := (Fin.appendEquiv c k).surjective x
  obtain ⟨⟨q, b⟩, rfl⟩ := (Fin.appendEquiv c k).surjective y
  rw [ucOp_apply, submatrix_apply, blockDiagonal_apply]
  simp [splitLast]

lemma ucOp_mem_unitaryGroup {c k : ℕ} {V : Qubits c → Op k}
    (hV : ∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) : ucOp V ∈ unitaryGroup (Qubits (c + k)) ℂ := by
  rw [ucOp_eq_blockDiagonal]
  exact submatrix_mem_unitaryGroup (blockDiagonal_mem_unitaryGroup V hV) _

lemma supp_ucOp {c k : ℕ} (V : Qubits c → Op k) :
    Supp (fun j : Fin (c + k) => c ≤ (j : ℕ)) (ucOp V) := by
  intro x y j hj hxy
  rw [ucOp_eq_blockDiagonal, submatrix_apply, blockDiagonal_apply, ite_eq_right]
  intro he
  apply hxy
  have hj' : (j : ℕ) < c := by omega
  have := congrFun he ⟨j, hj'⟩
  rwa [splitLast_apply_snd, splitLast_apply_snd,
    show Fin.castAdd k ⟨(j : ℕ), hj'⟩ = j from Fin.ext rfl] at this

/-- **A unitary on `c + k` wires with `Supp {j ≥ c}` is `ucOp V` with every `V x` unitary.** -/
lemma isMCLast_of_supp {c k : ℕ} {U : Op (c + k)} (hU : U ∈ unitaryGroup (Qubits (c + k)) ℂ)
    (h : Supp (fun j : Fin (c + k) => c ≤ (j : ℕ)) U) : IsMCLast c k U := by
  have h' : ∀ x y, (splitLast c k x).2 ≠ (splitLast c k y).2 → U x y = 0 := by
    intro x y hxy
    have : ∃ i : Fin c, x (Fin.castAdd k i) ≠ y (Fin.castAdd k i) := by
      by_contra hc
      push Not at hc
      exact hxy (funext fun i => by rw [splitLast_apply_snd, splitLast_apply_snd, hc i])
    obtain ⟨i, hi⟩ := this
    exact h x y _ (by simp) hi
  refine ⟨blk (splitLast c k) U, blk_mem_unitaryGroup _ hU h', ?_⟩
  rw [ucOp_eq_blockDiagonal]
  exact eq_blockDiagonal _ U h'

end

end QAlgLib.RECURSIVECSD
