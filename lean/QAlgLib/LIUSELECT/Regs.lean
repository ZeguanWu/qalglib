import QAlgLib.LIUSELECT.StatementPart2
import QAlgLib.BLOCKENC.Basic

/-!
# LIUSELECT, part 2: the registers of a query (proof)

A basis label of a query as `mk u f I i`: slot `u` (register `S`), flag `f` (`F`), block label `I`
(`B`) and position `i` (`T`); sums over basis labels as sums over the four registers; a data label
as a block label and a position (`hiB`, `loT`); an operator's entries through its blocks.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT

noncomputable section

section Regs

variable {σ β τ : ℕ}

/-- The basis label with slot `u`, flag `f`, block label `I` and position `i`. -/
def mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) : Qubits ((σ + 1) + (β + τ)) :=
  Fin.append (Fin.append u fun _ : Fin 1 => f) (Fin.append I i)

@[simp] lemma sReg_mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) :
    sReg (mk u f I i) = u := by
  funext j
  simp [sReg, mk]

@[simp] lemma fReg_mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) :
    fReg (mk u f I i) = f := by
  simp [fReg, mk]

@[simp] lemma bReg_mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) :
    bReg (mk u f I i) = I := by
  funext j
  simp [bReg, mk]

@[simp] lemma tReg_mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) :
    tReg (mk u f I i) = i := by
  funext j
  simp [tReg, mk]

lemma ftReg_mk (u : Qubits σ) (f : Fin 2) (I : Qubits β) (i : Qubits τ) :
    ftReg (mk u f I i) = Fin.append (fun _ : Fin 1 => f) i := by
  simp [ftReg]

lemma mk_regs (z : Qubits ((σ + 1) + (β + τ))) : mk (sReg z) (fReg z) (bReg z) (tReg z) = z := by
  funext j
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j₁
    · simp [mk, sReg]
    · rw [Fin.fin_one_eq_zero b]
      simp [mk, fReg]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j₂
    · simp [mk, bReg]
    · simp [mk, tReg]

lemma mk_inj {u u' : Qubits σ} {f f' : Fin 2} {I I' : Qubits β} {i i' : Qubits τ} :
    mk u f I i = mk u' f' I' i' ↔ u = u' ∧ f = f' ∧ I = I' ∧ i = i' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg sReg h
    · simpa using congrArg fReg h
    · simpa using congrArg bReg h
    · simpa using congrArg tReg h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

lemma eq_mk_iff (z : Qubits ((σ + 1) + (β + τ))) (u : Qubits σ) (f : Fin 2) (I : Qubits β)
    (i : Qubits τ) : z = mk u f I i ↔ sReg z = u ∧ fReg z = f ∧ bReg z = I ∧ tReg z = i := by
  conv_lhs => rw [← mk_regs z]
  exact mk_inj

lemma regs_ext {z z' : Qubits ((σ + 1) + (β + τ))} (h1 : sReg z = sReg z') (h2 : fReg z = fReg z')
    (h3 : bReg z = bReg z') (h4 : tReg z = tReg z') : z = z' := by
  rw [← mk_regs z', eq_mk_iff]
  exact ⟨h1, h2, h3, h4⟩

/-- The basis labels of a query as quadruples. -/
def regEquiv : (Qubits σ × Fin 2 × Qubits β × Qubits τ) ≃ Qubits ((σ + 1) + (β + τ)) where
  toFun p := mk p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun z := (sReg z, fReg z, bReg z, tReg z)
  left_inv p := by simp
  right_inv z := mk_regs z

lemma sum_regs {M : Type*} [AddCommMonoid M] (F : Qubits ((σ + 1) + (β + τ)) → M) :
    ∑ z, F z = ∑ u, ∑ f, ∑ I, ∑ i, F (mk u f I i) := by
  rw [← regEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The flag and the position together determine `ftReg`. -/
lemma ftReg_eq_iff (z z' : Qubits ((σ + 1) + (β + τ))) :
    ftReg z = ftReg z' ↔ fReg z = fReg z' ∧ tReg z = tReg z' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h (Fin.castAdd τ 0)
      simpa [ftReg] using this
    · funext j
      have := congrFun h (Fin.natAdd 1 j)
      simpa [ftReg] using this
  · rintro ⟨h1, h2⟩
    simp [ftReg, h1, h2]

/-- A label of `F, T` as a flag and a position. -/
lemma ft_split (y : Qubits (1 + τ)) :
    Fin.append (fun _ : Fin 1 => y (Fin.castAdd τ 0)) (fun j => y (Fin.natAdd 1 j)) = y := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [Fin.fin_one_eq_zero a]
    simp
  · simp

/-- Sums over the labels of `F, T` as sums over a flag and a position. -/
lemma sum_ft {M : Type*} [AddCommMonoid M] (G : Qubits (1 + τ) → M) :
    ∑ y, G y = ∑ f : Fin 2, ∑ i : Qubits τ, G (Fin.append (fun _ : Fin 1 => f) i) := by
  let e : Fin 2 × Qubits τ ≃ Qubits (1 + τ) :=
    { toFun := fun p => Fin.append (fun _ : Fin 1 => p.1) p.2
      invFun := fun y => (y (Fin.castAdd τ 0), fun j => y (Fin.natAdd 1 j))
      left_inv := fun p => by
        ext
        · simp
        · simp
      right_inv := fun y => ft_split y }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

/-! ## Data labels as blocks -/

/-- The block label of a data label: its first `β` wires. -/
def hiB (X : Qubits (β + τ)) : Qubits β := fun i => X (Fin.castAdd τ i)

/-- The position of a data label within its block: its last `τ` wires. -/
def loT (X : Qubits (β + τ)) : Qubits τ := fun i => X (Fin.natAdd β i)

lemma append_hiB_loT (X : Qubits (β + τ)) : Fin.append (hiB X) (loT X) = X := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [hiB, loT]

@[simp] lemma hiB_append (I : Qubits β) (i : Qubits τ) : hiB (Fin.append I i) = I := by
  funext j
  simp [hiB]

@[simp] lemma loT_append (I : Qubits β) (i : Qubits τ) : loT (Fin.append I i) = i := by
  funext j
  simp [loT]

/-- The ancilla-zero label of the data label `X`. -/
lemma append_zero_data (X : Qubits (β + τ)) :
    (Fin.append (0 : Qubits (σ + 1)) X : Qubits ((σ + 1) + (β + τ))) =
      mk 0 0 (hiB X) (loT X) := by
  rw [eq_mk_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j
    simp [sReg]
  · simp [fReg]
  · funext j
    simp [bReg, hiB]
  · funext j
    simp [tReg, loT]

/-- An entry of an operator on the data through its blocks. -/
lemma apply_eq_blk (K : Op (β + τ)) (X Y : Qubits (β + τ)) :
    K X Y = blk K (hiB X) (hiB Y) (loT X) (loT Y) := by
  simp [blk, append_hiB_loT]

lemma op_ext_blk {K K' : Op (β + τ)} (h : ∀ I J, blk K I J = blk K' I J) : K = K' := by
  ext X Y
  rw [apply_eq_blk K X Y, apply_eq_blk K' X Y, h]

lemma blk_conjTranspose (K : Op (β + τ)) (I J : Qubits β) : blk Kᴴ I J = (blk K J I)ᴴ := by
  ext x y
  simp [blk, conjTranspose_apply]

lemma blk_sub (K K' : Op (β + τ)) (I J : Qubits β) : blk (K - K') I J = blk K I J - blk K' I J := by
  ext x y
  simp [blk]

lemma blk_smul (c : ℂ) (K : Op (β + τ)) (I J : Qubits β) : blk (c • K) I J = c • blk K I J := by
  ext x y
  simp [blk]

/-- The ancilla-zero block of an operator on a query, at the data labels `X, Y`. -/
lemma block_apply_mk (U : Op ((σ + 1) + (β + τ))) (X Y : Qubits (β + τ)) :
    BLOCKENC.block U X Y = U (mk 0 0 (hiB X) (loT X)) (mk 0 0 (hiB Y) (loT Y)) := by
  rw [BLOCKENC.block_apply, append_zero_data, append_zero_data]

/-- The blocks of the ancilla-zero block. -/
lemma blk_block_apply (U : Op ((σ + 1) + (β + τ))) (I J : Qubits β) (i j : Qubits τ) :
    blk (BLOCKENC.block U) I J i j = U (mk 0 0 I i) (mk 0 0 J j) := by
  rw [blk, of_apply, block_apply_mk, hiB_append, hiB_append, loT_append, loT_append]

/-- The flag-`0` block of an operator on `F, T`. -/
lemma block_one_apply (W : Op (1 + τ)) (i j : Qubits τ) :
    BLOCKENC.block W i j = W (Fin.append (fun _ : Fin 1 => 0) i) (Fin.append (fun _ : Fin 1 => 0) j) :=
  BLOCKENC.block_apply W i j

end Regs

end

end QAlgLib.LIUSELECT
