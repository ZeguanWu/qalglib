import QCertBench.MATPOWER.Thm7
import QCertBench.MATPOWER.Sanity

/-!
# MATPOWER: controlled block-encodings on a register wire

For Lemma 52's factors `|0⟩⟨0|_r ⊗ I + |1⟩⟨1|_r ⊗ e^{iτH}` (CGJ Eq. (32)):
* `sumEmb n v`: the first `n` wires fixed, the rest placed by `v`; the block over the `n` ancillas of
  `embed (sumEmb n v) M` is `embed v (block M)` (`block_embed_sumEmb`);
* `ctlLast n s`: the control of `controlled X` moved behind the `n` ancillas of `X`; the block of the result is
  `controlled (block X)` (`block_ctlLast`);
* `vCtl m s r`: the control on wire `r` of an `m`-qubit register, the system after the register;
  `embed (vCtl m s r) (controlled X) = ∑_b |b⟩⟨b| ⊗ (X if b_r = 1, else I)` (`embed_vCtl`);
* `norm_embed_le` (as in item CASQLSP) and `norm_controlled_sub_le`.
-/

namespace QCertBench.MATPOWER

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Norms -/

/-- `embed w` as a unital `⋆`-algebra homomorphism (as in item CASQLSP). -/
def embedHom {k n : ℕ} (w : Fin k ↪ Fin n) : Op k →⋆ₐ[ℂ] Op n where
  toFun := embed w
  map_one' := embed_one w
  map_mul' U V := embed_mul w U V
  map_zero' := embed_zero w
  map_add' U V := embed_add w U V
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [embed_smul, embed_one]
  map_star' U := by
    simp only [star_eq_conjTranspose]
    exact embed_conjTranspose w U

lemma norm_embed_le {k n : ℕ} (w : Fin k ↪ Fin n) (U : Op k) : ‖embed w U‖ ≤ ‖U‖ :=
  NonUnitalStarAlgHom.norm_apply_le (embedHom w) U

lemma embed_sub' {k n : ℕ} (w : Fin k ↪ Fin n) (U V : Op k) :
    embed w (U - V) = embed w U - embed w V :=
  map_sub (embedHom w) U V

lemma norm_proj_le {m : ℕ} (b : Qubits m) : ‖proj b‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := proj b)
  rw [star_eq_conjTranspose, proj_conjTranspose, proj_mul_self] at h
  nlinarith [norm_nonneg (proj b)]

lemma kron_sub_right {m n : ℕ} (A : Op m) (B C : Op n) :
    DENSITY.kron A (B - C) = DENSITY.kron A B - DENSITY.kron A C := by
  ext x y
  simp [DENSITY.kron, mul_sub]

lemma norm_controlled_sub_le {n : ℕ} (E B : Op n) : ‖controlled E - controlled B‖ ≤ ‖E - B‖ := by
  rw [controlled_eq_kron, controlled_eq_kron, add_sub_add_left_eq_sub, ← kron_sub_right]
  have hk : DENSITY.kron P1 (E - B) = DENSITY.kron P1 1 * DENSITY.kron 1 (E - B) := by
    rw [DENSITY.kron_mul_kron, mul_one, one_mul]
  rw [hk, ← DENSITY.embed_castAddEmb_eq_kron, ← DENSITY.embed_natAddEmb_eq_kron]
  calc _ ≤ ‖embed (Fin.castAddEmb n) P1‖ * ‖embed (Fin.natAddEmb 1) (E - B)‖ := norm_mul_le _ _
    _ ≤ 1 * ‖E - B‖ := by
        gcongr
        · exact (norm_embed_le _ _).trans (norm_proj_le _)
        · exact norm_embed_le _ _
    _ = ‖E - B‖ := one_mul _

/-! ## Ancillas kept first -/

/-- `n + k` wires into `n + N` wires: the first `n` fixed, the other `k` placed by `v`. -/
def sumEmbFun (n : ℕ) {k N : ℕ} (v : Fin k ↪ Fin N) (i : Fin (n + k)) : Fin (n + N) :=
  Fin.addCases (fun j => Fin.castAdd N j) (fun j => Fin.natAdd n (v j)) i

/-- `sumEmbFun` as an embedding. -/
def sumEmb (n : ℕ) {k N : ℕ} (v : Fin k ↪ Fin N) : Fin (n + k) ↪ Fin (n + N) where
  toFun := sumEmbFun n v
  inj' := by
    intro i j h
    simp only [sumEmbFun] at h
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left] at h
        rw [Fin.castAdd_inj.1 h]
      | right j₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (castAdd_ne_natAdd _ _)
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (castAdd_ne_natAdd _ _)
      | right j₂ =>
        simp only [Fin.addCases_right] at h
        rw [v.injective ((Fin.natAdd_inj n).1 h)]

@[simp] lemma sumEmb_castAdd {n k N : ℕ} (v : Fin k ↪ Fin N) (j : Fin n) :
    sumEmb n v (Fin.castAdd k j) = Fin.castAdd N j := by
  show sumEmbFun n v (Fin.castAdd k j) = _
  simp [sumEmbFun]

@[simp] lemma sumEmb_natAdd {n k N : ℕ} (v : Fin k ↪ Fin N) (j : Fin k) :
    sumEmb n v (Fin.natAdd n j) = Fin.natAdd n (v j) := by
  show sumEmbFun n v (Fin.natAdd n j) = _
  simp [sumEmbFun]

lemma append_comp_sumEmb {n k N : ℕ} (v : Fin k ↪ Fin N) (u : Qubits n) (z : Qubits N) :
    Fin.append u z ∘ sumEmb n v = Fin.append u (z ∘ v) := by
  funext i
  induction i using Fin.addCases <;> simp

lemma agree_sumEmb {n k N : ℕ} (v : Fin k ↪ Fin N) (u : Qubits n) (x y : Qubits N) :
    Agree (sumEmb n v) (Fin.append u x) (Fin.append u y) ↔ Agree v x y := by
  constructor
  · intro hA j hj
    have := hA (Fin.natAdd n j) (fun i => by
      induction i using Fin.addCases with
      | left i₁ => simpa using castAdd_ne_natAdd i₁ j
      | right i₂ => simpa using hj i₂)
    simpa using this
  · intro hv j hj
    induction j using Fin.addCases with
    | left j₁ => exact absurd (sumEmb_castAdd v j₁) (hj _)
    | right j₂ =>
      simp only [Fin.append_right]
      exact hv j₂ fun i h => hj (Fin.natAdd n i) (by simp [h])

lemma block_embed_sumEmb {n k N : ℕ} (v : Fin k ↪ Fin N) (M : Op (n + k)) :
    block (a := n) (s := N) (embed (sumEmb n v) M) = embed v (block (a := n) (s := k) M) := by
  ext x y
  rw [block_apply, embed_apply, embed_apply, append_comp_sumEmb, append_comp_sumEmb]
  by_cases h : Agree v x y
  · rw [ite_eq_left ((agree_sumEmb v 0 x y).2 h), ite_eq_left h, block_apply]
  · rw [ite_eq_right fun h' => h ((agree_sumEmb v 0 x y).1 h'), ite_eq_right h]

/-! ## The control behind the ancillas -/

/-- The wires of `controlled X` (`1 + (n + s)`) in `n + (1 + s)`: the control goes after the `n` ancillas. -/
def ctlLastFun (n s : ℕ) (i : Fin (1 + (n + s))) : Fin (n + (1 + s)) :=
  Fin.addCases (fun c => Fin.natAdd n (Fin.castAdd s c))
    (fun j => Fin.addCases (fun k => Fin.castAdd (1 + s) k) (fun l => Fin.natAdd n (Fin.natAdd 1 l)) j) i

lemma ctlLastFun_surj (n s : ℕ) : Function.Surjective (ctlLastFun n s) := by
  intro j
  induction j using Fin.addCases with
  | left k => exact ⟨Fin.natAdd 1 (Fin.castAdd s k), by simp [ctlLastFun]⟩
  | right t =>
    induction t using Fin.addCases with
    | left c => exact ⟨Fin.castAdd (n + s) c, by simp [ctlLastFun]⟩
    | right l => exact ⟨Fin.natAdd 1 (Fin.natAdd n l), by simp [ctlLastFun]⟩

/-- `ctlLastFun` as an embedding (a bijection). -/
def ctlLast (n s : ℕ) : Fin (1 + (n + s)) ↪ Fin (n + (1 + s)) :=
  ⟨ctlLastFun n s, ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨ctlLastFun_surj n s, by simp only [Fintype.card_fin]; omega⟩).1⟩

@[simp] lemma ctlLast_castAdd {n s : ℕ} (c : Fin 1) :
    ctlLast n s (Fin.castAdd (n + s) c) = Fin.natAdd n (Fin.castAdd s c) := by
  simp [ctlLast, ctlLastFun, Function.Embedding.coeFn_mk]

@[simp] lemma ctlLast_natAdd_castAdd {n s : ℕ} (k : Fin n) :
    ctlLast n s (Fin.natAdd 1 (Fin.castAdd s k)) = Fin.castAdd (1 + s) k := by
  simp [ctlLast, ctlLastFun, Function.Embedding.coeFn_mk]

@[simp] lemma ctlLast_natAdd_natAdd {n s : ℕ} (l : Fin s) :
    ctlLast n s (Fin.natAdd 1 (Fin.natAdd n l)) = Fin.natAdd n (Fin.natAdd 1 l) := by
  simp [ctlLast, ctlLastFun, Function.Embedding.coeFn_mk]

lemma ctlLast_surj (n s : ℕ) (j : Fin (n + (1 + s))) : ∃ i, ctlLast n s i = j :=
  ctlLastFun_surj n s j

lemma append_comp_ctlLast {n s : ℕ} (u : Qubits n) (c : Qubits 1) (y : Qubits s) :
    Fin.append u (Fin.append c y) ∘ ctlLast n s = Fin.append c (Fin.append u y) := by
  funext i
  induction i using Fin.addCases with
  | left c₀ => simp
  | right j => induction j using Fin.addCases <;> simp

lemma one_append_zero {n s : ℕ} (y y' : Qubits s) :
    (1 : Op (n + s)) (Fin.append 0 y) (Fin.append 0 y') = (1 : Op s) y y' := by
  simp only [Matrix.one_apply, append_inj, true_and]

lemma block_ctlLast {n s : ℕ} (X : Op (n + s)) :
    block (a := n) (s := 1 + s) (embed (ctlLast n s) (controlled X)) =
      controlled (block (a := n) (s := s) X) := by
  apply op_ext_append
  intro c y c' y'
  have hA : Agree (ctlLast n s) (Fin.append 0 (Fin.append c y)) (Fin.append 0 (Fin.append c' y')) :=
    fun j hj => absurd (ctlLast_surj n s j) (fun ⟨i, hi⟩ => hj i hi)
  rw [block_apply, embed_apply, ite_eq_left hA, append_comp_ctlLast, append_comp_ctlLast,
    controlled_eq_kron, controlled_eq_kron, Matrix.add_apply, Matrix.add_apply,
    DENSITY.kron_apply, DENSITY.kron_apply, DENSITY.kron_apply, DENSITY.kron_apply,
    one_append_zero, block_apply]

/-! ## The control on a register wire -/

/-- The wires of `controlled X` (`1 + s`) in `m + s`: the control on register wire `r`. -/
def vCtlFun (m s : ℕ) (r : Fin m) (i : Fin (1 + s)) : Fin (m + s) :=
  Fin.addCases (fun _ => Fin.castAdd s r) (fun l => Fin.natAdd m l) i

/-- `vCtlFun` as an embedding. -/
def vCtl (m s : ℕ) (r : Fin m) : Fin (1 + s) ↪ Fin (m + s) where
  toFun := vCtlFun m s r
  inj' := by
    intro i j h
    simp only [vCtlFun] at h
    induction i using Fin.addCases with
    | left i₁ =>
      induction j using Fin.addCases with
      | left j₁ => rw [Subsingleton.elim i₁ j₁]
      | right j₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h (castAdd_ne_natAdd _ _)
    | right i₂ =>
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact absurd h.symm (castAdd_ne_natAdd _ _)
      | right j₂ =>
        simp only [Fin.addCases_right] at h
        rw [(Fin.natAdd_inj m).1 h]

@[simp] lemma vCtl_castAdd {m s : ℕ} (r : Fin m) (c : Fin 1) :
    vCtl m s r (Fin.castAdd s c) = Fin.castAdd s r := by
  show vCtlFun m s r (Fin.castAdd s c) = _
  simp [vCtlFun]

@[simp] lemma vCtl_natAdd {m s : ℕ} (r : Fin m) (l : Fin s) :
    vCtl m s r (Fin.natAdd 1 l) = Fin.natAdd m l := by
  show vCtlFun m s r (Fin.natAdd 1 l) = _
  simp [vCtlFun]

/-- The block-diagonal operator `∑_b |b⟩⟨b| ⊗ Y_b` on an `m`-qubit register and `s` qubits. -/
def bdiag {m s : ℕ} (Y : Qubits m → Op s) : Op (m + s) :=
  ∑ b, DENSITY.kron (proj b) (Y b)

lemma bdiag_apply {m s : ℕ} (Y : Qubits m → Op s) (x x' : Qubits m) (y y' : Qubits s) :
    bdiag Y (Fin.append x y) (Fin.append x' y') = if x = x' then Y x y y' else 0 := by
  simp only [bdiag, Matrix.sum_apply, DENSITY.kron_apply, proj, single_apply]
  by_cases h : x = x'
  · subst h
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun b _ => by
      by_cases hb : b = x
      · subst hb
        simp [h]
      · simp [hb]

lemma append_comp_vCtl {m s : ℕ} (r : Fin m) (x : Qubits m) (y : Qubits s) :
    Fin.append x y ∘ vCtl m s r = Fin.append ![x r] y := by
  funext i
  induction i using Fin.addCases with
  | left c => simp
  | right l => simp

lemma agree_vCtl {m s : ℕ} (r : Fin m) (x x' : Qubits m) (y y' : Qubits s) :
    Agree (vCtl m s r) (Fin.append x y) (Fin.append x' y') ↔ ∀ r', r' ≠ r → x r' = x' r' := by
  constructor
  · intro hA r' hr'
    have := hA (Fin.castAdd s r') (fun i => by
      induction i using Fin.addCases with
      | left c => simpa using Ne.symm hr'
      | right l => simpa using (castAdd_ne_natAdd r' l).symm)
    simpa using this
  · intro hx j hj
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.append_left]
      exact hx j₁ fun h => hj (Fin.castAdd s 0) (by simp [h])
    | right j₂ => exact absurd (vCtl_natAdd r j₂) (hj _)

lemma embed_vCtl {m s : ℕ} (r : Fin m) (X : Op s) :
    embed (vCtl m s r) (controlled X) = bdiag fun b => if b r = 1 then X else 1 := by
  apply op_ext_append
  intro x y x' y'
  rw [bdiag_apply, embed_apply, append_comp_vCtl, append_comp_vCtl, controlled_eq_kron,
    Matrix.add_apply, DENSITY.kron_apply, DENSITY.kron_apply]
  simp only [proj, single_apply, vec1_inj]
  by_cases hxx : x = x'
  · subst hxx
    rw [ite_eq_left ((agree_vCtl r x x y y').2 fun _ _ => rfl)]
    rcases Fin.exists_fin_two.1 ⟨x r, rfl⟩ with h0 | h1
    · simp [h0]
    · simp [h1]
  · rw [ite_eq_right hxx]
    by_cases hA : Agree (vCtl m s r) (Fin.append x y) (Fin.append x' y')
    · rw [ite_eq_left hA]
      have hr : x r ≠ x' r := fun h => hxx (funext fun r' => by
        by_cases hr' : r' = r
        · subst hr'
          exact h
        · exact (agree_vCtl r x x' y y').1 hA r' hr')
      have h0 : ¬(0 = x r ∧ 0 = x' r) := fun h => hr (h.1.symm.trans h.2)
      have h1 : ¬(1 = x r ∧ 1 = x' r) := fun h => hr (h.1.symm.trans h.2)
      simp [h0, h1]
    · rw [ite_eq_right hA]

end

end QCertBench.MATPOWER
