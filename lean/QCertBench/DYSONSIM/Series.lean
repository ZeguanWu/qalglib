import QCertBench.DYSONSIM.Realize

/-!
# DYSONSIM: the terms `B_k` as matrix elements, LW18 (B7)–(B11)

* `chainB`: the sum `∑_{m₁<⋯<m_k<i} f(m_k)⋯f(m₁)`, and its recursion `chainB_succ`, `sum_chain`;
* `uState`: the uniform superposition over the labels `m < M`;
* `gMat`: the matrix `G` of (B8), corrected (issue DSIM-2): it is lower triangular, `G_{ij} = 1/M` for
  `j < i < M`. With (B8) as printed, the products come out in the reverse order;
* `Yseq`: `D|u⟩|ψ⟩`, `DGD|u⟩|ψ⟩`, `DGDGD|u⟩|ψ⟩`, …; `Yseq_succ` computes them, and `inner_Yseq` is (B11):
  `⟨u|(DG)^{k−1}D|u⟩ = chainB F k M / M^k`.
-/

namespace QCertBench.DYSONSIM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open scoped InnerProductSpace

noncomputable section

variable {s d : ℕ}

/-! ## The sums -/

/-- `∑_{0≤m₁<⋯<m_k<i} f(m_k)⋯f(m₁)`: DYSONTRUNC's `discreteB`, without the time grid. -/
def chainB (f : ℕ → Op s) (k i : ℕ) : Op s :=
  ∑ x ∈ (Finset.range i).powersetCard k, ((x.sort (· ≥ ·)).map f).prod

lemma chainB_zero_left (f : ℕ → Op s) (i : ℕ) : chainB f 0 i = 1 := by
  simp [chainB]

lemma chainB_succ_zero (f : ℕ → Op s) (k : ℕ) : chainB f (k + 1) 0 = 0 := by
  have h : (Finset.range 0).powersetCard (k + 1) = ∅ := Finset.powersetCard_eq_empty.2 (by simp)
  rw [chainB, h, Finset.sum_empty]

/-- **The recursion of the sums**: either `i` is in the subset, as the largest element, or not. -/
lemma chainB_succ (f : ℕ → Op s) (k i : ℕ) :
    chainB f (k + 1) (i + 1) = chainB f (k + 1) i + f i * chainB f k i := by
  have hi : i ∉ Finset.range i := by simp
  rw [chainB, Finset.range_add_one, Finset.powersetCard_succ_insert hi]
  rw [Finset.sum_union, Finset.sum_image]
  · rw [chainB, chainB, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := (Finset.mem_powersetCard.1 hx).1
    have h1 : ∀ b ∈ x, i ≥ b := fun b hb => (Finset.mem_range.1 (hx' hb)).le
    have h2 : i ∉ x := fun h => hi (hx' h)
    rw [Finset.sort_insert _ h1 h2, List.map_cons, List.prod_cons]
  · intro x hx y hy hxy
    have hx' : i ∉ x := fun h => hi ((Finset.mem_powersetCard.1 hx).1 h)
    have hy' : i ∉ y := fun h => hi ((Finset.mem_powersetCard.1 hy).1 h)
    have := congrArg (fun z => Finset.erase z i) hxy
    simpa [Finset.erase_insert hx', Finset.erase_insert hy'] using this
  · rw [Finset.disjoint_left]
    intro x hx hx2
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx2
    exact hi ((Finset.mem_powersetCard.1 hx).1 (Finset.mem_insert_self i y))

/-- `∑_{j<i} f(j) chainB f k j = chainB f (k+1) i`. -/
lemma sum_chain (f : ℕ → Op s) (k i : ℕ) :
    ∑ j ∈ Finset.range i, f j * chainB f k j = chainB f (k + 1) i := by
  induction i with
  | zero => simp [chainB_succ_zero]
  | succ i ih => rw [Finset.sum_range_succ, ih, chainB_succ]

/-- The sums are homogeneous. -/
lemma chainB_smul (c : ℂ) (f : ℕ → Op s) (k i : ℕ) :
    chainB (fun j => c • f j) k i = c ^ k • chainB f k i := by
  induction k generalizing i with
  | zero => simp [chainB_zero_left]
  | succ k ihk =>
    induction i with
    | zero => simp [chainB_succ_zero]
    | succ i ihi =>
      rw [chainB_succ, chainB_succ, ihi, ihk, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pow_succ, mul_comm c (c ^ k)]

/-! ## Labels -/

/-- The labels below `i`, as numbers. -/
lemma sum_labels {β : Type*} [AddCommMonoid β] {i : ℕ} (hi : i ≤ 2 ^ d) (g : ℕ → β) :
    ∑ x ∈ Finset.univ.filter (fun x : Qubits d => toNat x < i), g (toNat x) =
      ∑ m ∈ Finset.range i, g m := by
  refine Finset.sum_nbij toNat ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
  · intro x _ y _ h
    exact toNat_bijOn.injOn (Set.mem_univ x) (Set.mem_univ y) h
  · intro m hm
    have hm' : m < i := Finset.mem_coe.1 hm |> Finset.mem_range.1
    obtain ⟨x, -, hx⟩ := (toNat_bijOn (n := d)).surjOn (lt_of_lt_of_le hm' hi)
    exact ⟨x, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx ▸ hm'⟩), hx⟩
  · intro _ _
    rfl

/-- `1/√M`. -/
def rM (M : ℕ) : ℝ := (Real.sqrt M)⁻¹

lemma rM_mul_self {M : ℕ} (hM : 0 < M) : ((rM M : ℝ) : ℂ) * ((rM M : ℝ) : ℂ) = (M : ℂ)⁻¹ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : rM M * rM M = (M : ℝ)⁻¹ := by
    rw [rM, ← mul_inv, Real.mul_self_sqrt hM'.le]
  rw [← Complex.ofReal_mul, this]
  push_cast
  rfl

/-- The uniform superposition `U|0⟩ = (1/√M)∑_{m<M}|m⟩` of (B7). -/
def uState (M d : ℕ) : State d :=
  WithLp.toLp 2 fun x => if toNat x < M then ((rM M : ℝ) : ℂ) else 0

lemma uState_apply (M : ℕ) (x : Qubits d) :
    uState M d x = if toNat x < M then ((rM M : ℝ) : ℂ) else 0 :=
  rfl

lemma uState_nonneg (M : ℕ) (x : Qubits d) : ∃ r : ℝ, 0 ≤ r ∧ uState M d x = r := by
  rw [uState_apply]
  split_ifs
  · exact ⟨rM M, inv_nonneg.2 (Real.sqrt_nonneg _), rfl⟩
  · exact ⟨0, le_rfl, by simp⟩

lemma norm_uState {M : ℕ} (hM : 0 < M) (hd : M ≤ 2 ^ d) : ‖uState M d‖ = 1 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h : ‖uState M d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ x : Qubits d, ‖uState M d x‖ ^ 2 = if toNat x < M then (M : ℝ)⁻¹ else 0 := by
      intro x
      rw [uState_apply]
      split_ifs
      · have hr : 0 ≤ rM M := inv_nonneg.2 (Real.sqrt_nonneg _)
        rw [Complex.norm_real, Real.norm_of_nonneg hr, rM, inv_pow, Real.sq_sqrt hM'.le]
      · simp
    simp only [h1]
    rw [← Finset.sum_filter, sum_labels hd (fun _ => (M : ℝ)⁻¹)]
    simp [hM'.ne']
  have h0 := norm_nonneg (uState M d)
  nlinarith

/-- **The matrix `G` of (B8), corrected** (issue DSIM-2): `G_{ij} = 1/M` for `j < i < M`. -/
def gMat (M d : ℕ) : Op d :=
  Matrix.of fun x' x => if toNat x < toNat x' ∧ toNat x' < M then (M : ℂ)⁻¹ else 0

/-! ## Vectors of the time register -/

/-- `∑_x |x⟩|g_x⟩`. -/
def vec (g : Qubits d → State s) : State (d + s) :=
  ∑ x, tensor (ket x) (g x)

lemma tensor_zero_right' (u : State d) : tensor u (0 : State s) = 0 := by
  ext z
  simp [tensor_apply]

lemma tensor_eq_vec (u : State d) (ψ : State s) : tensor u ψ = vec fun x => u x • ψ := by
  conv_lhs => rw [← UNCOMPUTE.sum_smul_ket u, UNCOMPUTE.tensor_sum_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensor_smul_left, tensor_smul_right]

/-- `D|m⟩|ψ⟩ = |m⟩F(m)|ψ⟩` on the labels `m < M`, hence on `∑_x |x⟩|g_x⟩` supported there. -/
lemma act_vec_diag {D : Op (d + s)} {F : ℕ → Op s} {M : ℕ}
    (hD : ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act D (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ))
    {g : Qubits d → State s} (hg : ∀ x, ¬ toNat x < M → g x = 0) :
    act D (vec g) = vec fun x => act (F (toNat x)) (g x) := by
  rw [vec, map_sum, vec]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : toNat x < M
  · exact hD x hx _
  · rw [hg x hx, tensor_zero_right', map_zero, map_zero, tensor_zero_right']

/-- `G ⊗ 𝟙` on `∑_x |x⟩|g_x⟩`. -/
lemma act_vec_embed (G : Op d) (g : Qubits d → State s) :
    act (embed (Fin.castAddEmb s) G) (vec g) = vec fun x' => ∑ x, G x' x • g x := by
  have h1 : ∀ x : Qubits d, act G (ket x) = ∑ x', G x' x • ket x' := by
    intro x
    conv_lhs => rw [← UNCOMPUTE.sum_smul_ket (act G (ket x))]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [act_ket]
  rw [vec, map_sum, vec]
  simp only [UNCOMPUTE.act_embed_castAdd_tensor, h1, UNCOMPUTE.tensor_sum_left, UNCOMPUTE.tensor_sum_right,
    tensor_smul_left, tensor_smul_right]
  exact Finset.sum_comm

/-- `⟨u|⟨ψ'| ∑_x |x⟩|g_x⟩`. -/
lemma inner_tensor_vec (u : State d) (ψ' : State s) (g : Qubits d → State s) :
    ⟪tensor u ψ', vec g⟫_ℂ = ∑ x, (starRingEnd ℂ) (u x) * ⟪ψ', g x⟫_ℂ := by
  rw [vec, inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [QUBITIZATION.inner_tensor, ket, EuclideanSpace.inner_single_right]
  simp

/-! ## The sequence -/

variable (D Gt : Op (d + s)) (Y0 : State (d + s))

/-- `Y0`, `D Y0`, `D Gt D Y0`, `D Gt D Gt D Y0`, …: the vectors `(DG)^{k−1} D|u⟩|ψ⟩`. -/
def Yseq : ℕ → State (d + s)
  | 0 => Y0
  | 1 => act D Y0
  | k + 2 => act D (act Gt (Yseq (k + 1)))

/-- The component of `Yseq (k + 1)` at `x`. -/
def yv (F : ℕ → Op s) (M : ℕ) (ψ : State s) (k : ℕ) (x : Qubits d) : State s :=
  if toNat x < M then
    ((((rM M : ℝ) : ℂ) * ((M : ℂ)⁻¹) ^ k)) • act (F (toNat x) * chainB F k (toNat x)) ψ
  else 0

variable {D} {F : ℕ → Op s} {M : ℕ}

/-- **The sequence, computed**: `Yseq (k+1) = (1/√M)(1/M)^k ∑_{m<M} |m⟩ F(m) chainB F k m |ψ⟩`. -/
theorem Yseq_succ
    (hD : ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act D (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ))
    (ψ : State s) (k : ℕ) :
    Yseq D (embed (Fin.castAddEmb s) (gMat M d)) (tensor (uState M d) ψ) (k + 1) =
      vec (yv F M ψ k) := by
  induction k with
  | zero =>
    show act D (tensor (uState M d) ψ) = _
    rw [tensor_eq_vec, act_vec_diag hD]
    · congr 1
      funext x
      rw [yv, uState_apply]
      split_ifs
      · simp [chainB_zero_left, map_smul]
      · simp
    · intro x hx
      rw [uState_apply, if_neg hx, zero_smul]
  | succ k ih =>
    show act D (act (embed (Fin.castAddEmb s) (gMat M d))
      (Yseq D (embed (Fin.castAddEmb s) (gMat M d)) (tensor (uState M d) ψ) (k + 1))) = _
    rw [ih, act_vec_embed]
    have hg : ∀ x' : Qubits d, (∑ x, gMat M d x' x • yv F M ψ k x) =
        if toNat x' < M then
          ((((rM M : ℝ) : ℂ) * ((M : ℂ)⁻¹) ^ (k + 1))) • act (chainB F (k + 1) (toNat x')) ψ
        else 0 := by
      intro x'
      split_ifs with hx'
      · have hle : toNat x' ≤ 2 ^ d := (toNat_lt x').le
        have h1 : ∀ x : Qubits d, gMat M d x' x • yv F M ψ k x =
            if toNat x < toNat x' then
              (fun j : ℕ => ((M : ℂ)⁻¹ * (((rM M : ℝ) : ℂ) * ((M : ℂ)⁻¹) ^ k)) •
                act (F j * chainB F k j) ψ) (toNat x)
            else 0 := by
          intro x
          by_cases hx : toNat x < toNat x'
          · have hxM : toNat x < M := hx.trans hx'
            simp only [gMat, of_apply, yv, if_pos hxM, if_pos hx, if_pos (And.intro hx hx'), smul_smul]
          · simp only [gMat, of_apply, if_neg hx, zero_smul]
            simp [hx]
        simp only [h1]
        rw [← Finset.sum_filter]
        refine (sum_labels hle (fun j : ℕ => ((M : ℂ)⁻¹ * (((rM M : ℝ) : ℂ) * ((M : ℂ)⁻¹) ^ k)) •
          act (F j * chainB F k j) ψ)).trans ?_
        rw [← Finset.smul_sum, ← sum_chain, act_sum]
        simp only [ContinuousLinearMap.sum_apply]
        congr 1
        ring
      · refine Finset.sum_eq_zero fun x _ => ?_
        have : gMat M d x' x = 0 := by
          simp [gMat, hx']
        rw [this, zero_smul]
    simp only [hg]
    rw [act_vec_diag hD]
    · congr 1
      funext x
      rw [yv]
      split_ifs
      · rw [map_smul, ← AA.act_mul_apply]
      · simp
    · intro x hx
      rw [if_neg hx]

/-- **(B11), corrected**: `⟨u|(DG)^{k−1}D|u⟩ = chainB F k M / M^k`, in vector form. -/
theorem inner_Yseq {d : ℕ} {D : Op (d + s)}
    (hM : 0 < M) (hd : M ≤ 2 ^ d)
    (hD : ∀ x : Qubits d, toNat x < M → ∀ ψ : State s,
      act D (tensor (ket x) ψ) = tensor (ket x) (act (F (toNat x)) ψ))
    (ψ' ψ : State s) (k : ℕ) :
    ⟪tensor (uState M d) ψ',
        Yseq D (embed (Fin.castAddEmb s) (gMat M d)) (tensor (uState M d) ψ) k⟫_ℂ =
      ((M : ℂ)⁻¹) ^ k * ⟪ψ', act (chainB F k M) ψ⟫_ℂ := by
  cases k with
  | zero =>
    show ⟪tensor (uState M d) ψ', tensor (uState M d) ψ⟫_ℂ = _
    rw [QUBITIZATION.inner_tensor, inner_self_eq_norm_sq_to_K, norm_uState hM hd, chainB_zero_left, act_one]
    simp
  | succ k =>
    rw [Yseq_succ hD, inner_tensor_vec]
    have h1 : ∀ x : Qubits d, (starRingEnd ℂ) (uState M d x) * ⟪ψ', yv F M ψ k x⟫_ℂ =
        if toNat x < M then
          (fun j : ℕ => ((M : ℂ)⁻¹) ^ (k + 1) * ⟪ψ', act (F j * chainB F k j) ψ⟫_ℂ) (toNat x)
        else 0 := by
      intro x
      rw [yv, uState_apply]
      split_ifs
      · rw [inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, rM_mul_self hM, pow_succ']
      · simp
    simp only [h1]
    rw [← Finset.sum_filter]
    refine (sum_labels hd (fun j : ℕ => ((M : ℂ)⁻¹) ^ (k + 1) *
      ⟪ψ', act (F j * chainB F k j) ψ⟫_ℂ)).trans ?_
    rw [← Finset.mul_sum, ← sum_chain, act_sum]
    simp only [ContinuousLinearMap.sum_apply, inner_sum]

end

end QCertBench.DYSONSIM
