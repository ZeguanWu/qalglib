import QCertBench.TROTTERCOMM.Order
import QCertBench.TROTTERCOMM.Words

/-!
# TROTTERCOMM: the factors of the product formula with their labels; the bound on `𝒮′ − H𝒮`

The factors of item TROTTER's `pfList a π H` (left to right) carry the labels
`lab = [(Υ−1, Γ−1), …, (Υ−1, 0), …, (0, Γ−1), …, (0, 0)]` (stage, position): the factor of the label
`(υ, γ)` is `a_{(υ,γ)} H_{π_υ(γ)}`. The labels are distinct and cover `Fin Υ × Fin Γ`, and
`(υ, γ) ↦ (υ, π_υ(γ))` is injective, so the counting of `Words` applies to every conjugation, and the
sum over the factors of a function of the summand `π_υ(γ)` is `Υ` times the sum over the summands.

`norm_errF_le`: for `τ ≥ 0`, a `p`th-order formula (`p ≥ 1`) and weights `w` with
`‖e^{uB}‖ ≤ e^{u w(B)}` on the factors, `‖𝒮′(τ) − H𝒮(τ)‖ ≤ Υ^{p+1} α̃_comm τ^p e^{τ∑ w}`.
-/

namespace QCertBench.TROTTERCOMM

open Matrix Filter Topology Asymptotics QCertBench.HADAMARDLEMMA QCertBench.TROTTER
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ}

local notation "M" => Matrix ι ι ℂ

/-- The labels `(υ, γ)` of the factors of the product formula, left to right. -/
def lab (Υ Γ : ℕ) : List (Fin Υ × Fin Γ) :=
  (List.ofFn fun υ : Fin Υ => (List.ofFn fun γ : Fin Γ => (υ, γ)).reverse).reverse.flatten

/-- The factor of a label. -/
noncomputable def gen (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → M) (x : Fin Υ × Fin Γ) : M :=
  a x.1 x.2 • H (π x.1 x.2)

omit [Fintype ι] [DecidableEq ι] in
theorem pfList_eq_map (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → M) :
    pfList a π H = (lab Υ Γ).map (gen a π H) := by
  simp [pfList, lab, gen, List.map_flatten, List.map_reverse, List.map_ofFn, Function.comp_def]

theorem mem_lab (x : Fin Υ × Fin Γ) : x ∈ lab Υ Γ := by
  simp only [lab, List.mem_flatten, List.mem_reverse, List.mem_ofFn]
  exact ⟨_, ⟨x.1, rfl⟩, by simp only [List.mem_reverse, List.mem_ofFn]; exact ⟨x.2, rfl⟩⟩

theorem nodup_lab : (lab Υ Γ).Nodup := by
  rw [lab, List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · simp only [List.mem_reverse, List.mem_ofFn] at hl
    obtain ⟨υ, rfl⟩ := hl
    exact List.nodup_reverse.2 (List.nodup_ofFn.2 fun γ γ' h => by simpa using h)
  · rw [List.pairwise_reverse, List.pairwise_ofFn]
    intro i j hij x hx hx'
    simp only [List.mem_reverse, List.mem_ofFn] at hx hx'
    obtain ⟨γ, rfl⟩ := hx
    obtain ⟨γ', h⟩ := hx'
    have hfst := congrArg Prod.fst h
    simp only at hfst
    exact absurd hij (by rw [hfst]; exact lt_irrefl _)

/-- The sum over the factors of a function of the summand is `Υ` times the sum over the summands. -/
theorem sum_lab_summand (π : Fin Υ → Equiv.Perm (Fin Γ)) (f : Fin Γ → ℝ) :
    ((lab Υ Γ).map fun x => f (π x.1 x.2)).sum = Υ * ∑ γ, f γ := by
  rw [← List.sum_toFinset _ nodup_lab]
  have hu : (lab Υ Γ).toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.2 (mem_lab x)
  rw [hu, Fintype.sum_prod_type]
  simp only [fun υ => Equiv.sum_comp (π υ) f, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **The counting for one conjugation** (CSTWZ (191)), for the factor `k` of the product formula and
the layers to its left. -/
theorem alphaComm_pfList_le (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → M) (ha : ∀ υ γ, |a υ γ| ≤ 1) (p : ℕ) (k : Fin ((lab Υ Γ).map (gen a π H)).length) :
    alphaComm (((lab Υ Γ).map (gen a π H)).take k).reverse.get
        (((lab Υ Γ).map (gen a π H)).get k) p ≤
      (p ! : ℝ) * (Υ : ℝ) ^ p * ∑ g : Fin p → Fin Γ, ‖nestedComm H
        (Fin.cons (π ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).1
          ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).2) g : Fin (p + 1) → Fin Γ)‖ := by
  set ℓ := ((lab Υ Γ).take k).reverse with hℓ
  have hℓnd : ℓ.Nodup := List.nodup_reverse.2 (nodup_lab.sublist (List.take_sublist _ _))
  have hlen : (((lab Υ Γ).map (gen a π H)).take k).reverse.length = ℓ.length := by simp [ℓ]
  -- the layers in the form `c_i • H_{σ i}`
  let x : Fin (((lab Υ Γ).map (gen a π H)).take k).reverse.length → Fin Υ × Fin Γ :=
    fun i => ℓ[(i : ℕ)]'(hlen ▸ i.2)
  have hA : (((lab Υ Γ).map (gen a π H)).take k).reverse.get =
      fun i => a (x i).1 (x i).2 • H (π (x i).1 (x i).2) := by
    funext i
    simp [x, ℓ, List.getElem_reverse, List.getElem_take, List.getElem_map, gen]
  have hX : ((lab Υ Γ).map (gen a π H)).get k =
      a ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).1 ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).2 •
        (1 : ℝ) • H (π ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).1
          ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).2) := by
    rw [one_smul, List.get_eq_getElem, List.getElem_map]
    rfl
  have hinj : Function.Injective fun i => ((x i).1, π (x i).1 (x i).2) := by
    intro i j h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2' : (x i).2 = (x j).2 := by
      rw [h1] at h2; exact (π (x j).1).injective h2
    have hx : x i = x j := Prod.ext h1 h2'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hℓnd).1 hx)
  rw [hA, hX, ← smul_assoc, smul_eq_mul, mul_one]
  exact alphaComm_le_count H (fun i => a (x i).1 (x i).2) (fun i => π (x i).1 (x i).2)
    (fun i => (x i).1) hinj (fun i => ha _ _) _ (ha _ _) _ p

/-- **CSTWZ (186)–(191) with the refinement of pp. 52–53**: for `τ ≥ 0`, a product formula with
`|a| ≤ 1` of order `p ≥ 1` for `H = ∑_γ H_γ`, and weights `w ≥ 0` with `‖e^{uB}‖ ≤ e^{u w(B)}` for
`0 ≤ u ≤ τ` on the factors, `‖𝒮′(τ) − H𝒮(τ)‖ ≤ Υ^{p+1} α̃_comm τ^p e^{τ ∑_B w(B)}`. -/
theorem norm_errF_le (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → M)
    (ha : ∀ υ γ, |a υ γ| ≤ 1) {p : ℕ} (hp : 1 ≤ p)
    (h : IsOrder p (productFormula a π H) (∑ γ, H γ)) (w : M → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hw0 : ∀ B ∈ pfList a π H, 0 ≤ w B)
    (hw : ∀ B ∈ pfList a π H, ∀ u : ℝ, 0 ≤ u → u ≤ τ →
      ‖NormedSpace.exp (u • B)‖ ≤ Real.exp (u * w B)) :
    ‖errF (pfList a π H) (∑ γ, H γ) τ‖ ≤
      (Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p *
        Real.exp (τ * ((pfList a π H).map w).sum) := by
  rw [productFormula_eq_listExp] at h
  set L := pfList a π H with hL
  have hE := error_eq_sum_remainder L (∑ γ, H γ) hp h τ
  set E := Real.exp (τ * (L.map w).sum)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  rw [hE]
  have hstep : ∀ k : Fin L.length,
      ‖remainder (L.take k).reverse.get (L.get k) p τ * listExp L τ‖ ≤
        alphaComm (L.take k).reverse.get (L.get k) p * τ ^ p / p ! * E :=
    norm_remainder_mul_listExp_le L w p hτ hw0 hw
  -- the counting, summed over the factors
  set f : Fin Γ → ℝ := fun γ => ∑ g : Fin p → Fin Γ,
    ‖nestedComm H (Fin.cons γ g : Fin (p + 1) → Fin Γ)‖
  have hcount : ∑ k : Fin L.length, alphaComm (L.take k).reverse.get (L.get k) p ≤
      (p ! : ℝ) * (Υ : ℝ) ^ p * (Υ * ∑ γ, f γ) := by
    rw [← sum_lab_summand π f, hL, pfList_eq_map]
    calc ∑ k : Fin ((lab Υ Γ).map (gen a π H)).length,
          alphaComm (((lab Υ Γ).map (gen a π H)).take k).reverse.get
            (((lab Υ Γ).map (gen a π H)).get k) p
        ≤ ∑ k : Fin ((lab Υ Γ).map (gen a π H)).length, (p ! : ℝ) * (Υ : ℝ) ^ p *
            f (π ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).1
              ((lab Υ Γ)[(k : ℕ)]'(by simpa using k.2)).2) :=
          Finset.sum_le_sum fun k _ => alphaComm_pfList_le a π H ha p k
      _ = (p ! : ℝ) * (Υ : ℝ) ^ p * ((lab Υ Γ).map fun x => f (π x.1 x.2)).sum := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp
  have hf0 : 0 ≤ ∑ γ, f γ := Finset.sum_nonneg fun γ _ =>
    Finset.sum_nonneg fun g _ => norm_nonneg _
  calc ‖∑ k : Fin L.length, remainder (L.take k).reverse.get (L.get k) p τ * listExp L τ‖
      ≤ ∑ k : Fin L.length, alphaComm (L.take k).reverse.get (L.get k) p * τ ^ p / p ! * E :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hstep k)
    _ = (∑ k : Fin L.length, alphaComm (L.take k).reverse.get (L.get k) p) *
          (τ ^ p / p ! * E) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (p ! : ℝ) * (Υ : ℝ) ^ p * (Υ * ∑ γ, f γ) * (τ ^ p / p ! * E) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p * E := by
        rw [alphaTilde_eq]
        have : (p ! : ℝ) ≠ 0 := by positivity
        field_simp
        ring

end QCertBench.TROTTERCOMM
