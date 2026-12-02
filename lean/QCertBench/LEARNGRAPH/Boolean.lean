import QCertBench.LEARNGRAPH.Statement
import QCertBench.SPANALG.Witness
import QCertBench.LEARNGRAPH.Basic

/-!
# LEARNGRAPH: the span program of a learning graph (`Bel12` §3.3, Boolean case)

Proof module.

* `prog G f D`: the span program of (1). The space has the orthonormal vectors `t_(S, σ)` for every
  set `S` and every `σ` restricted to `S` (`tv S σ`); the target is `t_∅`. Each arc `e = (S, j)`, each
  `σ` on `S` and each `b` give the input vector `√w_e (t_σ − t_{σ ∪ {j ↦ b}})` labeled `(j, b)`;
  every 1-certificate `σ` on `S` gives the free input vector `t_σ`.
* `negW x`: the negative witness `w' = ∑_S t_{x|S}` of a 0-input, of size `∑_e w_e`.
* `posW x p`: the positive witness of a 1-input with flow `p`: `p_e/√w_e` on the available vector of
  each arc at `σ = x|S`, and `in(S) − out(S)` on the free vector `t_{x|S}` of each accepting `S`
  (`coeff`), of size `∑_e p_e²/w_e`.
* `theorem3Boolean_claim`.
-/

namespace QCertBench.LEARNGRAPH

open Finset Matrix QCertBench.SPANALG QCertBench.SPANALG.SpanProgram

noncomputable section

namespace Boolean

variable {n : ℕ}

/-- The index `(S, σ)` of the basis vector `t_σ` for an assignment `σ` on `S`. -/
abbrev Vtx (n : ℕ) := Finset (Fin n) × (Fin n → Fin 2)

/-- `σ` restricted to `S`, and `0` outside `S`: the representative of the assignment `σ|_S`. -/
def rst (S : Finset (Fin n)) (σ : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i ∈ S then σ i else 0

/-- The basis vector `t_{σ|S}`. -/
def tv (S : Finset (Fin n)) (σ : Fin n → Fin 2) : Vtx n → ℂ :=
  fun c => if c = (S, rst S σ) then 1 else 0

/-- The assignments on `S`, by their representatives. -/
abbrev Canon (S : Finset (Fin n)) := {σ : Fin n → Fin 2 // rst S σ = σ}

/-- The input vectors of the arcs: `(e, σ, b)`. -/
abbrev ArcIdx (G : LearningGraph n) := Σ e : {e // e ∈ G.arcs}, Canon e.1.1 × Fin 2

/-- The free input vectors: the 1-certificates `(S, σ)`. -/
abbrev FreeIdx (f : (Fin n → Fin 2) → Fin 2) (D : Finset (Fin n → Fin 2)) :=
  {c : Vtx n // IsCertificate f D 1 c.1 c.2}

instance (f : (Fin n → Fin 2) → Fin 2) (D : Finset (Fin n → Fin 2)) : Fintype (FreeIdx f D) := by
  classical
  exact Subtype.fintype _

instance (G : LearningGraph n) : DecidableEq (ArcIdx G) := by
  unfold ArcIdx
  exact inferInstance

/-- All input vectors. -/
abbrev Idx (G : LearningGraph n) (f : (Fin n → Fin 2) → Fin 2) (D : Finset (Fin n → Fin 2)) :=
  ArcIdx G ⊕ FreeIdx f D

/-! ## Assignments -/

lemma rst_apply (S : Finset (Fin n)) (σ : Fin n → Fin 2) (i : Fin n) :
    rst S σ i = if i ∈ S then σ i else 0 := rfl

lemma rst_rst (S : Finset (Fin n)) (σ : Fin n → Fin 2) : rst S (rst S σ) = rst S σ := by
  funext i
  simp only [rst_apply]
  split_ifs <;> rfl

lemma rst_empty (σ τ : Fin n → Fin 2) : rst ∅ σ = rst ∅ τ := by
  funext i
  simp [rst_apply]

lemma rst_eq_rst_iff (S : Finset (Fin n)) (σ x : Fin n → Fin 2) :
    rst S σ = rst S x ↔ Agrees S σ x := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [rst_apply, hi] using this
  · intro h
    funext i
    simp only [rst_apply]
    split_ifs with hi
    · exact h i hi
    · rfl

lemma rst_update {S : Finset (Fin n)} {σ : Fin n → Fin 2} (hσ : rst S σ = σ) {j : Fin n}
    (hj : j ∉ S) (b : Fin 2) :
    rst (insert j S) (Function.update σ j b) = Function.update σ j b := by
  funext i
  simp only [rst_apply, mem_insert]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Function.update_of_ne hij]
    by_cases hi : i ∈ S
    · simp [hi]
    · have : σ i = 0 := by rw [← hσ, rst_apply, ite_eq_right hi]
      simp [hij, hi, this]

lemma update_eq_rst_iff {S : Finset (Fin n)} {σ : Fin n → Fin 2} (hσ : rst S σ = σ) {j : Fin n}
    (hj : j ∉ S) (b : Fin 2) (x : Fin n → Fin 2) :
    Function.update σ j b = rst (insert j S) x ↔ σ = rst S x ∧ b = x j := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      by_cases hij : i = j
      · subst hij
        rw [← hσ]
        simp [rst_apply, hj]
      · have := congrFun h i
        rw [Function.update_of_ne hij] at this
        rw [this]
        simp [rst_apply, hij]
    · have := congrFun h j
      simpa [rst_apply] using this
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases hij : i = j
    · subst hij
      simp [rst_apply]
    · rw [Function.update_of_ne hij]
      simp [rst_apply, hij]

lemma update_rst {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) (x : Fin n → Fin 2) :
    Function.update (rst S x) j (x j) = rst (insert j S) x :=
  (update_eq_rst_iff (rst_rst S x) hj (x j) x).2 ⟨rfl, rfl⟩

/-- An accepting vertex `S` makes `x|_S` a 1-certificate. -/
lemma isCertificate_of_accepting {α : Type*} {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)}
    {S : Finset (Fin n)} {x : Fin n → α} (h : Accepting f D S x) : IsCertificate f D 1 S x := by
  obtain ⟨T, hTS, σ, hag, hcert⟩ := h
  intro y hy hxy
  exact hcert y hy fun i hi => (hag i hi).trans (hxy i (hTS hi))

lemma accepting_of_isCertificate {α : Type*} {f : (Fin n → α) → Fin 2} {D : Finset (Fin n → α)}
    {S : Finset (Fin n)} {x : Fin n → α} (h : IsCertificate f D 1 S x) : Accepting f D S x :=
  ⟨S, subset_refl _, x, fun _ _ => rfl, h⟩

/-! ## The span program -/

variable (G : LearningGraph n) (f : (Fin n → Fin 2) → Fin 2) (D : Finset (Fin n → Fin 2))

/-- **`Bel12` (1)**: the span program of the learning graph `G`. -/
def prog : SpanProgram n (Vtx n) (Idx G f D) where
  target := tv ∅ 0
  vec := fun i => match i with
    | Sum.inl ⟨e, σ, b⟩ => fun c =>
        (Real.sqrt (G.weight e.1) : ℂ) * (tv e.1.1 σ.1 c - tv (LearningGraph.head e.1)
          (Function.update σ.1 e.1.2 b) c)
    | Sum.inr c => tv c.1.1 c.1.2
  label := fun i => match i with
    | Sum.inl ⟨e, _, b⟩ => some (e.1.2, b)
    | Sum.inr _ => none

variable {G f D}

@[simp] lemma prog_target : (prog G f D).target = tv ∅ 0 := rfl

lemma prog_vec_inl (e : {e // e ∈ G.arcs}) (σ : Canon e.1.1) (b : Fin 2) :
    (prog G f D).vec (Sum.inl ⟨e, σ, b⟩) = fun c =>
      (Real.sqrt (G.weight e.1) : ℂ) * (tv e.1.1 σ.1 c - tv (LearningGraph.head e.1)
        (Function.update σ.1 e.1.2 b) c) := rfl

lemma prog_vec_inr (c : FreeIdx f D) : (prog G f D).vec (Sum.inr c) = tv c.1.1 c.1.2 := rfl

lemma avail_inl (x : Fin n → Fin 2) (e : {e // e ∈ G.arcs}) (σ : Canon e.1.1) (b : Fin 2) :
    (prog G f D).Avail x (Sum.inl ⟨e, σ, b⟩) ↔ x e.1.2 = b := by
  simp [Avail, availB, prog]

lemma avail_inr (x : Fin n → Fin 2) (c : FreeIdx f D) : (prog G f D).Avail x (Sum.inr c) := by
  simp [Avail, availB, prog]

lemma costW_inl (e : {e // e ∈ G.arcs}) (σ : Canon e.1.1) (b : Fin 2) :
    (prog G f D).costW 1 (Sum.inl ⟨e, σ, b⟩) = 1 := by
  simp [costW, prog]

lemma costW_inr (c : FreeIdx f D) : (prog G f D).costW 1 (Sum.inr c) = 0 := by
  simp [costW, prog]

/-- `‖S|v⟩‖²` counts only the arcs' input vectors. -/
lemma sqNorm_Smat (v : Idx G f D → ℂ) :
    sqNorm ((prog G f D).Smat 1 *ᵥ v) = ∑ a : ArcIdx G, ‖v (Sum.inl a)‖ ^ 2 := by
  unfold sqNorm Smat
  simp only [mulVec_diagonal, Fintype.sum_sum_type]
  have h1 : ∀ a : ArcIdx G, ‖((Real.sqrt ((prog G f D).costW 1 (Sum.inl a)) : ℝ) : ℂ) *
      v (Sum.inl a)‖ ^ 2 = ‖v (Sum.inl a)‖ ^ 2 := by
    rintro ⟨e, σ, b⟩
    simp [costW_inl]
  have h2 : ∀ c : FreeIdx f D, ‖((Real.sqrt ((prog G f D).costW 1 (Sum.inr c)) : ℝ) : ℂ) *
      v (Sum.inr c)‖ ^ 2 = 0 := by
    intro c
    simp [costW_inr]
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

lemma sum_arcIdx {M : Type*} [AddCommMonoid M] (F : ArcIdx G → M) :
    ∑ a, F a = ∑ e : {e // e ∈ G.arcs}, ∑ σ : Canon e.1.1, ∑ b : Fin 2, F ⟨e, σ, b⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]

lemma ip_tv (S : Finset (Fin n)) (σ : Fin n → Fin 2) (w : Vtx n → ℂ) :
    ip (tv S σ) w = w (S, rst S σ) := by
  simp [ip, dotProduct, tv, apply_ite star]

lemma ip_vec_inl (e : {e // e ∈ G.arcs}) (σ : Canon e.1.1) (b : Fin 2) (w : Vtx n → ℂ) :
    ip ((prog G f D).vec (Sum.inl ⟨e, σ, b⟩)) w =
      (Real.sqrt (G.weight e.1) : ℂ) * (w (e.1.1, σ.1) - w (LearningGraph.head e.1,
        Function.update σ.1 e.1.2 b)) := by
  have hj := G.loads_new e.1 e.2
  have h1 := rst_update σ.2 hj b
  rw [prog_vec_inl]
  simp only [ip, dotProduct, Pi.star_apply, star_mul', star_sub, Complex.star_def,
    Complex.conj_ofReal]
  simp only [tv, apply_ite (starRingEnd ℂ), map_one, map_zero, mul_sub, sub_mul, ite_mul,
    Finset.sum_sub_distrib, mul_ite, mul_zero]
  simp [σ.2, LearningGraph.head, h1]

/-- The span program is real. -/
lemma prog_isReal : IsRealProgram (prog G f D) := by
  refine ⟨fun k => by simp [tv, apply_ite Complex.im], ?_⟩
  rintro (⟨e, σ, b⟩ | c) k
  · simp [prog_vec_inl, tv, apply_ite Complex.im, Complex.mul_im]
  · simp [prog_vec_inr, tv, apply_ite Complex.im]

lemma tv_rst (S : Finset (Fin n)) (σ : Fin n → Fin 2) : tv S (rst S σ) = tv S σ := by
  funext c
  simp [tv, rst_rst]

lemma tv_apply (S : Finset (Fin n)) (σ : Fin n → Fin 2) (c : Vtx n) :
    tv S σ c = if c = (S, rst S σ) then 1 else 0 := rfl

/-! ## The negative witness (`Bel12` §3.3, "Negative Witness Size") -/

/-- **The negative witness** `w' = ∑_S t_{x|S}`: `⟨w', t_σ⟩ = 1` iff `σ` agrees with `x`. -/
def negW (x : Fin n → Fin 2) : Vtx n → ℂ :=
  fun c => if c.2 = rst c.1 x then 1 else 0

lemma ip_vec_negW_inl (x : Fin n → Fin 2) (e : {e // e ∈ G.arcs}) (σ : Canon e.1.1) (b : Fin 2) :
    ip ((prog G f D).vec (Sum.inl ⟨e, σ, b⟩)) (negW x) =
      (Real.sqrt (G.weight e.1) : ℂ) * (if σ.1 = rst e.1.1 x ∧ b ≠ x e.1.2 then 1 else 0) := by
  rw [ip_vec_inl]
  have hj := G.loads_new e.1 e.2
  have key := update_eq_rst_iff σ.2 hj b x
  congr 1
  simp only [negW, LearningGraph.head]
  by_cases h1 : σ.1 = rst e.1.1 x
  · by_cases h2 : b = x e.1.2
    · have h3 : Function.update σ.1 e.1.2 b = rst (insert e.1.2 e.1.1) x := key.2 ⟨h1, h2⟩
      rw [h3]
      simp [h1, h2]
    · have h3 : Function.update σ.1 e.1.2 b ≠ rst (insert e.1.2 e.1.1) x :=
        fun h => h2 (key.1 h).2
      simp only [h3, ite_false]
      simp [h1, h2]
  · have h3 : Function.update σ.1 e.1.2 b ≠ rst (insert e.1.2 e.1.1) x := fun h => h1 (key.1 h).1
    simp only [h3, ite_false]
    simp [h1]

/-- `w'` is a negative witness for every 0-input of `D`. -/
lemma negW_isWitness0 {x : Fin n → Fin 2} (hx : x ∈ D) (hfx : f x = 0) :
    (prog G f D).IsWitness0 x (negW x) := by
  refine ⟨?_, ?_⟩
  · rw [prog_target, ip_tv]
    simp [negW, rst_empty 0 x]
  · funext i
    rw [proj_apply]
    split_ifs with hav
    · rw [Ah_mulVec_apply]
      rcases i with ⟨e, σ, b⟩ | c
      · rw [ip_vec_negW_inl]
        rw [avail_inl] at hav
        simp [hav]
      · rw [prog_vec_inr, ip_tv]
        simp only [negW]
        rw [Pi.zero_apply, ite_eq_right_iff]
        intro h
        have h1 := c.2 x hx ((rst_eq_rst_iff _ _ _).1 h)
        rw [hfx] at h1
        exact absurd h1 (by decide)
    · rfl

/-- **"we have the size of `w'` equal to `∑_e w_e`"**. -/
lemma negW_size (x : Fin n → Fin 2) :
    sqNorm ((prog G f D).Smat 1 *ᵥ ((prog G f D).Aᴴ *ᵥ negW x)) = G.negComplexity := by
  rw [sqNorm_Smat, sum_arcIdx]
  simp only [Ah_mulVec_apply, ip_vec_negW_inl]
  unfold LearningGraph.negComplexity
  rw [← Finset.sum_coe_sort G.arcs]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hw := (G.weight_pos e.1 e.2).le
  rw [Finset.sum_eq_single ⟨rst e.1.1 x, rst_rst _ _⟩]
  · rw [Fin.sum_univ_two]
    rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (x e.1.2) with h | h <;>
      simp [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt hw]
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro b _
    have : σ.1 ≠ rst e.1.1 x := fun h => hσ (Subtype.ext h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma negW_isReal (x : Fin n → Fin 2) : IsRealVec (negW x) := by
  intro c
  simp [negW, apply_ite Complex.im]

/-! ## The positive witness (`Bel12` §3.3, "Positive Witness Size") -/

variable (G) in
/-- The coefficient `[S = ∅] + in(S) − out(S)` of the free vector `t_{x|S}`: the difference of the
in-flow and the out-flow at a sink. -/
def coeff (p : Finset (Fin n) × Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (if S = ∅ then 1 else 0) + G.inflow p S - G.outflow p S

/-- **The positive witness** of a 1-input `x` with flow `p`. -/
def posW (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) : Idx G f D → ℂ :=
  fun i => match i with
    | Sum.inl ⟨e, σ, b⟩ =>
        if σ.1 = rst e.1.1 x ∧ b = x e.1.2 then ((p e.1 / Real.sqrt (G.weight e.1) : ℝ) : ℂ) else 0
    | Sum.inr c => if c.1.2 = x then ((coeff G p c.1.1 : ℝ) : ℂ) else 0

lemma posW_inl (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (e : {e // e ∈ G.arcs})
    (σ : Canon e.1.1) (b : Fin 2) :
    posW (G := G) (f := f) (D := D) x p (Sum.inl ⟨e, σ, b⟩) =
      if σ.1 = rst e.1.1 x ∧ b = x e.1.2 then ((p e.1 / Real.sqrt (G.weight e.1) : ℝ) : ℂ)
      else 0 := rfl

lemma posW_inr (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : FreeIdx f D) :
    posW (G := G) (f := f) (D := D) x p (Sum.inr c) =
      if c.1.2 = x then ((coeff G p c.1.1 : ℝ) : ℂ) else 0 := rfl

lemma posW_isReal (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) :
    IsRealVec (posW (G := G) (f := f) (D := D) x p) := by
  rintro (⟨e, σ, b⟩ | c)
  · rw [posW_inl]
    split_ifs <;> simp
  · rw [posW_inr]
    split_ifs <;> simp

lemma proj_posW (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) :
    (prog G f D).Proj x *ᵥ posW x p = posW x p := by
  funext i
  rw [proj_apply]
  split_ifs with hav
  · rfl
  · rcases i with ⟨e, σ, b⟩ | c
    · rw [avail_inl] at hav
      rw [posW_inl, ite_eq_right_iff.2]
      rintro ⟨-, h⟩
      exact absurd h.symm hav
    · exact absurd (avail_inr x c) hav

/-- The arcs' part of `A|w⟩`: `∑_e p_e (t_{x|S_e} − t_{x|S_e ∪ {j_e}})`. -/
lemma arc_part (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : Vtx n) :
    ∑ a : ArcIdx G, posW (G := G) (f := f) (D := D) x p (Sum.inl a) *
        (prog G f D).vec (Sum.inl a) c =
      ∑ e ∈ G.arcs, (p e : ℂ) * (tv e.1 x c - tv (LearningGraph.head e) x c) := by
  rw [sum_arcIdx, ← Finset.sum_coe_sort G.arcs]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hwpos := G.weight_pos e.1 e.2
  have hsq : Real.sqrt (G.weight e.1) ≠ 0 := (Real.sqrt_pos.2 hwpos).ne'
  rw [Finset.sum_eq_single ⟨rst e.1.1 x, rst_rst _ _⟩]
  · rw [Finset.sum_eq_single (x e.1.2)]
    · rw [posW_inl, ite_eq_left ⟨rfl, rfl⟩, prog_vec_inl]
      simp only
      rw [update_rst (G.loads_new e.1 e.2), tv_rst,
        show rst (insert e.1.2 e.1.1) x = rst (LearningGraph.head e.1) x from rfl, tv_rst,
        ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hsq]
    · intro b _ hb
      rw [posW_inl, ite_eq_right (fun h => hb h.2), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro b _
    have : σ.1 ≠ rst e.1.1 x := fun h => hσ (Subtype.ext h)
    rw [posW_inl, ite_eq_right (fun h => this h.1), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_tv_tail (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : Vtx n) :
    ∑ e ∈ G.arcs, (p e : ℂ) * tv e.1 x c =
      if c.2 = rst c.1 x then ((G.outflow p c.1 : ℝ) : ℂ) else 0 := by
  unfold LearningGraph.outflow
  rw [Finset.sum_filter]
  split_ifs with h
  · push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.1 = c.1
    · rw [tv_apply, ite_eq_left (by rw [Prod.ext_iff, he]; exact ⟨rfl, h⟩), ite_eq_left he, mul_one]
    · rw [tv_apply, ite_eq_right (fun hc => he (congrArg Prod.fst hc).symm), ite_eq_right he, mul_zero]
      simp
  · apply Finset.sum_eq_zero
    intro e _
    rw [tv_apply, ite_eq_right, mul_zero]
    intro hc
    apply h
    rw [hc]

lemma sum_tv_head (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : Vtx n) :
    ∑ e ∈ G.arcs, (p e : ℂ) * tv (LearningGraph.head e) x c =
      if c.2 = rst c.1 x then ((G.inflow p c.1 : ℝ) : ℂ) else 0 := by
  unfold LearningGraph.inflow
  rw [Finset.sum_filter]
  split_ifs with h
  · push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : LearningGraph.head e = c.1
    · rw [tv_apply, ite_eq_left (by rw [Prod.ext_iff, he]; exact ⟨rfl, h⟩), ite_eq_left he, mul_one]
    · rw [tv_apply, ite_eq_right (fun hc => he (congrArg Prod.fst hc).symm), ite_eq_right he, mul_zero]
      simp
  · apply Finset.sum_eq_zero
    intro e _
    rw [tv_apply, ite_eq_right, mul_zero]
    intro hc
    apply h
    rw [hc]

/-- The free vectors' part of `A|w⟩` where `x|_S` is a 1-certificate and `c = (S, x|_S)`. -/
lemma free_part_pos (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : Vtx n)
    (h : IsCertificate f D 1 c.1 x) (hc : c.2 = rst c.1 x) :
    ∑ d : FreeIdx f D, posW (G := G) (f := f) (D := D) x p (Sum.inr d) *
        (prog G f D).vec (Sum.inr d) c = ((coeff G p c.1 : ℝ) : ℂ) := by
  simp only [posW_inr, prog_vec_inr, tv_apply]
  rw [Finset.sum_eq_single (⟨(c.1, x), h⟩ : FreeIdx f D)]
  · have hc' : c = (c.1, rst c.1 x) := by rw [Prod.ext_iff]; exact ⟨rfl, hc⟩
    simp only [ite_true, mul_ite, mul_one, mul_zero]
    rw [ite_eq_left hc']
  · intro d _ hd
    by_cases hdx : d.1.2 = x
    · rw [ite_eq_left hdx, ite_eq_right, mul_zero]
      intro hc
      apply hd
      apply Subtype.ext
      rw [Prod.ext_iff]
      exact ⟨(congrArg Prod.fst hc).symm, hdx⟩
    · rw [ite_eq_right hdx, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The free vectors' part of `A|w⟩` vanishes elsewhere. -/
lemma free_part_neg (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) (c : Vtx n)
    (h : ¬(IsCertificate f D 1 c.1 x ∧ c.2 = rst c.1 x)) :
    ∑ d : FreeIdx f D, posW (G := G) (f := f) (D := D) x p (Sum.inr d) *
        (prog G f D).vec (Sum.inr d) c = 0 := by
  simp only [posW_inr, prog_vec_inr, tv_apply]
  apply Finset.sum_eq_zero
  intro d _
  by_cases hdx : d.1.2 = x
  · rw [ite_eq_left hdx, ite_eq_right, mul_zero]
    intro hc
    apply h
    have h1 : d.1.1 = c.1 := (congrArg Prod.fst hc).symm
    have h2 : c.2 = rst d.1.1 d.1.2 := congrArg Prod.snd hc
    refine ⟨?_, ?_⟩
    · have := d.2
      rw [h1, hdx] at this
      exact this
    · rw [h2, h1, hdx]
  · rw [ite_eq_right hdx, zero_mul]

/-- `w` is a positive witness for every 1-input `x` and every flow `p` for `x`. -/
lemma posW_isWitness1 {x : Fin n → Fin 2} {p : Finset (Fin n) × Fin n → ℝ}
    (hp : G.IsFlow f D x p) : (prog G f D).IsWitness1 x (posW x p) := by
  unfold IsWitness1
  rw [proj_posW, A_mulVec]
  funext c
  rw [Finset.sum_apply, Fintype.sum_sum_type]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [arc_part]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_tv_tail, sum_tv_head, prog_target, tv_apply]
  have ht : c = ((∅ : Finset (Fin n)), rst ∅ (0 : Fin n → Fin 2)) ↔ c.1 = ∅ ∧ c.2 = rst c.1 x := by
    constructor
    · rintro rfl
      exact ⟨rfl, rst_empty 0 x⟩
    · rintro ⟨h1, h2⟩
      rw [Prod.ext_iff]
      exact ⟨h1, by rw [h2, h1, rst_empty x 0]⟩
  by_cases hc : c.2 = rst c.1 x
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hcert : IsCertificate f D 1 c.1 x
    · rw [free_part_pos x p c hcert hc]
      unfold coeff
      by_cases h0 : c.1 = ∅
      · rw [ite_eq_left (ht.2 ⟨h0, hc⟩), ite_eq_left h0]
        push_cast
        ring
      · rw [ite_eq_right (fun h => h0 (ht.1 h).1), ite_eq_right h0]
        push_cast
        ring
    · rw [free_part_neg x p c (fun h => hcert h.1)]
      by_cases h0 : c.1 = ∅
      · rw [ite_eq_left (ht.2 ⟨h0, hc⟩), h0, hp.1, G.inflow_empty]
        norm_num
      · rw [ite_eq_right (fun h => h0 (ht.1 h).1)]
        have hcons := hp.2 c.1 h0 (fun hacc => hcert (isCertificate_of_accepting hacc))
        rw [hcons]
        simp
  · rw [ite_eq_right hc, ite_eq_right hc, free_part_neg x p c (fun h => hc h.2),
      ite_eq_right (fun h => hc (ht.1 h).2)]
    simp

/-- **"The witness size is `∑_e p_e²/w_e`"**. -/
lemma posW_size (x : Fin n → Fin 2) (p : Finset (Fin n) × Fin n → ℝ) :
    sqNorm ((prog G f D).Smat 1 *ᵥ posW x p) = G.flowCost p := by
  rw [sqNorm_Smat, sum_arcIdx]
  unfold LearningGraph.flowCost
  rw [← Finset.sum_coe_sort G.arcs]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hw := G.weight_pos e.1 e.2
  rw [Finset.sum_eq_single ⟨rst e.1.1 x, rst_rst _ _⟩]
  · rw [Finset.sum_eq_single (x e.1.2)]
    · rw [posW_inl, ite_eq_left ⟨rfl, rfl⟩, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt hw.le]
    · intro b _ hb
      rw [posW_inl, ite_eq_right (fun h => hb h.2)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro σ _ hσ
    apply Finset.sum_eq_zero
    intro b _
    have : σ.1 ≠ rst e.1.1 x := fun h => hσ (Subtype.ext h)
    rw [posW_inl, ite_eq_right (fun h => this h.1)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

end Boolean

open Boolean in
/-- **`Bel12` Theorem 3, Boolean case**: the span program `prog G f D` with the witnesses `negW` and
`posW`. -/
theorem theorem3Boolean_claim : Theorem3Boolean := by
  intro n D f G _ hflows
  have heval : ∀ x ∈ D, (prog G f D).eval x = f x := by
    intro x hx
    rcases (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) (f x) with h | h
    · rw [h]
      exact (prog G f D).eval_zero_of_witness0 (negW_isWitness0 hx h)
    · rw [h]
      obtain ⟨p, hp⟩ := hflows x hx h
      exact ((prog G f D).eval_eq_one_iff x).2 ⟨_, posW_isWitness1 hp⟩
  have h0 : wsizeB (prog G f D) D f 0 ≤ G.negComplexity := by
    unfold wsizeB
    refine Real.iSup_le (fun y => ?_) G.negComplexity_nonneg
    obtain ⟨x, hx, hfx⟩ := y
    exact ((prog G f D).wsize_le_zero 1 (negW_isWitness0 hx hfx)).trans (negW_size x).le
  have h1 : wsizeB (prog G f D) D f 1 ≤ G.posComplexity f D := by
    unfold wsizeB
    refine Real.iSup_le (fun y => ?_) (LearningGraph.posComplexity_nonneg f D)
    obtain ⟨x, hx, hfx⟩ := y
    refine le_trans ?_ (LearningGraph.posComplexityAt_le_posComplexity hx hfx)
    refine LearningGraph.le_posComplexityAt (hflows x hx hfx) fun p hp => ?_
    exact ((prog G f D).wsize_le_one 1 ((heval x hx).trans hfx) (posW_isWitness1 hp)).trans
      (posW_size x p).le
  have hb1 : 0 ≤ wsizeB (prog G f D) D f 1 :=
    Real.iSup_nonneg fun _ => (prog G f D).wsize_nonneg _ _
  refine ⟨Vtx n, Idx G f D, inferInstance, inferInstance, inferInstance, inferInstance,
    prog G f D, prog_isReal, heval,
    fun x hx hfx => ⟨negW x, negW_isReal x, negW_isWitness0 hx hfx, negW_size x⟩,
    fun x _ _ p hp => ⟨posW x p, posW_isReal x p, posW_isWitness1 hp, posW_size x p⟩, h0, h1, ?_⟩
  unfold wsizeGM LearningGraph.complexity
  exact Real.sqrt_le_sqrt (mul_le_mul h0 h1 hb1 G.negComplexity_nonneg)

end

end QCertBench.LEARNGRAPH
