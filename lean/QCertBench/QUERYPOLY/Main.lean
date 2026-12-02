import QCertBench.QUERYPOLY.Statement
import QCertBench.QUERYPOLY.Multilin
import QCertBench.ADVPOS.Basic

/-!
# QUERYPOLY: proof of the statement

`BBCMW01` (arXiv:quant-ph/9802049v3) §4.1, Lemmas 4.1 and 4.2, by the source's route:

1. **The query step** (`bitQuery_mulVec`, `queryStep_claim`): a query maps the amplitude of
   `|i, b, z⟩` to `(1 - x_i)ψ(i, b, z) + x_iψ(i, b ⊕ 1, z)`.
2. **Induction over the queries** (`foldl_polyVec`, `linearFinal_polyVec`): the amplitudes after
   `M₀` are constants; a query multiplies by `x_i` or `1 - x_i` and adds, raising the degree by at
   most `1`; a matrix `M_j` takes linear combinations, which keeps the degree. Only linearity is
   used, so the induction runs over `linearFinal` with arbitrary matrices (the source's remark).
3. **Multilinear** by `mlin`, "replacing all `x_i^k` by `x_i`", which keeps the values on
   `{0, 1}^P` and does not raise the degree (`QCertBench.QUERYPOLY.Multilin`).
4. **`ADVPOS`'s states** are `linearFinal` with the start `|zero⟩` and the unitaries as matrices
   (`stateAfter_eq_linearFinal`).
5. **Lemma 4.2**: `∑_{k∈B} (pr_k² + pi_k²)` with `pr_k = reP p_k`, `pi_k = imP p_k`, made
   multilinear.
-/

namespace QCertBench.QUERYPOLY

open MvPolynomial QCertBench.ADVPOS
open scoped Matrix

noncomputable section

/-! ## Functions of the black box given by polynomials of bounded degree -/

section PolyFun

variable {P : Type*}

/-- `f` agrees, on every black box, with a complex polynomial of degree at most `d` (not yet
multilinear). -/
def PolyFun (P : Type*) (d : ℕ) (f : (P → Fin 2) → ℂ) : Prop :=
  ∃ p : MvPolynomial P ℂ, p.totalDegree ≤ d ∧ ∀ x, f x = eval (cube ℂ x) p

lemma polyFun_const (c : ℂ) : PolyFun P 0 (fun _ => c) :=
  ⟨C c, by rw [totalDegree_C], fun x => (eval_C _).symm⟩

lemma PolyFun.mono {d d' : ℕ} {f : (P → Fin 2) → ℂ} (h : PolyFun P d f) (hd : d ≤ d') :
    PolyFun P d' f := by
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, hp.trans hd, hx⟩

lemma PolyFun.add {d : ℕ} {f g : (P → Fin 2) → ℂ} (hf : PolyFun P d f) (hg : PolyFun P d g) :
    PolyFun P d (fun x => f x + g x) := by
  obtain ⟨p, hp, hpx⟩ := hf
  obtain ⟨q, hq, hqx⟩ := hg
  refine ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun x => ?_⟩
  show f x + g x = _
  rw [hpx, hqx, eval_add]

lemma PolyFun.const_mul {d : ℕ} {f : (P → Fin 2) → ℂ} (hf : PolyFun P d f) (c : ℂ) :
    PolyFun P d (fun x => c * f x) := by
  obtain ⟨p, hp, hpx⟩ := hf
  refine ⟨C c * p, ?_, fun x => ?_⟩
  · rw [C_mul']
    exact (totalDegree_smul_le c p).trans hp
  · show c * f x = _
    rw [hpx, eval_mul, eval_C]

lemma PolyFun.sum {ι : Type*} {d : ℕ} (t : Finset ι) (f : ι → (P → Fin 2) → ℂ)
    (hf : ∀ j ∈ t, PolyFun P d (f j)) : PolyFun P d (fun x => ∑ j ∈ t, f j x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (polyFun_const (P := P) 0).mono (Nat.zero_le d)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The query step for polynomials: `(1 - x_i)f + x_i g` has degree at most `d + 1`. -/
lemma PolyFun.query {d : ℕ} {f g : (P → Fin 2) → ℂ} (hf : PolyFun P d f) (hg : PolyFun P d g)
    (i : P) : PolyFun P (d + 1) (fun x => (1 - cube ℂ x i) * f x + cube ℂ x i * g x) := by
  obtain ⟨p, hp, hpx⟩ := hf
  obtain ⟨q, hq, hqx⟩ := hg
  have h1 : (1 - X i : MvPolynomial P ℂ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; exact Nat.zero_le 1)
      (by rw [totalDegree_X]))
  refine ⟨(1 - X i) * p + X i * q, ?_, fun x => ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · show (1 - cube ℂ x i) * f x + cube ℂ x i * g x = _
    rw [hpx, hqx, eval_add, eval_mul, eval_mul, eval_sub, map_one, eval_X]

end PolyFun

/-! ## The query step -/

section Query

variable {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

lemma fin_two_add_add (a c : Fin 2) : a + c + c = a := by
  fin_cases a <;> fin_cases c <;> rfl

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
lemma cube_eq_zero_or_one {R : Type*} [Semiring R] (x : P → Fin 2) (i : P) :
    cube R x i = 0 ∨ cube R x i = 1 := by
  unfold cube
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]

/-- A query on a vector: `(O_x ψ)(i, b, z) = ψ(i, b ⊕ x_i, z)`. -/
lemma bitQuery_mulVec_apply (x : P → Fin 2) (ψ : P × Fin 2 × Z → ℂ) (w : P × Fin 2 × Z) :
    (bitQuery Z x *ᵥ ψ) w = ψ (w.1, w.2.1 + x w.1, w.2.2) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (w.1, w.2.1 + x w.1, w.2.2)]
  · simp [xorQuery, fin_two_add_add]
  · intro u _ hu
    have hne : ¬ (w = (u.1, u.2.1 + x u.1, u.2.2)) := by
      intro hw
      apply hu
      obtain ⟨i, b, z⟩ := u
      simp only [Prod.mk.injEq] at hw ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hw
      exact ⟨rfl, (fin_two_add_add b (x i)).symm, rfl⟩
    simp [xorQuery, hne]
  · simp

/-- **The step of the proof of Lemma 4.1**, on a vector: the amplitude of `|i, b, z⟩` after a
query is `(1 - x_i)ψ(i, b, z) + x_iψ(i, b ⊕ 1, z)`. -/
lemma bitQuery_mulVec (x : P → Fin 2) (ψ : P × Fin 2 × Z → ℂ) (i : P) (b : Fin 2) (z : Z) :
    (bitQuery Z x *ᵥ ψ) (i, b, z) =
      (1 - cube ℂ x i) * ψ (i, b, z) + cube ℂ x i * ψ (i, b + 1, z) := by
  rw [bitQuery_mulVec_apply]
  rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [cube, h]

/-- **`QueryStep`**: the step of the proof of Lemma 4.1, as printed. -/
theorem queryStep_claim : QueryStep := by
  intro P Z _ _ _ _ x ψ i z
  have h : ∀ b : Fin 2, opAct (bitQuery Z x) ψ (i, b, z) =
      (1 - cube ℂ x i) * ψ (i, b, z) + cube ℂ x i * ψ (i, b + 1, z) := fun b => by
    rw [opAct_eq]
    exact bitQuery_mulVec x (WithLp.ofLp ψ) i b z
  refine ⟨h 0, ?_⟩
  rw [h 1, show (1 : Fin 2) + 1 = 0 from rfl]
  ring

end Query

/-! ## Induction over the queries, for the linear sequence -/

section Induction

variable {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

local notation "W" => P × Fin 2 × Z

/-- Every amplitude of the vector `v x` is given by a polynomial of degree at most `d`. -/
def PolyVec (d : ℕ) (v : (P → Fin 2) → W → ℂ) : Prop :=
  ∀ w, PolyFun P d (fun x => v x w)

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
lemma PolyVec.mono {d d' : ℕ} {v : (P → Fin 2) → W → ℂ} (h : PolyVec d v) (hd : d ≤ d') :
    PolyVec d' v := fun w => (h w).mono hd

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
lemma polyVec_const (v : W → ℂ) : PolyVec 0 (fun (_ : P → Fin 2) => v) :=
  fun w => polyFun_const (v w)

omit [DecidableEq P] [DecidableEq Z] in
/-- A matrix `M` that does not depend on the black box keeps the degree. -/
lemma PolyVec.mulVec {d : ℕ} {v : (P → Fin 2) → W → ℂ} (h : PolyVec d v) (M : Matrix W W ℂ) :
    PolyVec d (fun x => M *ᵥ v x) := by
  intro w
  have : (fun x => (M *ᵥ v x) w) = fun x => ∑ u, M w u * v x u := by
    funext x
    rfl
  rw [this]
  exact PolyFun.sum _ _ fun u _ => (h u).const_mul (M w u)

/-- A query raises the degree by at most `1`. -/
lemma PolyVec.query {d : ℕ} {v : (P → Fin 2) → W → ℂ} (h : PolyVec d v) :
    PolyVec (d + 1) (fun x => bitQuery Z x *ᵥ v x) := by
  rintro ⟨i, b, z⟩
  have : (fun x => (bitQuery Z x *ᵥ v x) (i, b, z)) =
      fun x => (1 - cube ℂ x i) * v x (i, b, z) + cube ℂ x i * v x (i, b + 1, z) := by
    funext x
    exact bitQuery_mulVec x (v x) i b z
  rw [this]
  exact (h (i, b, z)).query (h (i, b + 1, z)) i

/-- The induction: after the further matrices `Ms`, each preceded by a query, the degree has grown
by at most the number of queries. -/
lemma foldl_polyVec (Ms : List (Matrix W W ℂ)) :
    ∀ (d : ℕ) (v : (P → Fin 2) → W → ℂ), PolyVec d v →
      PolyVec (d + Ms.length)
        (fun x => Ms.foldl (fun ψ M => M *ᵥ (bitQuery Z x *ᵥ ψ)) (v x)) := by
  induction Ms with
  | nil => intro d v h; simpa using h
  | cons M Ms ih =>
    intro d v h
    have h' := ih (d + 1) (fun x => M *ᵥ (bitQuery Z x *ᵥ v x)) (h.query.mulVec M)
    have hlen : d + (M :: Ms).length = d + 1 + Ms.length := by
      rw [List.length_cons]
      omega
    rw [hlen]
    simpa only [List.foldl_cons] using h'

/-- The amplitudes of the final vector of the linear sequence are polynomials of degree at most the
number of queries. -/
lemma linearFinal_polyVec (ψ₀ : W → ℂ) (M₀ : Matrix W W ℂ) (Ms : List (Matrix W W ℂ)) :
    PolyVec Ms.length (fun x => linearFinal ψ₀ M₀ Ms (bitQuery Z x)) := by
  have h := foldl_polyVec Ms 0 (fun _ => M₀ *ᵥ ψ₀) (polyVec_const (M₀ *ᵥ ψ₀))
  rw [Nat.zero_add] at h
  exact h

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
/-- From polynomials of degree at most `d` to multilinear ones, by `mlin`. -/
lemma exists_multilinear {d : ℕ} {v : (P → Fin 2) → W → ℂ} (h : PolyVec d v) :
    ∃ p : W → MvPolynomial P ℂ, (∀ k, IsMultilinear (p k) ∧ (p k).totalDegree ≤ d) ∧
      ∀ (x : P → Fin 2) (k : W), v x k = eval (cube ℂ x) (p k) := by
  choose p hp hpx using h
  refine ⟨fun k => mlin (p k), fun k => ⟨isMultilinear_mlin _, (totalDegree_mlin_le _).trans
    (hp k)⟩, fun x k => ?_⟩
  exact (hpx k x).trans (eval_mlin _ (cube_eq_zero_or_one x) _).symm

/-- **`Lemma41Linear`**: the remark after Lemma 4.1. -/
theorem lemma41Linear_claim : Lemma41Linear := by
  intro P Z _ _ _ _ ψ₀ M₀ Ms
  exact exists_multilinear (linearFinal_polyVec ψ₀ M₀ Ms)

end Induction

/-! ## The networks of `ADVPOS` -/

section Networks

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma ofLp_foldl (O : Matrix W W ℂ) (L : List (Matrix.unitaryGroup W ℂ)) (φ : EuclideanSpace ℂ W) :
    WithLp.ofLp (L.foldl
        (fun ψ (U : Matrix.unitaryGroup W ℂ) => opAct (U : Matrix W W ℂ) (opAct O ψ)) φ) =
      (L.map fun U : Matrix.unitaryGroup W ℂ => (U : Matrix W W ℂ)).foldl
        (fun ψ M => M *ᵥ (O *ᵥ ψ)) (WithLp.ofLp φ) := by
  induction L generalizing φ with
  | nil => rfl
  | cons U L ih =>
    rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih, opAct_eq, opAct_eq]

/-- `ADVPOS`'s state after `t` queries is the linear sequence with the start vector `|zero⟩`, the
matrices `U₀` and `U₁, …, U_t` (at most `T` of them). -/
theorem stateAfter_eq_linearFinal (A : Algorithm W) (O : Matrix W W ℂ) (t : ℕ) (k : W) :
    A.stateAfter O t k = linearFinal (Pi.single A.zero 1) (A.first : Matrix W W ℂ)
      ((A.rest.take t).map fun U : Matrix.unitaryGroup W ℂ => (U : Matrix W W ℂ)) O k := by
  rw [Algorithm.stateAfter_eq]
  rw [ofLp_foldl, opAct_eq]
  have hs : WithLp.ofLp (EuclideanSpace.single A.zero (1 : ℂ)) = Pi.single A.zero 1 := by
    ext v
    simp [Pi.single_apply]
  rw [WithLp.ofLp_toLp, hs]
  rfl

end Networks

/-! ## Lemma 4.1 -/

section Lemma41

variable {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

lemma stateAfter_polyVec (A : Algorithm (P × Fin 2 × Z)) (t : ℕ) :
    PolyVec (Z := Z) (min t A.queries) (fun x => A.stateAfter (bitQuery Z x) t) := by
  intro k
  have h := linearFinal_polyVec (Z := Z) (Pi.single A.zero 1) (A.first : Matrix _ _ ℂ)
    ((A.rest.take t).map fun U : Matrix.unitaryGroup _ ℂ => (U : Matrix _ _ ℂ)) k
  rw [List.length_map, List.length_take] at h
  have hq : min t A.rest.length = min t A.queries := rfl
  rw [hq] at h
  refine (funext fun x => stateAfter_eq_linearFinal A (bitQuery Z x) t k) ▸ h

/-- **`StatesBeforeQueries`**: the induction of the proof of Lemma 4.1. -/
theorem statesBeforeQueries_claim : StatesBeforeQueries := by
  intro P Z _ _ _ _ A t
  exact exists_multilinear ((stateAfter_polyVec A t).mono (min_le_left _ _))

/-- **`Lemma41`**: `BBCMW01` Lemma 4.1. -/
theorem lemma41_claim : Lemma41 := by
  intro P Z _ _ _ _ A
  have h := (stateAfter_polyVec (Z := Z) A A.queries).mono (min_le_right _ _)
  exact exists_multilinear h

end Lemma41

/-! ## Lemma 4.2 -/

section Lemma42

variable {P Z : Type*} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

omit [Fintype P] [DecidableEq P] in
lemma cube_ofReal (x : P → Fin 2) : (fun i => ((cube ℝ x i : ℝ) : ℂ)) = cube ℂ x := by
  funext i
  simp [cube]

/-- **`Lemma42`**: `BBCMW01` Lemma 4.2. -/
theorem lemma42_claim : Lemma42 := by
  intro P Z _ _ _ _ A B
  have h := (stateAfter_polyVec (Z := Z) A A.queries).mono (min_le_right _ _)
  choose p hp hpx using h
  set S : MvPolynomial P ℝ := ∑ k ∈ B, (reP (p k) ^ 2 + imP (p k) ^ 2) with hS
  refine ⟨mlin S, isMultilinear_mlin S, (totalDegree_mlin_le S).trans ?_, fun x => ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ((totalDegree_reP_le _).trans (hp k)))
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ((totalDegree_imP_le _).trans (hp k)))
  · rw [eval_mlin _ (cube_eq_zero_or_one x), hS, map_sum, probIn]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hpx k x
    beta_reduce at hk
    rw [eval_add, eval_pow, eval_pow, eval_reP, eval_imP, cube_ofReal, Algorithm.finalState,
      hk, Complex.sq_norm, Complex.normSq_apply]
    ring

end Lemma42

/-- **The statement of item `QUERYPOLY`**: `BBCMW01` Lemmas 4.1 and 4.2, with the step and the
induction of the proof of Lemma 4.1 and the remark that the proof uses only linearity. -/
theorem statement : Statement :=
  ⟨queryStep_claim, statesBeforeQueries_claim, lemma41_claim, lemma41Linear_claim, lemma42_claim⟩

end

end QCertBench.QUERYPOLY
