import QCertBench.TROTTERORDER.Products
import QCertBench.TORDERED.Main
import QCertBench.TROTTER.Lemma6

/-!
# TROTTERORDER: CSTWZ Theorem 8 (types of Trotter error)

CSTWZ App. A. The product formula is `𝒮 = ←∏_{(υ,γ)} e^{τ a H}` over `lexPairs` (`productFormula_eq_lprod`),
and `𝒯`, `ℰ` are the two derivative sums of `QCertBench.TROTTERORDER.Products` (`errT_eq`, `errE_eq`):
* `𝒮′ = H𝒮 + 𝒮𝒯` (`hasDerivAt_productFormula_T`), so item TORDERED's `Lemma1` (variation of
  parameters, uniqueness part) and `ConstantCase` give the additive form (161)–(163);
* `𝒮′ = (H + ℰ)𝒮` (`hasDerivAt_productFormula_E`, (165)–(166)), so uniqueness of the generated
  evolution (`TORDERED.eq_texp_of_isTOE`) gives the exponentiated form (167)–(168) (R10: in place of
  CSTWZ's Lemma 3, direction 1 ⇒ 2, TROTORD-1);
* `V(t) = e^{−tH}𝒮(t)` solves `V′ = e^{−tH}ℰ(t)e^{tH}V`, `V(0) = I` (the proof of CSTWZ's Lemma 2,
  p. 11, with `𝒜 = H` constant), so uniqueness gives the multiplicative form (169)–(170).
-/

namespace QCertBench.TROTTERORDER

open Matrix Filter Topology Set
open scoped Matrix.Norms.L2Operator ContDiff
open QCertBench.TROTTER (productFormula)
open QCertBench.TORDERED (texp IsTOE)

section Lex

variable {Υ Γ : ℕ}

theorem lexLt_irrefl (p : Fin Υ × Fin Γ) : ¬ LexLt p p := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem lexLt_asymm (p q : Fin Υ × Fin Γ) (h : LexLt p q) : ¬ LexLt q p := by
  rintro (h' | ⟨e', h'⟩)
  · rcases h with h | ⟨e, h⟩
    · exact lt_asymm h h'
    · rw [e] at h'; exact lt_irrefl _ h'
  · rcases h with h | ⟨_, h⟩
    · rw [e'] at h; exact lt_irrefl _ h
    · exact lt_asymm h h'

theorem pairwise_lexPairs (Υ Γ : ℕ) : (lexPairs Υ Γ).Pairwise LexLt := by
  unfold lexPairs
  rw [List.pairwise_flatMap]
  refine ⟨fun υ _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange Γ).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange Υ).imp fun h x hx y hy => ?_
    simp only [List.mem_map] at hx hy
    obtain ⟨γ, -, rfl⟩ := hx
    obtain ⟨γ', -, rfl⟩ := hy
    exact Or.inl h

theorem mem_lexPairs (p : Fin Υ × Fin Γ) : p ∈ lexPairs Υ Γ := by
  obtain ⟨υ, γ⟩ := p
  simp [lexPairs]

theorem nodup_lexPairs (Υ Γ : ℕ) : (lexPairs Υ Γ).Nodup :=
  (pairwise_lexPairs Υ Γ).imp fun {a _} h hab => by subst hab; exact lexLt_irrefl a h

theorem sum_eq_lexPairs {M : Type*} [AddCommMonoid M] (f : Fin Υ × Fin Γ → M) :
    ∑ p, f p = ((lexPairs Υ Γ).map f).sum := by
  rw [← List.sum_toFinset f (nodup_lexPairs Υ Γ)]
  congr 1
  ext p
  simp [mem_lexPairs]

end Lex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ} (a : Fin Υ → Fin Γ → ℝ)
  (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → Matrix ι ι ℂ)

theorem factorExp_eq : factorExp a π H = ex (generator a π H) := by
  funext τ q
  simp [factorExp, ex, generator, mul_smul]

/-- `𝒮(t) = ←∏_{(υ,γ)} e^{t a_{(υ,γ)} H_{π_υ(γ)}}` in the lexicographic order (CSTWZ (158)). -/
theorem prod_reverse_flatMap {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).reverse.prod = (l.map fun x => (f x).reverse.prod).reverse.prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.reverse_append, List.prod_append, ih]

theorem productFormula_eq_lprod :
    productFormula a π H = lprod (generator a π H) (lexPairs Υ Γ) := by
  funext t
  have hmap : (lexPairs Υ Γ).map (ex (generator a π H) t) = (List.finRange Υ).flatMap fun υ =>
      (List.finRange Γ).map fun γ => NormedSpace.exp ((t * a υ γ) • H (π υ γ)) := by
    simp only [lexPairs, List.map_flatMap, List.map_map]
    congr 1
    funext υ
    refine List.map_congr_left fun γ _ => ?_
    simp [ex, generator, mul_smul]
  rw [lprod, hmap, prod_reverse_flatMap, productFormula]
  simp only [List.ofFn_eq_map]

theorem productFormula_zero : productFormula a π H 0 = 1 := by
  rw [productFormula_eq_lprod, lprod_zero]

theorem contDiff_productFormula : ContDiff ℝ ∞ (productFormula a π H) := by
  rw [TROTTER.productFormula_eq_listExp]
  exact TROTTER.contDiff_listExp _

theorem continuous_productFormula : Continuous (productFormula a π H) :=
  (contDiff_productFormula a π H).continuous

/-- `𝒯` is the right derivative sum minus `𝒮⁻¹ H 𝒮` (CSTWZ (163)). -/
theorem errT_eq (τ : ℝ) :
    errT a π H τ = tSum (generator a π H) LexLt (lexPairs Υ Γ) τ -
      rprodNeg (generator a π H) (lexPairs Υ Γ) τ * (∑ γ, H γ) *
        lprod (generator a π H) (lexPairs Υ Γ) τ := by
  rw [errT, sum_eq_lexPairs, factorExp_eq]
  rfl

/-- `ℰ` is the left derivative sum minus `H` (CSTWZ (166), (168)). -/
theorem errE_eq (τ : ℝ) :
    errE a π H τ = eSum (generator a π H) LexLt (lexPairs Υ Γ) τ - ∑ γ, H γ := by
  rw [errE, sum_eq_lexPairs, factorExp_eq]
  rfl

theorem continuous_errT : Continuous (errT a π H) := by
  have : errT a π H = fun τ => tSum (generator a π H) LexLt (lexPairs Υ Γ) τ -
      rprodNeg (generator a π H) (lexPairs Υ Γ) τ * (∑ γ, H γ) *
        lprod (generator a π H) (lexPairs Υ Γ) τ := funext (errT_eq a π H)
  rw [this]
  exact (continuous_tSum _ _ _).sub
    (((continuous_rprodNeg _ _).mul continuous_const).mul (continuous_lprod _ _))

theorem continuous_errE : Continuous (errE a π H) := by
  have : errE a π H = fun τ => eSum (generator a π H) LexLt (lexPairs Υ Γ) τ - ∑ γ, H γ :=
    funext (errE_eq a π H)
  rw [this]
  exact (continuous_eSum _ _ _).sub continuous_const

/-- `𝒮′(t) = H𝒮(t) + 𝒮(t)𝒯(t)` (CSTWZ (159)–(163)). -/
theorem hasDerivAt_productFormula_T (t : ℝ) :
    HasDerivAt (productFormula a π H)
      ((∑ γ, H γ) * productFormula a π H t + productFormula a π H t * errT a π H t) t := by
  rw [productFormula_eq_lprod, errT_eq]
  have hd := hasDerivAt_lprod_right (generator a π H) lexLt_irrefl lexLt_asymm _
    (pairwise_lexPairs Υ Γ) t
  convert hd using 1
  have key := lprod_mul_rprodNeg (generator a π H) (lexPairs Υ Γ) t
  simp only [mul_sub, ← mul_assoc, key, one_mul]
  abel

/-- `𝒮′(t) = (H + ℰ(t))𝒮(t)` (CSTWZ (165)–(166), (168)). -/
theorem hasDerivAt_productFormula_E (t : ℝ) :
    HasDerivAt (productFormula a π H) (((∑ γ, H γ) + errE a π H t) * productFormula a π H t) t := by
  rw [productFormula_eq_lprod, errE_eq, add_sub_cancel]
  exact hasDerivAt_lprod_left (generator a π H) lexLt_irrefl lexLt_asymm _
    (pairwise_lexPairs Υ Γ) t

/-- **Theorem 8.1** (the additive form). -/
theorem additive_form (t : ℝ) :
    productFormula a π H t = NormedSpace.exp (t • ∑ γ, H γ) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • ∑ γ, H γ) * productFormula a π H τ *
        errT a π H τ := by
  set P := productFormula a π H with hP
  set Hs := ∑ γ, H γ with hHs
  have hR : Continuous fun τ => P τ * errT a π H τ :=
    (continuous_productFormula a π H).mul (continuous_errT a π H)
  have hL1 := (TORDERED.statement ι).2.2.2.1 (fun _ => Hs) (fun τ => P τ * errT a π H τ)
    continuous_const hR 1
  have hsol : TORDERED.SolvesOn (min 0 t) (max 0 t) (fun _ => Hs) (fun τ => P τ * errT a π H τ)
      P := fun s _ => (hasDerivAt_productFormula_T a π H s).hasDerivWithinAt
  have h := hL1.2 (min 0 t) (max 0 t) P ⟨min_le_left _ _, le_max_left _ _⟩
    (productFormula_zero a π H) hsol t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [h, TORDERED.variationOfParameters]
  have hcc : ∀ (A : Matrix ι ι ℂ) (s u : ℝ), texp (fun _ => A) s u = NormedSpace.exp ((u - s) • A) :=
    (TORDERED.statement ι).2.1
  simp only [hcc, sub_zero, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mul_assoc]

/-- **Theorem 8.2** (the exponentiated form). -/
theorem exponentiated_form (t : ℝ) :
    productFormula a π H t = texp (fun τ => (∑ γ, H γ) + errE a π H τ) 0 t :=
  TORDERED.eq_texp_of_isTOE (continuous_const.add (continuous_errE a π H))
    ⟨productFormula_zero a π H, fun s => hasDerivAt_productFormula_E a π H s⟩ t

/-- **Theorem 8.3** (the multiplicative form). -/
theorem multiplicative_form (t : ℝ) :
    productFormula a π H t = NormedSpace.exp (t • ∑ γ, H γ) * (1 + errM a π H t) := by
  have hGc : Continuous fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ) * errE a π H τ *
      NormedSpace.exp (τ • ∑ γ, H γ) :=
    (((continuous_exp_smul _).comp continuous_neg).mul (continuous_errE a π H)).mul
      (continuous_exp_smul _)
  have hneg : ∀ s : ℝ, HasDerivAt (fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ))
      (-(∑ γ, H γ) * NormedSpace.exp ((-s) • ∑ γ, H γ)) s := by
    intro s
    have h := hasDerivAt_exp_smul_const' (-∑ γ, H γ) s
    simp only [smul_neg, ← neg_smul] at h
    exact h
  have hVt : IsTOE (fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ) * errE a π H τ *
      NormedSpace.exp (τ • ∑ γ, H γ)) 0
      (fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ) * productFormula a π H τ) := by
    refine ⟨by simp [productFormula_zero], fun s => ?_⟩
    have h2 := (hneg s).mul (hasDerivAt_productFormula_E a π H s)
    convert h2 using 1
    have hc : Commute (∑ γ, H γ) (NormedSpace.exp ((-s) • ∑ γ, H γ)) := commute_exp _ (-s)
    have e1 := exp_mul_exp_neg (∑ γ, H γ) s
    calc NormedSpace.exp ((-s) • ∑ γ, H γ) * errE a π H s * NormedSpace.exp (s • ∑ γ, H γ) *
          (NormedSpace.exp ((-s) • ∑ γ, H γ) * productFormula a π H s)
        = NormedSpace.exp ((-s) • ∑ γ, H γ) * errE a π H s *
            (NormedSpace.exp (s • ∑ γ, H γ) * NormedSpace.exp ((-s) • ∑ γ, H γ)) *
              productFormula a π H s := by simp only [mul_assoc]
      _ = NormedSpace.exp ((-s) • ∑ γ, H γ) * errE a π H s * productFormula a π H s := by
            rw [e1, mul_one]
      _ = -(∑ γ, H γ) * NormedSpace.exp ((-s) • ∑ γ, H γ) * productFormula a π H s +
            NormedSpace.exp ((-s) • ∑ γ, H γ) *
              (((∑ γ, H γ) + errE a π H s) * productFormula a π H s) := by
            rw [neg_mul, hc.eq]
            noncomm_ring
  have hVeq := TORDERED.eq_texp_of_isTOE hGc hVt t
  have hM : 1 + errM a π H t = texp (fun τ : ℝ => NormedSpace.exp ((-τ) • ∑ γ, H γ) *
      errE a π H τ * NormedSpace.exp (τ • ∑ γ, H γ)) 0 t := by
    rw [errM]
    abel
  rw [hM, ← hVeq, ← mul_assoc, exp_mul_exp_neg, one_mul]

/-- **CSTWZ Theorem 8.** -/
theorem theorem8 : Theorem8 := fun _ _ _ _ _ a π H t =>
  ⟨additive_form a π H t, exponentiated_form a π H t, multiplicative_form a π H t⟩

end QCertBench.TROTTERORDER
