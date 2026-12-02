import QCertBench.SPANALG.Witness

/-!
# SPANALG: canonical span programs (Theorem 5.2)

Proof module, the source's construction (pp. 26–27). For each `x ∈ F₀` an optimal witness `|w'(x)⟩`
for `f_P(x) = 0` (`optW`, (5.1)); `P̂` (`canon`) applies the map `∑_{x ∈ F₀} |x⟩⟨w'(x)|` to the target
and the input vectors and drops the free ones, whose images are `0`.

* `canon_witness1`: a witness `|w⟩` for `P` is one for `P̂` ((5.3)), with the same cost.
* `canon_Ah`: `Â†|û⟩ = A†|u⟩` with `|u⟩ = ∑_y û_y |w'(y)⟩` ((5.2) and its use in the proof).
* `theorem52_claim`.
-/

namespace QCertBench.SPANALG

open Matrix Finset

noncomputable section

namespace SpanProgram

variable {n : ℕ} {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : SpanProgram n ι I)

/-- An optimal witness `|w'(x)⟩` for `f_P(x) = 0`, for each `x ∈ F₀` ((5.1)). -/
def optW (s : Fin n → ℝ) (x : {x // P.eval x = 0}) : ι → ℂ :=
  (P.exists_opt_zero s x.2).choose

lemma optW_spec (s : Fin n → ℝ) (x : {x // P.eval x = 0}) :
    P.IsWitness0 x.1 (P.optW s x) ∧ sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ P.optW s x)) = P.wsize s x.1 :=
  (P.exists_opt_zero s x.2).choose_spec

/-- **`Rei09` Theorem 5.2**, the construction: `|t̂⟩ = ∑_{x ∈ F₀} |x⟩⟨w'(x)|t⟩` and
`|v̂_i⟩ = ∑_{x ∈ F₀} |x⟩⟨w'(x)|v_i⟩`, for the labeled `i` only. -/
def canon (s : Fin n → ℝ) : SpanProgram n {x // P.eval x = 0} {i : I // P.label i ≠ none} where
  target := fun x => ip (P.optW s x) P.target
  vec := fun i x => ip (P.optW s x) (P.vec i.1)
  label := fun i => P.label i.1

lemma avail_of_free {i : I} (hi : P.label i = none) (x : Fin n → Fin 2) : P.Avail x i := by
  simp [Avail, availB, hi]

lemma avail_of_label {i : I} {j : Fin n} {x : Fin n → Fin 2} (hi : P.label i = some (j, x j)) :
    P.Avail x i := by
  simp [Avail, availB, hi]

lemma Ah_optW_avail (s : Fin n → ℝ) (y : {x // P.eval x = 0}) {i : I} (hi : P.Avail y.1 i) :
    (P.Aᴴ *ᵥ P.optW s y) i = 0 := by
  have h := congrFun (P.optW_spec s y).1.2 i
  rwa [proj_apply, ite_eq_left hi] at h

/-- Sums over `I` with nothing on `I_free` are sums over the labeled indices. -/
lemma sum_labeled {M : Type*} [AddCommMonoid M] (f : I → M) (hfree : ∀ i, P.label i = none → f i = 0) :
    ∑ i, f i = ∑ i : {i : I // P.label i ≠ none}, f i.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => P.label i ≠ none) f]
  have : ∑ i : {i : I // ¬ P.label i ≠ none}, f i.1 = 0 :=
    Finset.sum_eq_zero fun i _ => hfree i.1 (not_not.1 i.2)
  rw [this, add_zero]

lemma canon_target (s : Fin n → ℝ) : (P.canon s).target = fun _ => 1 := by
  funext y
  show ip (P.optW s y) P.target = 1
  rw [← star_ip, (P.optW_spec s y).1.1, star_one]

/-- The costs of `P̂` are those of `P`, and `P`'s free indices cost nothing. -/
lemma sqNorm_canon_Smat (s s' : Fin n → ℝ) (v : I → ℂ) :
    sqNorm ((P.canon s).Smat s' *ᵥ fun i => v i.1) = sqNorm (P.Smat s' *ᵥ v) := by
  unfold sqNorm
  rw [P.sum_labeled (fun i => ‖(P.Smat s' *ᵥ v) i‖ ^ 2) (fun i hi => by
    simp [Smat, mulVec_diagonal, costW, hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Smat, mulVec_diagonal]
  rfl

lemma canon_proj_apply (s : Fin n → ℝ) (x : Fin n → Fin 2) (w : I → ℂ)
    (i : {i : I // P.label i ≠ none}) :
    ((P.canon s).Proj x *ᵥ fun i => w i.1) i = (P.Proj x *ᵥ w) i.1 := by
  rw [proj_apply, proj_apply]
  rfl

/-- **(5.2)**: `Â†|û⟩ = A†|u⟩` on the labeled indices, with `|u⟩ = ∑_y û_y |w'(y)⟩`. -/
lemma canon_Ah (s : Fin n → ℝ) (u : {x // P.eval x = 0} → ℂ) (i : {i : I // P.label i ≠ none}) :
    ((P.canon s).Aᴴ *ᵥ u) i = (P.Aᴴ *ᵥ ∑ y, u y • P.optW s y) i.1 := by
  rw [Ah_mulVec_apply, Ah_mulVec_apply, ip_sum_right, ip_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ip_smul_right]
  show star (ip (P.optW s y) (P.vec i.1)) * u y = u y * ip (P.vec i.1) (P.optW s y)
  rw [star_ip, mul_comm]

/-- `A†|u⟩` vanishes on `I_free` for `|u⟩ = ∑_y û_y |w'(y)⟩`. -/
lemma Ah_lift_free (s : Fin n → ℝ) (u : {x // P.eval x = 0} → ℂ) {i : I} (hi : P.label i = none) :
    (P.Aᴴ *ᵥ ∑ y, u y • P.optW s y) i = 0 := by
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [mulVec_smul, Pi.smul_apply, P.Ah_optW_avail s y (P.avail_of_free hi y.1), smul_zero]

/-- **(5.3)**: a witness for `f_P(x) = 1` is a witness for `f_P̂(x) = 1`. -/
lemma canon_witness1 (s : Fin n → ℝ) {x : Fin n → Fin 2} {w : I → ℂ} (hw : P.IsWitness1 x w) :
    (P.canon s).IsWitness1 x (fun i => w i.1) := by
  funext y
  have hy : (P.canon s).target y = ip (P.optW s y) (P.A *ᵥ (P.Proj x *ᵥ w)) := by
    rw [hw]
    rfl
  rw [hy, A_mulVec, A_mulVec, Finset.sum_apply, ip_sum_right]
  simp_rw [ip_smul_right]
  rw [P.sum_labeled (fun i => (P.Proj x *ᵥ w) i * ip (P.optW s y) (P.vec i)) (fun i hi => by
    rw [← star_ip, ← Ah_mulVec_apply, P.Ah_optW_avail s y (P.avail_of_free hi y.1), star_zero,
      mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, canon_proj_apply]
  rfl

end SpanProgram

/-! ## Theorem 5.2 -/

theorem theorem52_claim : Theorem52 := by
  intro n ι I _ _ _ _ P s hs
  set Q := P.canon s with hQ
  -- `|x⟩` is a witness for `f_P̂(x) = 0`, with cost `wsize_s(P, x)`
  have hex : ∀ (x : Fin n → Fin 2) (hx : P.eval x = 0),
      Q.IsWitness0 x (Pi.single ⟨x, hx⟩ 1) ∧
        sqNorm (Q.Smat s *ᵥ (Q.Aᴴ *ᵥ Pi.single ⟨x, hx⟩ 1)) = P.wsize s x := by
    intro x hx
    have hlift : ∑ y, (Pi.single ⟨x, hx⟩ (1 : ℂ) : {x // P.eval x = 0} → ℂ) y • P.optW s y =
        P.optW s ⟨x, hx⟩ := by
      rw [Finset.sum_eq_single ⟨x, hx⟩ (fun y _ hy => by simp [Pi.single_apply, hy])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hAh : (Q.Aᴴ *ᵥ Pi.single ⟨x, hx⟩ 1) = fun i => (P.Aᴴ *ᵥ P.optW s ⟨x, hx⟩) i.1 := by
      funext i
      rw [P.canon_Ah s, hlift]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hQ, P.canon_target, ip_apply, Finset.sum_eq_single ⟨x, hx⟩
        (fun y _ hy => by simp [Pi.single_apply, hy]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    · rw [hAh]
      funext i
      rw [SpanProgram.canon_proj_apply]
      exact congrFun (P.optW_spec s ⟨x, hx⟩).1.2 i.1
    · rw [hAh, P.sqNorm_canon_Smat s s, (P.optW_spec s ⟨x, hx⟩).2]
  -- `f_P̂ = f_P`
  have heval : ∀ x, Q.eval x = P.eval x := by
    intro x
    rcases P.eval_cases x with h | h
    · rw [h]
      exact Q.eval_zero_of_witness0 (hex x h).1
    · rw [h]
      obtain ⟨w, hw⟩ := (P.eval_eq_one_iff x).1 h
      exact (Q.eval_eq_one_iff x).2 ⟨_, P.canon_witness1 s hw⟩
  -- the equality for `f_P(x) = 0`
  have hzero : ∀ (x : Fin n → Fin 2) (hx : P.eval x = 0), Q.wsize s x = P.wsize s x := by
    intro x hx
    apply le_antisymm
    · rw [← (hex x hx).2]
      exact Q.wsize_le_zero s (hex x hx).1
    · obtain ⟨u, hu, hcost⟩ := Q.exists_opt_zero s (by rw [heval]; exact hx)
      set v := ∑ y, u y • P.optW s y
      have hvt : ip P.target v = 1 := by
        rw [ip_sum_right]
        have h1 := hu.1
        rw [hQ, P.canon_target, ip_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ip_smul_right, (P.optW_spec s y).1.1]
        simp
      have hvA : P.Proj x *ᵥ (P.Aᴴ *ᵥ v) = 0 := by
        funext i
        rw [SpanProgram.proj_apply]
        split_ifs with hi
        · by_cases hf : P.label i = none
          · exact P.Ah_lift_free s u hf
          · have h2 := congrFun hu.2 ⟨i, hf⟩
            rw [SpanProgram.proj_apply, ite_eq_left (show Q.Avail x ⟨i, hf⟩ from hi),
              P.canon_Ah s] at h2
            exact h2
        · rfl
      have hcv : sqNorm (P.Smat s *ᵥ (P.Aᴴ *ᵥ v)) = Q.wsize s x := by
        rw [← hcost, ← P.sqNorm_canon_Smat s s]
        congr 2
        funext i
        rw [P.canon_Ah s]
      rw [← hcv]
      exact P.wsize_le_zero s ⟨hvt, hvA⟩
  refine ⟨Q, ⟨fun i => i.2, congrFun (P.canon_target s), ?_⟩, heval, ?_, ?_, fun i => rfl, ?_⟩
  · -- `⟨x|v̂_i⟩ = 0` for `i ∈ I_{j,x_j}`
    intro x i j hi
    show ip (P.optW s x) (P.vec i.1) = 0
    rw [← star_ip, ← SpanProgram.Ah_mulVec_apply, P.Ah_optW_avail s x (P.avail_of_label hi),
      star_zero]
  · intro x
    rcases P.eval_cases x with h | h
    · exact (hzero x h).le
    · obtain ⟨w, hw, hcost⟩ := P.exists_opt_one s h
      have hQ1 : Q.eval x = 1 := by rw [heval, h]
      calc Q.wsize s x ≤ sqNorm (Q.Smat s *ᵥ fun i => w i.1) :=
            Q.wsize_le_one s hQ1 (P.canon_witness1 s hw)
        _ = P.wsize s x := by rw [P.sqNorm_canon_Smat, hcost]
  · intro x hx
    refine ⟨hzero x hx, (hex x hx).1, ?_⟩
    rw [(hex x hx).2, hzero x hx]
  · intro hmono i j
    exact hmono i.1 j

end

end QCertBench.SPANALG
