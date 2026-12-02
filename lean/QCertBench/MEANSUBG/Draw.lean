import QCertBench.MEANSUBG.Search
import QCertBench.KODIST.Bridge

/-!
# MEANSUBG: one draw of `y` (KO Lemma 4.6)

* `run_draw`: after `P` and `Y`, the state is `|0⟩ ⊗ ∑_ℓ √p(ℓ) |ℓ⟩|garb_ℓ⟩|code ℓ⟩|0⟩`.
* `outcomeProb_draw`: measuring the value bits gives `v` with probability `∑_{code ℓ = v} p(ℓ)`
  (the components are orthogonal).
* `probOf_bind_draw`, `maxQueries_bind_draw`: a draw followed by `f` has the law
  `∑_ℓ p(ℓ) · law(f(y_ℓ))` and costs two calls more than `f`.
* `draw_far_le`: Chebyshev, `Pr[|m − μ| > 2σ_bound] ≤ 1/4`.
* `secondMoment_shift_scale`: `𝐄[((y − m)/r)²] = (σ² + (μ − m)²)/r²` (KO (79)).
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE QCertBench.ADAPTIVE.Alg Matrix
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {a g b c : ℕ}

/-- The component of the drawn state with outcome `ℓ`. -/
def chi (garb : Qubits a → State g) (code : Qubits a → Qubits b) (ℓ : Qubits a) :
    State ((a + g) + (b + c)) :=
  tensor (tensor (ket ℓ) (garb ℓ)) (tensor (ket (code ℓ)) (ket 0))

lemma tensor_ket_garb (ℓ : Qubits a) (v : State g) :
    tensor (ket ℓ) v = ∑ z, v z • ket (Fin.append ℓ z) := by
  conv_lhs => rw [state_eq_sum v]
  rw [QPE.tensor_sum_smul_right]
  simp only [tensor_ket]

lemma chi_eq_sum (garb : Qubits a → State g) (code : Qubits a → Qubits b) (ℓ : Qubits a) :
    chi (c := c) garb code ℓ =
      ∑ z, garb ℓ z • ket (Fin.append (Fin.append ℓ z) (Fin.append (code ℓ) (0 : Qubits c))) := by
  rw [chi, tensor_ket (code ℓ) 0, tensor_ket_garb, tensor_sum_left]
  simp only [tensor_smul_left, tensor_ket]

lemma outcome_append (ℓ : Qubits a) (z : Qubits g) :
    outcome (Fin.append ℓ z : Qubits (a + g)) = ℓ := by
  funext i
  simp [outcome, Fin.append_left]

lemma act_Yw_garb {Y : Op (a + (b + c))} {code : Qubits a → Qubits b}
    (hY : IsValueOracle a b c Y code) (garb : Qubits a → State g) (ℓ : Qubits a) :
    act (embed (yWork a g b c) Y) (tensor (tensor (ket ℓ) (garb ℓ)) (ket 0)) =
      chi garb code ℓ := by
  rw [tensor_ket_garb, tensor_sum_left, chi_eq_sum]
  simp only [tensor_smul_left, tensor_ket, map_sum, map_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [act_Yw hY, outcome_append]

/-- **The state after the draw program.** -/
lemma run_draw {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {garb : Qubits a → State g} {code : Qubits a → Qubits b} (hsyn : SynthWith a g P p garb)
    (hY : IsValueOracle a b c Y code) :
    (drawProgram a g b c).run (boxes a g b c P Y) (ket 0) =
      tensor (ket 0) (∑ ℓ, ((Real.sqrt (p ℓ) : ℝ) : ℂ) • chi garb code ℓ) := by
  have eP : (callOn (a := a) (g := g) (b := b) (c := c) Box.P BoxSym.fwd
      (codeW a g b c)).eval (interp (boxes a g b c P Y)) = embed (codeW a g b c) P := rfl
  have eY : (callOn (a := a) (g := g) (b := b) (c := c) Box.Y BoxSym.fwd
      (yW a g b c)).eval (interp (boxes a g b c P Y)) = embed (yW a g b c) Y := rfl
  rw [AA.Program.run_eq, drawProgram, AA.Program.eval_cons, AA.Program.eval_cons,
    AA.Program.eval_nil, one_mul, eP, eY, act_mul_apply, ket_zero_eq_tensor, codeW_eq,
    AE.embed_trans, AE.act_embed_natAdd, ket_zero_eq_tensor, act_codeWork, yW_eq,
    AE.embed_trans, AE.act_embed_natAdd, hsyn.2.2.2.2, tensor_sum_left]
  congr 1
  simp only [tensor_smul_left, map_sum, map_smul, act_Yw_garb hY]

lemma act_valWork_proj (v : Qubits b) (x : Qubits (a + g)) (u : Qubits b) (u₂ : Qubits c) :
    act (embed (valWork a g b c) (proj v)) (ket (Fin.append x (Fin.append u u₂))) =
      (if u = v then (1 : ℂ) else 0) • ket (Fin.append x (Fin.append u u₂)) := by
  have hcomp : (Fin.append x (Fin.append u u₂) : Qubits ((a + g) + (b + c))) ∘
      valWork a g b c = u := by
    funext i
    show Fin.append x (Fin.append u u₂) (Fin.natAdd (a + g) (Fin.castAdd c i)) = u i
    rw [Fin.append_right, Fin.append_left]
  rw [AA.act_embed_ket_of_diag _ (fun z => if z = v then (1 : ℂ) else 0) ?_, hcomp]
  intro z
  rw [AA.act_proj, ket_apply]
  by_cases h : z = v
  · subst h
    simp
  · simp [h, Ne.symm h]

lemma act_valWork_chi (garb : Qubits a → State g) (code : Qubits a → Qubits b) (v : Qubits b)
    (ℓ : Qubits a) :
    act (embed (valWork a g b c) (proj v)) (chi garb code ℓ) =
      (if code ℓ = v then (1 : ℂ) else 0) • chi garb code ℓ := by
  rw [chi_eq_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, act_valWork_proj, smul_comm]

lemma norm_chi {garb : Qubits a → State g} (hg : ∀ ℓ, ‖garb ℓ‖ = 1)
    (code : Qubits a → Qubits b) (ℓ : Qubits a) : ‖chi (c := c) garb code ℓ‖ = 1 := by
  rw [chi, norm_tensor, norm_tensor, norm_tensor, norm_ket, norm_ket, norm_ket, hg ℓ]
  norm_num

lemma inner_chi (garb : Qubits a → State g) (code : Qubits a → Qubits b) {ℓ ℓ' : Qubits a}
    (h : ℓ ≠ ℓ') : ⟪chi (c := c) garb code ℓ, chi garb code ℓ'⟫_ℂ = 0 := by
  rw [chi, chi, inner_tensor, inner_tensor, inner_ket_ket, ite_eq_right h]
  simp

/-- **The law of one draw**: the value bits read `v` with probability `∑_{code ℓ = v} p(ℓ)`. -/
lemma outcomeProb_draw {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {garb : Qubits a → State g} {code : Qubits a → Qubits b} (hsyn : SynthWith a g P p garb)
    (hY : IsValueOracle a b c Y code) (v : Qubits b) :
    outcomeProb (boxes a g b c P Y) (drawProgram a g b c) (valW a g b c) v =
      ∑ ℓ, if code ℓ = v then p ℓ else 0 := by
  rw [outcomeProb, prob, run_draw hsyn hY, measProj_eq, valW_eq, AE.embed_trans,
    AE.act_embed_natAdd, norm_tensor, norm_ket, one_mul, map_sum]
  simp only [map_smul, act_valWork_chi, smul_smul]
  rw [norm_sq_sum_of_orth]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [norm_smul, norm_chi hsyn.2.2.2.1, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hsyn.2.1 ℓ)]
    split_ifs <;> simp
  · intro i _ j _ hij
    rw [inner_smul_left, inner_smul_right, inner_chi _ _ hij, mul_zero, mul_zero]

/-- **A draw, then `f`.** -/
lemma probOf_bind_draw {β : Type} {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (dec : Qubits b → ℝ) (f : ℝ → CodeAlg a g b c β) (E : β → Prop) :
    (Alg.bind (drawAlg a g b c dec) f).probOf (boxes a g b c P Y) E =
      ∑ ℓ, p ℓ * (f (value dec code ℓ)).probOf (boxes a g b c P Y) E := by
  obtain ⟨garb, hsyn⟩ := hP
  show ∑ v, outcomeProb (boxes a g b c P Y) (drawProgram a g b c) (valW a g b c) v *
      (f (dec v)).probOf (boxes a g b c P Y) E = _
  simp only [outcomeProb_draw hsyn hY, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_eq_single (code ℓ)]
  · rw [ite_eq_left rfl]
    rfl
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), zero_mul]
  · simp

lemma maxQueries_bind_draw {β : Type} (dec : Qubits b → ℝ) (f : ℝ → CodeAlg a g b c β) (B : ℕ)
    (hB : ∀ m, (f m).maxQueries ≤ B) :
    (Alg.bind (drawAlg a g b c dec) f).maxQueries ≤ 2 + B := by
  refine le_trans (maxQueries_bind_le _ f B hB) ?_
  have h0 : (Finset.univ.sup fun _ : Qubits b => (0 : ℕ)) = 0 :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Nat.zero_le _)
  have h : (drawAlg a g b c dec).maxQueries = 2 := by
    simp [drawAlg, drawProgram, Alg.maxQueries, Program.queries, Circuit.count, callOn, h0]
    rfl
  rw [h]

/-! ## Chebyshev and (79) -/

/-- **Chebyshev**: `∑_{|y − μ| > 2σ_bound} p ≤ 1/4`. -/
lemma draw_far_le {p y : Qubits a → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) {σb : ℝ} (hσ : 0 < σb)
    (hvar : variance p y ≤ σb ^ 2) :
    ∑ ℓ, p ℓ * (if 2 * σb < |y ℓ - mean p y| then 1 else 0) ≤ 1 / 4 := by
  calc ∑ ℓ, p ℓ * (if 2 * σb < |y ℓ - mean p y| then 1 else 0)
      ≤ ∑ ℓ, p ℓ * ((y ℓ - mean p y) ^ 2 / (4 * σb ^ 2)) := by
        refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (hp ℓ)
        split_ifs with h
        · rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (y ℓ - mean p y)]
          nlinarith
        · positivity
    _ = variance p y / (4 * σb ^ 2) := by
        rw [variance, Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        ring
    _ ≤ σb ^ 2 / (4 * σb ^ 2) := div_le_div_of_nonneg_right hvar (by positivity)
    _ = 1 / 4 := by field_simp

/-- **(79)**: `𝐄[((y − m)/r)²] = (σ² + (μ − m)²)/r²`. -/
lemma secondMoment_shift_scale {p y : Qubits a → ℝ} (hp1 : ∑ ℓ, p ℓ = 1) (m r : ℝ) :
    secondMoment p (fun ℓ => (y ℓ - m) / r) = (variance p y + (mean p y - m) ^ 2) / r ^ 2 := by
  have h1 : ∑ ℓ, p ℓ * (y ℓ - mean p y) = 0 := by
    rw [Finset.sum_congr rfl fun ℓ _ => mul_sub (p ℓ) (y ℓ) (mean p y), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp1, one_mul, mean, sub_self]
  have e : ∑ ℓ, p ℓ * ((y ℓ - m) / r) ^ 2 =
      (∑ ℓ, p ℓ * (y ℓ - mean p y) ^ 2 + 2 * (mean p y - m) * ∑ ℓ, p ℓ * (y ℓ - mean p y) +
        (mean p y - m) ^ 2 * ∑ ℓ, p ℓ) / r ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hr : r = 0
    · subst hr
      simp
    · field_simp
      ring
  rw [secondMoment, e, h1, hp1, variance]
  ring

end

end QCertBench.MEANSUBG
