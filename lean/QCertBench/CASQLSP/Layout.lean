import QCertBench.CASQLSP.NestRel

/-!
# CASQLSP: from the working register to the block-encoding layout

The working register is `a₃, a₄, a₂, a₁, (anc, sys)`. The block-encoding layout of item `BLOCKENC`
puts the ancillas first: `m = 1 + (1 + s)` ancillas `a₂, a₃, anc`, then the system
`S = 1 + (1 + n)` wires `a₄, a₁, sys`. `sig` sends each working wire to its place:
`a₃ ↦ 1`, `a₄ ↦ m`, `a₂ ↦ 0`, `a₁ ↦ m + 1`, `anc k ↦ 2 + k`, `sys j ↦ m + 2 + j`.

`block_sig_nest`: the block of `A₃ ⊗ A₄ ⊗ A₂ ⊗ A₁ ⊗ M` in that layout is
`(A₃)₀₀ (A₂)₀₀ · A₄ ⊗ A₁ ⊗ block M`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_apply)

noncomputable section

variable {s n : ℕ}

/-- The ancillas of the block-encoding layout: `a₂, a₃` and the `s` ancillas of `U_A`. -/
abbrev Ma (s : ℕ) : ℕ := 1 + (1 + s)
/-- The system of the block-encoding layout: `a₄, a₁` and the `n` system qubits. -/
abbrev Sy (n : ℕ) : ℕ := 1 + (1 + n)

/-- The value of `sig` on a wire index. -/
def sigVal (s : ℕ) (v : ℕ) : ℕ :=
  if v = 0 then 1 else if v = 1 then s + 2 else if v = 2 then 0 else if v = 3 then s + 3
  else if v < 4 + s then v - 2 else v

lemma sigVal_lt {v : ℕ} (h : v < Kw s n) : sigVal s v < Ma s + Sy n := by
  unfold sigVal Kw Ma Sy at *
  split_ifs <;> omega

lemma sigVal_inj {v w : ℕ} (hv : v < Kw s n) (hw : w < Kw s n) (h : sigVal s v = sigVal s w) :
    v = w := by
  unfold sigVal Kw at *
  split_ifs at h <;> omega

/-- The wire map from the working register to the block-encoding layout. -/
def sig (s n : ℕ) : Fin (Kw s n) ↪ Fin (Ma s + Sy n) :=
  ⟨fun i => ⟨sigVal s i.val, sigVal_lt i.isLt⟩, fun i j h => Fin.ext (sigVal_inj i.isLt j.isLt
    (congrArg Fin.val h))⟩

lemma sig_val (i : Fin (Kw s n)) : ((sig s n i : Fin _) : ℕ) = sigVal s i.val := rfl

lemma sig_surj (j : Fin (Ma s + Sy n)) : ∃ i, sig s n i = j := by
  have hj := j.isLt
  have key : ∃ v, v < Kw s n ∧ sigVal s v = j.val := by
    unfold sigVal Kw Ma Sy at *
    by_cases h0 : j.val = 1
    · exact ⟨0, by omega, by simp [h0]⟩
    by_cases h1 : j.val = s + 2
    · exact ⟨1, by omega, by simp [h1]⟩
    by_cases h2 : j.val = 0
    · exact ⟨2, by omega, by simp [h2]⟩
    by_cases h3 : j.val = s + 3
    · exact ⟨3, by omega, by simp [h3]⟩
    by_cases h4 : j.val < s + 2
    · refine ⟨j.val + 2, by omega, ?_⟩
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      omega
    · refine ⟨j.val, by omega, ?_⟩
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
  obtain ⟨v, hv, he⟩ := key
  exact ⟨⟨v, hv⟩, Fin.ext he⟩

lemma agree_sig (x y : Qubits (Ma s + Sy n)) : Agree (sig s n) x y := by
  intro j hj
  obtain ⟨i, hi⟩ := sig_surj j
  exact (hj i hi).elim

lemma embed_sig_apply (M : Op (Kw s n)) (x y : Qubits (Ma s + Sy n)) :
    embed (sig s n) M x y = M (x ∘ sig s n) (y ∘ sig s n) := by
  rw [embed_apply, if_pos (agree_sig x y)]

/-! ## Entries of `A₃ ⊗ A₄ ⊗ A₂ ⊗ A₁ ⊗ M` -/

lemma op1_app (A : M2) (u v : Qubits 1) : op1 A u v = A (u 0) (v 0) := rfl

lemma nest_apply (A3 A4 A2 A1 : M2) (M : Op (s + n)) (x y : Qubits (Kw s n)) :
    nest A3 A4 A2 A1 M x y =
      A3 (x (Fin.castAdd _ 0)) (y (Fin.castAdd _ 0)) *
        A4 (x (Fin.natAdd 1 (Fin.castAdd _ 0))) (y (Fin.natAdd 1 (Fin.castAdd _ 0))) *
        A2 (x (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0))))
          (y (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)))) *
        A1 (x (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)))))
          (y (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0))))) *
        M (fun j => x (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 j)))))
          (fun j => y (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 j))))) := by
  simp only [nest, anc_apply, op1_app]
  ring

/-! ## Values of `Fin.append` -/

lemma append_val_lt {m k : ℕ} (x : Qubits m) (y : Qubits k) (v : ℕ) (h : v < m + k) (hv : v < m) :
    Fin.append x y ⟨v, h⟩ = x ⟨v, hv⟩ := by
  have : (⟨v, h⟩ : Fin (m + k)) = Fin.castAdd k ⟨v, hv⟩ := rfl
  rw [this, Fin.append_left]

lemma append_val_ge {m k : ℕ} (x : Qubits m) (y : Qubits k) (v : ℕ) (h : v < m + k) (hv : m ≤ v) :
    Fin.append x y ⟨v, h⟩ = y ⟨v - m, by omega⟩ := by
  have : (⟨v, h⟩ : Fin (m + k)) = Fin.natAdd m ⟨v - m, by omega⟩ := Fin.ext (by simp; omega)
  rw [this, Fin.append_right]

/-- `Fin.append 0 y` read through `sig`, at a wire of value `v`. -/
lemma sig_comp_append (y : Qubits (Sy n)) (i : Fin (Kw s n)) :
    (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n) i =
      if h : sigVal s i.val < Ma s then 0 else y ⟨sigVal s i.val - Ma s, by
        have := sigVal_lt (s := s) (n := n) i.isLt; omega⟩ := by
  simp only [Function.comp_apply]
  split_ifs with h
  · exact append_val_lt _ _ _ _ h
  · exact append_val_ge _ _ _ _ (by omega)

section Wires

variable (y : Qubits (Sy n))

lemma sig_a3 : (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n) (Fin.castAdd _ 0) = 0 := by
  rw [sig_comp_append, dif_pos]; simp [sigVal, Ma]

lemma sig_a4 : (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n) (Fin.natAdd 1 (Fin.castAdd _ 0)) =
    y (Fin.castAdd _ 0) := by
  rw [sig_comp_append, dif_neg (by simp [sigVal, Ma]; omega)]
  congr 1; ext; simp [sigVal, Ma]; omega

lemma sig_a2 : (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n)
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0))) = 0 := by
  rw [sig_comp_append, dif_pos]; simp [sigVal, Ma]

lemma sig_a1 : (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n)
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)))) = y (Fin.natAdd 1 (Fin.castAdd _ 0)) := by
  rw [sig_comp_append, dif_neg (by simp [sigVal, Ma]; omega)]
  congr 1; ext; simp [sigVal, Ma]; omega

lemma sig_reg : (fun j : Fin (s + n) => (Fin.append (0 : Qubits (Ma s)) y ∘ sig s n)
    (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 j))))) =
      Fin.append (0 : Qubits s) (fun j => y (Fin.natAdd 1 (Fin.natAdd 1 j))) := by
  funext j
  rw [sig_comp_append]
  have hv : ((Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 j))) : Fin (Kw s n)) : ℕ) =
      4 + j.val := by simp; omega
  by_cases hj : j.val < s
  · have hs : sigVal s (4 + j.val) = 2 + j.val := by
      unfold sigVal; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]; omega
    rw [dif_pos (by rw [hv, hs]; simp only [Ma]; omega)]
    have : j = Fin.castAdd n ⟨j.val, hj⟩ := Fin.ext rfl
    rw [this, Fin.append_left]; rfl
  · have hs : sigVal s (4 + j.val) = 4 + j.val := by
      unfold sigVal; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
    rw [dif_neg (by rw [hv, hs]; simp only [Ma]; omega)]
    have : j = Fin.natAdd s ⟨j.val - s, by omega⟩ := Fin.ext (by simp; omega)
    conv_rhs => rw [this, Fin.append_right]
    congr 1; ext; simp only [hv, hs, Ma, Fin.val_natAdd]; omega

end Wires

/-- **The block of a tensor product in the block-encoding layout.** -/
theorem block_sig_nest (A3 A4 A2 A1 : M2) (M : Op (s + n)) :
    block (embed (sig s n) (nest A3 A4 A2 A1 M)) =
      (A3 0 0 * A2 0 0) • anc A4 (anc A1 (block M)) := by
  ext y y'
  rw [block_apply, embed_sig_apply, nest_apply, Matrix.smul_apply, smul_eq_mul, anc_apply,
    anc_apply, op1_app, op1_app, block_apply]
  have e3 := sig_a3 (s := s) y; have e3' := sig_a3 (s := s) y'
  have e4 := sig_a4 (s := s) y; have e4' := sig_a4 (s := s) y'
  have e2 := sig_a2 (s := s) y; have e2' := sig_a2 (s := s) y'
  have e1 := sig_a1 (s := s) y; have e1' := sig_a1 (s := s) y'
  have eM := sig_reg (s := s) y; have eM' := sig_reg (s := s) y'
  rw [e3, e3', e4, e4', e2, e2', e1, e1', eM, eM']
  ring

end

end QCertBench.CASQLSP
