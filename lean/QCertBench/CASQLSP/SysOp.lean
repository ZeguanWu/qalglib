import QCertBench.CASQLSP.WalkGap3

/-!
# CASQLSP: system operators in the block-encoding layout

`embed_sig_sys`: an operator `I ⊗ A₄ ⊗ I ⊗ A₁ ⊗ (I_s ⊗ N)` of the working register acts only on the
system wires `a₄, a₁, sys`; in the block-encoding layout it is `I_m ⊗ (A₄ ⊗ A₁ ⊗ N)`.
-/

namespace QCertBench.CASQLSP

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC
open QCertBench.QSP (anc anc_apply)

noncomputable section

variable {s n : ℕ}

lemma agree_natAdd_iff {a k : ℕ} (x y : Qubits (a + k)) :
    Agree (Fin.natAddEmb a) x y ↔ ∀ i : Fin a, x (Fin.castAdd k i) = y (Fin.castAdd k i) := by
  constructor
  · intro h i
    exact h _ fun i' h' => by
      have := congrArg Fin.val h'; simp at this; omega
  · intro h j hj
    refine Fin.addCases (motive := fun j => (∀ i, (Fin.natAddEmb a) i ≠ j) → x j = y j)
      (fun i _ => h i) (fun i hi => absurd rfl (hi i)) j hj

lemma one_M2_apply (a b : Fin 2) : (1 : M2) a b = if a = b then 1 else 0 := Matrix.one_apply

lemma embed_natAdd_apply' {a k : ℕ} (N : Op k) (x y : Qubits (a + k)) :
    embed (Fin.natAddEmb a) N x y =
      if (∀ i : Fin a, x (Fin.castAdd k i) = y (Fin.castAdd k i)) then
        N (fun j => x (Fin.natAdd a j)) (fun j => y (Fin.natAdd a j)) else 0 := by
  rw [embed_apply]
  simp only [agree_natAdd_iff]
  rfl

/-- The wire of value `v` of the block-encoding layout. -/
def bw (v : ℕ) (h : v < Ma s + Sy n) : Fin (Ma s + Sy n) := ⟨v, h⟩

lemma sig_eq_bw (i : Fin (Kw s n)) : sig s n i = bw (sigVal s i.val) (sigVal_lt i.isLt) := rfl

/-- **System operators of the working register are system operators of the block-encoding layout.** -/
theorem embed_sig_sys (A4 A1 : M2) (N : Op n) :
    embed (sig s n) (nest 1 A4 1 A1 (embed (Fin.natAddEmb s) N)) =
      embed (Fin.natAddEmb (Ma s)) (anc A4 (anc A1 N)) := by
  ext x y
  rw [embed_sig_apply, nest_apply, embed_natAdd_apply', embed_natAdd_apply', anc_apply, anc_apply,
    op1_app, op1_app]
  simp only [Function.comp_apply, sig_eq_bw, one_M2_apply]
  have e0 : bw (sigVal s ((Fin.castAdd (1 + (1 + (1 + (s + n)))) 0 : Fin (Kw s n)) : ℕ))
      (sigVal_lt (Fin.isLt _)) = Fin.castAdd (Sy n) (⟨1, by simp [Ma]⟩ : Fin (Ma s)) := by
    ext; simp [bw, sigVal]
  have e1 : bw (sigVal s ((Fin.natAdd 1 (Fin.castAdd (1 + (1 + (s + n))) 0) : Fin (Kw s n)) : ℕ))
      (sigVal_lt (Fin.isLt _)) = Fin.natAdd (Ma s) (Fin.castAdd (1 + n) 0) := by
    ext; simp [bw, sigVal, Ma]; omega
  have e2 : bw (sigVal s ((Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (1 + (s + n)) 0)) : Fin (Kw s n)) : ℕ))
      (sigVal_lt (Fin.isLt _)) = Fin.castAdd (Sy n) (⟨0, by simp [Ma]⟩ : Fin (Ma s)) := by
    ext; simp [bw, sigVal]
  have e3 : bw (sigVal s ((Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (s + n) 0))) :
      Fin (Kw s n)) : ℕ)) (sigVal_lt (Fin.isLt _)) =
        Fin.natAdd (Ma s) (Fin.natAdd 1 (Fin.castAdd n 0)) := by
    ext; simp [bw, sigVal, Ma]; omega
  have eA : ∀ i : Fin s, bw (sigVal s ((Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.castAdd n i)))) : Fin (Kw s n)) : ℕ)) (sigVal_lt (Fin.isLt _)) =
        Fin.castAdd (Sy n) (⟨2 + i.val, by simp [Ma]; omega⟩ : Fin (Ma s)) := by
    intro i
    have hi := i.isLt
    ext
    simp only [bw, sigVal, Fin.val_natAdd, Fin.val_castAdd]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    omega
  have eS : ∀ j : Fin n, bw (sigVal s ((Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
      (Fin.natAdd s j)))) : Fin (Kw s n)) : ℕ)) (sigVal_lt (Fin.isLt _)) =
        Fin.natAdd (Ma s) (Fin.natAdd 1 (Fin.natAdd 1 j)) := by
    intro j
    ext
    simp only [bw, sigVal, Fin.val_natAdd, Ma]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    omega
  simp only [e0, e1, e2, e3, eA, eS]
  have hcond : (∀ i : Fin (Ma s), x (Fin.castAdd (Sy n) i) = y (Fin.castAdd (Sy n) i)) ↔
      (x (Fin.castAdd (Sy n) ⟨1, by simp [Ma]⟩) = y (Fin.castAdd (Sy n) ⟨1, by simp [Ma]⟩) ∧
        x (Fin.castAdd (Sy n) ⟨0, by simp [Ma]⟩) = y (Fin.castAdd (Sy n) ⟨0, by simp [Ma]⟩) ∧
        ∀ i : Fin s, x (Fin.castAdd (Sy n) ⟨2 + i.val, by simp [Ma]; omega⟩) =
          y (Fin.castAdd (Sy n) ⟨2 + i.val, by simp [Ma]; omega⟩)) := by
    constructor
    · intro h; exact ⟨h _, h _, fun i => h _⟩
    · rintro ⟨h1, h0, hA⟩ i
      have hi := i.isLt
      simp only [Ma] at hi
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by simp [Ma]⟩ := Fin.ext hi0
        rw [this]; exact h0
      by_cases hi1 : i.val = 1
      · have : i = ⟨1, by simp [Ma]⟩ := Fin.ext hi1
        rw [this]; exact h1
      · have := hA ⟨i.val - 2, by omega⟩
        have e : (⟨2 + (i.val - 2), by simp [Ma]; omega⟩ : Fin (Ma s)) = i := Fin.ext (by simp; omega)
        rwa [e] at this
  rw [if_congr hcond rfl rfl]
  by_cases c1 : x (Fin.castAdd (Sy n) ⟨1, by simp [Ma]⟩) = y (Fin.castAdd (Sy n) ⟨1, by simp [Ma]⟩) <;>
  by_cases c0 : x (Fin.castAdd (Sy n) ⟨0, by simp [Ma]⟩) = y (Fin.castAdd (Sy n) ⟨0, by simp [Ma]⟩) <;>
  by_cases cA : ∀ i : Fin s, x (Fin.castAdd (Sy n) ⟨2 + i.val, by simp [Ma]; omega⟩) =
          y (Fin.castAdd (Sy n) ⟨2 + i.val, by simp [Ma]; omega⟩) <;>
  simp only [c1, c0, cA, if_true, if_false, and_self, true_and, and_true, false_and, and_false,
    implies_true, ite_true,
    mul_one, one_mul, mul_zero, zero_mul] <;> ring

end

end QCertBench.CASQLSP
