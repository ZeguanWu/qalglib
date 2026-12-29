import QAlgLib.YZZUSYN.Statement
import QAlgLib.LIUQSVTSIM.Wires

/-!
# YZZUSYN: the wires of `W̃` with the data first

Lemma V.3 (item `EXACTAMP`) is stated for the signal projector `Π = J₀J₀†` with `J₀ = |x⟩ ↦ |x⟩|0^a⟩`, the data on
the first wires. In §V the isometry is `J = ιJ₀` (61), whose data sit on the registers `B` and `Y` of `W`, while
`X`, `f` and the workspace are the `a = r + 1 + a_work` signal ancillas (p. 6). This file renames the wires of
`W̃` so that `B`, `Y` come first and `X`, `f`, the workspace last (`sigmaE`, a permutation of wires: no gate). After
the renaming `J` is `EXACTUNIV.J (r + k) a` (`J_eq_relabel`), and the encoded block `J†W̃J` is unchanged
(`conj_relabel`).
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open QAlgLib.LIUQSVTSIM (Jd eq_fill_iff Jd_apply Jd_mul_Jd J_eq_Jd embed_mul_Jd
  Jd_conjTranspose_mul_self)

noncomputable section

/-! ## The data wires of `W` -/

/-- The wires of the registers `B` (the second `r` wires) and `Y` (the last `k` wires) of `W`, in this order. -/
def dataW (r k : ℕ) : Fin (r + k) ↪ Fin (r + r + (1 + k)) where
  toFun := Fin.append (fun i => Fin.castAdd (1 + k) (Fin.natAdd r i))
    (fun j => Fin.natAdd (r + r) (Fin.natAdd 1 j))
  inj' := by
    intro x y h
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h ⊢ <;>
      omega

lemma dataW_castAdd (r k : ℕ) (i : Fin r) :
    dataW r k (Fin.castAdd k i) = Fin.castAdd (1 + k) (Fin.natAdd r i) := by
  simp [dataW]

lemma dataW_natAdd (r k : ℕ) (j : Fin k) :
    dataW r k (Fin.natAdd r j) = Fin.natAdd (r + r) (Fin.natAdd 1 j) := by
  simp [dataW]

/-- **`J₀` puts the data on `B` and `Y`** and `|0⟩` on `X` and `f` (49). -/
theorem cleanEmb_eq_Jd (r k : ℕ) : BLOCKDIL.cleanEmb r k = Jd (dataW r k) := by
  ext z x
  have hfill : BLOCKDIL.label 0 (fun i => x (Fin.castAdd k i)) 0 (fun j => x (Fin.natAdd r j)) =
      LIUQSVTSIM.fill (dataW r k) x := by
    refine (eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, funext fun i => ?_⟩
    · induction j using Fin.addCases with
      | left j =>
        induction j using Fin.addCases with
        | left i => simp [BLOCKDIL.label]
        | right i => exact absurd (dataW_castAdd r k i) (hj _)
      | right j =>
        induction j using Fin.addCases with
        | left c => simp [BLOCKDIL.label]
        | right j => exact absurd (dataW_natAdd r k j) (hj _)
    · induction i using Fin.addCases with
      | left i =>
        simp only [Function.comp_apply, dataW_castAdd, BLOCKDIL.label, Fin.append_left,
          Fin.append_right]
      | right j =>
        simp only [Function.comp_apply, dataW_natAdd, BLOCKDIL.label, Fin.append_right]
  rw [BLOCKDIL.cleanEmb, of_apply, Jd_apply, hfill]

/-! ## The renaming -/

/-- `((X ⊕ B) ⊕ (f ⊕ Y)) ⊕ work` regrouped as `(B ⊕ Y) ⊕ ((X ⊕ f) ⊕ work)`. -/
def shuffle (α β γ δ ε : Type*) : ((α ⊕ β) ⊕ (γ ⊕ δ)) ⊕ ε ≃ (β ⊕ δ) ⊕ ((α ⊕ γ) ⊕ ε) where
  toFun
    | .inl (.inl (.inl a)) => .inr (.inl (.inl a))
    | .inl (.inl (.inr b)) => .inl (.inl b)
    | .inl (.inr (.inl c)) => .inr (.inl (.inr c))
    | .inl (.inr (.inr d)) => .inl (.inr d)
    | .inr e => .inr (.inr e)
  invFun
    | .inl (.inl b) => .inl (.inl (.inr b))
    | .inl (.inr d) => .inl (.inr (.inr d))
    | .inr (.inl (.inl a)) => .inl (.inl (.inl a))
    | .inr (.inl (.inr c)) => .inl (.inr (.inl c))
    | .inr (.inr e) => .inr e
  left_inv x := by rcases x with ((a | b) | (c | d)) | e <;> rfl
  right_inv x := by rcases x with (b | d) | ((a | c) | e) <;> rfl

/-- The wires of `W` and of `m` work qubits as the registers `((X ⊕ B) ⊕ (f ⊕ Y)) ⊕ work`. -/
def splitW (r k m : ℕ) : Fin (r + r + (1 + k) + m) ≃ ((Fin r ⊕ Fin r) ⊕ (Fin 1 ⊕ Fin k)) ⊕ Fin m :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)) (Equiv.refl _))

/-- The wires `(r + k) + ((r + 1) + m)` as the registers `(B ⊕ Y) ⊕ ((X ⊕ f) ⊕ work)`. -/
def splitD (r k m : ℕ) : Fin ((r + k) + ((r + 1) + m)) ≃ (Fin r ⊕ Fin k) ⊕ ((Fin r ⊕ Fin 1) ⊕ Fin m) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr finSumFinEquiv.symm
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))))

/-- **The renaming of the wires**: `B`, `Y` first, then `X`, `f` and the workspace. -/
def sigmaE (r k m : ℕ) : Fin (r + r + (1 + k) + m) ≃ Fin ((r + k) + ((r + 1) + m)) :=
  ((splitW r k m).trans (shuffle _ _ _ _ _)).trans (splitD r k m).symm

/-- After the renaming, the data wires of `J = ιJ₀` are the first `r + k` wires. -/
theorem sigma_comp (r k m : ℕ) :
    ((dataW r k).trans (Fin.castAddEmb m)).trans (sigmaE r k m).toEmbedding =
      Fin.castAddEmb ((r + 1) + m) := by
  refine Function.Embedding.ext fun i => ?_
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.coe_castAddEmb]
  rw [sigmaE, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_eq]
  induction i using Fin.addCases with
  | left i =>
    rw [dataW_castAdd]
    simp only [splitW, splitD, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl]
    rfl
  | right j =>
    rw [dataW_natAdd]
    simp only [splitW, splitD, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rfl

/-- **`J` with the data first**: `EXACTUNIV.J (r + k) a`, with `a = r + 1 + m`, is the renaming of `J = ιJ₀`. -/
theorem J_eq_relabel (r k m : ℕ) :
    EXACTUNIV.J (r + k) ((r + 1) + m) =
      Jd (sigmaE r k m).toEmbedding * BLOCKDIL.cleanEmbWork r k m := by
  rw [BLOCKDIL.cleanEmbWork, cleanEmb_eq_Jd, J_eq_Jd, J_eq_Jd, Jd_mul_Jd, Jd_mul_Jd, sigma_comp]

/-- **The encoded block is unchanged by the renaming**: `J'†(σW̃σ⁻¹)J' = J†W̃J`. -/
theorem conj_relabel (r k m : ℕ) (Wt : Op (r + r + (1 + k) + m)) :
    (EXACTUNIV.J (r + k) ((r + 1) + m))ᴴ * embed (sigmaE r k m).toEmbedding Wt *
        EXACTUNIV.J (r + k) ((r + 1) + m) =
      (BLOCKDIL.cleanEmbWork r k m)ᴴ * Wt * BLOCKDIL.cleanEmbWork r k m := by
  rw [J_eq_relabel, conjTranspose_mul]
  calc (BLOCKDIL.cleanEmbWork r k m)ᴴ * (Jd (sigmaE r k m).toEmbedding)ᴴ *
          embed (sigmaE r k m).toEmbedding Wt *
          (Jd (sigmaE r k m).toEmbedding * BLOCKDIL.cleanEmbWork r k m)
      = (BLOCKDIL.cleanEmbWork r k m)ᴴ * ((Jd (sigmaE r k m).toEmbedding)ᴴ *
          (embed (sigmaE r k m).toEmbedding Wt * Jd (sigmaE r k m).toEmbedding)) *
          BLOCKDIL.cleanEmbWork r k m := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [embed_mul_Jd, ← Matrix.mul_assoc (Jd _)ᴴ, Jd_conjTranspose_mul_self, Matrix.one_mul]

end

end QAlgLib.YZZUSYN
