import QCertBench.HUBBARDGEN.Statement
import QCertBench.KITAEVGEN.Main
import QCertBench.JORDANWIGNER.Main

/-!
# HUBBARDGEN: the panels' gates on `2N` wires

Local derivation steps:
* `quadW n o`: the wires `o, …, o + 3` of `n`; HUBBARDMBQC's gates on four wires placed there are the same
  gates on `n` wires at `o` (`embed_onW`, `embed_rzzW`, `embed_rzzzW`, `embed_vGate`, `embed_wGate`);
* a placed gate commutes with a tensor product that is the identity on its wires (`embed_comm_prodOp`,
  through PAULI's expansion), so a Pauli frame passes a panel changing only on its four wires
  (`frame_step4`);
* `pGate N j`: panel `j`'s gate on `2N` wires, `V_g^{(j)}` or `W_g^{(N−1)}`; their product over the panels is
  Eq. (6) (`hStepProd_eq`, from item HUBBARDEND's claim `TrotterStep`, (S57)).
-/

namespace QCertBench.HUBBARDGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JORDANWIGNER QCertBench.KITAEVMBQC
  QCertBench.KITAEVCHAIN QCertBench.HUBBARDMBQC

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Four consecutive wires -/

/-- **The wires `o, …, o + 3`** of `n`. -/
def quadW (n o : ℕ) (h : o + 4 ≤ n) : Fin 4 ↪ Fin n :=
  ⟨fun i => ⟨o + i, by omega⟩, fun a b hab => by
    have := congrArg Fin.val hab
    simp only at this
    exact Fin.ext (by omega)⟩

lemma quadW_val (n o : ℕ) (h : o + 4 ≤ n) (i : Fin 4) : ((quadW n o h i : Fin n) : ℕ) = o + i :=
  rfl

lemma quadW_range (n o : ℕ) (h : o + 4 ≤ n) (j : Fin n) (hj : ∀ i, quadW n o h i ≠ j) :
    (j : ℕ) < o ∨ o + 4 ≤ j := by
  by_contra hc
  exact hj ⟨(j : ℕ) - o, by omega⟩ (Fin.ext (by rw [quadW_val]; simp only; omega))

/-! ## Gates placed on four wires -/

section Embed

variable (n o : ℕ) (h : o + 4 ≤ n)

lemma embed_onW (i : ℕ) (hi : i < 4) (A : M2) : embed (quadW n o h) (onW 4 i A) = onW n (o + i) A := by
  rw [onW_eq, onW_eq]
  refine KITAEVGEN.embed_prodOp _ _ _ (fun a => ?_) (fun j hj => ?_)
  · have hq := quadW_val n o h a
    split_ifs <;> first | rfl | omega
  · refine ite_eq_right fun hj' => ?_
    exact hj ⟨i, hi⟩ (Fin.ext (by rw [quadW_val]; simp only; omega))

/-- A Pauli rotation placed on wires is the rotation of the extended string. -/
lemma embed_pauliRot {k m : ℕ} (w : Fin k ↪ Fin m) (s : PauliIndex k) (s' : PauliIndex m) (θ : ℝ)
    (h1 : ∀ i, s' (w i) = s i) (h2 : ∀ j, (∀ i, w i ≠ j) → s' j = 0) :
    embed w (pauliRot s θ) = pauliRot s' θ := by
  rw [pauliRot_closedForm, pauliRot_closedForm, KITAEVGEN.embed_sub, embed_smul, embed_smul, embed_one,
    pauliString_eq, pauliString_eq,
    KITAEVGEN.embed_prodOp _ (fun i => pauliMat (s i)) (fun j => pauliMat (s' j))
      (fun i => by simp only [h1]) (fun j hj => by simp only [h2 j hj, pauliMat_zero])]

lemma embed_rzzW (i : ℕ) (hi : i + 1 < 4) (θ : ℝ) :
    embed (quadW n o h) (rzzW 4 i θ) = rzzW n (o + i) θ := by
  rw [rzzW, dite_eq_left hi, rzzW, dite_eq_left (by omega)]
  refine embed_pauliRot _ _ _ _ (fun a => ?_) (fun j hj => ?_)
  · simp only [str2_apply, Fin.ext_iff, quadW_val]
    split_ifs <;> first | rfl | omega
  · have hr := quadW_range n o h j hj
    simp only [str2_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

lemma embed_rzzzW (i : ℕ) (hi : i + 2 < 4) (θ : ℝ) :
    embed (quadW n o h) (rzzzW 4 i θ) = rzzzW n (o + i) θ := by
  rw [rzzzW, dite_eq_left hi, rzzzW, dite_eq_left (by omega)]
  refine embed_pauliRot _ _ _ _ (fun a => ?_) (fun j hj => ?_)
  · simp only [str3_apply, Fin.ext_iff, quadW_val]
    split_ifs <;> first | rfl | omega
  · have hr := quadW_range n o h j hj
    simp only [str3_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

lemma embed_eulW (i : ℕ) (hi : i < 4) (a b c : ℝ) :
    embed (quadW n o h) (eulW 4 i a b c) = eulW n (o + i) a b c := by
  rw [eulW, eulW, embed_mul, embed_mul, embed_onW n o h i hi, embed_onW n o h i hi, embed_onW n o h i hi]

lemma embed_hopPart (φ : ℝ) : embed (quadW n o h) (hopPart 4 0 φ) = hopPart n o φ := by
  simp only [hopPart, embed_mul, embed_rzzzW n o h 1 (by norm_num), embed_rzzzW n o h 0 (by norm_num),
    embed_eulW n o h 1 (by norm_num), embed_eulW n o h 3 (by norm_num), embed_eulW n o h 0 (by norm_num),
    embed_eulW n o h 2 (by norm_num), embed_onW n o h 0 (by norm_num), embed_onW n o h 1 (by norm_num),
    embed_onW n o h 2 (by norm_num), embed_onW n o h 3 (by norm_num), zero_add, add_zero]

lemma embed_vGate (φ g : ℝ) : embed (quadW n o h) (HUBBARDMBQC.vGate 4 0 φ g) = HUBBARDMBQC.vGate n o φ g := by
  simp only [HUBBARDMBQC.vGate, embed_mul, embed_rzzW n o h 0 (by norm_num), embed_onW n o h 0 (by norm_num),
    embed_eulW n o h 1 (by norm_num), embed_eulW n o h 3 (by norm_num), embed_hopPart, zero_add, add_zero]

lemma embed_wGate (φ g : ℝ) :
    embed (quadW n o h) (HUBBARDMBQC.wGate 4 0 φ g) = HUBBARDMBQC.wGate n o φ g := by
  simp only [HUBBARDMBQC.wGate, embed_mul, embed_rzzW n o h 0 (by norm_num),
    embed_rzzW n o h 2 (by norm_num), embed_onW n o h 0 (by norm_num), embed_onW n o h 2 (by norm_num),
    embed_eulW n o h 1 (by norm_num), embed_eulW n o h 3 (by norm_num), embed_hopPart, zero_add, add_zero]

end Embed

/-! ## A Pauli frame past a placed gate -/

/-- **A placed gate commutes with a tensor product that is the identity on its wires** (PAULI's
expansion: each Pauli string placed on the wires `w` commutes factor by factor). -/
lemma embed_comm_prodOp {k m : ℕ} (w : Fin k ↪ Fin m) (G : Op k) (F : Fin m → M2)
    (hF : ∀ i, F (w i) = 1) : embed w G * prodOp F = prodOp F * embed w G := by
  rw [pauli_expansion G, embed_smul, embed_sum, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [embed_smul, smul_mul_assoc, mul_smul_comm, embed_pauliString, pauliString_eq]
  congr 1
  refine prodOp_comm _ _ fun j => ?_
  by_cases hj : ∃ i, w i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [hF, Matrix.mul_one, Matrix.one_mul]
  · rw [Function.extend_apply' _ _ _ hj, pauliMat_zero, Matrix.one_mul, Matrix.mul_one]

/-- A byproduct on four wires placed at `o`: a Pauli frame on `n` wires, the identity off them. -/
lemma embed_uSigma4 (n o : ℕ) (h : o + 4 ≤ n) (e : KITAEVGEN.ExpsN) :
    embed (quadW n o h) (KITAEVGEN.uSigmaN 4 e) =
      KITAEVGEN.pw n fun k => if o ≤ k ∧ k < o + 4 then pz (e.z (k - o)) (e.x (k - o)) else 1 := by
  rw [KITAEVGEN.uSigmaN_eq]
  refine KITAEVGEN.embed_prodOp _ _ _ (fun a => ?_) (fun j hj => ?_)
  · simp [quadW_val]
  · have hr := quadW_range n o h j hj
    dsimp only
    exact ite_eq_right fun hc => by omega

/-- **The frame after a panel on the wires `o, …, o + 3`**: the outgoing frame `(a', b')` agrees with the
incoming `(a, b)` off these wires; a panel realizing `U_Σ(f_out) G U_Σ(f_in)†` on its wires, with `f_in`, `f_out`
the frames read on them, turns `frm a b` into `frm a' b'` after the placed gate. -/
lemma frame_step4 (n o : ℕ) (h : o + 4 ≤ n) (G : Op 4) (a b a' b' : ℕ → Fin 2)
    (fin fout : KITAEVGEN.ExpsN) (hin : ∀ w < 4, fin.z w = a (o + w) ∧ fin.x w = b (o + w))
    (hout : ∀ w < 4, fout.z w = a' (o + w) ∧ fout.x w = b' (o + w))
    (hoff : ∀ k, (k < o ∨ o + 4 ≤ k) → a' k = a k ∧ b' k = b k) :
    embed (quadW n o h) (KITAEVGEN.uSigmaN 4 fout * G * (KITAEVGEN.uSigmaN 4 fin)ᴴ) * KITAEVGEN.frm n a b =
      KITAEVGEN.frm n a' b' * embed (quadW n o h) G := by
  set f : ℕ → M2 := fun k => if o ≤ k ∧ k < o + 4 then 1 else pz (a k) (b k) with hf
  have hI : embed (quadW n o h) (KITAEVGEN.uSigmaN 4 fin)ᴴ * KITAEVGEN.frm n a b = KITAEVGEN.pw n f := by
    rw [embed_conjTranspose, embed_uSigma4, KITAEVGEN.pw_conjTranspose, KITAEVGEN.pw_mul]
    refine KITAEVGEN.pw_congr fun k _ => ?_
    simp only [hf]
    split_ifs with hk
    · obtain ⟨h1, h2⟩ := hin (k - o) (by omega)
      rw [h1, h2, show o + (k - o) = k by omega]
      exact pz_conjTranspose_mul _ _
    · simp
  have hO : embed (quadW n o h) (KITAEVGEN.uSigmaN 4 fout) * KITAEVGEN.pw n f = KITAEVGEN.frm n a' b' := by
    rw [embed_uSigma4, KITAEVGEN.pw_mul]
    refine KITAEVGEN.pw_congr fun k _ => ?_
    simp only [hf]
    split_ifs with hk
    · obtain ⟨h1, h2⟩ := hout (k - o) (by omega)
      rw [h1, h2, show o + (k - o) = k by omega, Matrix.mul_one]
    · obtain ⟨h1, h2⟩ := hoff k (by omega)
      rw [Matrix.one_mul, h1, h2]
  have hC : embed (quadW n o h) G * KITAEVGEN.pw n f = KITAEVGEN.pw n f * embed (quadW n o h) G :=
    embed_comm_prodOp _ G _ fun i => by
      show f (o + i) = 1
      simp only [hf]
      exact ite_eq_left ⟨by omega, by omega⟩
  rw [embed_mul, embed_mul, Matrix.mul_assoc, hI, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hO]

/-! ## The panels' gates and the step -/

/-- **Panel `j`'s gate on four wires**: (S59) `W_g^{(N−1)}` when `last`, (S58) `V_g^{(j)}` otherwise. -/
def gate4 (last : Bool) (φ g : ℝ) : Op 4 :=
  if last then HUBBARDMBQC.wGate 4 0 φ g else HUBBARDMBQC.vGate 4 0 φ g

/-- **Panel `j`'s gate on `2N` wires**, on the wires `2j − 2, …, 2j + 1`. -/
def pGate (N j : ℕ) (φ g : ℝ) : Op (2 * N) :=
  if j = N - 1 then HUBBARDMBQC.wGate (2 * N) (2 * j - 2) φ g else HUBBARDMBQC.vGate (2 * N) (2 * j - 2) φ g

lemma quad_le {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N - 1) : 2 * j - 2 + 4 ≤ 2 * N := by
  omega

lemma isW_true {N j : ℕ} : isW N j = true ↔ j = N - 1 := by
  simp [isW]

lemma embed_gate4 (N j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N - 1) (φ g : ℝ) :
    embed (quadW (2 * N) (2 * j - 2) (quad_le hj hjN)) (gate4 (isW N j) φ g) = pGate N j φ g := by
  unfold gate4 pGate
  by_cases hw : j = N - 1
  · rw [show isW N j = true from isW_true.2 hw, ite_eq_left rfl, ite_eq_left hw, embed_wGate]
  · rw [show isW N j = false by simpa [isW] using hw, ite_eq_right Bool.false_ne_true,
      ite_eq_right hw, embed_vGate]

/-- `pGate N J ⋯ pGate N 1`, panel 1 acting first. -/
def hStepProd (N : ℕ) (φ g : ℝ) : ℕ → Op (2 * N)
  | 0 => 1
  | J + 1 => pGate N (J + 1) φ g * hStepProd N φ g J

lemma hStepProd_mid (N : ℕ) (φ g : ℝ) (J : ℕ) (hJ : J + 1 < N) :
    hStepProd N φ g J = ((List.range J).reverse.map fun i => HUBBARDMBQC.vGate (2 * N) (2 * i) φ g).prod := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [hStepProd, ih (by omega), List.range_succ, List.reverse_append, List.map_append, List.prod_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Matrix.mul_one]
    rw [pGate, ite_eq_right (by omega), show 2 * (J + 1) - 2 = 2 * J by omega]

/-- **The product of the panels' gates is one Trotter step** Eq. (6) (item HUBBARDEND's `TrotterStep`, (S57),
with `vProd`). -/
lemma hStepProd_eq (hT : HUBBARDEND.TrotterStep) (N : ℕ) (hN : 2 ≤ N) (w U t : ℝ) (M : ℕ) :
    hStepProd N (phiM w t M) (gU w U) (N - 1) = hubbardStep N w U t M := by
  obtain ⟨h2, h3⟩ := hT w U t M
  rcases Nat.eq_or_lt_of_le hN with rfl | hN3
  · rw [h2]
    simp [hStepProd, pGate]
  · rw [h3 N hN3, show N - 1 = (N - 2) + 1 by omega, hStepProd, hStepProd_mid N _ _ (N - 2) (by omega),
      pGate, ite_eq_left (by omega), show 2 * (N - 2 + 1) - 2 = 2 * N - 4 by omega]
    rfl

end

end QCertBench.HUBBARDGEN
