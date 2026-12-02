import QCertBench.KITAEVGEN.Spec
import QCertBench.KITAEVMBQC.Main

/-!
# KITAEVGEN: Pauli frames on `N` wires and the gates of the panels

Local derivation steps on `N` wires:
* `pw N f`: the product of the one-qubit matrices `f k` on the wires `k` (item PAULI's `prodOp`), and
  the Pauli frames `frm N a b = ⊗_k Z^{a k} X^{b k}` (`uSigmaN` is one);
* `pairW N j`: the wires `j − 1, j` of panel `j`; a two-wire tensor product and `R_zz` placed there
  (`embed_pp`, `embed_rzz`);
* `G2 N j`: panel `j`'s gate on its two wires, and `pgate N j` the same gate on `N` wires, which is
  `W_g^{(1)}`, `V_g^{(j)}` or `W̃_g^{(N−1)}` of (S34)–(S36); their product over the panels is the Trotter step
  (`stepProd_eq`, from item KITAEVCHAIN's `decomposition`);
* `frame_step`: after panel `j`, the frame changes only on its two wires.
-/

namespace QCertBench.KITAEVGEN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.ZZPATTERN QCertBench.KITAEVMBQC QCertBench.KITAEVCHAIN

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable {N : ℕ}

/-! ## Products of one-qubit matrices on the wires -/

/-- `⊗_k f k` on the wires `0, …, N − 1`. -/
def pw (N : ℕ) (f : ℕ → M2) : Op N :=
  prodOp fun k : Fin N => f k

lemma pw_mul (f g : ℕ → M2) : pw N f * pw N g = pw N fun k => f k * g k :=
  prodOp_mul _ _

lemma pw_conjTranspose (f : ℕ → M2) : (pw N f)ᴴ = pw N fun k => (f k)ᴴ :=
  prodOp_conjTranspose _

lemma pw_congr {f g : ℕ → M2} (h : ∀ k < N, f k = g k) : pw N f = pw N g := by
  unfold pw
  congr 1
  funext k
  exact h k k.2

lemma pw_one : pw N (fun _ => (1 : M2)) = 1 :=
  prodOp_one

lemma onW_pw (i : ℕ) (A : M2) : onW N i A = pw N fun k => if k = i then A else 1 :=
  onW_eq N i A

/-- `onW` commutes with a product that is the identity on its wire. -/
lemma onW_comm_pw (i : ℕ) (A : M2) (f : ℕ → M2) (hf : f i = 1) :
    onW N i A * pw N f = pw N f * onW N i A := by
  rw [onW_eq]
  refine prodOp_comm _ _ fun k => ?_
  by_cases hk : (k : ℕ) = i
  · rw [ite_eq_left hk, hk, hf, Matrix.one_mul, Matrix.mul_one]
  · rw [ite_eq_right hk, Matrix.one_mul, Matrix.mul_one]

lemma rzzW_comm_pw (i : ℕ) (θ : ℝ) (f : ℕ → M2) (h0 : f i = 1) (h1 : f (i + 1) = 1) :
    rzzW N i θ * pw N f = pw N f * rzzW N i θ :=
  rzzW_comm i θ _ fun k hk => by rcases hk with hk | hk <;> rw [hk] <;> assumption

/-- **A Pauli frame** `⊗_k Z^{a k} X^{b k}`. -/
abbrev frm (N : ℕ) (a b : ℕ → Fin 2) : Op N :=
  pw N fun k => pz (a k) (b k)

lemma uSigmaN_eq (e : ExpsN) : uSigmaN N e = frm N e.z e.x :=
  rfl

lemma frm_conjTranspose_mul (a b : ℕ → Fin 2) : (frm N a b)ᴴ * frm N a b = 1 := by
  rw [pw_conjTranspose, pw_mul, ← pw_one]
  exact pw_congr fun k _ => pz_conjTranspose_mul _ _

lemma frm_mem (a b : ℕ → Fin 2) : frm N a b ∈ unitaryGroup (Qubits N) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact frm_conjTranspose_mul a b

lemma frm_zero : frm N (fun _ => 0) (fun _ => 0) = 1 := by
  rw [← pw_one]
  exact pw_congr fun k _ => pz_zero

/-! ## The two wires of a panel -/

/-- **The wires `j − 1, j`** of `N` (the paper's qubits `j, j + 1`, panel `j`). -/
def pairW (N j : ℕ) (hj : 1 ≤ j) (hjN : j < N) : Fin 2 ↪ Fin N :=
  ⟨![⟨j - 1, by omega⟩, ⟨j, hjN⟩], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff] <;> omega⟩

lemma pairW_zero (N j : ℕ) (hj : 1 ≤ j) (hjN : j < N) : ((pairW N j hj hjN 0 : Fin N) : ℕ) = j - 1 :=
  rfl

lemma pairW_one (N j : ℕ) (hj : 1 ≤ j) (hjN : j < N) : ((pairW N j hj hjN 1 : Fin N) : ℕ) = j :=
  rfl

/-- **A tensor product on the wires of an embedding** is a tensor product on all wires, the identity
off the embedding. -/
lemma embed_prodOp {k : ℕ} (w : Fin k ↪ Fin N) (B : Fin k → M2) (F : Fin N → M2)
    (hF1 : ∀ i, F (w i) = B i) (hF2 : ∀ j, (∀ i, w i ≠ j) → F j = 1) :
    embed w (prodOp B) = prodOp F := by
  ext x y
  rw [embed_apply, prodOp_apply, prodOp_apply, ← Finset.prod_compl_mul_prod (Finset.univ.map w),
    Finset.prod_map]
  simp only [Function.comp_apply, hF1]
  have hc : ∀ j ∈ (Finset.univ.map w)ᶜ, ∀ i, w i ≠ j := fun j hj i hi =>
    Finset.mem_compl.1 hj (hi ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
  by_cases hxy : Agree w x y
  · have h1 : ∏ j ∈ (Finset.univ.map w)ᶜ, F j (x j) (y j) = 1 := Finset.prod_eq_one fun j hj => by
      rw [hF2 j (hc j hj), Matrix.one_apply, ite_eq_left (hxy j (hc j hj))]
    rw [ite_eq_left hxy, h1, one_mul]
  · rw [ite_eq_right hxy]
    obtain ⟨j, hj, hne⟩ : ∃ j, (∀ i, w i ≠ j) ∧ x j ≠ y j := by
      by_contra hcon
      exact hxy fun j hj => by_contra fun hne => hcon ⟨j, hj, hne⟩
    rw [Finset.prod_eq_zero (i := j) (Finset.mem_compl.2 fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
      exact hj i hi) (by rw [hF2 j hj, Matrix.one_apply, ite_eq_right hne]), zero_mul]

/-- `A ⊗ B` on the wires `j − 1, j`. -/
lemma embed_pp (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (A B : M2) :
    embed (pairW N j hj hjN) (pp A B) = pw N fun k => if k = j - 1 then A else if k = j then B else 1 := by
  rw [pp]
  refine embed_prodOp _ _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) fun k hk => ?_
  · show (if ((pairW N j hj hjN 0 : Fin N) : ℕ) = j - 1 then A else _) = A
    rw [pairW_zero, ite_eq_left rfl]
  · show (if ((pairW N j hj hjN 1 : Fin N) : ℕ) = j - 1 then A
      else if ((pairW N j hj hjN 1 : Fin N) : ℕ) = j then B else 1) = B
    rw [pairW_one, ite_eq_right (by omega), ite_eq_left rfl]
  · have h0 : (k : ℕ) ≠ j - 1 := fun h0 => hk 0 (Fin.ext (by rw [pairW_zero]; exact h0.symm))
    have h1 : (k : ℕ) ≠ j := fun h1 => hk 1 (Fin.ext (by rw [pairW_one]; exact h1.symm))
    show (if (k : ℕ) = j - 1 then A else if (k : ℕ) = j then B else 1) = 1
    rw [ite_eq_right h0, ite_eq_right h1]

lemma embed_sub {k : ℕ} (w : Fin k ↪ Fin N) (U V : Op k) : embed w (U - V) = embed w U - embed w V := by
  have h : embed w (-V) = -embed w V := by
    rw [show -V = (-1 : ℂ) • V from (neg_one_smul ℂ V).symm, embed_smul, neg_one_smul]
  rw [sub_eq_add_neg, embed_add, h, ← sub_eq_add_neg]

/-- `R_zz(θ)` on the wires `j − 1, j`. -/
lemma embed_rzz (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (θ : ℝ) :
    embed (pairW N j hj hjN) (rzz θ) = rzzW N (j - 1) θ := by
  have hi : j - 1 + 1 < N := by omega
  rw [rzz_eq, rzzW, dite_eq_left hi, pauliRot_closedForm, embed_sub, embed_smul, embed_smul, embed_one,
    embed_pp]
  congr 2
  rw [pauliString_eq]
  unfold pw
  congr 1
  funext k
  rw [str2_apply]
  dsimp only
  split_ifs with h1 h2 h3 h4 <;> simp only [Fin.ext_iff] at * <;> first | rfl | omega

/-! ## The gates of the panels -/

/-- **Panel `j`'s gate on its two wires** (the paper's qubits `j`, `j + 1`): `R_y(π/2)` on qubit `j` (and on
qubit `N` when `j = N − 1`), after `R_zz(−2φ)`, after `L = R_x(2gφ + γ)R_z(β)R_x(α)` on qubit `j + 1` (and on qubit
1 when `j = 1`). -/
def G2 (N j : ℕ) (φ g : ℝ) : Op 2 :=
  pp sMat (if j = N - 1 then sMat else 1) * rzz (-2 * φ) * pp (if j = 1 then lMat φ g else 1) (lMat φ g)

/-- **Panel `j`'s gate on `N` wires**: `W_g^{(1)}` (S34) for `j = 1`, `V_g^{(j)}` (S35), `W̃_g^{(N−1)}` (S36) for
`j = N − 1`, and (S32) when `N = 2`. -/
def pgate (N j : ℕ) (φ g : ℝ) : Op N :=
  (if j = N - 1 then legOut N (j - 1) * legOut N j else legOut N (j - 1)) * rzzW N (j - 1) (-2 * φ) *
    (if j = 1 then legIn N 0 φ g * legIn N 1 φ g else legIn N j φ g)

lemma embed_G2 (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (φ g : ℝ) :
    embed (pairW N j hj hjN) (G2 N j φ g) = pgate N j φ g := by
  rw [G2, embed_mul, embed_mul, embed_pp, embed_pp, embed_rzz, pgate]
  congr 2
  · split_ifs with h
    · rw [legOut_eq, legOut_eq, onW_pw, onW_pw, pw_mul]
      refine pw_congr fun k _ => ?_
      split_ifs <;> first | simp | omega
    · rw [legOut_eq, onW_pw]
      refine pw_congr fun k _ => ?_
      split_ifs <;> simp
  · split_ifs with h
    · subst h
      rw [legIn_eq, legIn_eq, onW_pw, onW_pw, pw_mul]
      refine pw_congr fun k _ => ?_
      split_ifs <;> first | simp | omega
    · rw [legIn_eq, onW_pw]
      refine pw_congr fun k _ => ?_
      split_ifs <;> first | simp | omega

/-- `pgate N j` commutes with a product that is the identity on the wires `j − 1, j`. -/
lemma pgate_comm (j : ℕ) (hj : 1 ≤ j) (φ g : ℝ) (f : ℕ → M2) (h0 : f (j - 1) = 1) (h1 : f j = 1) :
    pgate N j φ g * pw N f = pw N f * pgate N j φ g := by
  have hj1 : j - 1 + 1 = j := by omega
  have hO : ∀ i, (i = j - 1 ∨ i = j) → legOut N i * pw N f = pw N f * legOut N i := fun i hi => by
    rw [legOut_eq]
    exact onW_comm_pw i _ f (by rcases hi with rfl | rfl <;> assumption)
  have hI : ∀ i, (i = j - 1 ∨ i = j) → legIn N i φ g * pw N f = pw N f * legIn N i φ g := fun i hi => by
    rw [legIn_eq]
    exact onW_comm_pw i _ f (by rcases hi with rfl | rfl <;> assumption)
  have hZ : rzzW N (j - 1) (-2 * φ) * pw N f = pw N f * rzzW N (j - 1) (-2 * φ) :=
    rzzW_comm_pw _ _ f h0 (by rw [hj1]; exact h1)
  unfold pgate
  have hA : ∀ {X Y : Op N}, X * pw N f = pw N f * X → Y * pw N f = pw N f * Y →
      X * Y * pw N f = pw N f * (X * Y) := fun hX hY => by
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc]
  refine hA (hA ?_ hZ) ?_
  · split_ifs
    · exact hA (hO _ (Or.inl rfl)) (hO _ (Or.inr rfl))
    · exact hO _ (Or.inl rfl)
  · split_ifs with h
    · subst h
      exact hA (hI 0 (Or.inl rfl)) (hI 1 (Or.inr rfl))
    · exact hI _ (Or.inr rfl)

/-- **The frame after panel `j`**: the outgoing frame `(a', b')` agrees with the incoming `(a, b)` off the
wires `j − 1, j`; panel `j` realizing `P_out G2 P_in†` on its wires turns `frm a b` into `frm a' b'`, and
its gate is `pgate N j`. -/
lemma frame_step (j : ℕ) (hj : 1 ≤ j) (hjN : j < N) (φ g : ℝ) (a b a' b' : ℕ → Fin 2)
    (h : ∀ k, k ≠ j - 1 → k ≠ j → a' k = a k ∧ b' k = b k) :
    embed (pairW N j hj hjN) (pp (pz (a' (j - 1)) (b' (j - 1))) (pz (a' j) (b' j)) * G2 N j φ g *
        (pp (pz (a (j - 1)) (b (j - 1))) (pz (a j) (b j)))ᴴ) * frm N a b =
      frm N a' b' * pgate N j φ g := by
  set f : ℕ → M2 := fun k => if k = j - 1 then 1 else if k = j then 1 else pz (a k) (b k) with hf
  have hin : embed (pairW N j hj hjN) (pp (pz (a (j - 1)) (b (j - 1))) (pz (a j) (b j)))ᴴ * frm N a b =
      pw N f := by
    rw [embed_conjTranspose, embed_pp, pw_conjTranspose, pw_mul]
    refine pw_congr fun k _ => ?_
    simp only [hf]
    split_ifs with h0 h1 <;> first
      | (subst h0; exact pz_conjTranspose_mul _ _) | (subst h1; exact pz_conjTranspose_mul _ _)
      | simp
  have hout : embed (pairW N j hj hjN) (pp (pz (a' (j - 1)) (b' (j - 1))) (pz (a' j) (b' j))) * pw N f =
      frm N a' b' := by
    rw [embed_pp, pw_mul]
    refine pw_congr fun k _ => ?_
    simp only [hf]
    split_ifs with h0 h1
    · rw [h0, Matrix.mul_one]
    · rw [h1, Matrix.mul_one]
    · rw [Matrix.one_mul, (h k h0 h1).1, (h k h0 h1).2]
  rw [embed_mul, embed_mul, Matrix.mul_assoc, hin, embed_G2, Matrix.mul_assoc,
    pgate_comm j hj φ g f (by simp [hf]) (by simp [hf]), ← Matrix.mul_assoc, hout]

/-! ## The step: the product of the panels' gates -/

/-- `pgate N J ⋯ pgate N 1`, panel 1 acting first. -/
def stepProd (N : ℕ) (φ g : ℝ) : ℕ → Op N
  | 0 => 1
  | J + 1 => pgate N (J + 1) φ g * stepProd N φ g J

lemma stepProd_mid (N : ℕ) (hN : 3 ≤ N) (φ g : ℝ) (J : ℕ) (hJ1 : 1 ≤ J) (hJN : J ≤ N - 2) :
    stepProd N φ g J =
      ((List.range (J - 1)).reverse.map fun i => vGate N (i + 2) φ g).prod * wGate N φ g := by
  induction J with
  | zero => omega
  | succ J ih =>
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp only [stepProd, pgate, ite_eq_right (show ¬ (0 + 1 = N - 1) by omega), Matrix.mul_one,
        wGate]
      simp [Matrix.mul_assoc]
    · rw [stepProd, ih hJ (by omega), show J + 1 - 1 = (J - 1) + 1 by omega, List.range_succ,
        List.reverse_append, List.map_append, List.prod_append, ← Matrix.mul_assoc]
      congr 1
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Matrix.mul_one]
      rw [show J - 1 + 2 = J + 1 by omega, pgate, ite_eq_right (by omega), ite_eq_right (by omega), vGate,
        show J + 1 - 1 = J by omega]

/-- **The product of the panels' gates is one Trotter step** (item KITAEVCHAIN's `decomposition`:
Eqs. (S32)–(S36), with (S33) in the time order of MBS-17). -/
lemma stepProd_eq (N : ℕ) (hN : 2 ≤ N) (w μ t : ℝ) (M : ℕ) :
    stepProd N (phiM w t M) (gMu w μ) (N - 1) = trotterStep N w μ t M := by
  obtain ⟨h2, h3⟩ := decomposition w μ t M
  rcases Nat.eq_or_lt_of_le hN with rfl | hN3
  · rw [h2]
    simp only [stepProd, pgate, Matrix.mul_one]
    simp [Matrix.mul_assoc]
  · rw [h3 N hN3, show N - 1 = (N - 2) + 1 by omega, stepProd, stepProd_mid N hN3 _ _ (N - 2) (by omega)
      le_rfl, show N - 2 - 1 = N - 3 by omega, pgate, ite_eq_left (by omega), ite_eq_right (by omega), vChain,
      wtGate, show N - 2 + 1 - 1 = N - 2 by omega, show N - 2 + 1 = N - 1 by omega]
    simp only [Matrix.mul_assoc]

end

end QCertBench.KITAEVGEN
