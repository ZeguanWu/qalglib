import QCertBench.KITAEVCHAIN.Statement
import QCertBench.JORDANWIGNER.Main

/-!
# KITAEVCHAIN: Eqs. (S32)–(S36) (proof)

The claim `Decomposition`, a local derivation (issue MBS-4) along the source's (S31) route. Write
`S = R_y(π/2) = R_x(−α)R_z(−β)R_x(−γ)` and `L = R_x(2gφ + γ)R_z(β)R_x(α) = R_y(−π/2) R_z(−2gφ)`.
* `U_g = (⊗S) (∏_j R_zz^{(j,j+1)}) (⊗L)`: each `R_xx^{(j,j+1)}` is `(⊗S) R_zz^{(j,j+1)} (⊗S)†` (JORDANWIGNER's
  `prodOp_conj_pauliRot` with `keyX`, the content of (S31)), and `(⊗S)† (⊗R_z(−2gφ)) = ⊗L` (JORDANWIGNER's
  `ry_euler` and `EulerMerges`).
* `V^{(J)} ⋯ V^{(2)} W^{(1)} = (S on the wires < J) (R_zz^{(J−1,J)} ⋯ R_zz^{(0,1)}) (L on the wires ≤ J)`, by
  induction over the panels: gates on different wires commute, and the `R_zz` commute.
* `W̃^{(N−1)}` completes both products.
-/

namespace QCertBench.KITAEVCHAIN

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.KITAEVMBQC

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## One-qubit matrices -/

/-- `S = R_y(π/2)`. -/
abbrev sMat : M2 :=
  ryMat (Real.pi / 2)

/-- `L = R_x(2gφ + γ) R_z(β) R_x(α)`. -/
def lMat (φ g : ℝ) : M2 :=
  rxMat (2 * g * φ + γE) * rzMat βE * rxMat αE

lemma sMat_eq : rxMat (-αE) * rzMat (-βE) * rxMat (-γE) = sMat := by
  have h := congrArg Matrix.conjTranspose ry_euler
  rw [ryMat_conjTranspose, neg_neg, eulerMat, conjTranspose_mul, conjTranspose_mul,
    rxMat_conjTranspose, rzMat_conjTranspose, rxMat_conjTranspose, neg_neg] at h
  show _ = ryMat (Real.pi / 2)
  rw [h]
  simp only [αE, βE, γE, neg_neg, Matrix.mul_assoc]

lemma lMat_eq (φ g : ℝ) : lMat φ g = ryMat (-(Real.pi / 2)) * rzMat (-2 * g * φ) := by
  have hm := eulerMerges
  unfold EulerMerges at hm
  dsimp only at hm
  rw [ry_euler, eulerMat, show -2 * g * φ = -(2 * g * φ) by ring, (hm (2 * g * φ)).1, lMat, αE, βE, γE]

/-! ## Gates on wires as tensor products -/

variable {N : ℕ}

lemma onW_eq (N i : ℕ) (A : M2) : onW N i A = prodOp fun k : Fin N => if (k : ℕ) = i then A else 1 := by
  unfold onW
  split_ifs with h
  · rw [onWire_eq_prodOp]
    congr 1
    funext k
    simp [Function.update_apply, Fin.ext_iff]
  · rw [← prodOp_one]
    congr 1
    funext k
    exact (ite_eq_right fun hk : (k : ℕ) = i => h (hk ▸ k.2)).symm

lemma onW_mul (N i : ℕ) (A B : M2) : onW N i A * onW N i B = onW N i (A * B) := by
  rw [onW_eq, onW_eq, onW_eq, prodOp_mul]
  congr 1
  funext k
  split_ifs <;> simp

lemma legOut_eq (N i : ℕ) : legOut N i = onW N i sMat := by
  rw [legOut, onW_mul, onW_mul, sMat_eq]

lemma legIn_eq (N i : ℕ) (φ g : ℝ) : legIn N i φ g = onW N i (lMat φ g) := by
  rw [legIn, onW_mul, onW_mul, lMat]

/-! ## Commuting -/

lemma swap_mul {a b c : Op N} (h : a * b = b * a) : a * (b * c) = b * (a * c) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma prodOp_comm (A B : Fin N → M2) (h : ∀ k, A k * B k = B k * A k) :
    prodOp A * prodOp B = prodOp B * prodOp A := by
  rw [prodOp_mul, prodOp_mul]
  congr 1
  funext k
  exact h k

lemma pauliRot_comm (s : PauliIndex N) (θ : ℝ) (A : Fin N → M2) (h : ∀ k, s k ≠ 0 → A k = 1) :
    pauliRot s θ * prodOp A = prodOp A * pauliRot s θ := by
  have hP : Commute (pauliString s) (prodOp A) := by
    show pauliString s * prodOp A = prodOp A * pauliString s
    rw [pauliString_eq]
    refine prodOp_comm _ _ fun k => ?_
    by_cases hk : s k = 0
    · rw [hk, pauliMat_zero, Matrix.one_mul, Matrix.mul_one]
    · rw [h k hk, Matrix.one_mul, Matrix.mul_one]
  rw [pauliRot_closedForm]
  exact (((Commute.one_left _).smul_left _).sub_left (hP.smul_left _)).eq

lemma rzzW_comm (i : ℕ) (θ : ℝ) (A : Fin N → M2)
    (h : ∀ k : Fin N, ((k : ℕ) = i ∨ (k : ℕ) = i + 1) → A k = 1) :
    rzzW N i θ * prodOp A = prodOp A * rzzW N i θ := by
  unfold rzzW
  split_ifs with hi
  · refine pauliRot_comm _ _ _ fun k hk => h k ?_
    rw [str2_apply] at hk
    by_cases h1 : k = ⟨i + 1, hi⟩
    · exact Or.inr (by rw [h1])
    · by_cases h2 : k = ⟨i, by omega⟩
      · exact Or.inl (by rw [h2])
      · rw [ite_eq_right h1, ite_eq_right h2] at hk
        exact absurd rfl hk
  · rw [Matrix.one_mul, Matrix.mul_one]

lemma zz_letters (i : ℕ) (hi : i + 1 < N) (k : Fin N) :
    str2 (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ 3 3 k = 0 ∨ str2 (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ 3 3 k = 3 := by
  rw [str2_apply]
  split_ifs <;> simp

lemma rzzW_comm_rzzW (i j : ℕ) (θ θ' : ℝ) :
    rzzW N i θ * rzzW N j θ' = rzzW N j θ' * rzzW N i θ := by
  unfold rzzW
  split_ifs with hi hj
  · have hP : Commute (pauliString (str2 (⟨i, by omega⟩ : Fin N) ⟨i + 1, hi⟩ 3 3))
        (pauliString (str2 (⟨j, by omega⟩ : Fin N) ⟨j + 1, hj⟩ 3 3)) := by
      show _ * _ = _ * _
      rw [pauliString_eq, pauliString_eq]
      refine prodOp_comm _ _ fun k => ?_
      rcases zz_letters i hi k with h1 | h1 <;> rcases zz_letters j hj k with h2 | h2 <;>
        rw [h1, h2] <;> simp [pauliMat_zero]
    rw [pauliRot_closedForm, pauliRot_closedForm]
    have h1 := ((Commute.one_right _).smul_right ((Real.cos (θ' / 2) : ℂ))).sub_right
      (hP.smul_right (Complex.I * Real.sin (θ' / 2)))
    exact (((Commute.one_left _).smul_left _).sub_left (h1.smul_left _)).eq
  · rw [Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.one_mul, Matrix.mul_one]
  · rfl

/-! ## The layers -/

/-- `S` on the wires `< J`. -/
def sPart (N J : ℕ) : Op N :=
  prodOp fun k : Fin N => if (k : ℕ) < J then sMat else 1

/-- `L` on the wires `≤ J`. -/
def lPart (N J : ℕ) (φ g : ℝ) : Op N :=
  prodOp fun k : Fin N => if (k : ℕ) ≤ J then lMat φ g else 1

/-- `R_zz^{(J−1,J)}(θ) ⋯ R_zz^{(0,1)}(θ)`. -/
def zzRev (N J : ℕ) (θ : ℝ) : Op N :=
  ((List.range J).reverse.map fun j => rzzW N j θ).prod

lemma zzRev_succ (N J : ℕ) (θ : ℝ) : zzRev N (J + 1) θ = rzzW N J θ * zzRev N J θ := by
  rw [zzRev, zzRev, List.range_succ, List.reverse_append, List.map_append, List.prod_append]
  simp

lemma zzRev_comm (N J : ℕ) (θ : ℝ) (A : Fin N → M2)
    (h : ∀ k : Fin N, (k : ℕ) ≤ J → A k = 1) : prodOp A * zzRev N J θ = zzRev N J θ * prodOp A := by
  refine (Commute.list_prod_right _ _ fun b hb => ?_).eq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  have hj' : j < J := List.mem_range.1 (List.mem_reverse.1 hj)
  exact (rzzW_comm j θ A fun k hk => h k (by omega)).symm

lemma zz_fwd_rev (N J : ℕ) (θ : ℝ) :
    ((List.range J).map fun j => rzzW N j θ).prod = zzRev N J θ := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, zzRev_succ]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    have hc : Commute (zzRev N J θ) (rzzW N J θ) := by
      unfold zzRev
      exact Commute.list_prod_left _ _ fun b hb => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact rzzW_comm_rzzW j J θ θ
    exact hc.eq

/-! ## The left side: one Trotter step -/

lemma conj_list_prod {X : Type*} (S T : Op N) (hTS : T * S = 1) (hST : S * T = 1) (G : X → Op N)
    (l : List X) : (l.map fun x => S * G x * T).prod = S * (l.map G).prod * T := by
  induction l with
  | nil => simp [hST]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    calc S * G x * T * (S * (l.map G).prod * T)
        = S * G x * (T * S) * (l.map G).prod * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma sAll_mul_tAll :
    (prodOp fun _ : Fin N => sMat) * (prodOp fun _ : Fin N => ryMat (-(Real.pi / 2))) = 1 := by
  rw [prodOp_mul, ← prodOp_one]
  congr 1
  funext k
  rw [ryMat_add, add_neg_cancel, ryMat_zero]

lemma tAll_mul_sAll :
    (prodOp fun _ : Fin N => ryMat (-(Real.pi / 2))) * (prodOp fun _ : Fin N => sMat) = 1 := by
  rw [prodOp_mul, ← prodOp_one]
  congr 1
  funext k
  rw [ryMat_add, neg_add_cancel, ryMat_zero]

lemma xx_factor (θ : ℝ) (j : Fin N) :
    (if h : (j : ℕ) + 1 < N then pauliRot (str2 j ⟨(j : ℕ) + 1, h⟩ 1 1) θ else 1) =
      (prodOp fun _ : Fin N => sMat) * rzzW N j θ * prodOp fun _ : Fin N => ryMat (-(Real.pi / 2)) := by
  unfold rzzW
  split_ifs with h
  · have hc := prodOp_conj_pauliRot (fun _ : Fin N => ryMat (-(Real.pi / 2)))
      (fun _ => ryMat_conjTranspose_mul _) (str2 j ⟨(j : ℕ) + 1, h⟩ 1 1)
      (str2 j ⟨(j : ℕ) + 1, h⟩ 3 3) (fun k => ?_) θ
    · rw [← hc, prodOp_conjTranspose, ryMat_conjTranspose, neg_neg]
    · rw [str2_apply, str2_apply]
      split_ifs
      · exact keyX
      · exact keyX
      · rw [pauliMat_zero, Matrix.mul_one, ryMat_conjTranspose_mul]
  · rw [Matrix.mul_one, sAll_mul_tAll]

lemma prod_onWire (A : M2) (l : List (Fin N)) (hl : l.Nodup) :
    (l.map fun k => onWire k A).prod = prodOp fun k => if k ∈ l then A else 1 := by
  induction l with
  | nil => simp [prodOp_one]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.1 hl).2, onWire_eq_prodOp, prodOp_mul]
    congr 1
    funext k
    by_cases hk : k = a
    · subst hk
      simp [(List.nodup_cons.1 hl).1]
    · simp [hk]

/-- **One Trotter step** is `(⊗S) (∏_j R_zz^{(j,j+1)}) (⊗L)`. -/
lemma trotterStep_eq (w μ t : ℝ) (M : ℕ) (hN : 1 ≤ N) :
    trotterStep N w μ t M =
      (prodOp fun _ : Fin N => sMat) * zzRev N (N - 1) (-2 * phiM w t M) *
        prodOp fun _ : Fin N => lMat (phiM w t M) (gMu w μ) := by
  have hx : xxLayer N (-2 * phiM w t M) = (prodOp fun _ : Fin N => sMat) *
      zzRev N (N - 1) (-2 * phiM w t M) * prodOp fun _ : Fin N => ryMat (-(Real.pi / 2)) := by
    rw [xxLayer]
    simp only [xx_factor]
    have hfin : (List.finRange N).map (fun j : Fin N => rzzW N j (-2 * phiM w t M)) =
        (List.range N).map (fun j => rzzW N j (-2 * phiM w t M)) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp
    rw [conj_list_prod _ _ tAll_mul_sAll sAll_mul_tAll (fun j : Fin N => rzzW N j (-2 * phiM w t M)),
      hfin]
    congr 2
    rw [← zz_fwd_rev, show N = (N - 1) + 1 by omega, List.range_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [Nat.add_sub_cancel]
    unfold rzzW
    rw [dite_eq_right (by omega), Matrix.mul_one]
  have hz : zLayer N (-2 * gMu w μ * phiM w t M) =
      prodOp fun _ : Fin N => rzMat (-2 * gMu w μ * phiM w t M) := by
    rw [zLayer]
    simp only [fun k : Fin N => (oneQubitRotations N k (-2 * gMu w μ * phiM w t M)).2.2]
    rw [prod_onWire _ _ (List.nodup_finRange N)]
    congr 1
    funext k
    simp
  rw [trotterStep, hx, hz, Matrix.mul_assoc _ (prodOp _), prodOp_mul]
  congr 2
  funext k
  rw [lMat_eq, mul_assoc (-2 : ℝ)]

/-! ## The right side: the panels -/

lemma vprod_succ (N J : ℕ) (φ g : ℝ) (hJ : 1 ≤ J) :
    ((List.range J).reverse.map fun i => vGate N (i + 2) φ g).prod =
      vGate N (J + 1) φ g * ((List.range (J - 1)).reverse.map fun i => vGate N (i + 2) φ g).prod := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hJ
  rw [Nat.add_comm 1 J, List.range_succ, List.reverse_append, Nat.add_sub_cancel]
  simp

/-- **`V^{(J)} ⋯ V^{(2)} W^{(1)}`** is `S` on the wires `< J`, `R_zz^{(J−1,J)} ⋯ R_zz^{(0,1)}` and `L` on the wires
`≤ J`. -/
lemma panels (φ g : ℝ) (J : ℕ) (hJ1 : 1 ≤ J) (hJN : J + 1 < N) :
    ((List.range (J - 1)).reverse.map fun i => vGate N (i + 2) φ g).prod * wGate N φ g =
      sPart N J * zzRev N J (-2 * φ) * lPart N J φ g := by
  induction J, hJ1 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Matrix.one_mul]
    rw [wGate, legOut_eq, legIn_eq, legIn_eq, show zzRev N 1 (-2 * φ) = rzzW N 0 (-2 * φ) by
      simp [zzRev], Matrix.mul_assoc _ (onW N 0 _), onW_eq, onW_eq, onW_eq, prodOp_mul, sPart, lPart]
    congr 2
    · funext k
      simp
    · funext k
      by_cases h0 : (k : ℕ) = 0
      · simp [h0]
      · by_cases h1 : (k : ℕ) = 1
        · simp [h1]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), Matrix.one_mul]
  | succ J hJ ih =>
    rw [Nat.add_sub_cancel, vprod_succ N J φ g hJ, Matrix.mul_assoc, ih (by omega), vGate, Nat.add_sub_cancel,
      legOut_eq, legIn_eq]
    -- the factors
    have hbP : onW N (J + 1) (lMat φ g) * sPart N J = sPart N J * onW N (J + 1) (lMat φ g) := by
      rw [onW_eq, sPart]
      refine prodOp_comm _ _ fun k => ?_
      by_cases hk : (k : ℕ) = J + 1
      · rw [ite_eq_right (show ¬ (k : ℕ) < J by omega), Matrix.one_mul, Matrix.mul_one]
      · rw [ite_eq_right hk, Matrix.one_mul, Matrix.mul_one]
    have hbZ : onW N (J + 1) (lMat φ g) * zzRev N J (-2 * φ) =
        zzRev N J (-2 * φ) * onW N (J + 1) (lMat φ g) := by
      rw [onW_eq]
      exact zzRev_comm N J _ _ fun k hk => ite_eq_right (by omega)
    have hbL : onW N (J + 1) (lMat φ g) * lPart N J φ g = lPart N (J + 1) φ g := by
      rw [onW_eq, lPart, lPart, prodOp_mul]
      congr 1
      funext k
      by_cases hk : (k : ℕ) = J + 1
      · rw [ite_eq_left hk, ite_eq_right (show ¬ (k : ℕ) ≤ J by omega),
          ite_eq_left (show (k : ℕ) ≤ J + 1 by omega), Matrix.mul_one]
      · rw [ite_eq_right hk, Matrix.one_mul]
        by_cases hk' : (k : ℕ) ≤ J
        · rw [ite_eq_left hk', ite_eq_left (show (k : ℕ) ≤ J + 1 by omega)]
        · rw [ite_eq_right hk', ite_eq_right (show ¬ (k : ℕ) ≤ J + 1 by omega)]
    have hzP : rzzW N J (-2 * φ) * sPart N J = sPart N J * rzzW N J (-2 * φ) :=
      rzzW_comm J _ _ fun k hk => ite_eq_right (by omega)
    have haP : onW N J sMat * sPart N J = sPart N (J + 1) := by
      rw [onW_eq, sPart, sPart, prodOp_mul]
      congr 1
      funext k
      by_cases hk : (k : ℕ) = J
      · rw [ite_eq_left hk, ite_eq_right (show ¬ (k : ℕ) < J by omega),
          ite_eq_left (show (k : ℕ) < J + 1 by omega), Matrix.mul_one]
      · rw [ite_eq_right hk, Matrix.one_mul]
        by_cases hk' : (k : ℕ) < J
        · rw [ite_eq_left hk', ite_eq_left (show (k : ℕ) < J + 1 by omega)]
        · rw [ite_eq_right hk', ite_eq_right (show ¬ (k : ℕ) < J + 1 by omega)]
    simp only [Matrix.mul_assoc]
    rw [swap_mul hbP, swap_mul hbZ, hbL, swap_mul hzP, ← Matrix.mul_assoc (onW N J sMat), haP,
      zzRev_succ]
    simp only [Matrix.mul_assoc]

/-! ## The claim -/

/-- **Eq. (S32)**, `N = 2`. -/
lemma decomp_two (φ g : ℝ) :
    (prodOp fun _ : Fin 2 => sMat) * zzRev 2 (2 - 1) (-2 * φ) * (prodOp fun _ : Fin 2 => lMat φ g) =
      legOut 2 0 * legOut 2 1 * rzzW 2 0 (-2 * φ) * legIn 2 0 φ g * legIn 2 1 φ g := by
    rw [legOut_eq, legOut_eq, legIn_eq, legIn_eq]
    rw [show zzRev 2 (2 - 1) (-2 * φ) = rzzW 2 0 (-2 * φ) by simp [zzRev]]
    have hS : onW 2 0 sMat * onW 2 1 sMat = prodOp fun _ : Fin 2 => sMat := by
      rw [onW_eq, onW_eq, prodOp_mul]
      congr 1
      funext k
      fin_cases k <;> simp
    have hL : onW 2 0 (lMat φ g) * onW 2 1 (lMat φ g) = prodOp fun _ : Fin 2 => lMat φ g := by
      rw [onW_eq, onW_eq, prodOp_mul]
      congr 1
      funext k
      fin_cases k <;> simp
    rw [← hS, ← hL]
    simp only [Matrix.mul_assoc]

/-- **Eq. (S33)**, `N ≥ 3`. -/
lemma decomp_ge3 (N : ℕ) (hN : 3 ≤ N) (φ g : ℝ) :
    (prodOp fun _ : Fin N => sMat) * zzRev N (N - 1) (-2 * φ) * (prodOp fun _ : Fin N => lMat φ g) =
      wtGate N φ g * vChain N φ g * wGate N φ g := by
    have hJ := panels (N := N) φ g (N - 2) (by omega) (by omega)
    rw [show N - 2 - 1 = N - 3 by omega] at hJ
    rw [Matrix.mul_assoc (wtGate N φ g), vChain, hJ, wtGate, legOut_eq, legOut_eq, legIn_eq]
    have hbP : onW N (N - 1) (lMat φ g) * sPart N (N - 2) =
        sPart N (N - 2) * onW N (N - 1) (lMat φ g) := by
      rw [onW_eq, sPart]
      refine prodOp_comm _ _ fun k => ?_
      by_cases hk : (k : ℕ) = N - 1
      · rw [ite_eq_right (show ¬ (k : ℕ) < N - 2 by omega), Matrix.one_mul, Matrix.mul_one]
      · rw [ite_eq_right hk, Matrix.one_mul, Matrix.mul_one]
    have hbZ : onW N (N - 1) (lMat φ g) * zzRev N (N - 2) (-2 * φ) =
        zzRev N (N - 2) (-2 * φ) * onW N (N - 1) (lMat φ g) := by
      rw [onW_eq]
      exact zzRev_comm N (N - 2) _ _ fun k hk => ite_eq_right (by omega)
    have hbL : onW N (N - 1) (lMat φ g) * lPart N (N - 2) φ g = prodOp fun _ : Fin N => lMat φ g := by
      rw [onW_eq, lPart, prodOp_mul]
      congr 1
      funext k
      by_cases hk : (k : ℕ) = N - 1
      · rw [ite_eq_left hk, ite_eq_right (show ¬ (k : ℕ) ≤ N - 2 by omega), Matrix.mul_one]
      · rw [ite_eq_right hk, ite_eq_left (show (k : ℕ) ≤ N - 2 by omega), Matrix.one_mul]
    have hzP : rzzW N (N - 2) (-2 * φ) * sPart N (N - 2) = sPart N (N - 2) * rzzW N (N - 2) (-2 * φ) :=
      rzzW_comm (N - 2) _ _ fun k hk => ite_eq_right (by omega)
    have haP : onW N (N - 2) sMat * (onW N (N - 1) sMat * sPart N (N - 2)) =
        prodOp fun _ : Fin N => sMat := by
      rw [onW_eq, onW_eq, sPart, prodOp_mul, prodOp_mul]
      congr 1
      funext k
      by_cases hk : (k : ℕ) = N - 2
      · rw [ite_eq_left hk, ite_eq_right (show ¬ (k : ℕ) = N - 1 by omega),
          ite_eq_right (show ¬ (k : ℕ) < N - 2 by omega), Matrix.one_mul, Matrix.mul_one]
      · rw [ite_eq_right hk, Matrix.one_mul]
        by_cases hk' : (k : ℕ) = N - 1
        · rw [ite_eq_left hk', ite_eq_right (show ¬ (k : ℕ) < N - 2 by omega), Matrix.mul_one]
        · rw [ite_eq_right hk', ite_eq_left (show (k : ℕ) < N - 2 by omega), Matrix.one_mul]
    have hzz : zzRev N (N - 1) (-2 * φ) = rzzW N (N - 2) (-2 * φ) * zzRev N (N - 2) (-2 * φ) := by
      rw [show N - 1 = (N - 2) + 1 by omega, zzRev_succ]
    simp only [Matrix.mul_assoc]
    rw [swap_mul hbP, swap_mul hbZ, hbL, swap_mul hzP, ← Matrix.mul_assoc (onW N (N - 1) sMat),
      ← Matrix.mul_assoc (onW N (N - 2) sMat), haP, hzz]
    simp only [Matrix.mul_assoc]

/-- **The claim `Decomposition`** (Eqs. (S32)–(S36)). -/
theorem decomposition : Decomposition := by
  intro w μ t M
  refine ⟨?_, fun N hN => ?_⟩
  · rw [trotterStep_eq w μ t M (by norm_num)]
    exact decomp_two _ _
  · rw [trotterStep_eq w μ t M (by omega)]
    exact decomp_ge3 N hN _ _

end

end QCertBench.KITAEVCHAIN
