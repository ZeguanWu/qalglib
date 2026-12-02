import QCertBench.HUBBARDEND.Rot

/-!
# HUBBARDEND: the gate of each panel (proof of Eq. (S57), part 1)

Each panel's gate is its on-site factors and its two hopping factors (the content of "after some algebra,
Eq. (S54) is rearranged", SM p. 9):
* `V_g^{(j)} = [R_zz^{(2j−1,2j)} R_z^{(2j−1)} R_z^{(2j)}](g_Uφ_M) · hop(2j) · hop(2j − 1)` (`vGate_eq`);
* `W_g^{(N−1)}` is the same with the on-site factors of both sites `N − 1`, `N` (`wGate_eq`).

The core (`core`): with (S55)–(S56) (item JORDANWIGNER's `HubbardBasisChange`), both
`R_y^{(2j)}(−α) R_y^{(2j+2)}(−α) · hopPart` and `hop(2j) hop(2j − 1)` are five layers of one-qubit gates around the
four `R_zzz` factors; the layers agree wire by wire, by the Euler decomposition `R_y(α) = R_x(γ)R_z(β)R_x(α)`
(JORDANWIGNER's `ry_euler`) and `R_x(a)R_x(b) = R_x(a + b)`. The on-site `R_z^{(2j)}` is merged into the Euler
leg by the merge below (S56) (JORDANWIGNER's `EulerMerges`). Within the first hopping factor, `R_xzx` and
`R_yzy` are applied in the other order; they commute (`xzx_comm_yzy`).
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.EXACTUNIV QCertBench.JORDANWIGNER
  QCertBench.KITAEVMBQC QCertBench.HUBBARDMBQC
open QCertBench.KITAEVCHAIN (onW rzzW onW_eq onW_mul prodOp_comm sMat_eq rzzW_comm swap_mul)

noncomputable section

local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable {n : ℕ}

/-! ## One-qubit identities -/

/-- The Euler decomposition below (S56): `R_x(γ) R_z(β) R_x(α) = R_y(α)` (`= R_y(−π/2)`). -/
lemma eul_ry : rxMat γE * (rzMat βE * rxMat αE) = ryMat αE := by
  rw [← Matrix.mul_assoc]
  exact ry_euler.symm

/-- `R_x(−α) R_z(−β) R_x(−γ) = R_y(−α)` (`= R_y(π/2)`). -/
lemma eul_ryp : rxMat (-αE) * rzMat (-βE) * rxMat (-γE) = ryMat (-αE) := by
  rw [sMat_eq]
  show ryMat (Real.pi / 2) = ryMat (-αE)
  rw [αE, neg_neg]

/-- Between the two `R_zzz^{(2j,2j+1,2j+2)}` factors: `R_x(γ) R_z(β) R_x(λ + α) = R_y(α) R_x(α)` (closing `R_yzy`,
opening `R_xzx`). -/
lemma eul_L2 : rxMat γE * (rzMat βE * rxMat (lamE + αE)) = ryMat αE * rxMat αE := by
  rw [← eul_ry, lamE, ← rxMat_add]
  simp only [Matrix.mul_assoc]

/-- Between the two `R_zzz^{(2j−1,2j,2j+1)}` factors: `R_x(−λ − α) R_z(−β) R_x(−γ) = R_x(−α) R_y(−α)` (closing
`R_xzx`, opening `R_yzy`). -/
lemma eul_L4 : rxMat (-lamE - αE) * (rzMat (-βE) * rxMat (-γE)) = rxMat (-αE) * ryMat (-αE) := by
  rw [← eul_ryp, lamE, show -αE - αE = -αE + -αE by ring, ← rxMat_add]
  simp only [Matrix.mul_assoc]

/-- The merge below (S56): `R_x(−α) R_z(−β) R_x(−θ − γ) = R_z(θ) R_y(−α)`. -/
lemma eul_site (θ : ℝ) : rxMat (-αE) * rzMat (-βE) * rxMat (-θ - γE) = rzMat θ * ryMat (-αE) := by
  have hm := eulerMerges
  unfold EulerMerges at hm
  dsimp only at hm
  rw [← eul_ryp, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact (hm θ).2.symm

lemma eulW_site (i : ℕ) (θ : ℝ) :
    eulW n i (-θ - γE) (-βE) (-αE) = onW n i (rzMat θ) * onW n i (ryMat (-αE)) := by
  rw [eulW, onW_mul, onW_mul, eul_site, onW_mul]

lemma eulW_out (i : ℕ) : eulW n i (-γE) (-βE) (-αE) = onW n i (ryMat (-αE)) := by
  rw [eulW, onW_mul, onW_mul, eul_ryp]

/-! ## The hopping factors, (S55)–(S56) -/

/-- (S55) on the wires `k, k + 1, k + 2`. -/
lemma xzx_eq (k : ℕ) (hk : k + 2 < n) (θ : ℝ) :
    pauliRot (str3 (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ 1 3 1) θ =
      onW n k (ryMat (-αE)) * onW n (k + 2) (ryMat (-αE)) * rzzzW n k θ * onW n k (ryMat αE) *
        onW n (k + 2) (ryMat αE) := by
  have h := (hubbardBasisChange n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ (by simp) (by simp)
    (by simp) θ).1
  rw [h, rzzzW, dite_eq_left hk]
  simp only [onW, dite_eq_left (show k < n by omega), dite_eq_left hk]
  rfl

/-- (S56) on the wires `k, k + 1, k + 2`. -/
lemma yzy_eq (k : ℕ) (hk : k + 2 < n) (θ : ℝ) :
    pauliRot (str3 (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ 2 3 2) θ =
      onW n k (rxMat αE) * onW n (k + 2) (rxMat αE) * rzzzW n k θ * onW n k (rxMat (-αE)) *
        onW n (k + 2) (rxMat (-αE)) := by
  have h := (hubbardBasisChange n ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩ (by simp) (by simp)
    (by simp) θ).2
  rw [h, rzzzW, dite_eq_left hk]
  simp only [onW, dite_eq_left (show k < n by omega), dite_eq_left hk]
  rfl

/-! ## The core identity -/

lemma lay_congr {A B : ℕ → M2} (h : ∀ k, A k = B k) : lay n A = lay n B := by
  rw [funext h]

/-- **The core of a panel**: `R_y^{(i+1)}(−α) R_y^{(i+3)}(−α) · hopPart = hop(i + 1) · hop(i)` on the wires
`i, …, i + 3`. -/
lemma core (i : ℕ) (hi : i + 3 < n) (φ : ℝ) :
    onW n (i + 1) (ryMat (-αE)) * onW n (i + 3) (ryMat (-αE)) * hopPart n i φ =
      hopW n (i + 1) φ * hopW n i φ := by
  have h1 : i + 1 + 2 < n := by omega
  have h0 : i + 2 < n := by omega
  rw [hopW, dite_eq_left h1, hopW, dite_eq_left h0,
    (xzx_comm_yzy (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩ ⟨i + 2, h0⟩ (by simp) (by simp) (by simp)
      φ φ).eq,
    xzx_eq (i + 1) h1, yzy_eq (i + 1) h1, xzx_eq i h0, yzy_eq i h0]
  unfold hopPart eulW
  simp only [onW_lay, Matrix.mul_assoc, lay_mul_assoc, lay_mul]
  refine congrArg₂ (· * ·) (lay_congr fun k => ?_) (congrArg₂ (· * ·) rfl
    (congrArg₂ (· * ·) (lay_congr fun k => ?_) (congrArg₂ (· * ·) rfl
    (congrArg₂ (· * ·) (lay_congr fun k => ?_) (congrArg₂ (· * ·) rfl
    (congrArg₂ (· * ·) (lay_congr fun k => ?_) (congrArg₂ (· * ·) rfl (lay_congr fun k => ?_))))))))
  all_goals
    rcases (show k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2 ∧ k ≠ i + 3) by omega) with
      rfl | rfl | rfl | rfl | ⟨k0, k1, k2, k3⟩
    all_goals simp (disch := omega) only [ite_eq_right, Matrix.one_mul, Matrix.mul_one]
  all_goals first
    | exact eul_L2
    | exact eul_L4
    | exact eul_ry

/-! ## The panels -/

lemma onW_comm_onW {i i' : ℕ} (h : i ≠ i') (A B : M2) :
    onW n i A * onW n i' B = onW n i' B * onW n i A := by
  rw [onW_eq, onW_eq]
  refine prodOp_comm _ _ fun k => ?_
  by_cases h1 : (k : ℕ) = i
  · rw [ite_eq_left h1, ite_eq_right (by omega), Matrix.mul_one, Matrix.one_mul]
  · rw [ite_eq_right h1, Matrix.one_mul, Matrix.mul_one]

lemma onW_comm_rzzW {i i' : ℕ} (h1 : i ≠ i') (h2 : i ≠ i' + 1) (A : M2) (θ : ℝ) :
    onW n i A * rzzW n i' θ = rzzW n i' θ * onW n i A := by
  rw [onW_eq]
  exact (rzzW_comm i' θ _ fun k hk => ite_eq_right (by omega)).symm

/-- The on-site factor of site `j + 1` (wires `2j`, `2j + 1`) as gates on wires. -/
lemma siteW_eq (j : ℕ) (hj : 2 * j + 1 < n) (θ : ℝ) :
    siteW n (j + 1) θ =
      rzzW n (2 * j) θ * onW n (2 * j) (rzMat θ) * onW n (2 * j + 1) (rzMat θ) := by
  have h : 2 * (j + 1) - 1 < n ∧ 1 ≤ j + 1 := ⟨by omega, by omega⟩
  rw [siteW, dite_eq_left h, rzzW, dite_eq_left hj, onW, dite_eq_left (show 2 * j < n by omega), onW, dite_eq_left hj,
    ← (oneQubitRotations n _ θ).2.2, ← (oneQubitRotations n _ θ).2.2,
    show (⟨2 * (j + 1) - 2, by omega⟩ : Fin n) = ⟨2 * j, by omega⟩ from Fin.ext (by simp only; omega),
    show (⟨2 * (j + 1) - 1, h.1⟩ : Fin n) = ⟨2 * j + 1, hj⟩ from Fin.ext (by simp only; omega)]

/-- **Panel `V_g^{(j+1)}`** (S58) on the wires `2j, …, 2j + 3`: its on-site factor and its two hopping factors. -/
lemma vGate_eq (j : ℕ) (hj : 2 * j + 3 < n) (φ g : ℝ) :
    vGate n (2 * j) φ g = siteW n (j + 1) (g * φ) * (hopW n (2 * j + 1) φ * hopW n (2 * j) φ) := by
  rw [← core (2 * j) hj φ, siteW_eq j (by omega), vGate, eulW_site, eulW_out]
  simp only [Matrix.mul_assoc]

/-- **Panel `W_g^{(j+1)}`** (S59) on the wires `2j, …, 2j + 3`: the on-site factors of its two sites and its two
hopping factors. -/
lemma wGate_eq (j : ℕ) (hj : 2 * j + 3 < n) (φ g : ℝ) :
    wGate n (2 * j) φ g =
      siteW n (j + 1) (g * φ) * siteW n (j + 2) (g * φ) * (hopW n (2 * j + 1) φ * hopW n (2 * j) φ) := by
  have hs2 : siteW n (j + 2) (g * φ) = rzzW n (2 * j + 2) (g * φ) * onW n (2 * j + 2) (rzMat (g * φ)) *
      onW n (2 * j + 3) (rzMat (g * φ)) := by
    have h := siteW_eq (n := n) (j + 1) (by omega) (g * φ)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at h
    exact h
  rw [← core (2 * j) hj φ, siteW_eq j (by omega), hs2, wGate, eulW_site, eulW_site]
  simp only [Matrix.mul_assoc]
  rw [swap_mul (onW_comm_rzzW (i := 2 * j + 1) (i' := 2 * j + 2) (by omega) (by omega) _ _),
    swap_mul (onW_comm_onW (i := 2 * j + 1) (i' := 2 * j + 2) (by omega) _ _),
    swap_mul (onW_comm_onW (i := 2 * j + 1) (i' := 2 * j + 3) (by omega) _ _)]

end

end QCertBench.HUBBARDEND
