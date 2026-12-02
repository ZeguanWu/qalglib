import QCertBench.HUBBARDEND.PanelGate

/-!
# HUBBARDEND: Eq. (S57) for every `N` (proof of the claim `TrotterStep`)

By `vGate_eq`, `V_g^{(J)} ⋯ V_g^{(1)} = (site_1 ⋯ site_J) · (hop(2J − 1) ⋯ hop(0))` by induction over the panels
(`pProd_eq`): each new panel's hopping factors act on wires `≥ 2J`, so they commute with the earlier on-site
factors (wires `< 2J`), and on-site factors commute with each other. `W_g^{(N−1)}` (`wGate_eq`) completes both
products, which gives Eq. (6) (`hubbardStep`): all on-site factors after the hopping factors `k = 1, …, 2N − 2`
in time order.
-/

namespace QCertBench.HUBBARDEND

open Matrix QCertBench.CIRCUIT QCertBench.KITAEVMBQC QCertBench.HUBBARDMBQC

noncomputable section

/-- The on-site factors of the sites `1, …, J`, in list order. -/
def sProd (N J : ℕ) (θ : ℝ) : Op (2 * N) :=
  ((List.range J).map fun j => siteW (2 * N) (j + 1) θ).prod

/-- The hopping factors `hop(2J − 1) ⋯ hop(0)` (`hop(0)`, the paper's `k = 1`, acts first). -/
def hProd (N J : ℕ) (φ : ℝ) : Op (2 * N) :=
  ((List.range (2 * J)).reverse.map fun k => hopW (2 * N) k φ).prod

/-- The panels `V_g^{(J)} ⋯ V_g^{(1)}` (`V_g^{(1)}` acts first). -/
def pProd (N J : ℕ) (φ g : ℝ) : Op (2 * N) :=
  ((List.range J).reverse.map fun i => HUBBARDMBQC.vGate (2 * N) (2 * i) φ g).prod

lemma sProd_succ (N J : ℕ) (θ : ℝ) :
    sProd N (J + 1) θ = sProd N J θ * siteW (2 * N) (J + 1) θ := by
  simp [sProd, List.range_succ]

lemma hProd_succ (N J : ℕ) (φ : ℝ) :
    hProd N (J + 1) φ = hopW (2 * N) (2 * J + 1) φ * hopW (2 * N) (2 * J) φ * hProd N J φ := by
  rw [hProd, hProd, show 2 * (J + 1) = 2 * J + 1 + 1 by ring, List.range_succ, List.range_succ]
  simp [Matrix.mul_assoc]

lemma pProd_succ (N J : ℕ) (φ g : ℝ) :
    pProd N (J + 1) φ g = HUBBARDMBQC.vGate (2 * N) (2 * J) φ g * pProd N J φ g := by
  simp [pProd, List.range_succ]

lemma sProd_comm_hop (N J k : ℕ) (hk : 2 * J ≤ k) (θ φ : ℝ) :
    Commute (sProd N J θ) (hopW (2 * N) k φ) := by
  refine Commute.list_prod_left _ _ fun b hb => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  exact siteW_comm_hopW _ _ _ (by have := List.mem_range.1 hj; omega) θ φ

lemma sProd_comm_site (N J j : ℕ) (θ θ' : ℝ) : Commute (sProd N J θ) (siteW (2 * N) j θ') :=
  Commute.list_prod_left _ _ fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact siteW_comm_siteW _ _ _ _ _

lemma rearr {n : ℕ} {A B S H : Op n} (c1 : Commute B S) (c2 : Commute A S) :
    A * B * (S * H) = S * A * (B * H) := by
  rw [Matrix.mul_assoc A B, ← Matrix.mul_assoc B S H, c1.eq, Matrix.mul_assoc S B H,
    ← Matrix.mul_assoc A S, c2.eq]

/-- **The panels `V_g^{(J)} ⋯ V_g^{(1)}`** are the on-site factors of the sites `1, …, J` after the hopping factors
`k = 0, …, 2J − 1` (wires counted from 0). -/
lemma pProd_eq (N J : ℕ) (hJ : J + 2 ≤ N) (φ g : ℝ) :
    pProd N J φ g = sProd N J (g * φ) * hProd N J φ := by
  induction J with
  | zero => simp [pProd, sProd, hProd]
  | succ J ih =>
    rw [pProd_succ, ih (by omega), vGate_eq J (by omega), sProd_succ, hProd_succ,
      rearr (((sProd_comm_hop N J _ (by omega) _ _).mul_right
        (sProd_comm_hop N J _ (by omega) _ _)).symm) (sProd_comm_site N J _ _ _).symm]

/-- **The right side of (S57)** is the on-site factors of all sites after all hopping factors. -/
lemma chain_eq (N : ℕ) (hN : 2 ≤ N) (φ g : ℝ) :
    HUBBARDMBQC.wGate (2 * N) (2 * N - 4) φ g * vProd N φ g = sProd N N (g * φ) * hProd N (N - 1) φ := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hW := wGate_eq (n := 2 * (M + 2)) M (by omega) φ g
  have hP := pProd_eq (M + 2) M (by omega) φ g
  have hS : sProd (M + 2) (M + 2) (g * φ) = sProd (M + 2) M (g * φ) *
      siteW (2 * (M + 2)) (M + 1) (g * φ) * siteW (2 * (M + 2)) (M + 2) (g * φ) := by
    rw [sProd_succ, sProd_succ]
  have hH : hProd (M + 2) (M + 2 - 1) φ = hopW (2 * (M + 2)) (2 * M + 1) φ *
      hopW (2 * (M + 2)) (2 * M) φ * hProd (M + 2) M φ := by
    rw [show M + 2 - 1 = M + 1 by omega, hProd_succ]
  have hv : vProd (M + 2) φ g = pProd (M + 2) M φ g := rfl
  rw [show 2 * (M + 2) - 4 = 2 * M by omega, hv, hW, hP, hS, hH,
    rearr (((sProd_comm_hop (M + 2) M _ (by omega) _ _).mul_right
      (sProd_comm_hop (M + 2) M _ (by omega) _ _)).symm)
      ((sProd_comm_site (M + 2) M _ _ _).mul_right (sProd_comm_site (M + 2) M _ _ _)).symm]
  simp only [Matrix.mul_assoc]

/-- (S57) in one form for every `N ≥ 2`. -/
lemma trotter_eq (N : ℕ) (hN : 2 ≤ N) (w U t : ℝ) (M : ℕ) :
    hubbardStep N w U t M =
      HUBBARDMBQC.wGate (2 * N) (2 * N - 4) (phiM w t M) (gU w U) * vProd N (phiM w t M) (gU w U) := by
  rw [chain_eq N hN, hubbardStep, sProd, hProd, show 2 * (N - 1) = 2 * N - 2 by omega]

/-- **The claim `TrotterStep`** (Eq. (S57)). -/
theorem trotterStep : TrotterStep := by
  intro w U t M
  refine ⟨?_, fun N hN => trotter_eq N (by omega) w U t M⟩
  rw [trotter_eq 2 le_rfl w U t M]
  simp [vProd]

end

end QCertBench.HUBBARDEND
