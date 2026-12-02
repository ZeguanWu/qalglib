import QCertBench.CENTRALPATH.Basic
import QCertBench.CENTRALPATH.Statement

/-!
# CENTRALPATH: the central path (RTV §5.3–5.9, §6.4)

Proofs of `CentralPath` (Theorem II.4 with its uniqueness) and `DualCenter` (§5.9 and the end of
§6.4).

* KKT ⇒ minimizer: the gap of the barrier is `µ ∑ⱼ ψ(uⱼ)` with `ψ(u) = u − 1 − log u ≥ 0` (the
  function of RTV (5.5), shifted), and `ψ(u) = 0` only at `u = 1`, which also gives uniqueness.
* minimizer ⇒ KKT: a first-order condition along every feasible line (`first_order_log`), and for
  the primal barrier the explicit `y = (AAᵀ)⁻¹A(c − µx⁻¹)` in place of RTV's Proposition A.1
  (`ITEM.md`, R7).
* IPC ⇒ minimizer: RTV's compact level set, with the explicit bounds
  `e^{−1−M} ≤ xⱼs⁰ⱼ/µ ≤ 2M + 2` from `ψ ≤ M` (R7).
-/

namespace QCertBench.CENTRALPATH

open Matrix Finset Filter Topology

noncomputable section

variable {m n : ℕ}

/-! ## The function `ψ(u) = u − 1 − log u` -/

theorem psi_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

theorem psi_eq_zero {u : ℝ} (hu : 0 < u) (h : u - 1 - Real.log u = 0) : u = 1 := by
  by_contra hne
  have := Real.log_lt_sub_one_of_pos hu hne
  linarith

theorem log_le_half {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hu)
  rw [Real.log_div hu.ne' two_ne_zero] at h1
  have h2 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos two_pos (by norm_num)
  linarith

/-- `ψ(u) ≤ M` bounds `u` above. -/
theorem le_of_psi_le {u M : ℝ} (hu : 0 < u) (h : u - 1 - Real.log u ≤ M) : u ≤ 2 * M + 2 := by
  linarith [log_le_half hu]

/-- `ψ(u) ≤ M` bounds `u` below, away from `0`. -/
theorem exp_le_of_psi_le {u M : ℝ} (hu : 0 < u) (h : u - 1 - Real.log u ≤ M) :
    Real.exp (-1 - M) ≤ u := by
  rw [← Real.exp_log hu]
  exact Real.exp_le_exp.2 (by linarith)

/-- `∑ⱼ µψ(uⱼ) = 0` with all `uⱼ > 0` forces `u = e`. -/
theorem sum_psi_eq_zero {u : Fin n → ℝ} (hu : EntrywisePos u)
    (h : ∑ j, (u j - 1 - Real.log (u j)) = 0) : ∀ j, u j = 1 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => psi_nonneg (hu j)).1 h
  exact fun j => psi_eq_zero (hu j) (hz j (Finset.mem_univ j))

/-! ## The gaps of the barriers at a `µ`-center -/

variable {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {μ : ℝ}

theorem kkt_x_eq {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ} (h : KKT A b c μ x y s)
    (j : Fin n) : x j = μ / s j := by
  have hj := congrFun h.2.2.2.2 j
  simp only [Pi.mul_apply] at hj
  rw [eq_div_iff (h.2.2.2.1 j).ne', hj]

theorem kkt_s_eq {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ} (h : KKT A b c μ x y s)
    (j : Fin n) : s j = μ / x j := by
  have hj := congrFun h.2.2.2.2 j
  simp only [Pi.mul_apply] at hj
  rw [eq_div_iff (h.2.1 j).ne', mul_comm, hj]

/-- At a `µ`-center `(x, y, s)`, `g̃_µ(x') − g̃_µ(x) = µ ∑ⱼ ψ(x'ⱼ/xⱼ)` on `P⁺`. -/
theorem primal_gap {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ} (h : KKT A b c μ x y s)
    {x' : Fin n → ℝ} (hx' : A *ᵥ x' = b) (hp' : EntrywisePos x') :
    primalBarrier c μ x' - primalBarrier c μ x =
      μ * ∑ j, (x' j / x j - 1 - Real.log (x' j / x j)) := by
  obtain ⟨hx, hxp, hy, hsp, _⟩ := h
  have hlin : c ⬝ᵥ x' - c ⬝ᵥ x = s ⬝ᵥ (x' - x) := by
    rw [← dotProduct_sub, ← hy, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ y),
      ← mulVec_dotProduct, mulVec_sub, hx', hx, sub_self, zero_dotProduct, zero_add]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      s j * (x' - x) j - μ * (Real.log (x' j) - Real.log (x j)) =
        μ * (x' j / x j - 1 - Real.log (x' j / x j)) := by
    intro j _
    have hxj : x j ≠ 0 := (hxp j).ne'
    rw [kkt_s_eq ⟨hx, hxp, hy, hsp, ‹_›⟩ j, Real.log_div (hp' j).ne' hxj, Pi.sub_apply]
    field_simp
  unfold primalBarrier
  have e : c ⬝ᵥ x' - μ * ∑ j, Real.log (x' j) - (c ⬝ᵥ x - μ * ∑ j, Real.log (x j)) =
      ∑ j, (s j * (x' - x) j - μ * (Real.log (x' j) - Real.log (x j))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      show ∑ j, s j * (x' - x) j = s ⬝ᵥ (x' - x) from rfl, ← hlin]
    ring
  rw [e, Finset.sum_congr rfl hterm, Finset.mul_sum]

/-- At a `µ`-center `(x, y, s)`, `k_µ(y', s') − k_µ(y, s) = µ ∑ⱼ ψ(s'ⱼ/sⱼ)` on `D°`. -/
theorem dual_gap {x : Fin n → ℝ} {y : Fin m → ℝ} {s : Fin n → ℝ} (h : KKT A b c μ x y s)
    {y' : Fin m → ℝ} {s' : Fin n → ℝ} (hy' : Aᵀ *ᵥ y' + s' = c) (hp' : EntrywisePos s') :
    dualBarrier b μ y' s' - dualBarrier b μ y s =
      μ * ∑ j, (s' j / s j - 1 - Real.log (s' j / s j)) := by
  have hkkt := h
  obtain ⟨hx, hxp, hy, hsp, _⟩ := h
  have hlin : -(b ⬝ᵥ y') + b ⬝ᵥ y = x ⬝ᵥ (s' - s) := by
    have hAt : Aᵀ *ᵥ (y' - y) = s - s' := by
      rw [mulVec_sub]
      have h1 : Aᵀ *ᵥ y' = c - s' := eq_sub_of_add_eq hy'
      have h2 : Aᵀ *ᵥ y = c - s := eq_sub_of_add_eq hy
      rw [h1, h2]
      abel
    have : b ⬝ᵥ (y' - y) = x ⬝ᵥ (s - s') := by
      rw [← hx, mulVec_dotProduct, hAt]
    rw [dotProduct_sub] at this
    rw [show s' - s = -(s - s') by abel, dotProduct_neg, ← this]
    ring
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      x j * (s' - s) j - μ * (Real.log (s' j) - Real.log (s j)) =
        μ * (s' j / s j - 1 - Real.log (s' j / s j)) := by
    intro j _
    have hsj : s j ≠ 0 := (hsp j).ne'
    rw [kkt_x_eq hkkt j, Real.log_div (hp' j).ne' hsj, Pi.sub_apply]
    field_simp
  unfold dualBarrier
  have e : -(b ⬝ᵥ y') - μ * ∑ j, Real.log (s' j) - (-(b ⬝ᵥ y) - μ * ∑ j, Real.log (s j)) =
      ∑ j, (x j * (s' - s) j - μ * (Real.log (s' j) - Real.log (s j))) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      show ∑ j, x j * (s' - s) j = x ⬝ᵥ (s' - s) from rfl, ← hlin]
    ring
  rw [e, Finset.sum_congr rfl hterm, Finset.mul_sum]

theorem ratio_pos {u v : Fin n → ℝ} (hu : EntrywisePos u) (hv : EntrywisePos v) :
    EntrywisePos fun j => u j / v j := fun j => div_pos (hu j) (hv j)

/-! ## A first-order condition along a line -/

/-- If `t ↦ at − µ ∑ⱼ log(vⱼ + t dⱼ)` is minimal at `t = 0` among the `t` keeping `v + td > 0`, then
`a = µ ∑ⱼ dⱼ/vⱼ`. -/
theorem first_order_log {v d : Fin n → ℝ} (hv : EntrywisePos v) (a μ : ℝ)
    (hmin : ∀ t : ℝ, (∀ j, 0 < v j + t * d j) →
      a * 0 - μ * ∑ j, Real.log (v j + 0 * d j) ≤ a * t - μ * ∑ j, Real.log (v j + t * d j)) :
    a = μ * ∑ j, d j / v j := by
  let f : ℝ → ℝ := fun t => a * t - μ * ∑ j, Real.log (v j + t * d j)
  have hderiv : HasDerivAt f (a * 1 - μ * ∑ j, 1 * d j / (v j + 0 * d j)) 0 := by
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t => Real.log (v j + t * d j)) (1 * d j / (v j + 0 * d j)) 0 := by
      intro j _
      have h1 : HasDerivAt (fun t : ℝ => v j + t * d j) (1 * d j) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (d j)).const_add (v j)
      exact h1.log (by simpa using (hv j).ne')
    exact ((hasDerivAt_id' (0 : ℝ)).const_mul a).sub ((HasDerivAt.fun_sum hj).const_mul μ)
  have hloc : IsLocalMin f 0 := by
    have hev : ∀ j, ∀ᶠ t in 𝓝 (0 : ℝ), 0 < v j + t * d j := fun j => by
      have hc : Continuous (fun t : ℝ => v j + t * d j) := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hv j))
    filter_upwards [Filter.eventually_all.2 hev] with t ht
    exact hmin t ht
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  have e : a * 1 - μ * ∑ j, 1 * d j / (v j + 0 * d j) = a - μ * ∑ j, d j / v j := by simp
  linarith

/-! ## The primal barrier: minimizers and KKT solutions -/

/-- For `v ⊥ N(A)` there is `y` with `Aᵀy = v`, by `y = (AAᵀ)⁻¹Av` (`rank A = m`). -/
theorem exists_transpose_eq (hA : A.rank = m) {v : Fin n → ℝ}
    (hv : ∀ d, A *ᵥ d = 0 → v ⬝ᵥ d = 0) : ∃ y : Fin m → ℝ, Aᵀ *ᵥ y = v := by
  have hone : EntrywisePos (fun _ : Fin n => (1 : ℝ)) := fun _ => one_pos
  let M := nesMatrix A (fun _ => (1 : ℝ))
  let y := M⁻¹ *ᵥ (A *ᵥ v)
  refine ⟨y, ?_⟩
  have hMy : M *ᵥ y = A *ᵥ v := by
    show M *ᵥ (M⁻¹ *ᵥ (A *ᵥ v)) = A *ᵥ v
    rw [mulVec_mulVec, nesMatrix_mul_inv hA hone, one_mulVec]
  have hAAt : A *ᵥ (Aᵀ *ᵥ y) = M *ᵥ y := by
    show A *ᵥ (Aᵀ *ᵥ y) = nesMatrix A (fun _ => (1 : ℝ)) *ᵥ y
    rw [nesMatrix_mulVec]
    congr 1
    funext j
    simp
  let w := v - Aᵀ *ᵥ y
  have hAw : A *ᵥ w = 0 := by
    show A *ᵥ (v - Aᵀ *ᵥ y) = 0
    rw [mulVec_sub, hAAt, hMy, sub_self]
  have h1 : v ⬝ᵥ w = 0 := hv w hAw
  have h2 : (Aᵀ *ᵥ y) ⬝ᵥ w = 0 := by
    rw [dotProduct_comm, ← mulVec_dotProduct, hAw, zero_dotProduct]
  have h3 : w ⬝ᵥ w = 0 := by
    show (v - Aᵀ *ᵥ y) ⬝ᵥ w = 0
    rw [sub_dotProduct, h1, h2, sub_zero]
  have hw : w = 0 := dotProduct_self_eq_zero.1 h3
  exact (sub_eq_zero.1 hw).symm

/-- The minimizers of `g̃_µ` on `P⁺` are exactly the `x`-parts of the KKT solutions (RTV §5.4). -/
theorem primal_min_iff (hA : A.rank = m) (hμ : 0 < μ) (x : Fin n → ℝ) :
    (A *ᵥ x = b ∧ EntrywisePos x ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
        primalBarrier c μ x ≤ primalBarrier c μ x') ↔
    ∃ (y : Fin m → ℝ) (s : Fin n → ℝ), KKT A b c μ x y s := by
  constructor
  · rintro ⟨hx, hxp, hmin⟩
    let v : Fin n → ℝ := fun j => c j - μ / x j
    have hv : ∀ d, A *ᵥ d = 0 → v ⬝ᵥ d = 0 := by
      intro d hd
      have hfo := first_order_log hxp (c ⬝ᵥ d) μ (fun t ht => by
        have hx' : A *ᵥ (x + t • d) = b := by rw [mulVec_add, mulVec_smul, hd, smul_zero, add_zero, hx]
        have hle := hmin (x + t • d) hx' (fun j => by simpa using ht j)
        unfold primalBarrier at hle
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct_add,
          dotProduct_smul] at hle
        simp only [zero_mul, add_zero, mul_zero, sub_eq_add_neg]
        linarith)
      have e : v ⬝ᵥ d = c ⬝ᵥ d - μ * ∑ j, d j / x j := by
        simp only [v, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hfo, sub_self]
    obtain ⟨y, hy⟩ := exists_transpose_eq hA hv
    refine ⟨y, fun j => μ / x j, hx, hxp, ?_, fun j => div_pos hμ (hxp j), ?_⟩
    · rw [hy]
      funext j
      simp [v]
    · funext j
      simp only [Pi.mul_apply]
      field_simp [(hxp j).ne']
  · rintro ⟨y, s, h⟩
    refine ⟨h.1, h.2.1, fun x' hx' hp' => ?_⟩
    have hgap := primal_gap h hx' hp'
    have hnn : 0 ≤ μ * ∑ j, (x' j / x j - 1 - Real.log (x' j / x j)) :=
      mul_nonneg hμ.le (Finset.sum_nonneg fun j _ => psi_nonneg (div_pos (hp' j) (h.2.1 j)))
    linarith

/-- Two minimizers of `g̃_µ` on `P⁺` coincide. -/
theorem primal_min_unique (hA : A.rank = m) (hμ : 0 < μ) {x₁ x₂ : Fin n → ℝ}
    (h₁ : A *ᵥ x₁ = b ∧ EntrywisePos x₁ ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
        primalBarrier c μ x₁ ≤ primalBarrier c μ x')
    (h₂ : A *ᵥ x₂ = b ∧ EntrywisePos x₂ ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
        primalBarrier c μ x₂ ≤ primalBarrier c μ x') :
    x₁ = x₂ := by
  obtain ⟨y, s, hk⟩ := (primal_min_iff hA hμ x₁).1 h₁
  have hgap := primal_gap hk h₂.1 h₂.2.1
  have hle := h₂.2.2 x₁ h₁.1 h₁.2.1
  have hle' := h₁.2.2 x₂ h₂.1 h₂.2.1
  have hz : ∑ j, (x₂ j / x₁ j - 1 - Real.log (x₂ j / x₁ j)) = 0 := by
    have : μ * ∑ j, (x₂ j / x₁ j - 1 - Real.log (x₂ j / x₁ j)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hμ.ne'
    · exact h
  have hone := sum_psi_eq_zero (u := fun j => x₂ j / x₁ j) (ratio_pos h₂.2.1 h₁.2.1) hz
  funext j
  have := hone j
  rw [div_eq_one_iff_eq (h₁.2.1 j).ne'] at this
  exact this.symm

/-! ## IPC ⇒ the primal barrier has a minimizer (RTV Theorem II.4, (i) ⇒ (ii)) -/

theorem exists_primal_min (hμ : 0 < μ) (hipc : IPC A b c) :
    ∃ x : Fin n → ℝ, A *ᵥ x = b ∧ EntrywisePos x ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
        primalBarrier c μ x ≤ primalBarrier c μ x' := by
  obtain ⟨x0, y0, s0, hx0, hx0p, hy0, hs0p⟩ := hipc
  let g : (Fin n → ℝ) → ℝ := primalBarrier c μ
  let K := g x0
  -- the barrier on `P⁺` in terms of `ψ(xⱼs⁰ⱼ/µ)`
  have hform : ∀ x : Fin n → ℝ, A *ᵥ x = b → EntrywisePos x →
      g x = b ⬝ᵥ y0 + ∑ j, (μ + μ * (x j * s0 j / μ - 1 - Real.log (x j * s0 j / μ)) -
        μ * Real.log (μ / s0 j)) := by
    intro x hx hxp
    have hcx : c ⬝ᵥ x = b ⬝ᵥ y0 + s0 ⬝ᵥ x := by
      rw [← hy0, add_dotProduct, dotProduct_comm (Aᵀ *ᵥ y0), ← mulVec_dotProduct, hx]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), s0 j * x j - μ * Real.log (x j) =
        μ + μ * (x j * s0 j / μ - 1 - Real.log (x j * s0 j / μ)) - μ * Real.log (μ / s0 j) := by
      intro j _
      have hxj := (hxp j).ne'
      have hsj := (hs0p j).ne'
      rw [Real.log_div (mul_ne_zero hxj hsj) hμ.ne', Real.log_mul hxj hsj,
        Real.log_div hμ.ne' hsj]
      field_simp
      ring
    show c ⬝ᵥ x - μ * ∑ j, Real.log (x j) = _
    rw [hcx, ← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [dotProduct]
    ring
  let M := (K - b ⬝ᵥ y0 - ∑ j, (μ - μ * Real.log (μ / s0 j))) / μ
  -- `g x ≤ K` bounds every `ψ(xⱼs⁰ⱼ/µ)` by `M`
  have hpsi : ∀ x : Fin n → ℝ, A *ᵥ x = b → EntrywisePos x → g x ≤ K →
      ∀ j, x j * s0 j / μ - 1 - Real.log (x j * s0 j / μ) ≤ M := by
    intro x hx hxp hK j
    have hu : ∀ k, 0 < x k * s0 k / μ := fun k => div_pos (mul_pos (hxp k) (hs0p k)) hμ
    have hsum : ∑ k, (x k * s0 k / μ - 1 - Real.log (x k * s0 k / μ)) ≤ M := by
      rw [le_div_iff₀ hμ]
      have e := hform x hx hxp
      have e2 : ∑ k, (μ + μ * (x k * s0 k / μ - 1 - Real.log (x k * s0 k / μ)) -
          μ * Real.log (μ / s0 k)) = ∑ k, (μ - μ * Real.log (μ / s0 k)) +
          (∑ k, (x k * s0 k / μ - 1 - Real.log (x k * s0 k / μ))) * μ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    exact (Finset.single_le_sum (f := fun k => x k * s0 k / μ - 1 - Real.log (x k * s0 k / μ))
      (fun k _ => psi_nonneg (hu k)) (Finset.mem_univ j)).trans hsum
  let lo : Fin n → ℝ := fun j => Real.exp (-1 - M) * μ / s0 j
  let hi : Fin n → ℝ := fun j => (2 * M + 2) * μ / s0 j
  have hlo_pos : ∀ j, 0 < lo j := fun j => div_pos (mul_pos (Real.exp_pos _) hμ) (hs0p j)
  have hbox : ∀ x : Fin n → ℝ, A *ᵥ x = b → EntrywisePos x → g x ≤ K →
      ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
    intro x hx hxp hK j
    have hu : 0 < x j * s0 j / μ := div_pos (mul_pos (hxp j) (hs0p j)) hμ
    have hp := hpsi x hx hxp hK j
    have h1 := exp_le_of_psi_le hu hp
    have h2 := le_of_psi_le hu hp
    constructor
    · show Real.exp (-1 - M) * μ / s0 j ≤ x j
      rw [div_le_iff₀ (hs0p j)]
      have := mul_le_mul_of_nonneg_right h1 hμ.le
      rwa [div_mul_cancel₀ _ hμ.ne'] at this
    · show x j ≤ (2 * M + 2) * μ / s0 j
      rw [le_div_iff₀ (hs0p j)]
      have := mul_le_mul_of_nonneg_right h2 hμ.le
      rwa [div_mul_cancel₀ _ hμ.ne'] at this
  -- the compact set
  let B : Set (Fin n → ℝ) := Set.univ.pi fun j => Set.Icc (lo j) (hi j)
  have hBc : IsCompact B := isCompact_univ_pi fun j => isCompact_Icc
  have hBcl : IsClosed B := isClosed_set_pi fun j _ => isClosed_Icc
  have hBpos : ∀ x ∈ B, EntrywisePos x := fun x hx j =>
    lt_of_lt_of_le (hlo_pos j) ((Set.mem_univ_pi.1 hx j).1)
  have hgc : ContinuousOn g B := by
    have h1 : Continuous fun x : Fin n → ℝ => c ⬝ᵥ x := by fun_prop
    have h2 : ContinuousOn (fun x : Fin n → ℝ => ∑ j, Real.log (x j)) B :=
      continuousOn_finsetSum _ fun j _ =>
        (continuous_apply j).continuousOn.log fun x hx => (hBpos x hx j).ne'
    exact h1.continuousOn.sub (continuousOn_const.mul h2)
  have hAc : Continuous fun x : Fin n → ℝ => A *ᵥ x := continuous_const.matrix_mulVec continuous_id
  let T : Set (Fin n → ℝ) := (B ∩ g ⁻¹' Set.Iic K) ∩ {x | A *ᵥ x = b}
  have hTcl : IsClosed T :=
    (hgc.preimage_isClosed_of_isClosed hBcl isClosed_Iic).inter
      (isClosed_eq hAc continuous_const)
  have hTc : IsCompact T := hBc.of_isClosed_subset hTcl fun x hx => hx.1.1
  have hmemT : ∀ x : Fin n → ℝ, A *ᵥ x = b → EntrywisePos x → g x ≤ K → x ∈ T :=
    fun x hx hxp hK => ⟨⟨Set.mem_univ_pi.2 fun j => hbox x hx hxp hK j, hK⟩, hx⟩
  have hx0T : x0 ∈ T := hmemT x0 hx0 hx0p le_rfl
  obtain ⟨xs, hxsT, hxsmin⟩ := hTc.exists_isMinOn ⟨x0, hx0T⟩ (hgc.mono fun x hx => hx.1.1)
  refine ⟨xs, hxsT.2, hBpos xs hxsT.1.1, fun x' hx' hp' => ?_⟩
  by_cases hK : g x' ≤ K
  · exact hxsmin (hmemT x' hx' hp' hK)
  · exact le_of_lt (lt_of_le_of_lt hxsT.1.2 (not_le.1 hK))

/-! ## `CentralPath` -/

theorem kkt_unique (hA : A.rank = m) (hμ : 0 < μ) {x₁ x₂ : Fin n → ℝ} {y₁ y₂ : Fin m → ℝ}
    {s₁ s₂ : Fin n → ℝ} (h₁ : KKT A b c μ x₁ y₁ s₁) (h₂ : KKT A b c μ x₂ y₂ s₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ s₁ = s₂ := by
  have hx : x₁ = x₂ := primal_min_unique hA hμ ((primal_min_iff hA hμ x₁).2 ⟨y₁, s₁, h₁⟩)
    ((primal_min_iff hA hμ x₂).2 ⟨y₂, s₂, h₂⟩)
  have hs : s₁ = s₂ := by
    funext j
    rw [kkt_s_eq h₁ j, kkt_s_eq h₂ j, hx]
  refine ⟨hx, ?_, hs⟩
  apply transpose_mulVec_injective hA
  rw [eq_sub_of_add_eq h₁.2.2.1, eq_sub_of_add_eq h₂.2.2.1, hs]

theorem centralPath : CentralPath := by
  intro m n A b c μ hA hμ
  have hiff := primal_min_iff (b := b) (c := c) hA hμ
  have h12 : IPC A b c ↔ ∃ x : Fin n → ℝ, A *ᵥ x = b ∧ EntrywisePos x ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = b → EntrywisePos x' →
        primalBarrier c μ x ≤ primalBarrier c μ x' := by
    constructor
    · exact exists_primal_min hμ
    · rintro ⟨x, hx⟩
      obtain ⟨y, s, h⟩ := (hiff x).1 hx
      exact ⟨x, y, s, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine ⟨h12, ?_, hiff, fun x₁ x₂ h₁ h₂ => primal_min_unique hA hμ h₁ h₂,
    fun x₁ y₁ s₁ x₂ y₂ s₂ h₁ h₂ => kkt_unique hA hμ h₁ h₂⟩
  constructor
  · intro hipc
    obtain ⟨x, hx⟩ := h12.1 hipc
    obtain ⟨y, s, h⟩ := (hiff x).1 hx
    exact ⟨x, y, s, h⟩
  · rintro ⟨x, y, s, h⟩
    exact ⟨x, y, s, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## `DualCenter` -/

/-- For a strictly feasible dual pair, the KKT system has a solution with this `(y, s)` iff
`r_p = b − µAs⁻¹ = 0`, and then `x = µs⁻¹`. -/
theorem kkt_iff_rp (hμ : 0 < μ) {y : Fin m → ℝ} {s : Fin n → ℝ} (hy : Aᵀ *ᵥ y + s = c)
    (hs : EntrywisePos s) : (∃ x : Fin n → ℝ, KKT A b c μ x y s) ↔ rp A b μ s = 0 := by
  constructor
  · rintro ⟨x, h⟩
    have hx : x = μ • fun j => (s j)⁻¹ := by
      funext j
      rw [kkt_x_eq h j, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rw [rp, ← h.1, hx, mulVec_smul, sub_self]
  · intro h
    refine ⟨fun j => μ / s j, ?_, fun j => div_pos hμ (hs j), hy, hs, ?_⟩
    · have hb : b = μ • (A *ᵥ fun j => (s j)⁻¹) := sub_eq_zero.1 h
      rw [hb, ← mulVec_smul]
      congr 1
    · funext j
      simp only [Pi.mul_apply]
      field_simp [(hs j).ne']

theorem newtonDs_eq_zero_iff (hA : A.rank = m) (hμ : 0 < μ) {s : Fin n → ℝ}
    (hs : EntrywisePos s) : newtonDs A b μ s = 0 ↔ rp A b μ s = 0 := by
  constructor
  · intro h
    have hdy : newtonDy A b μ s = 0 :=
      transpose_mulVec_eq_zero hA (neg_eq_zero.1 h)
    have hnes := nes_newtonDy (b := b) (μ := μ) hA hs
    rw [hdy, mulVec_zero] at hnes
    have := hnes.symm
    rw [smul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  · intro h
    simp [newtonDs, newtonDy, h]

theorem dualCenter : DualCenter := by
  intro m n A b c μ y s hA hμ hy hs
  have hrp := kkt_iff_rp (b := b) hμ hy hs
  have hds := newtonDs_eq_zero_iff (b := b) hA hμ hs
  have hprox : proximity A b μ s = 0 ↔ newtonDs A b μ s = 0 := by
    rw [proximity, norm2_eq_zero_iff]
    constructor
    · intro h
      funext j
      have hj := congrFun h j
      simp only [scaledStep, Pi.zero_apply, div_eq_zero_iff] at hj
      rcases hj with hj | hj
      · exact hj
      · exact absurd hj (hs j).ne'
    · intro h
      funext j
      simp [scaledStep, h]
  refine ⟨?_, hrp.trans hds.symm, (hrp.trans hds.symm).trans hprox.symm, ?_⟩
  · constructor
    · rintro ⟨x, h⟩ y' s' hy' hs'
      have hgap := dual_gap h hy' hs'
      have hnn : 0 ≤ μ * ∑ j, (s' j / s j - 1 - Real.log (s' j / s j)) :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun j _ => psi_nonneg (div_pos (hs' j) (hs j)))
      linarith
    · intro hmin
      rw [hrp]
      -- the first-order condition along `(y + tz, s − tAᵀz)` for every `z`
      have hz : ∀ z : Fin m → ℝ, b ⬝ᵥ z = μ * ∑ j, (Aᵀ *ᵥ z) j / s j := by
        intro z
        have hfo := first_order_log hs (-(b ⬝ᵥ z)) μ (d := -(Aᵀ *ᵥ z)) (fun t ht => by
          have hy' : Aᵀ *ᵥ (y + t • z) + (s + t • -(Aᵀ *ᵥ z)) = c := by
            rw [mulVec_add, mulVec_smul, ← hy]
            simp only [smul_neg]
            abel
          have hle := hmin (y + t • z) (s + t • -(Aᵀ *ᵥ z)) hy' (fun j => by simpa using ht j)
          unfold dualBarrier at hle
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Pi.add_apply,
            Pi.smul_apply, Pi.neg_apply] at hle
          simp only [zero_mul, add_zero, mul_zero, Pi.neg_apply]
          linarith)
        simp only [Pi.neg_apply, neg_div, Finset.sum_neg_distrib, mul_neg] at hfo
        linarith
      have hzero : ∀ z : Fin m → ℝ, rp A b μ s ⬝ᵥ z = 0 := by
        intro z
        rw [rp, sub_dotProduct, smul_dotProduct, mulVec_dotProduct, hz z, smul_eq_mul]
        simp only [dotProduct, div_eq_mul_inv]
        rw [sub_eq_zero]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      exact dotProduct_self_eq_zero.1 (hzero _)
  · intro x h
    have hdz : newtonDs A b μ s = 0 := hds.2 (hrp.1 ⟨x, h⟩)
    funext j
    rw [kkt_x_eq h j, xOf, scaledStep, hdz]
    simp

end

end QCertBench.CENTRALPATH
