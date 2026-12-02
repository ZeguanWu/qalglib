import QCertBench.SSOORACLE.Uniform

/-!
# SSOORACLE: Prep on `R₂` (issue SSO-17)

`prepCirc n d` on `R₂ = (t, r)` (`1 + n` qubits) and one work qubit: `R_y(φ)` on `t` with
`cos(φ/2) = √(d/(d+1))`, then `X` on `t`, MCGATE's controlled circuit of `svCirc n d` (control `t`),
and `X` on `t`. It implements `prepOp n d` with its work qubit clean (`cleanImpl_prep`), and
`prepOp n d |0⟩ = (d+1)^{-1/2} (∑_{l<d} |0⟩|l⟩ + |1⟩|0⟩)` (`act_prepOp`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

/-! ## The uniform circuit: two-qubit gates and size -/

lemma twoQubit_oc {N : ℕ} (g g' : Gate 1) (c t : Fin N) : MCGATE.TwoQubit (oc g g' c t) :=
  MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_oneC _ _, MCGATE.twoQubit_ctrlC _ _ _⟩

lemma twoQubit_svCirc (n M : ℕ) : MCGATE.TwoQubit (svCirc n M) := by
  refine MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨?_,
    MCGATE.twoQubit_flatMap _ _ fun _ _ => MCGATE.twoQubit_oneC _ _⟩,
    MCGATE.twoQubit_flatMap _ _ fun k _ => ?_⟩
  · intro i hi
    rw [List.mem_map] at hi
    obtain ⟨_, _, rfl⟩ := hi
    show 1 ≤ 2
    omega
  · unfold step
    split_ifs
    · exact MCGATE.twoQubit_append.2 ⟨twoQubit_oc _ _ _ _,
        MCGATE.twoQubit_flatMap _ _ fun _ _ => twoQubit_oc _ _ _ _⟩
    · intro i hi
      exact absurd hi List.not_mem_nil

lemma size_oc {N : ℕ} (g g' : Gate 1) {c t : Fin N} (h : c ≠ t) :
    Circuit.size (oc g g' c t) = 2 := by
  rw [oc, MCGATE.size_append, MCGATE.size_oneC, MCGATE.size_ctrlC _ h]

lemma size_flatMap_oc {N : ℕ} (c : Fin N) (ts : List (Fin N)) (hc : c ∉ ts) :
    Circuit.size (ts.flatMap fun t => oc Gate.H Gate.H c t) = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, MCGATE.size_append, size_oc _ _ (fun h => hc (by rw [h]; exact List.mem_cons_self)),
      ih (fun h => hc (List.mem_cons_of_mem _ h)), List.length_cons]
    ring

lemma size_steps {M : ℕ} (hM : 1 ≤ M) : ∀ k, k ≤ n →
    Circuit.size ((List.range k).flatMap (step (n := n) M)) ≤ 2 * k + 2 * max (l0 M) (anc M (k - 1))
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    rw [List.range_succ, List.flatMap_append, MCGATE.size_append, List.flatMap_singleton,
      Nat.add_sub_cancel]
    have ih := size_steps hM k (by omega)
    suffices hs : Circuit.size (step (n := n) M k) + 2 * max (l0 M) (anc M (k - 1)) ≤
        2 + 2 * max (l0 M) (anc M k) by omega
    unfold step
    split_ifs with h
    · have hq := anc_le M (k - 1)
      have hle : l0 M ≤ anc M (k - 1) := le_anc (by omega) (Mb_l0 hM)
      rw [stage, MCGATE.size_append, size_oc _ _ (fun e => absurd (wr_inj e) (by omega)),
        size_flatMap_oc _ _ (fun hm => absurd ((wr_mem_hw h.1).1 hm).2 (lt_irrefl _)),
        length_hw (by omega) h.1.le, anc_eq h.2.1, max_eq_right h.2.2.le, max_eq_right hle]
      omega
    · rw [show Circuit.size ([] : Circuit Gate n) = 0 from rfl, zero_add]
      have hmono : max (l0 M) (anc M (k - 1)) ≤ max (l0 M) (anc M k) :=
        max_le_max le_rfl (Nat.findGreatest_mono_right _ (by omega))
      omega

lemma size_svCirc {M : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) : Circuit.size (svCirc n M) ≤ 6 * n := by
  have hl0n := l0_le_n hM hMn
  have h1 := size_steps (n := n) hM n le_rfl
  have h2 : max (l0 M) (anc M (n - 1)) ≤ n := max_le hl0n (by have := anc_le M (n - 1); omega)
  have hx : (xw n M).length ≤ n := by
    have := List.length_filter_le (fun w : Fin n => decide (l0 M < n - 1 - (w : ℕ) ∧
      Mb M (n - 1 - (w : ℕ)) = 1)) (List.finRange n)
    rwa [List.length_finRange] at this
  have hh : Circuit.size ((hw n 0 (l0 M)).flatMap fun t => MBU.oneC Gate.H t) ≤ n := by
    rw [MCGATE.size_flatMap]
    have : ∀ t ∈ hw n 0 (l0 M), Circuit.size (MBU.oneC Gate.H t) = 1 := fun t _ => MCGATE.size_oneC _ _
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
      length_hw (Nat.zero_le _) hl0n]
    omega
  rw [svCirc, svInit, MCGATE.size_append, MCGATE.size_append]
  have : Circuit.size ((xw n M).map fun i => (⟨Gate.X, AA.wire i⟩ : Instr Gate n)) =
      (xw n M).length := List.length_map _
  omega

/-! ## Prep -/

/-- `cos(φ/2) = √(d/(d+1))`. -/
def phiP (d : ℕ) : ℝ := 2 * Real.arccos (Real.sqrt ((d : ℝ) / (d + 1)))

/-- The top qubit `t` of `R₂`, in the register of `prepCirc`. -/
def w0 (n : ℕ) : Fin 1 ↪ Fin ((1 + n) + 1) :=
  (Fin.castAddEmb n).trans (Fin.castAddEmb 1)

/-- A one-qubit gate on `t`. -/
def g0 (n : ℕ) (g : Gate 1) : Instr Gate ((1 + n) + 1) :=
  ⟨g, w0 n⟩

/-- **Prep** on `R₂` with one work qubit. -/
def prepCirc (n d : ℕ) : Circuit Gate ((1 + n) + 1) :=
  (([g0 n (Gate.Ry (phiP d))] ++ [g0 n Gate.X]) ++ MCGATE.ctrlCirc (svCirc n d)) ++ [g0 n Gate.X]

/-- The operator of Prep on `R₂`. -/
def prepOp (n d : ℕ) : Op (1 + n) :=
  kron Gate.X.mat 1 * (controlled (MBU.gateOp (svCirc n d)) *
    (kron Gate.X.mat 1 * kron (Gate.Ry (phiP d)).mat 1))

lemma cleanImpl_g0 (g : Gate 1) :
    MCGATE.CleanImpl MCGATE.gateI [g0 n g] (kron g.mat (1 : Op n)) := by
  intro ψ
  have h : Circuit.eval MCGATE.gateI [g0 n g] = kron (kron g.mat (1 : Op n)) (1 : Op 1) := by
    show 1 * embed (w0 n) g.mat = _
    rw [one_mul, w0, embed_trans_castAdd, DENSITY.embed_castAddEmb_eq_kron]
    rfl
  rw [h, LTQLSP.act_kron, act_one_apply]

theorem cleanImpl_prep (n d : ℕ) : MCGATE.CleanImpl MCGATE.gateI (prepCirc n d) (prepOp n d) := by
  have h1 : MCGATE.CleanImpl MCGATE.gateI ([g0 n (Gate.Ry (phiP d))] ++ [g0 n Gate.X])
      (kron Gate.X.mat (1 : Op n) * kron (Gate.Ry (phiP d)).mat 1) :=
    MCGATE.cleanImpl_append (I := MCGATE.gateI) (cleanImpl_g0 _) (cleanImpl_g0 _)
  have h2 : MCGATE.CleanImpl MCGATE.gateI (MCGATE.ctrlCirc (svCirc n d))
      (controlled (MBU.gateOp (svCirc n d))) :=
    (MCGATE.controlledCircuit_claim.1 n (svCirc n d) (twoQubit_svCirc n d)).1
  have h3 := MCGATE.cleanImpl_append (I := MCGATE.gateI)
    (MCGATE.cleanImpl_append (I := MCGATE.gateI) h1 h2) (cleanImpl_g0 (n := n) Gate.X)
  rw [prepCirc, prepOp]
  exact h3

lemma size_prepCirc {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) :
    Circuit.size (prepCirc n d) ≤ 198 * n + 3 := by
  have h1 := (MCGATE.controlledCircuit_claim.1 n (svCirc n d) (twoQubit_svCirc n d)).2.1
  have h2 := size_svCirc hd hdn
  rw [prepCirc, MCGATE.size_append, MCGATE.size_append]
  have : Circuit.size ([g0 n (Gate.Ry (phiP d))] ++ [g0 n Gate.X]) = 2 := rfl
  have : Circuit.size [g0 n Gate.X] = 1 := rfl
  omega

lemma twoQubit_prepCirc (n d : ℕ) : MCGATE.TwoQubit (prepCirc n d) := by
  have hg : ∀ g : Gate 1, MCGATE.TwoQubit [g0 n g] := by
    intro g i hi
    rw [List.mem_singleton] at hi
    subst hi
    show 1 ≤ 2
    omega
  exact MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨MCGATE.twoQubit_append.2 ⟨hg _, hg _⟩,
    (MCGATE.controlledCircuit_claim.1 n (svCirc n d) (twoQubit_svCirc n d)).2.2.1⟩, hg _⟩

/-! ### Prep on `|0⟩` -/

/-- The state Prep makes: `(d+1)^{-1/2} (∑_{l<d} |0⟩|l⟩ + |1⟩|0⟩)`. -/
def prepState (n d : ℕ) : State (1 + n) :=
  SSOLCU.nrm d • ((∑ l ∈ Finset.univ.filter fun l : Qubits n => toNat l < d,
    ket (Fin.append ![0] l)) + ket (Fin.append ![1] (0 : Qubits n)))

lemma act_ry_ket0 (φ : ℝ) :
    act (Gate.Ry φ).mat (ket ![0]) =
      ((Real.cos (φ / 2) : ℝ) : ℂ) • ket ![0] + ((Real.sin (φ / 2) : ℝ) : ℂ) • ket ![1] := by
  ext z
  rw [qubits1_eq z, act_ket]
  show op1 (ryMat φ) ![z 0] ![0] = _
  rcases EXACTUNIV.fin2_cases (z 0) with h | h <;> rw [h] <;>
    simp [op1, ryMat, ket_apply]

lemma state_eq_sum {m : ℕ} (f : Qubits m → ℂ) :
    (WithLp.toLp 2 f : State m) = ∑ x, f x • ket x := by
  ext y
  rw [QPE.sum_smul_ket_apply]

lemma tensor_sum_right' {m k : ℕ} {ι : Type*} (s : Finset ι) (u : State m) (f : ι → State k) :
    tensor u (∑ i ∈ s, f i) = ∑ i ∈ s, tensor u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext z
    rw [tensor_apply]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext z
    simp only [tensor_apply, PiLp.add_apply, mul_add]

theorem act_prepOp {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) :
    act (prepOp n d) (ket 0) = prepState n d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : Qubits 1) = ![0] := by
    funext i
    fin_cases i
    rfl
  have hc : Real.cos (phiP d / 2) = Real.sqrt ((d : ℝ) / (d + 1)) := by
    rw [phiP, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by
      linarith [Real.sqrt_nonneg ((d : ℝ) / (d + 1))])]
    rw [Real.sqrt_le_one, div_le_one (by positivity)]
    linarith
  have hs : Real.sin (phiP d / 2) = (Real.sqrt ((d : ℝ) + 1))⁻¹ := by
    rw [phiP, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos,
      Real.sq_sqrt (by positivity), show 1 - (d : ℝ) / (d + 1) = 1 / (d + 1) by field_simp; ring,
      Real.sqrt_div' 1 (by positivity), Real.sqrt_one, one_div]
  have hcm : Real.sqrt ((d : ℝ) / (d + 1)) * (Real.sqrt d)⁻¹ = (Real.sqrt ((d : ℝ) + 1))⁻¹ := by
    rw [Real.sqrt_div' _ (by positivity)]
    have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdpos
    have : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [ket0_tensor (a := 1) (b := n), h0, prepOp, AA.act_mul_apply, AA.act_mul_apply,
    AA.act_mul_apply, LTQLSP.act_kron, act_one_apply, act_ry_ket0]
  simp only [map_add, map_smul, tensor_add_left, tensor_smul_left, LTQLSP.act_kron,
    act_one_apply, AA.act_X_ket]
  rw [show ![1 - (![0] : Qubits 1) 0] = (![1] : Qubits 1) from rfl,
    show ![1 - (![1] : Qubits 1) 0] = (![0] : Qubits 1) from rfl,
    act_controlled_tensor, act_controlled_tensor]
  rw [LTQLSP.act_kron, LTQLSP.act_kron, act_one_apply, act_one_apply, AA.act_X_ket, AA.act_X_ket]
  rw [show (![1 - (![1] : Qubits 1) 0] : Qubits 1) = ![0] from rfl,
    show (![1 - (![0] : Qubits 1) 0] : Qubits 1) = ![1] from rfl,
    show ((1 : Fin 2) : ℕ) = 1 from rfl, show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_one, pow_zero,
    act_one_apply, act_svCirc hd hdn, state_eq_sum, tensor_sum_right', tensor_ket, prepState,
    smul_add, Finset.sum_filter, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [tensor_smul_right, tensor_ket, smul_smul]
    split_ifs with hx
    · congr 1
      rw [hc, SSOLCU.nrm, mu]
      exact_mod_cast hcm
    · rw [mul_zero, zero_smul, smul_zero]
  · rw [hs]
    rfl

end

end QCertBench.SSOORACLE
