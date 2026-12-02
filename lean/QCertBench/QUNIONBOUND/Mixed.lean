import QCertBench.QUNIONBOUND.Chain
import QCertBench.FVDG.Basic
import QCertBench.FIDELITY.Basic

/-!
# QUNIONBOUND: mixed states (Theorem 1)

Gao (arXiv:1410.5688v2), p. 8 ((1-a)) and p. 10 ((1-b)): a purification `|ψ⟩^{RA}` of `ρ`, the
projectors `Q_i = P_i ⊗ I`, the pure-state bounds, and for (1-a) "the monotonicity of trace
distance" (TQI (1.183), item FVDG's `traceNorm_trB_le`). On qubit registers first (item DENSITY's
purification on `m + m` qubits); then for any finite `ι` through a coordinate isometry
`V : ℂ^ι → ℂ^{2^m}` (item FVDG's pattern), under which `tr`, `‖·‖₁`, projectors and the sequence
are preserved.
-/

namespace QCertBench.QUNIONBOUND

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.TRACEDIST
open scoped InnerProductSpace

noncomputable section

/-! ## Products of `A ⊗ I`, and `Tr_B` -/

section Kron

variable {m n : ℕ}

lemma prod_map_kron_one (L : List (Op m)) :
    (L.map fun A => kron A (1 : Op n)).prod = kron L.prod (1 : Op n) := by
  induction L with
  | nil => simp [kron_one_one]
  | cons A L ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, kron_mul_kron, Matrix.mul_one]

lemma kron_one_mul_inB (A : Op m) (y : Qubits n) :
    kron A (1 : Op n) * inB (m := m) y = inB (m := m) y * A := by
  ext z x
  obtain ⟨z1, z2, rfl⟩ : ∃ z1 z2, z = Fin.append z1 z2 := ⟨_, _, (append_split z).symm⟩
  rw [mul_apply, mul_apply, sum_qubits_add]
  simp only [kron_apply, inB, of_apply, one_apply, append_inj]
  by_cases hz : z2 = y
  · subst hz
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  · simp [hz, ite_and]

/-- `Tr_B((A ⊗ I) X (A ⊗ I)†) = A (Tr_B X) A†`. -/
lemma trB_kron_conj (A : Op m) (X : Op (m + n)) :
    trB (kron A (1 : Op n) * X * (kron A (1 : Op n))ᴴ) = A * trB X * Aᴴ := by
  have hK : (kron A (1 : Op n))ᴴ = kron Aᴴ (1 : Op n) := by
    rw [kron_conjTranspose, conjTranspose_one]
  have hl : ∀ y : Qubits n, (inB (m := m) y)ᴴ * kron A (1 : Op n) = A * (inB (m := m) y)ᴴ := by
    intro y
    have := congrArg conjTranspose (kron_one_mul_inB (n := n) Aᴴ y)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, kron_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_one] at this
  rw [trB_eq_sum, trB_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc (inB (m := m) y)ᴴ * (kron A (1 : Op n) * X * (kron A (1 : Op n))ᴴ) * inB (m := m) y
      = ((inB (m := m) y)ᴴ * kron A (1 : Op n)) * X * ((kron A (1 : Op n))ᴴ * inB (m := m) y) := by
        simp only [Matrix.mul_assoc]
    _ = (A * (inB (m := m) y)ᴴ) * X * (inB (m := m) y * Aᴴ) := by
        rw [hl, hK, kron_one_mul_inB]
    _ = A * ((inB (m := m) y)ᴴ * X * inB (m := m) y) * Aᴴ := by
        simp only [Matrix.mul_assoc]

lemma isProj_kron {P : Op m} (hP : IsProj P) : IsProj (kron P (1 : Op n)) :=
  ⟨by rw [kron_conjTranspose, conjTranspose_one, hP.1],
    by rw [kron_mul_kron, hP.2, Matrix.one_mul]⟩

end Kron

/-- `List.ofFn` read backwards: `P_N, …, P_1`. -/
lemma ofFn_rev {α : Type*} {N : ℕ} (f : Fin N → α) :
    (List.ofFn fun j => f (Fin.rev j)) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.rev, Fin.val_mk]
  simp at h1
  omega

lemma seqProd_eq {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (P : Fin N → Matrix ι ι ℂ) :
    seqProd P = (List.ofFn P).reverse.prod := by
  rw [seqProd, ofFn_rev]

/-! ## Qubit registers -/

section Qubits

variable {m : ℕ}

/-- **Theorem 1 on `m` qubits, through a purification**: with `Ψ` a purification of `ρ` on `m + m`
qubits and `Q_i = P_i ⊗ I`, the probability is `‖Q_N ⋯ Q_1 Ψ‖²`, `ε_i = ‖(I − Q_i)Ψ‖²`, and
`ρ − ρ_N = Tr_B(|Ψ⟩⟨Ψ| − |Ψ_N⟩⟨Ψ_N|)`. -/
theorem qubit_parts {N : ℕ} {ρ : Op m} (hρ : IsDensity ρ) {P : Fin N → Op m}
    (hP : ∀ i, IsProj (P i)) {ε : Fin N → ℝ} (hε : ∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) :
    ∃ Ψ : State (m + m), ‖Ψ‖ = 1 ∧
      (∀ Q ∈ List.ofFn (fun i => kron (P i) (1 : Op m)), IsProj Q) ∧
      epsL Ψ (List.ofFn fun i => kron (P i) (1 : Op m)) = ∑ i, ε i ∧
      seqProb ρ P = ‖run (List.ofFn fun i => kron (P i) (1 : Op m)) Ψ‖ ^ 2 ∧
      trB (ketbra Ψ) = ρ ∧
      (trace (seqOut ρ P) ≠ 0 →
        trB (ketbra (unit (run (List.ofFn fun i => kron (P i) (1 : Op m)) Ψ))) =
          postState ρ P) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isPurification (n := m) hρ.1 le_rfl
  have hΨ1 : ‖Ψ‖ = 1 := norm_eq_one_of_isPurification hρ hΨ
  set L := List.ofFn fun i => kron (P i) (1 : Op m) with hLdef
  have hLp : ∀ Q ∈ L, IsProj Q := by
    intro Q hQ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hQ
    exact isProj_kron (hP i)
  -- the product
  have hprod : prodL L = kron (seqProd P) (1 : Op m) := by
    have hmap : (List.ofFn fun i => kron (P i) (1 : Op m)) =
        (List.ofFn P).map (fun A => kron A (1 : Op m)) := by
      rw [List.map_ofFn]
      rfl
    rw [prodL, hLdef, seqProd_eq, hmap, ← List.map_reverse, prod_map_kron_one]
  -- the unnormalized output
  have hout : trB (ketbra (run L Ψ)) = seqOut ρ P := by
    rw [run, ketbra_act, hprod, trB_kron_conj, hΨ, seqOut]
  have htr : trace (seqOut ρ P) = ((‖run L Ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hout, trace_trB, trace_ketbra]
  -- the `ε_i`
  have heps : ∀ i, ‖act (1 - kron (P i) (1 : Op m)) Ψ‖ ^ 2 = ε i := by
    intro i
    have hQ := isProj_kron (n := m) (hP i)
    have h1 : trace (kron (P i) (1 : Op m) * ketbra Ψ) = 1 - (ε i : ℂ) := by
      rw [trace_kron_one_mul, show trB (ketbra Ψ) = ρ from hΨ, hε i]
    rw [← inner_act_eq_trace, ← hQ.inner_act_act'] at h1
    have h2 : ‖act (kron (P i) (1 : Op m)) Ψ‖ ^ 2 = 1 - ε i := by
      have := congrArg (fun z : ℂ => RCLike.re z) h1
      simp only [inner_self_eq_norm_sq] at this
      rw [this, RCLike.re_to_complex]
      simp
    have h3 := hQ.norm_sq_split Ψ
    rw [hΨ1, one_pow] at h3
    linarith
  refine ⟨Ψ, hΨ1, hLp, ?_, ?_, hΨ, ?_⟩
  · rw [epsL, hLdef, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => heps i
  · rw [seqProb, htr, Complex.ofReal_re]
  · intro hne
    have hrun : run L Ψ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at htr
      exact hne (by rw [htr]; simp)
    have hk : ketbra (unit (run L Ψ)) = ((‖run L Ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketbra (run L Ψ) := by
      ext x y
      simp only [unit, ketbra, of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    have htrB : trB (((‖run L Ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketbra (run L Ψ)) =
        ((‖run L Ψ‖ ^ 2 : ℝ) : ℂ)⁻¹ • trB (ketbra (run L Ψ)) := by
      ext x x'
      simp [trB_apply, Finset.mul_sum]
    rw [hk, htrB, hout, postState, htr]

/-- Theorem 1 (1-a) on qubit registers. -/
theorem theorem1a_qubits {N : ℕ} {ρ : Op m} (hρ : IsDensity ρ) {P : Fin N → Op m}
    (hP : ∀ i, IsProj (P i)) {ε : Fin N → ℝ} (hε : ∀ i, trace (P i * ρ) = 1 - (ε i : ℂ))
    (hpos : 0 < seqProb ρ P) : traceNorm (ρ - postState ρ P) ≤ 2 * √(∑ i, ε i) := by
  obtain ⟨Ψ, hΨ1, hLp, heps, hprob, hΨ, hpost⟩ := qubit_parts hρ hP hε
  set L := List.ofFn fun i => kron (P i) (1 : Op m)
  have hne : trace (seqOut ρ P) ≠ 0 := by
    intro h0
    rw [seqProb, h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hrun : run L Ψ ≠ 0 := by
    intro h0
    rw [hprob, h0, norm_zero] at hpos
    norm_num at hpos
  have hN1 : ‖unit (run L Ψ)‖ = 1 := norm_unit hrun
  have hd := dist_seq Ψ L Ψ hLp hΨ1 hrun
  rw [heps] at hd
  have hself : ‖⟪Ψ, Ψ⟫_ℂ‖ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hΨ1, one_pow]
  rw [hself] at hd
  have hpure := (TRACEDIST.pureStates_claim (Qubits (m + m)) Ψ (unit (run L Ψ)) hΨ1 hN1).2.1
  have hswap : ‖⟪Ψ, unit (run L Ψ)⟫_ℂ‖ = ‖⟪unit (run L Ψ), Ψ⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  calc traceNorm (ρ - postState ρ P)
      = traceNorm (trB (ketbra Ψ - ketbra (unit (run L Ψ)))) := by
        rw [FVDG.trB_sub, hΨ, hpost hne]
    _ ≤ traceNorm (ketbra Ψ - ketbra (unit (run L Ψ))) := FVDG.traceNorm_trB_le _
    _ = 2 * √(1 - ‖⟪unit (run L Ψ), Ψ⟫_ℂ‖ ^ 2) := by rw [hpure, hswap]
    _ ≤ 2 * √(∑ i, ε i) := by
        have : 1 - ‖⟪unit (run L Ψ), Ψ⟫_ℂ‖ ^ 2 ≤ ∑ i, ε i := by linarith
        have := Real.sqrt_le_sqrt this
        linarith

/-- Theorem 1 (1-b) on qubit registers. -/
theorem theorem1b_qubits {N : ℕ} {ρ : Op m} (hρ : IsDensity ρ) {P : Fin N → Op m}
    (hP : ∀ i, IsProj (P i)) {ε : Fin N → ℝ} (hε : ∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) :
    1 - 4 * ∑ i, ε i ≤ seqProb ρ P := by
  obtain ⟨Ψ, hΨ1, hLp, heps, hprob, -, -⟩ := qubit_parts hρ hP hε
  rw [hprob, ← heps]
  exact probB_pure hΨ1 _ hLp

end Qubits

/-! ## Any finite `ι`, through a coordinate isometry -/

section Isometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma prod_map_conj {V : Matrix (Qubits m) ι ℂ} (hV : Vᴴ * V = 1) (L : List (Matrix ι ι ℂ)) :
    (L.map fun A => V * A * Vᴴ).prod * V = V * L.prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      Matrix.mul_assoc V A, Matrix.mul_assoc V (A * Vᴴ), Matrix.mul_assoc A, hV, Matrix.mul_one,
      Matrix.mul_assoc]

/-- Under `V`, the sequence's output is `V (P_N ⋯ P_1 ρ P_1 ⋯ P_N) V*`. -/
lemma seqOut_conj {V : Matrix (Qubits m) ι ℂ} (hV : Vᴴ * V = 1) {N : ℕ} (ρ : Matrix ι ι ℂ)
    (P : Fin N → Matrix ι ι ℂ) :
    seqOut (V * ρ * Vᴴ) (fun i => V * P i * Vᴴ) = V * seqOut ρ P * Vᴴ := by
  have hM : seqProd (fun i => V * P i * Vᴴ) * V = V * seqProd P := by
    have hmap : (List.ofFn fun j => V * P (Fin.rev j) * Vᴴ) =
        (List.ofFn fun j => P (Fin.rev j)).map (fun A => V * A * Vᴴ) := by
      rw [List.map_ofFn]
      rfl
    rw [seqProd, seqProd, hmap]
    exact prod_map_conj hV _
  rw [seqOut, seqOut]
  calc seqProd (fun i => V * P i * Vᴴ) * (V * ρ * Vᴴ) * (seqProd fun i => V * P i * Vᴴ)ᴴ
      = (seqProd (fun i => V * P i * Vᴴ) * V) * ρ * (Vᴴ * (seqProd fun i => V * P i * Vᴴ)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = V * seqProd P * ρ * (seqProd P)ᴴ * Vᴴ := by
        rw [hM]
        have : Vᴴ * (seqProd fun i => V * P i * Vᴴ)ᴴ = ((seqProd fun i => V * P i * Vᴴ) * V)ᴴ := by
          rw [conjTranspose_mul]
        rw [this, hM, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = V * (seqProd P * ρ * (seqProd P)ᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]

lemma transport {V : Matrix (Qubits m) ι ℂ} (hV : Vᴴ * V = 1) {N : ℕ} {ρ : Matrix ι ι ℂ}
    (hρ : IsDensity ρ) {P : Fin N → Matrix ι ι ℂ} (hP : ∀ i, IsProj (P i)) {ε : Fin N → ℝ}
    (hε : ∀ i, trace (P i * ρ) = 1 - (ε i : ℂ)) :
    IsDensity (V * ρ * Vᴴ) ∧ (∀ i, IsProj (V * P i * Vᴴ)) ∧
      (∀ i, trace (V * P i * Vᴴ * (V * ρ * Vᴴ)) = 1 - (ε i : ℂ)) ∧
      seqProb (V * ρ * Vᴴ) (fun i => V * P i * Vᴴ) = seqProb ρ P ∧
      V * ρ * Vᴴ - postState (V * ρ * Vᴴ) (fun i => V * P i * Vᴴ) =
        V * (ρ - postState ρ P) * Vᴴ := by
  have hcollapse : ∀ A B : Matrix ι ι ℂ, V * A * Vᴴ * (V * B * Vᴴ) = V * (A * B) * Vᴴ := by
    intro A B
    rw [show V * A * Vᴴ * (V * B * Vᴴ) = V * A * (Vᴴ * V) * B * Vᴴ by simp only [Matrix.mul_assoc],
      hV, Matrix.mul_one, Matrix.mul_assoc V A B]
  refine ⟨FVDG.isDensity_isometry_conj hρ hV, fun i => ⟨?_, ?_⟩, fun i => ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hP i).1,
      Matrix.mul_assoc]
  · rw [hcollapse, (hP i).2]
  · rw [hcollapse, FIDELITY.trace_isometry_conj hV, hε i]
  · rw [seqProb, seqProb, seqOut_conj hV, FIDELITY.trace_isometry_conj hV]
  · rw [postState, postState, seqOut_conj hV, FIDELITY.trace_isometry_conj hV, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end Isometry

/-! ## Theorem 1 -/

/-- **Gao Theorem 1 (1-a)**. -/
theorem theorem1a : Theorem1a := by
  intro ι _ _ N ρ P ε hρ hP hε hpos
  obtain ⟨V, hV⟩ := FVDG.exists_isometry_qubits ι
  obtain ⟨hρ', hP', hε', hprob, hdiff⟩ := transport hV hρ hP hε
  have h := theorem1a_qubits hρ' hP' hε' (by rw [hprob]; exact hpos)
  rwa [hdiff, FIDELITY.traceNorm_isometry_conj hV] at h

/-- **Gao Theorem 1 (1-a)** in the trace distance `½‖ρ − ρ_N‖₁`. -/
theorem theorem1aDist : Theorem1aDist := by
  intro ι _ _ N ρ P ε hρ hP hε hpos
  have h := theorem1a ι N ρ P ε hρ hP hε hpos
  rw [traceDist]
  linarith

/-- **Gao Theorem 1 (1-b)**. -/
theorem theorem1b : Theorem1b := by
  intro ι _ _ N ρ P ε hρ hP hε
  obtain ⟨V, hV⟩ := FVDG.exists_isometry_qubits ι
  obtain ⟨hρ', hP', hε', hprob, -⟩ := transport hV hρ hP hε
  rw [← hprob]
  exact theorem1b_qubits hρ' hP' hε'

end

end QCertBench.QUNIONBOUND
