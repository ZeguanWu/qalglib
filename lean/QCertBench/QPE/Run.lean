import QCertBench.QPE.Amp
import QCertBench.QFT.Main
import QCertBench.KICKBACK.Main
import QCertBench.AA.Main

/-!
# QPE: the program's state (CEMM (5.1)–(5.2), Figure 6)

The three steps of `qpeProgram`, on `|0⟩^{⊗m}|ψ⟩`:
* the Hadamards make the estimate register uniform (de Wolf §4.6 step 2);
* the devices together are KICKBACK's conditional operator `∑_x |x⟩⟨x| ⊗ U^x` (Lin Lin (3.39)),
  because device `j` applies `U^{2^j}` when estimate bit `m - 1 - j` is `1` and
  `∑_j 2^j x_{m-1-j} = x`; KICKBACK's family claim (CEMM (7.1)–(7.2)) then gives CEMM (5.1);
* the inverse QFT is QFT's `F_{2^m}^†` (QFT's `InverseCircuit`), whose basis action gives the
  amplitudes `amp` of CEMM (5.2).
-/

namespace QCertBench.QPE

open QCertBench.CIRCUIT QCertBench.Query QCertBench.QFT QCertBench.KICKBACK Matrix
open scoped Kronecker

noncomputable section

variable {m q : ℕ}

/-! ## A gate on some wires, on a basis state -/

/-- `U` on the wires `w` maps `|z⟩` to `∑_v U_{v, z∘w} |z with the wires w set to v⟩`. -/
lemma act_embed_ket {k n : ℕ} (w : Fin k ↪ Fin n) (M : Op k) (z : Qubits n) :
    act (embed w M) (ket z) = ∑ v : Qubits k, M v (z ∘ w) • ket (fill w v z) := by
  ext x
  rw [act_ket]
  have hs : (∑ v : Qubits k, M v (z ∘ w) • ket (fill w v z)) x =
      ∑ v : Qubits k, if x = fill w v z then M v (z ∘ w) else 0 := by
    simp [ket_apply]
  rw [hs]
  show embed w M x z = _
  rw [embed_apply]
  by_cases h : Agree w x z
  · rw [if_pos h, Finset.sum_eq_single (x ∘ w)]
    · rw [if_pos (fill_of_agree h.symm).symm]
    · intro v _ hv
      rw [if_neg]
      intro hx
      apply hv
      rw [hx, fill_comp]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [if_neg]
    intro hx
    apply h
    rw [hx]
    exact (agree_fill w v z).symm

lemma tensor_apply_append {k n : ℕ} (u : State k) (v : State n) (a : Qubits k) (b : Qubits n) :
    tensor u v (Fin.append a b) = u a * v b := by
  rw [tensor_apply]
  simp only [Fin.append_left, Fin.append_right]

/-- A sum over the labels of `1 + n` qubits against `|b⟩ ⊗ φ` is a sum over the last `n` bits. -/
lemma sum_tensor_ket_single {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E] (b : Fin 2)
    (φ : State n) (F : Qubits (1 + n) → E) :
    ∑ v : Qubits (1 + n), (tensor (ket ![b]) φ) v • F v = ∑ u : Qubits n, φ u • F (Fin.append ![b] u) := by
  have hA : ∀ p : Qubits 1 × Qubits n, Fin.appendEquiv 1 n p = Fin.append p.1 p.2 :=
    fun p => funext fun i => by rw [Fin.appendEquiv_apply]
  rw [← (Fin.appendEquiv 1 n).sum_comp, Fintype.sum_prod_type]
  simp only [hA, tensor_apply_append, ket_apply]
  rw [Finset.sum_eq_single ![b]]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma tensor_sum_smul_right {k n : ℕ} {ι : Type*} (s : Finset ι) (u : State k) (c : ι → ℂ)
    (f : ι → State n) : tensor u (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • tensor u (f i) := by
  have h := map_sum (tensorRight (n := n) u) (fun i => c i • f i) s
  simp only [map_smul] at h
  exact h

/-! ## The devices -/

lemma devWires_apply (j : Fin m) (i : Fin (1 + q)) :
    devWires m q j i = Fin.append (fun _ : Fin 1 => Fin.castAdd q (Fin.rev j)) (Fin.natAdd m) i :=
  rfl

lemma append_comp_devWires (j : Fin m) (x : Qubits m) (u : Qubits q) :
    Fin.append x u ∘ devWires m q j = Fin.append ![x (Fin.rev j)] u := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Function.comp_apply, devWires_apply, Fin.append_left, Fin.append_left, Fin.append_left,
      Fin.fin_one_eq_zero i]
    rfl
  | right i =>
    rw [Function.comp_apply, devWires_apply, Fin.append_right, Fin.append_right, Fin.append_right]

lemma agree_devWires (j : Fin m) (x : Qubits m) (u u' : Qubits q) :
    Agree (devWires m q j) (Fin.append x u) (Fin.append x u') := by
  intro J hJ
  induction J using Fin.addCases with
  | left i => rw [Fin.append_left, Fin.append_left]
  | right i =>
    exact absurd (by rw [devWires_apply, Fin.append_right]) (hJ (Fin.natAdd 1 i))

lemma fill_devWires (j : Fin m) (x : Qubits m) (u u' : Qubits q) :
    fill (devWires m q j) (Fin.append ![x (Fin.rev j)] u') (Fin.append x u) = Fin.append x u' := by
  apply eq_of_agree_of_comp_eq (w := devWires m q j)
  · exact (agree_fill _ _ _).symm.trans (agree_devWires j x u u')
  · rw [fill_comp, append_comp_devWires]

/-- Device `j`, when it performs controlled-`V`, applies `V^{x_{m-1-j}}` to the target register
of `|x⟩|v⟩`. -/
lemma act_devCall (W : Fin m → Op (1 + q)) (V : Op q) (j : Fin m) (hW : W j = controlled V)
    (x : Qubits m) (v : State q) :
    act ((devCall m q j).eval (interp W)) (tensor (ket x) v) =
      tensor (ket x) (act (V ^ (x (Fin.rev j) : ℕ)) v) := by
  have he : (devCall m q j).eval (interp W) = embed (devWires m q j) (controlled V) := by
    rw [← hW]
    rfl
  rw [he]
  have hbasis : ∀ u : Qubits q, act (embed (devWires m q j) (controlled V)) (tensor (ket x) (ket u)) =
      tensor (ket x) (act (V ^ (x (Fin.rev j) : ℕ)) (ket u)) := by
    intro u
    rw [tensor_ket, act_embed_ket, append_comp_devWires]
    have hcol : ∀ v, controlled V v (Fin.append ![x (Fin.rev j)] u) =
        (tensor (ket ![x (Fin.rev j)]) (act (V ^ (x (Fin.rev j) : ℕ)) (ket u))) v := by
      intro v
      rw [← act_controlled_tensor, tensor_ket, act_ket]
    simp_rw [hcol]
    rw [sum_tensor_ket_single]
    simp_rw [fill_devWires, ← tensor_ket]
    rw [← tensor_sum_smul_right, ← eq_sum_ket]
  rw [eq_sum_ket v, tensor_sum_smul_right]
  simp only [map_sum, map_smul, hbasis]
  rw [tensor_sum_smul_right]

/-- `x = ∑_j 2^j x_{m-1-j}`: estimate bit `m - 1 - j` has weight `2^j`. -/
lemma toNat_eq_sum_rev (x : Qubits m) :
    toNat x = ((List.finRange m).map fun j : Fin m => 2 ^ (j : ℕ) * (x (Fin.rev j) : ℕ)).sum := by
  rw [← Fin.sum_univ_def]
  unfold CIRCUIT.toNat
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [mul_comm]
  congr 2
  omega

lemma act_powers_list (W : Fin m → Op (1 + q)) (U : Op q)
    (hW : ∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ))) (x : Qubits m) :
    ∀ (l : List (Fin m)) (v : State q),
      act (Circuit.eval (interp W) (l.map (devCall m q))) (tensor (ket x) v) =
        tensor (ket x) (act (U ^ (l.map fun j : Fin m => 2 ^ (j : ℕ) * (x (Fin.rev j) : ℕ)).sum) v)
  | [], v => by simp [Circuit.eval, act_one]
  | j :: l, v => by
    simp only [List.map_cons, Circuit.eval, List.sum_cons]
    rw [QFT.act_mul_apply, act_devCall W _ j (hW j), act_powers_list W U hW x l, ← pow_mul,
      ← QFT.act_mul_apply, ← pow_add, Nat.add_comm _ (2 ^ (j : ℕ) * (x (Fin.rev j) : ℕ))]

/-- The devices together are the conditional operator `∑_x |x⟩⟨x| ⊗ U^x` of KICKBACK. -/
lemma eval_powers (W : Fin m → Op (1 + q)) (U : Op q)
    (hW : ∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ))) :
    Program.eval W (powers m q) = condOp (fun x : Qubits m => U ^ toNat x) := by
  refine op_ext_ket fun z => ?_
  obtain ⟨x, u, rfl⟩ : ∃ x u, z = Fin.append x u := ⟨_, _, (eq_append_iff z _ _).2 ⟨rfl, rfl⟩⟩
  rw [← tensor_ket, act_condOp_tensor, toNat_eq_sum_rev]
  exact act_powers_list W U hW x _ (ket u)

/-! ## The Hadamards -/

lemma act_hadamards_list :
    ∀ (l : List (Fin m)), l.Nodup → ∀ w : Fin m → Fin 2 → ℂ,
      act (Circuit.eval (fun _ g => Gate.mat g) (l.map hInstr)) (prodState w) =
        prodState (fun t => if t ∈ l then hadamardMat *ᵥ w t else w t)
  | [], _, w => by simp [Circuit.eval, act_one]
  | t :: l, hl, w => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, Circuit.eval]
    rw [QFT.act_mul_apply, act_hInstr, act_hadamards_list l hl.2]
    congr 1
    funext i
    by_cases hi : i = t
    · subst hi
      simp [hl.1]
    · simp [hi, Function.update_of_ne hi]

/-- The product of the phase qubits `(|0⟩ + e^{2πi2^{m-1-ℓ}φ}|1⟩)/√2` is
`2^{-m/2} ∑_y e^{2πiφy}|y⟩` (CEMM (5.1)). -/
lemma prodState_qubitPhase_pow (φ : ℝ) :
    prodState (fun ℓ : Fin m => qubitPhase (2 ^ (m - 1 - (ℓ : ℕ)) * φ)) =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
        ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y := by
  ext x
  have hs : (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
      ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y) x =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (φ * toNat x)) := by
    simp [ket_apply]
  rw [hs, prodState_apply]
  simp only [qubitPhase_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [sqrt_two_pow]
    push_cast
    rw [inv_pow]
  · simp_rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_sum]
    congr 1
    have hT : ((toNat x : ℕ) : ℂ) = ∑ ℓ : Fin m, ((x ℓ : ℕ) : ℂ) * 2 ^ (m - 1 - (ℓ : ℕ)) := by
      simp [CIRCUIT.toNat]
    rw [hT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    push_cast
    ring

lemma eval_hLayer (W : Fin m → Op (1 + q)) :
    Program.eval W (hLayer m q) =
      reindex (Fin.appendEquiv m q) (Fin.appendEquiv m q)
        (Circuit.eval (fun _ g => Gate.mat g) (hadamards m) ⊗ₖ (1 : Op q)) := by
  rw [hLayer, AA.Program.eval_ofCircuit, Circuit.eval_mapWires_castAdd]

/-- The Hadamards make the estimate register uniform. -/
lemma act_hadamards_zero :
    act (Circuit.eval (fun _ g => Gate.mat g) (hadamards m)) (ket 0) =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ • ∑ y : Qubits m, ket y := by
  rw [ket_eq_prodState, hadamards, act_hadamards_list _ (List.nodup_finRange m)]
  have h0 := prodState_qubitPhase_pow (m := m) 0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at h0
  rw [← h0]
  congr 1
  funext t
  simp only [List.mem_finRange, if_true, Pi.zero_apply]
  rw [hadamardMat_mulVec_basisVec]
  simp

/-! ## The inverse QFT -/

lemma eval_iqft (W : Fin m → Op (1 + q)) :
    Program.eval W (iqft m q) =
      reindex (Fin.appendEquiv m q) (Fin.appendEquiv m q) ((qftOp m)ᴴ ⊗ₖ (1 : Op q)) := by
  obtain ⟨h1, h2, -⟩ := inverseCircuit m
  rw [iqft, AA.Program.eval_ofCircuit, Circuit.eval_mapWires_castAdd, h1, h2]

lemma sum_qubits_toNat {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ y : Qubits m, g (toNat y) = ∑ t ∈ Finset.range (2 ^ m), g t := by
  rw [← Fin.sum_univ_eq_sum_range, ← (labelEquiv m).sum_comp (fun i : Fin (2 ^ m) => g i)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [labelEquiv_apply]

/-- CEMM (5.2): `F^†` maps `2^{-m/2} ∑_y e^{2πiφy}|y⟩` to `∑_x a_x(φ)|x⟩`. -/
lemma act_iqft_phases (φ : ℝ) :
    act (qftOp m)ᴴ (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
        ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y) =
      ∑ x : Qubits m, amp m φ (toNat x) • ket x := by
  rw [map_smul, map_sum]
  simp_rw [map_smul, act_conjTranspose_qftOp_ket, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hss : ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ =
      ((2 : ℂ) ^ m)⁻¹ := by
    rw [← scale_two_pow, DFT.scale_mul_scale]
    push_cast
    rfl
  have hterm : ∀ y : Qubits m,
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) *
        (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
          DFT.root (2 ^ m) ^ (-((toNat y : ℤ) * (toNat x : ℤ))))) =
      ((2 : ℂ) ^ m)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((φ - (toNat x : ℕ) / 2 ^ m) * (toNat y : ℕ) : ℝ) : ℂ)) := by
    intro y
    rw [← hss, DFT.root, ← Complex.exp_int_mul]
    rw [show ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) *
        (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * Complex.exp (((-((toNat y : ℤ) * (toNat x : ℤ)) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ))))) =
        ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) *
            Complex.exp (((-((toNat y : ℤ) * (toNat x : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I / ((2 ^ m : ℕ) : ℂ)))) by ring]
    rw [← Complex.exp_add]
    congr 2
    have h2 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, amp]
  congr 1
  exact sum_qubits_toNat (fun t => Complex.exp (2 * Real.pi * Complex.I *
    (((φ - (toNat x : ℕ) / 2 ^ m) * t : ℝ) : ℂ)))

/-! ## The program on `|0⟩|ψ⟩` -/

lemma act_tensor_reindex_one {k : ℕ} (A : Op m) (u : State m) (v : State k) :
    act (reindex (Fin.appendEquiv m k) (Fin.appendEquiv m k) (A ⊗ₖ (1 : Op k))) (tensor u v) =
      tensor (act A u) v := by
  rw [act_reindex_kronecker, act_one]
  rfl

lemma run_hLayer (W : Fin m → Op (1 + q)) (ψ : State q) :
    (hLayer m q).run W (tensor (ket 0) ψ) =
      tensor (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ • ∑ y : Qubits m, ket y) ψ := by
  rw [AA.Program.run_eq, eval_hLayer, act_tensor_reindex_one, act_hadamards_zero]

lemma run_hLayer_powers {U : Op q} {W : Fin m → Op (1 + q)} {ψ : State q} {φ : ℝ}
    (hU : U ∈ unitaryGroup (Qubits q) ℂ) (hW : ∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ)))
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ) :
    (hLayer m q ++ powers m q).run W (tensor (ket 0) ψ) =
      tensor (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ •
        ∑ y : Qubits m, Complex.exp (2 * Real.pi * Complex.I * (φ * toNat y)) • ket y) ψ := by
  have h1 := run_hLayer W ψ
  rw [AA.Program.run_eq] at h1
  rw [AA.Program.run_eq, AA.Program.eval_append, QFT.act_mul_apply, h1, eval_powers W U hW,
    Finset.smul_sum]
  have hfam := kickback_family m q (fun x : Qubits m => U ^ toNat x) ψ
    (fun x => (toNat x : ℝ) * φ) (fun x => pow_mem hU _)
    (fun x => by rw [(kickback_pow q U ψ φ hU hψ (toNat x)).1]; push_cast; ring_nf)
    (fun _ => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹)
  rw [hfam, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul]
  congr 2
  push_cast
  ring_nf

lemma run_qpe {U : Op q} {W : Fin m → Op (1 + q)} {ψ : State q} {φ : ℝ}
    (hU : U ∈ unitaryGroup (Qubits q) ℂ) (hW : ∀ j : Fin m, W j = controlled (U ^ 2 ^ (j : ℕ)))
    (hψ : act U ψ = Complex.exp (2 * Real.pi * Complex.I * φ) • ψ) :
    (qpeProgram m q).run W (tensor (ket 0) ψ) =
      tensor (∑ x : Qubits m, amp m φ (toNat x) • ket x) ψ := by
  have h1 := run_hLayer_powers (m := m) hU hW hψ
  rw [AA.Program.run_eq] at h1
  rw [qpeProgram, AA.Program.run_eq, AA.Program.eval_append, QFT.act_mul_apply, h1, eval_iqft,
    act_tensor_reindex_one, act_iqft_phases]

end

end QCertBench.QPE
