import QCertBench.QSVT.Blocks
import QCertBench.CIRCUIT.Circuits
import QCertBench.CIRCUIT.Gates

/-!
# QSVT: Lemma 19, the circuit of Figure 1

* `cNot_mem_unitaryGroup`, `cNot_tensor`: `C_ΠNOT` (Definition 2) on `|b⟩ ⊗ v` is
  `|b+1⟩ ⊗ Πv + |b⟩ ⊗ (I−Π)v`.
* `act_phaseProg`: Figure 1b.
* `progL`, `prog_eq_progL`: Figure 1d by the recursion of `alt`.
* `act_progL`, `counts_progL`, `lemma19`: `prog Φ` is `|b⟩ ⊗ U_{(−1)^bΦ}`, and the counts of the same
  list.
-/

namespace QCertBench.QSVT

open scoped InnerProductSpace Kronecker
open QCertBench.CIRCUIT Matrix

noncomputable section

set_option linter.unusedSectionVars false

variable {s : ℕ}

/-! ### Registers -/

theorem tensor_add_right {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp [tensor_apply, mul_add]

theorem act_sub' {n : ℕ} (A B : Op n) : act (A - B) = act A - act B :=
  map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) A B

theorem starProj_act {P : Op s} (h : IsProjOp P) : IsStarProjection (act P) := by
  refine ⟨?_, ?_⟩
  · show act P * act P = act P
    rw [← act_mul, h.1]
  · show star (act P) = act P
    rw [star_act, h.2]

theorem unitary_act {U : Op s} (h : U ∈ unitaryGroup (Qubits s) ℂ) :
    act U ∈ unitary (State s →L[ℂ] State s) := by
  have h' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at h
  refine ⟨?_, ?_⟩
  · rw [star_act, ← act_mul, h', act_one]
  · rw [star_act, ← act_mul, h, act_one]

/-! ### The gates -/

theorem add_one_add_one (b : Fin 2) : b + 1 + 1 = b := by
  fin_cases b <;> rfl

theorem sign_add_one (b : Fin 2) : (-1 : ℝ) ^ ((b + 1 : Fin 2) : ℕ) = -(-1) ^ (b : ℕ) := by
  fin_cases b <;> simp

/-- `X|b⟩ = |b+1⟩`. -/
theorem act_X_ket (b : Fin 2) : act (op1 pauliXMat) (ket ![b]) = ket ![b + 1] := by
  rw [act_op1_ket]
  fin_cases b <;> simp [pauliXMat]

/-- `e^{−iφσ_z}|b⟩ = e^{−i(−1)^bφ}|b⟩`. -/
theorem act_rz_ket (φ : ℝ) (b : Fin 2) :
    act (op1 (QSPCHAR.phase (-φ))) (ket ![b]) =
      Complex.exp (-((((-1) ^ (b : ℕ) * φ : ℝ) : ℂ) * Complex.I)) • ket ![b] := by
  rw [act_op1_ket]
  fin_cases b <;> simp [QSPCHAR.phase]

/-- Definition 2's matrix before the reindexing. -/
def cNotCore (P : Op s) : Matrix (Qubits 1 × Qubits s) (Qubits 1 × Qubits s) ℂ :=
  op1 pauliXMat ⊗ₖ P + (1 : Op 1) ⊗ₖ (1 - P)

theorem cNot_eq (P : Op s) :
    cNot P = reindex (Fin.appendEquiv 1 s) (Fin.appendEquiv 1 s) (cNotCore P) := rfl

theorem cNot_eq_add (P : Op s) :
    cNot P = reindex (Fin.appendEquiv 1 s) (Fin.appendEquiv 1 s) (op1 pauliXMat ⊗ₖ P) +
      reindex (Fin.appendEquiv 1 s) (Fin.appendEquiv 1 s) ((1 : Op 1) ⊗ₖ (1 - P)) := by
  ext x y
  simp [cNot]

theorem cNotCore_mul_self {P : Op s} (h : IsProjOp P) : cNotCore P * cNotCore P = 1 := by
  have hX : op1 pauliXMat * op1 pauliXMat = 1 := by
    rw [← op1_mul, pauliXMat_mul_self, op1_one]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, h.1, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, h.1, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, mul_one, hQP, sub_zero]
  rw [cNotCore, add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hX, h.1, hPQ, hQP, hQQ, kronecker_zero,
    kronecker_zero, add_zero, zero_add, one_mul, ← kronecker_add]
  simp

theorem cNotCore_conjTranspose {P : Op s} (h : IsProjOp P) : (cNotCore P)ᴴ = cNotCore P := by
  rw [cNotCore, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    ← op1_conjTranspose, pauliXMat_conjTranspose, h.2, conjTranspose_sub, conjTranspose_one, h.2,
    conjTranspose_one]

/-- `C_ΠNOT` is unitary (Definition 2). -/
theorem cNot_mem_unitaryGroup {P : Op s} (h : IsProjOp P) :
    cNot P ∈ unitaryGroup (Qubits (1 + s)) ℂ := by
  have hH : (cNot P)ᴴ = cNot P := by
    rw [cNot_eq, reindex_apply, conjTranspose_submatrix, cNotCore_conjTranspose h]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hH, cNot_eq, reindex_mul_reindex,
    cNotCore_mul_self h]
  simp

/-- **`C_ΠNOT` on a basis state of the ancilla.** -/
theorem cNot_tensor (P : Op s) (b : Fin 2) (v : State s) :
    act (cNot P) (tensor (ket ![b]) v) =
      tensor (ket ![b + 1]) (act P v) + tensor (ket ![b]) (act (1 - P) v) := by
  rw [cNot_eq_add, act_add]
  show act _ _ + act _ _ = _
  rw [act_reindex_kronecker, act_reindex_kronecker, act_X_ket, act_one]
  rfl

/-! ### One instruction -/

variable {U CPi CPit : Op _}

theorem act_onSystem (U : Op s) (CPi CPit : Op (1 + s)) (g : Sym s s) (u : State 1) (v : State s) :
    act ((onSystem g).eval (Sym.mat U CPi CPit)) (tensor u v) =
      tensor u (act (Sym.mat U CPi CPit s g) v) := by
  show act (embed (Fin.natAddEmb 1) (Sym.mat U CPi CPit s g)) _ = _
  rw [embed_natAddEmb, act_reindex_kronecker, act_one]
  rfl

theorem eval_onAll (U : Op s) (CPi CPit : Op (1 + s)) (g : Sym s (1 + s)) :
    (onAll g).eval (Sym.mat U CPi CPit) = Sym.mat U CPi CPit (1 + s) g :=
  embed_refl _

theorem act_onAncilla_rz (U : Op s) (CPi CPit : Op (1 + s)) (φ : ℝ) (b : Fin 2) (v : State s) :
    act ((onAncilla (Sym.rz φ)).eval (Sym.mat U CPi CPit)) (tensor (ket ![b]) v) =
      Complex.exp (-((((-1) ^ (b : ℕ) * φ : ℝ) : ℂ) * Complex.I)) • tensor (ket ![b]) v := by
  show act (embed (Fin.castAddEmb s) (op1 (QSPCHAR.phase (-φ)))) _ = _
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, act_rz_ket, tensor_smul_left]
  rfl

theorem act_onAncilla_rz_smul (U : Op s) (CPi CPit : Op (1 + s)) (φ : ℝ) (b : Fin 2) (v : State s) :
    act ((onAncilla (Sym.rz φ)).eval (Sym.mat U CPi CPit)) (tensor (ket ![b]) v) =
      tensor (ket ![b]) (Complex.exp (-((((-1) ^ (b : ℕ) * φ : ℝ) : ℂ) * Complex.I)) • v) := by
  rw [act_onAncilla_rz, tensor_smul_right]

/-! ### Figure 1b -/

/-- **Figure 1b**: `C_ΠNOT`, `e^{−iφσ_z}`, `C_ΠNOT` on `|b⟩ ⊗ v` is `|b⟩ ⊗ e^{(−1)^b iφ(2Π−I)}v`. -/
theorem act_phaseProg {Q : Op s} (hQ : IsProjOp Q) (U : Op s) (CPi CPit : Op (1 + s))
    (g : Sym s (1 + s)) (hg : Sym.mat U CPi CPit (1 + s) g = cNot Q) (φ : ℝ) (b : Fin 2)
    (v : State s) :
    act (Circuit.eval (Sym.mat U CPi CPit) (phaseProg g φ)) (tensor (ket ![b]) v) =
      tensor (ket ![b]) (phaseOp (act Q) ((-1) ^ (b : ℕ) * φ) v) := by
  have hstar := starProj_act hQ
  have hev : Circuit.eval (Sym.mat U CPi CPit) (phaseProg g φ) =
      cNot Q * (onAncilla (Sym.rz φ)).eval (Sym.mat U CPi CPit) * cNot Q := by
    simp [phaseProg, Circuit.eval, eval_onAll, hg]
  set P := act Q with hPdef
  have hPP : ∀ w, P (P w) = P w := proj_proj hstar
  have hsub : ∀ w, act (1 - Q) w = (1 - P) w := by
    intro w
    rw [act_sub', act_one]
  have hQQ : ∀ w, P ((1 - P) w) = 0 := proj_compl_proj hstar
  have hQ' : ∀ w, (1 - P) (P w) = 0 := by
    intro w
    simp [hPP]
  have hQ'' : ∀ w, (1 - P) ((1 - P) w) = (1 - P) w := by
    intro w
    have : (1 - P) ((1 - P) w) = (1 - P) w - P ((1 - P) w) := by simp
    rw [this, hQQ, sub_zero]
  rw [hev, act_mul, act_mul, mul_apply_eq_comp, mul_apply_eq_comp, cNot_tensor, hsub, map_add,
    act_onAncilla_rz_smul, act_onAncilla_rz_smul, map_add, cNot_tensor, cNot_tensor, hsub, hsub,
    map_smul, map_smul, map_smul, map_smul, hPP, hQ', hQQ, hQ'', add_one_add_one, sign_add_one,
    smul_zero, smul_zero]
  have h0 : tensor (ket ![b + 1]) (0 : State s) = 0 := by
    have := tensor_smul_right (0 : ℂ) (ket ![b + 1]) (0 : State s)
    simpa using this
  rw [h0, add_zero, zero_add, ← tensor_add_right, phaseOp_eq _ _ hstar]
  congr 1
  simp only [_root_.add_apply, _root_.smul_apply]
  congr 2
  push_cast
  ring_nf

/-! ### Figure 1d by recursion -/

/-- Figure 1d in time order, by a recursion on the list of phases from `φ₁`. -/
def progL : List ℝ → Circuit (Sym s) (1 + s)
  | [] => []
  | φ :: L =>
    progL L ++
      if Even L.length then onSystem .U :: phaseProg .cPit φ
      else onSystem .Udag :: phaseProg .cPi φ

theorem prog_eq_progL : ∀ {n : ℕ} (Φ : Fin n → ℝ), prog (s := s) Φ = progL (List.ofFn Φ) := by
  intro n
  induction n with
  | zero => intro Φ; simp [prog, progL]
  | succ n ih =>
    intro Φ
    rw [List.ofFn_succ, progL, ← ih, prog, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last, Fin.rev_last,
      List.length_ofFn]
    congr 1
    refine List.flatMap_congr fun t _ => ?_
    simp [Fin.rev_castSucc]

/-- `(−1)^b φ`. -/
def signPh (b : Fin 2) (φ : ℝ) : ℝ := (-1) ^ (b : ℕ) * φ

/-- **The program is `|b⟩ ⊗ U_{(−1)^bΦ}`,** by the recursion. -/
theorem act_progL (U Pi Pit : Op s) (hPi : IsProjOp Pi) (hPit : IsProjOp Pit) (L : List ℝ)
    (b : Fin 2) (v : State s) :
    act (Circuit.eval (Sym.mat U (cNot Pi) (cNot Pit)) (progL L)) (tensor (ket ![b]) v) =
      tensor (ket ![b]) (alt (act U) (act Pi) (act Pit) (L.map (signPh b)) v) := by
  induction L generalizing v with
  | nil =>
    simp [progL, alt_nil, act_one]
  | cons φ L ih =>
    have hlen : (L.map (signPh b)).length = L.length := by simp
    rw [progL, Circuit.eval_append, act_mul, mul_apply_eq_comp, ih]
    by_cases hL : Even L.length
    · rw [ite_eq_left hL, List.map_cons, alt_cons_even _ _ _ _ (by rwa [hlen]), Circuit.eval_cons, act_mul,
        mul_apply_eq_comp, act_onSystem, act_phaseProg hPit U (cNot Pi) (cNot Pit) Sym.cPit rfl]
      rfl
    · rw [ite_eq_right hL, List.map_cons, alt_cons_odd _ _ _ _ (by rwa [hlen]), Circuit.eval_cons, act_mul,
        mul_apply_eq_comp, act_onSystem, act_phaseProg hPi U (cNot Pi) (cNot Pit) Sym.cPi rfl]
      show _ = tensor _ (phaseOp (act Pi) _ (star (act U) (alt _ _ _ _ v)))
      rw [star_act]
      rfl

/-! ### The counts -/

theorem count_append (p : ∀ k, Sym s k → Bool) (C₁ C₂ : Circuit (Sym s) (1 + s)) :
    Circuit.count p (C₁ ++ C₂) = Circuit.count p C₁ + Circuit.count p C₂ :=
  List.countP_append

/-- **The counts of the same list.** -/
theorem counts_progL (L : List ℝ) :
    countU (progL (s := s) L) = (L.length + 1) / 2 ∧ countUdag (progL (s := s) L) = L.length / 2 ∧
    countRz (progL (s := s) L) = L.length ∧ countPi (progL (s := s) L) = 2 * (L.length / 2) ∧
    countPit (progL (s := s) L) = 2 * ((L.length + 1) / 2) ∧
    Circuit.size (progL (s := s) L) = 4 * L.length := by
  induction L with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons φ L ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have hsize : ∀ C₁ C₂ : Circuit (Sym s) (1 + s),
        Circuit.size (C₁ ++ C₂) = Circuit.size C₁ + Circuit.size C₂ :=
      fun _ _ => List.length_append
    simp only [progL, List.length_cons, countU, countUdag, countRz, countPi, countPit,
      count_append, hsize] at *
    by_cases hL : Even L.length
    · obtain ⟨m, hm⟩ := hL
      have hL' : Even L.length := ⟨m, hm⟩
      rw [ite_eq_left hL']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        [rw [h1]; rw [h2]; rw [h3]; rw [h4]; rw [h5]; rw [h6]] <;>
        (have e : ∀ a b : ℕ, a = b → a = b := fun _ _ h => h) <;>
        simp only [Circuit.count, Circuit.size, onSystem, phaseProg, onAll, onAncilla,
          List.countP_cons, List.countP_nil, List.length_cons, List.length_nil] <;>
        simp <;> omega
    · have hodd := Nat.not_even_iff_odd.mp hL
      obtain ⟨m, hm⟩ := hodd
      rw [ite_eq_right hL]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        [rw [h1]; rw [h2]; rw [h3]; rw [h4]; rw [h5]; rw [h6]] <;>
        simp only [Circuit.count, Circuit.size, onSystem, phaseProg, onAll, onAncilla,
          List.countP_cons, List.countP_nil, List.length_cons, List.length_nil] <;>
        simp <;> omega

/-! ### Lemma 19 -/

/-- **GSLW Lemma 19**, its first sentence, with Definition 2 and Figure 1. -/
theorem lemma19 : Lemma19 := by
  intro s U Pi Pit _ hPi hPit
  refine ⟨cNot_mem_unitaryGroup hPi, fun b φ v => act_phaseProg hPi U _ _ Sym.cPi rfl φ b v,
    fun n Φ => ?_⟩
  have hcounts := counts_progL (s := s) (List.ofFn Φ)
  simp only [List.length_ofFn] at hcounts
  rw [prog_eq_progL]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcounts
  refine ⟨fun b v => ?_, h1, h2, h3, h4, h5, h6⟩
  rw [act_progL U Pi Pit hPi hPit, Uphi_eq_alt]
  congr 3
  rw [List.map_ofFn]
  rfl

end

end QCertBench.QSVT
