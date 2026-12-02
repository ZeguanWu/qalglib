import QCertBench.SSOORACLE.YAct
import QCertBench.LTQLSP.Encode
import QCertBench.SSOORACLE.Sanity

/-!
# SSOORACLE: `C = O_val M O_val` (Eqs. (45)–(47); issue SSO-21)

General tools first: a norm-preserving operator is unitary (`mem_unitaryGroup_of_norm`), so the
operator of a clean implementation by a unitary program is unitary (`isU_of_cleanImpl`); a box whose
column on a basis state is a finite sum of basis states (`act_embed_ket_of_sum`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-! ## Unitary operators from clean implementations -/

lemma mem_unitaryGroup_of_norm {m : ℕ} (U : Op m) (h : ∀ ψ : State m, ‖act U ψ‖ = ‖ψ‖) :
    U ∈ unitaryGroup (Qubits m) ℂ := by
  have hin := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (act U)).1 h
  rw [mem_unitaryGroup_iff']
  ext x y
  have hxy := hin (ket x) (ket y)
  rw [act_ket, act_ket, PiLp.inner_apply, PiLp.inner_apply] at hxy
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hL : ∀ j, star U x j * U j y = inner ℂ (U j x) (U j y) := fun j => by
    rw [Matrix.star_apply, RCLike.inner_apply, mul_comm]
    rfl
  have hR : ∑ k, inner ℂ ((ket x : State m) k) ((ket y : State m) k) = if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases h' : x = y <;> simp [ket_apply, RCLike.inner_apply, h']
    · intro k _ hk
      simp [ket_apply, RCLike.inner_apply, hk]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  rw [Finset.sum_congr rfl fun j _ => hL j]
  exact hxy.trans hR

lemma isU_of_cleanImpl {G : ℕ → Type} {I : ∀ k, G k → Op k} {m w : ℕ} {C : Circuit G (m + w)}
    {U : Op m} (h : MCGATE.CleanImpl I C U) (hC : Circuit.eval I C ∈ unitaryGroup (Qubits (m + w)) ℂ) :
    U ∈ unitaryGroup (Qubits m) ℂ := by
  apply mem_unitaryGroup_of_norm
  intro ψ
  have h1 := LTQLSP.norm_act_mem hC (tensor ψ (ket 0))
  rw [h ψ, norm_tensor, norm_tensor] at h1
  have hk : ‖(ket (0 : Qubits w) : State w)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Finset.sum_eq_single (0 : Qubits w)]
    · simp [ket_apply]
    · intro b _ hb
      simp [ket_apply, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hk, mul_one, mul_one] at h1
  exact h1

/-! ## Boxes with a finite sum as column -/

lemma act_embed_ket_of_sum {k N : ℕ} {ι : Type*} (e : Fin k ↪ Fin N) {U : Op k} {y : Qubits N}
    (s : Finset ι) (c : ι → ℂ) (a : ι → Qubits k)
    (h : act U (ket (y ∘ e)) = ∑ t ∈ s, c t • ket (a t)) :
    act (embed e U) (ket y) = ∑ t ∈ s, c t • ket (fill e (a t) y) := by
  have hent : ∀ z, U z (y ∘ e) = ∑ t ∈ s, if z = a t then c t else 0 := by
    intro z
    have := congrArg (fun φ : State k => φ z) h
    simpa [act_ket, ket_apply, Finset.sum_apply] using this
  ext x
  rw [act_ket]
  show embed e U x y = _
  rw [embed_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hA : Agree e x y
  · rw [ite_eq_left hA, hent]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hiff : x = fill e (a t) y ↔ x ∘ e = a t := by
      constructor
      · rintro rfl
        exact fill_comp e _ y
      · intro h'
        rw [← h', fill_of_agree hA.symm]
    by_cases hx : x ∘ e = a t
    · rw [ite_eq_left hx, ite_eq_left (hiff.2 hx)]
    · rw [ite_eq_right hx, ite_eq_right fun h' => hx (hiff.1 h')]
  · rw [ite_eq_right hA]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [ite_eq_right]
    rintro rfl
    exact hA (agree_fill e _ y).symm


/-! ## CNOT on basis states -/

lemma act_cnot {N : ℕ} {c t : Fin N} (h : c ≠ t) (y : Qubits N) :
    act (MBU.gateOp (MCGATE.ctrlC Gate.X c t)) (ket y) = ket (Function.update y t (y t + y c)) := by
  rw [MCGATE.gateOp_ctrlC_fib Gate.X h, show MCGATE.m2 Gate.X = pauliXMat by ext a b; rfl,
    EXACTUNIV.fib_X_eq_perm t (fun y => y c = 1) (fun y b => by rw [Function.update_of_ne h]),
    MCGATE.act_perm_ket]
  congr 1
  rcases EXACTUNIV.fin2_cases (y c) with hc | hc
  · rw [ite_eq_right (by rw [hc]; decide), hc, add_zero, Function.update_eq_self]
  · rw [ite_eq_left hc, hc]

/-! ## The registers of `C` -/

variable {n p w : ℕ}

/-- `q₄`, the last qubit of `R₁R₂q₃q₄`. -/
def q4 (n : ℕ) : Fin (Rg n) := Fin.natAdd (1 + n) (Fin.natAdd (1 + n) (1 : Fin 2))

/-- The work register of `C`: copies of `β`, `τ`, the value register, the target, `M`'s work. -/
abbrev WC (p w : ℕ) : ℕ := ((1 + 1 + p) + 1) + w

/-- A label of `R₁R₂q₃q₄` and the work register of `C`. -/
def flab (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    Qubits (Rg n + WC p w) :=
  Fin.append x (Fin.append (Fin.append (mIn b1 b2 V) ![u]) 0)

def cB (n p w : ℕ) : Fin (Rg n + WC p w) :=
  Fin.natAdd (Rg n) (Fin.castAdd w (Fin.castAdd 1 (Fin.castAdd p (Fin.castAdd 1 (0 : Fin 1)))))
def cT (n p w : ℕ) : Fin (Rg n + WC p w) :=
  Fin.natAdd (Rg n) (Fin.castAdd w (Fin.castAdd 1 (Fin.castAdd p (Fin.natAdd 1 (0 : Fin 1)))))
def cU (n p w : ℕ) : Fin (Rg n + WC p w) :=
  Fin.natAdd (Rg n) (Fin.castAdd w (Fin.natAdd (1 + 1 + p) (0 : Fin 1)))
def dB (n p w : ℕ) : Fin (Rg n + WC p w) := Fin.castAdd (WC p w) (yb n)
def dT (n p w : ℕ) : Fin (Rg n + WC p w) := Fin.castAdd (WC p w) (yt n)
def dQ (n p w : ℕ) : Fin (Rg n + WC p w) := Fin.castAdd (WC p w) (q4 n)

/-- The value oracle on `(j, i, V)`. -/
def eV (n p w : ℕ) : Fin ((n + n) + p) ↪ Fin (Rg n + WC p w) :=
  MCGATE.sumEmb (ejr n) (((Fin.natAddEmb (1 + 1)).trans (Fin.castAddEmb 1)).trans (Fin.castAddEmb w))

/-- `CNOT` from `c` to `t`. -/
abbrev cnot {N : ℕ} (c t : Fin N) : Circuit Gate N := MCGATE.ctrlC Gate.X c t

def preC (n p w : ℕ) : Circuit Gate (Rg n + WC p w) :=
  cnot (dB n p w) (cB n p w) ++ cnot (dT n p w) (cT n p w) ++ cnot (dQ n p w) (cU n p w) ++
    cnot (cU n p w) (dQ n p w)

def postC (n p w : ℕ) : Circuit Gate (Rg n + WC p w) :=
  cnot (cU n p w) (dQ n p w) ++ cnot (dQ n p w) (cU n p w) ++ cnot (dT n p w) (cT n p w) ++
    cnot (dB n p w) (cB n p w)

/-- **`C = O_val M O_val`**, with copies of `β`, `τ` and of the target in the work register so that
`M` acts on the work register only. -/
def cProg (n p : ℕ) (M : Circuit Gate (WC p w)) : Program Box (size n p) access (Rg n + WC p w) :=
  Program.ofCircuit (preC n p w) ++
    [(⟨Sum.inr ⟨Box.val, BoxSym.fwd⟩, eV n p w⟩ : Instr (QSym Box (size n p) access) _)] ++
    Program.ofCircuit (M.mapWires (Fin.natAddEmb (Rg n))) ++
    [(⟨Sum.inr ⟨Box.val, BoxSym.fwd⟩, eV n p w⟩ : Instr (QSym Box (size n p) access) _)] ++
    Program.ofCircuit (postC n p w)



/-! ### `flab` under the gates of `C` -/

lemma upd1 (b v : Fin 2) : Function.update (![b] : Qubits 1) 0 v = ![v] := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

lemma flab_dB (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (dB n p w) = x (yb n) := by
  simp [flab, dB]

lemma flab_dT (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (dT n p w) = x (yt n) := by
  simp [flab, dT]

lemma flab_dQ (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (dQ n p w) = x (q4 n) := by
  simp [flab, dQ]

lemma flab_cB (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (cB n p w) = b1 := by
  simp [flab, cB, mIn]
  rfl

lemma flab_cT (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (cT n p w) = b2 := by
  simp [flab, cT, mIn]
  rfl

lemma flab_cU (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u (cU n p w) = u := by
  simp [flab, cU]

lemma upd_flab_cB (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u v : Fin 2) :
    Function.update (flab (w := w) x b1 b2 V u) (cB n p w) v = flab x v b2 V u := by
  rw [flab, cB, Sanity.update_append_right, Sanity.update_append_left, Sanity.update_append_left,
    mIn, Sanity.update_append_left, Sanity.update_append_left, upd1]
  rfl

lemma upd_flab_cT (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u v : Fin 2) :
    Function.update (flab (w := w) x b1 b2 V u) (cT n p w) v = flab x b1 v V u := by
  rw [flab, cT, Sanity.update_append_right, Sanity.update_append_left, Sanity.update_append_left,
    mIn, Sanity.update_append_left, Sanity.update_append_right, upd1]
  rfl

lemma upd_flab_cU (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u v : Fin 2) :
    Function.update (flab (w := w) x b1 b2 V u) (cU n p w) v = flab x b1 b2 V v := by
  rw [flab, cU, Sanity.update_append_right, Sanity.update_append_left, Sanity.update_append_right,
    upd1]
  rfl

lemma upd_flab_dQ (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u v : Fin 2) :
    Function.update (flab (w := w) x b1 b2 V u) (dQ n p w) v =
      flab (Function.update x (q4 n) v) b1 b2 V u := by
  rw [flab, dQ, Sanity.update_append_left]
  rfl

lemma ne_dB_cB : dB n p w ≠ cB n p w := fun h => by
  have := congrArg Fin.val h
  simp [dB, cB, yb] at this

lemma ne_dT_cT : dT n p w ≠ cT n p w := fun h => by
  have := congrArg Fin.val h
  simp [dT, cT, yt, Rg, SSOLCU.L] at this
  omega

lemma ne_dQ_cU : dQ n p w ≠ cU n p w := fun h => by
  have := congrArg Fin.val h
  simp [dQ, cU, q4, Rg, SSOLCU.L] at this
  omega

lemma q4_ne_yb : q4 n ≠ yb n := fun h => by
  have := congrArg Fin.val h
  simp [q4, yb, Rg, SSOLCU.L] at this

lemma q4_ne_yt : q4 n ≠ yt n := fun h => by
  have := congrArg Fin.val h
  simp [q4, yt, Rg, SSOLCU.L] at this

lemma q4_ne_yj (i : Fin n) : q4 n ≠ yj i := fun h => by
  have := congrArg Fin.val h
  simp [q4, yj, Rg, SSOLCU.L] at this
  omega

lemma q4_ne_yr (i : Fin n) : q4 n ≠ yr i := fun h => by
  have := congrArg Fin.val h
  simp [q4, yr, Rg, SSOLCU.L] at this
  omega

lemma act_cnot_dB_cB (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    act (MBU.gateOp (cnot (dB n p w) (cB n p w))) (ket (flab x b1 b2 V u)) =
      ket (flab x (b1 + x (yb n)) b2 V u) := by
  rw [act_cnot ne_dB_cB, flab_cB, flab_dB, upd_flab_cB]

lemma act_cnot_dT_cT (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    act (MBU.gateOp (cnot (dT n p w) (cT n p w))) (ket (flab x b1 b2 V u)) =
      ket (flab x b1 (b2 + x (yt n)) V u) := by
  rw [act_cnot ne_dT_cT, flab_cT, flab_dT, upd_flab_cT]

lemma act_cnot_dQ_cU (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    act (MBU.gateOp (cnot (dQ n p w) (cU n p w))) (ket (flab x b1 b2 V u)) =
      ket (flab x b1 b2 V (u + x (q4 n))) := by
  rw [act_cnot ne_dQ_cU, flab_cU, flab_dQ, upd_flab_cU]

lemma act_cnot_cU_dQ (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    act (MBU.gateOp (cnot (cU n p w) (dQ n p w))) (ket (flab x b1 b2 V u)) =
      ket (flab (Function.update x (q4 n) (x (q4 n) + u)) b1 b2 V u) := by
  rw [act_cnot (Ne.symm ne_dQ_cU), flab_cU, flab_dQ, upd_flab_dQ]



/-! ### The value oracle, `M`, and `fib` on basis states -/

/-- The row and column labels `j`, `i` of a label of `R₁R₂q₃q₄`. -/
def jx (x : Qubits (Rg n)) : Qubits n := fun k => x (yj k)
def ix (x : Qubits (Rg n)) : Qubits n := fun k => x (yr k)

lemma comp_ejr (x : Qubits (Rg n)) : x ∘ ejr n = Fin.append (jx x) (ix x) := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    rw [Function.comp_apply, ejr, MCGATE.sumEmb_castAdd, Fin.append_left]
    rfl
  | right k =>
    rw [Function.comp_apply, ejr, MCGATE.sumEmb_natAdd, Fin.append_right]
    rfl

lemma flab_comp_eV (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    flab (w := w) x b1 b2 V u ∘ eV n p w = Fin.append (Fin.append (jx x) (ix x)) V := by
  rw [flab, eV, MCGATE.append_comp_sumEmb, comp_ejr]
  congr 1
  show ((Fin.append (Fin.append (mIn b1 b2 V) ![u]) (0 : Qubits w) ∘ Fin.castAddEmb w) ∘
    Fin.castAddEmb 1) ∘ Fin.natAddEmb (1 + 1) = V
  rw [append_comp_castAddEmb, append_comp_castAddEmb, mIn, append_comp_natAddEmb]

lemma fill_eV_flab (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V V' : Qubits p) (u : Fin 2) :
    fill (eV n p w) (Fin.append (Fin.append (jx x) (ix x)) V') (flab x b1 b2 V u) =
      flab x b1 b2 V' u := by
  rw [flab, eV, fill_sumEmb, ← comp_ejr, fill_of_agree (fun _ _ => rfl), fill_trans, fill_trans,
    append_comp_castAddEmb, append_comp_castAddEmb, mIn, fill_natAddEmb, fill_castAddEmb,
    fill_castAddEmb]
  rfl

lemma act_Oval_flab {O : Op ((n + n) + p)} {c : Qubits n → Qubits n → Qubits p}
    (hO : ∀ j i z, act O (ket (Fin.append (Fin.append j i) z)) =
      ket (Fin.append (Fin.append j i) (fun k => z k + c j i k)))
    (x : Qubits (Rg n)) (b1 b2 : Fin 2) (V : Qubits p) (u : Fin 2) :
    act (embed (eV n p w) O) (ket (flab x b1 b2 V u)) =
      ket (flab x b1 b2 (fun k => V k + c (jx x) (ix x) k) u) := by
  rw [act_embed_ket_of_eq (eV n p w) (by rw [flab_comp_eV]; exact hO _ _ _), fill_eV_flab]

lemma act_op1_ket (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2) :
    act (op1 A) (ket ![u]) = A 0 u • ket ![0] + A 1 u • ket ![1] := by
  ext z
  rw [act_ket, qubits1_eq z]
  rcases EXACTUNIV.fin2_cases (z 0) with h | h <;> rw [h] <;> simp [op1, ket_apply]

lemma act_M_flab {M : Circuit Gate (WC p w)} {R : Matrix (Fin 2) (Fin 2) ℂ} {β τ : Fin 2}
    {z : Qubits p}
    (hR : ∀ u : Fin 2, act (Circuit.eval MCGATE.gateI M)
      (tensor (tensor (ket (mIn β τ z)) (ket ![u])) (ket 0)) =
        tensor (tensor (ket (mIn β τ z)) (act (op1 R) (ket ![u]))) (ket 0))
    (x : Qubits (Rg n)) (u : Fin 2) :
    act (MBU.gateOp (M.mapWires (Fin.natAddEmb (Rg n)))) (ket (flab x β τ z u)) =
      R 0 u • ket (flab x β τ z 0) + R 1 u • ket (flab x β τ z 1) := by
  rw [MBU.gateOp, AE.eval_mapWires, DENSITY.embed_natAddEmb_eq_kron, flab, ← tensor_ket,
    LTQLSP.act_kron, act_one_apply, ← tensor_ket, ← tensor_ket]
  rw [show Circuit.eval (fun _ g => g.mat) M = Circuit.eval MCGATE.gateI M from rfl, hR u,
    act_op1_ket, tensor_add_right', tensor_smul_right, tensor_smul_right, tensor_add_left,
    tensor_smul_left, tensor_smul_left, tensor_add_right', tensor_smul_right, tensor_smul_right]
  simp only [tensor_ket, flab]

lemma act_fib_ket {N : ℕ} (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) (x : Qubits N) :
    act (EXACTUNIV.fib t F) (ket x) =
      F (Function.update x t 0) 0 (x t) • ket (Function.update x t 0) +
        F (Function.update x t 0) 1 (x t) • ket (Function.update x t 1) := by
  ext z
  rw [act_ket]
  simp only [PiLp.add_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  rw [EXACTUNIV.fib_apply]
  have hne : Function.update x t 0 ≠ Function.update x t 1 := fun h => by
    simpa using congrFun h t
  by_cases hA : EXACTUNIV.AgreeOff t z x
  · obtain ⟨b, rfl⟩ : ∃ b, z = Function.update x t b :=
      ⟨z t, EXACTUNIV.eq_update_of_agree hA⟩
    rw [ite_eq_left hA]
    rcases EXACTUNIV.fin2_cases b with rfl | rfl <;>
      simp [hne, Ne.symm hne]
  · rw [ite_eq_right hA]
    have h0 : ∀ b, z ≠ Function.update x t b := fun b h =>
      hA (h ▸ EXACTUNIV.agreeOff_update t x b)
    simp [h0]



/-! ### `C` as a clean implementation -/

lemma fin2_add_self (a : Fin 2) : a + a = 0 := by
  rcases EXACTUNIV.fin2_cases a with rfl | rfl <;> rfl

lemma flab_zero (x : Qubits (Rg n)) : flab (w := w) x 0 0 (0 : Qubits p) 0 = Fin.append x 0 := by
  rw [flab]
  congr 1
  funext k
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left, mIn]
      induction k using Fin.addCases with
      | left k =>
        rw [Fin.append_left]
        induction k using Fin.addCases with
        | left k =>
          obtain rfl : k = 0 := Subsingleton.elim _ _
          rfl
        | right k =>
          obtain rfl : k = 0 := Subsingleton.elim _ _
          rfl
      | right k =>
        rw [Fin.append_right]
        rfl
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [Fin.append_right]
      rfl
  | right k =>
    rw [Fin.append_right]
    rfl

lemma act_preC (x : Qubits (Rg n)) (V : Qubits p) :
    act (MBU.gateOp (preC n p w)) (ket (flab x 0 0 V 0)) =
      ket (flab (Function.update x (q4 n) 0) (x (yb n)) (x (yt n)) V (x (q4 n))) := by
  rw [preC, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply]
  show act (MBU.gateOp (cnot (cU n p w) (dQ n p w))) (act (MBU.gateOp (cnot (dQ n p w) (cU n p w)))
    (act (MBU.gateOp (cnot (dT n p w) (cT n p w)))
      (act (MBU.gateOp (cnot (dB n p w) (cB n p w))) (ket (flab x 0 0 V 0))))) = _
  rw [act_cnot_dB_cB, act_cnot_dT_cT, act_cnot_dQ_cU, act_cnot_cU_dQ]
  simp only [zero_add, fin2_add_self]

lemma act_postC (x : Qubits (Rg n)) (V : Qubits p) (b : Fin 2) (hq : x (q4 n) = 0) {b1 b2 : Fin 2}
    (hb1 : b1 = x (yb n)) (hb2 : b2 = x (yt n)) :
    act (MBU.gateOp (postC n p w)) (ket (flab x b1 b2 V b)) =
      ket (flab (Function.update x (q4 n) b) 0 0 V 0) := by
  rw [postC, MBU.gateOp, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply]
  subst hb1 hb2
  show act (MBU.gateOp (cnot (dB n p w) (cB n p w))) (act (MBU.gateOp (cnot (dT n p w) (cT n p w)))
    (act (MBU.gateOp (cnot (dQ n p w) (cU n p w)))
      (act (MBU.gateOp (cnot (cU n p w) (dQ n p w))) (ket (flab x (x (yb n)) (x (yt n)) V b))))) = _
  rw [act_cnot_cU_dQ, hq, zero_add, act_cnot_dQ_cU, Function.update_self, fin2_add_self,
    act_cnot_dT_cT, Function.update_of_ne q4_ne_yt.symm, fin2_add_self, act_cnot_dB_cB,
    Function.update_of_ne q4_ne_yb.symm, fin2_add_self]

section COp

variable {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ} {M : Circuit Gate (WC p w)}

open Classical in
/-- The one-qubit unitary that `M` applies for `(β, τ, z)` (`1` off the valid labels). -/
def RB (hM : IsArith code s g CM M) (β τ : Fin 2) (z : Qubits p) : Matrix (Fin 2) (Fin 2) ℂ :=
  if h : code.Valid z then Classical.choose (hM.2.2 β τ z h) else 1

lemma RB_spec (hM : IsArith code s g CM M) (β τ : Fin 2) {z : Qubits p} (hz : code.Valid z) :
    RB hM β τ z ∈ unitaryGroup (Fin 2) ℂ ∧ RB hM β τ z 0 0 = g (entryS s β τ (code.dec z)) ∧
      RB hM β τ z 1 0 = ((Real.sqrt (1 - ‖entryS s β τ (code.dec z)‖) : ℝ) : ℂ) ∧
      ∀ u : Fin 2, act (Circuit.eval MCGATE.gateI M)
        (tensor (tensor (ket (mIn β τ z)) (ket ![u])) (ket 0)) =
          tensor (tensor (ket (mIn β τ z)) (act (op1 (RB hM β τ z)) (ket ![u]))) (ket 0) := by
  rw [RB, dite_eq_left hz]
  exact Classical.choose_spec (hM.2.2 β τ z hz)

/-- The labels of the entries chosen for the value oracle. -/
def cval {A : Op n} {Ov : Op (n + n + p)} (hO : IsValXor code A Ov) : Qubits n → Qubits n → Qubits p :=
  Classical.choose hO.2

/-- **The operator of `C`**: `R(β, τ, c_{ji})` on `q₄`. -/
def cOp (hM : IsArith code s g CM M) {A : Op n} {Ov : Op (n + n + p)} (hO : IsValXor code A Ov) :
    Op (Rg n) :=
  EXACTUNIV.fib (q4 n) fun y => RB hM (y (yb n)) (y (yt n)) (cval hO (jx y) (ix y))

theorem cleanImpl_cProg (hM : IsArith code s g CM M) {A : Op n} {O : ∀ i, Op (size n p i)}
    (hO : IsValXor code A (O .val)) :
    MCGATE.CleanImpl (interp O) (cProg n p M) (cOp hM hO) := by
  obtain ⟨hcv, hcact⟩ := Classical.choose_spec hO.2
  have hOv : ∀ j i z, act (O .val : Op ((n + n) + p)) (ket (Fin.append (Fin.append j i) z)) =
      ket (Fin.append (Fin.append j i) (fun k => z k + cval hO j i k)) := hcact
  have e1 : Circuit.eval (interp O)
      [(⟨Sum.inr ⟨Box.val, BoxSym.fwd⟩, eV n p w⟩ : Instr (QSym Box (size n p) access) _)] =
      embed (k := (n + n) + p) (eV n p w) (O .val) := by
    show 1 * _ = _
    rw [one_mul]
    rfl
  apply MCGATE.cleanImpl_of_ket
  intro x
  set x' := Function.update x (q4 n) 0 with hx'
  have hj : jx x' = jx x := funext fun k => Function.update_of_ne (q4_ne_yj k).symm _ _
  have hi : ix x' = ix x := funext fun k => Function.update_of_ne (q4_ne_yr k).symm _ _
  have hb : x' (yb n) = x (yb n) := Function.update_of_ne q4_ne_yb.symm _ _
  have ht : x' (yt n) = x (yt n) := Function.update_of_ne q4_ne_yt.symm _ _
  set c0 := cval hO (jx x) (ix x) with hc0
  have hv : code.Valid c0 := (hcv _ _).1
  obtain ⟨-, -, -, hR⟩ := RB_spec hM (x (yb n)) (x (yt n)) hv
  have hcc : (fun k => c0 k + c0 k) = (0 : Qubits p) := funext fun k => fin2_add_self _
  have hc1 : (fun k => (0 : Qubits p) k + cval hO (jx x') (ix x') k) = c0 := by
    funext k
    rw [hj, hi, Pi.zero_apply, zero_add]
  have s2 : act (embed (k := (n + n) + p) (eV n p w) (O .val))
      (ket (flab x' (x (yb n)) (x (yt n)) (0 : Qubits p) (x (q4 n)))) =
      ket (flab x' (x (yb n)) (x (yt n)) c0 (x (q4 n))) := by
    have := act_Oval_flab (w := w) hOv x' (x (yb n)) (x (yt n)) 0 (x (q4 n))
    exact this.trans (by rw [hc1])
  have s4 : ∀ b : Fin 2, act (embed (k := (n + n) + p) (eV n p w) (O .val))
      (ket (flab x' (x (yb n)) (x (yt n)) c0 b)) = ket (flab x' (x (yb n)) (x (yt n)) 0 b) := by
    intro b
    have := act_Oval_flab (w := w) hOv x' (x (yb n)) (x (yt n)) c0 b
    refine this.trans ?_
    rw [hj, hi, ← hc0, hcc]
  have hq' : x' (q4 n) = 0 := Function.update_self _ _ _
  rw [← flab_zero, cProg, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, eval_ofCircuit', eval_ofCircuit', eval_ofCircuit', e1, AA.act_mul_apply,
    AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_preC, ← hx', s2, act_M_flab hR,
    map_add, map_smul, map_smul, s4, s4, map_add, map_smul, map_smul,
    act_postC x' 0 0 hq' hb.symm ht.symm, act_postC x' 0 1 hq' hb.symm ht.symm]
  show _ = tensor (act (EXACTUNIV.fib (q4 n) fun y => RB hM (y (yb n)) (y (yt n))
    (cval hO (jx y) (ix y))) (ket x)) (ket 0)
  rw [act_fib_ket,    hx', Function.update_idem, Function.update_idem, flab_zero, flab_zero, tensor_add_left,
    tensor_smul_left, tensor_smul_left, tensor_ket, tensor_ket]
  have hF : RB hM (Function.update x (q4 n) 0 (yb n)) (Function.update x (q4 n) 0 (yt n))
      (cval hO (jx (Function.update x (q4 n) 0)) (ix (Function.update x (q4 n) 0))) =
      RB hM (x (yb n)) (x (yt n)) c0 := by
    rw [← hx', hb, ht, hj, hi]
  rw [hF]

end COp


end

end QCertBench.SSOORACLE
