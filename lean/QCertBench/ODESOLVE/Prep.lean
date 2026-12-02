import QCertBench.ODESOLVE.Lemmas
import QCertBench.APPROXREFL.Program
import QCertBench.AA.Theorem2
import QCertBench.AA.Iterate
import QCertBench.EXACTUNIV.Main
import QCertBench.CIRCUIT.Gates

/-!
# ODESOLVE: Lemma 8, the state preparation (BCOW17 p. 13)

Wires: the first register `0, …, r − 1` (block labels, `toNat`), the system register `r, …, r + n − 1`, and
`w = r − 2` ancillas (EXACTUNIV's work wires). The program, as in the source's proof:
1. `R_y(θ)` on the wire `r − 1` (labels `0` and `1` differ only there), with `cos(θ/2) = ax/Z` and
   `sin(θ/2) = σh·ab/Z` (Eq. (108)), `σ = ‖Σ_j |l_j⟩‖`, `l_j` the label `j(k+1)+1`, `Z² = ax² + σ²h²ab²`;
2. `O_x`, then `O_b`, on the wire `r − 1` (control) and the system register (Eq. (109));
3. a unitary `W` on the first register with `W|0⟩ = |0⟩` and `W|1⟩ = (Σ_j |l_j⟩)/σ` (an orthonormal basis
   extension), as an exact circuit from EXACTUNIV's `universality`.
The state is followed through `act_embed_factor` (item APPROXREFL): first in the frame of the oracles' wires,
then in the frame of `W`'s wires. The result is `(|0⟩|x_in⟩ + hΣ_j|l_j⟩|b⟩)/Z ⊗ |0⟩`; the program is unitary, so
`‖(106)‖ = Z` and the result is the normalized vector (106). (`σ = √m`, which the source's `U` uses, is not
needed.)
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.CIRCUIT QCertBench.Query Finset

noncomputable section

namespace Prep

variable {r n w : ℕ}

/-- The last wire `r − 1` of the first register. -/
def lastIdx (hr : 1 ≤ r) : Fin r := ⟨r - 1, by omega⟩

/-- The map of the oracles' wires. -/
def eBf (hr : 1 ≤ r) : Fin (1 + n) → Fin ((r + n) + w) :=
  Fin.addCases (fun _ => Fin.castAdd w (Fin.castAdd n (lastIdx hr))) (fun j => Fin.castAdd w (Fin.natAdd r j))

/-- The oracles' wires: `r − 1` (control), then the system register. -/
def eB (hr : 1 ≤ r) : Fin (1 + n) ↪ Fin ((r + n) + w) where
  toFun := eBf hr
  inj' := by
    intro i j h
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left b => exact congrArg _ (Subsingleton.elim a b)
      | right b =>
        simp only [eBf, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd, lastIdx] at this
        omega
    | right a =>
      induction j using Fin.addCases with
      | left b =>
        simp only [eBf, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd, lastIdx] at this
        omega
      | right b =>
        simp only [eBf, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        exact congrArg _ (Fin.ext (by omega))

/-- The map of `W`'s wires. -/
def eWf : Fin (r + w) → Fin ((r + n) + w) :=
  Fin.addCases (fun a => Fin.castAdd w (Fin.castAdd n a)) (fun b => Fin.natAdd (r + n) b)

/-- `W`'s wires: the first register, then the ancillas. -/
def eW : Fin (r + w) ↪ Fin ((r + n) + w) where
  toFun := eWf
  inj' := by
    intro i j h
    induction i using Fin.addCases with
    | left a =>
      induction j using Fin.addCases with
      | left b =>
        simp only [eWf, Fin.addCases_left] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd] at this
        exact congrArg _ (Fin.ext this)
      | right b =>
        simp only [eWf, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := a.isLt
        omega
    | right a =>
      induction j using Fin.addCases with
      | left b =>
        simp only [eWf, Fin.addCases_left, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := b.isLt
        omega
      | right b =>
        simp only [eWf, Fin.addCases_right] at h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd] at this
        exact congrArg _ (Fin.ext (by omega))

@[simp] lemma eB_castAdd (hr : 1 ≤ r) (c : Fin 1) :
    eB (n := n) (w := w) hr (Fin.castAdd n c) = Fin.castAdd w (Fin.castAdd n (lastIdx hr)) := by
  show eBf hr (Fin.castAdd n c) = _
  simp only [eBf, Fin.addCases_left]

@[simp] lemma eB_natAdd (hr : 1 ≤ r) (j : Fin n) :
    eB (w := w) hr (Fin.natAdd 1 j) = Fin.castAdd w (Fin.natAdd r j) := by
  show eBf hr (Fin.natAdd 1 j) = _
  simp only [eBf, Fin.addCases_right]

@[simp] lemma eW_castAdd (a : Fin r) : eW (n := n) (Fin.castAdd w a) = Fin.castAdd w (Fin.castAdd n a) := by
  show eWf (Fin.castAdd w a) = _
  simp only [eWf, Fin.addCases_left]

@[simp] lemma eW_natAdd (b : Fin w) : eW (n := n) (Fin.natAdd r b) = Fin.natAdd (r + n) b := by
  show eWf (Fin.natAdd r b) = _
  simp only [eWf, Fin.addCases_right]

/-! ## Registers -/

/-- The first register's label. -/
def idx (z : Qubits ((r + n) + w)) : Qubits r := fun a => z (Fin.castAdd w (Fin.castAdd n a))

/-- The system register's label. -/
def sys (z : Qubits ((r + n) + w)) : Qubits n := fun j => z (Fin.castAdd w (Fin.natAdd r j))

/-- The ancillas' label. -/
def anc (z : Qubits ((r + n) + w)) : Qubits w := fun b => z (Fin.natAdd (r + n) b)

/-- The label `1` of the first register. -/
def lab1 (hr : 1 ≤ r) : Qubits r := fun a => if a = lastIdx hr then 1 else 0

lemma toNat_lab1 (hr : 1 ≤ r) : toNat (lab1 hr) = 1 := by
  rw [CIRCUIT.toNat, Finset.sum_eq_single (lastIdx hr)]
  · simp [lab1, lastIdx]
  · intro a _ ha
    simp [lab1, ha]
  · simp

lemma toNat_zero' : toNat (fun _ => (0 : Fin 2) : Qubits r) = 0 := by
  simp [CIRCUIT.toNat]

lemma toNat_injective {x y : Qubits r} (h : toNat x = toNat y) : x = y :=
  toNat_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h

lemma lab1_ne_zero (hr : 1 ≤ r) : lab1 hr ≠ fun _ => 0 := fun h => by
  have := congrFun h (lastIdx hr)
  simp [lab1] at this

lemma idx_zero_iff (hr : 1 ≤ r) (y : Qubits r) :
    y = (fun _ => 0) ↔ y (lastIdx hr) = 0 ∧ ∀ a, a ≠ lastIdx hr → y a = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · rintro ⟨h1, h2⟩
    funext a
    by_cases ha : a = lastIdx hr
    · rw [ha, h1]
    · exact h2 a ha

lemma idx_lab1_iff (hr : 1 ≤ r) (y : Qubits r) :
    y = lab1 hr ↔ y (lastIdx hr) = 1 ∧ ∀ a, a ≠ lastIdx hr → y a = 0 := by
  constructor
  · rintro rfl
    exact ⟨by simp [lab1], fun a ha => by simp [lab1, ha]⟩
  · rintro ⟨h1, h2⟩
    funext a
    by_cases ha : a = lastIdx hr
    · rw [ha, h1]; simp [lab1]
    · rw [h2 a ha]; simp [lab1, ha]

lemma fun1_eq_iff (x b : Fin 2) : ((fun _ : Fin 1 => x) = ![b]) ↔ x = b := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext i
    fin_cases i
    simp [h]

lemma vec_zero_eq : (![0] : Qubits 1) = fun _ => 0 := by
  funext i; fin_cases i; rfl

lemma vec_one_eq : (![1] : Qubits 1) = fun _ => 1 := by
  funext i; fin_cases i; rfl

/-! ## The frame of the oracles' wires -/

/-- The wires off `eB` are `0`: the first register's wires other than `r − 1`, and the ancillas. -/
def zB (hr : 1 ≤ r) (z : Qubits ((r + n) + w)) : ℂ :=
  if (∀ a, a ≠ lastIdx hr → idx z a = 0) ∧ anc z = (fun _ => 0) then 1 else 0

lemma val_eB (hr : 1 ≤ r) (i : Fin (1 + n)) : ((eB (w := w) hr i : Fin _) : ℕ) = r - 1 + i := by
  induction i using Fin.addCases with
  | left c =>
    have := c.isLt
    simp only [eB_castAdd, Fin.val_castAdd, lastIdx]
    omega
  | right j =>
    simp only [eB_natAdd, Fin.val_castAdd, Fin.val_natAdd]
    omega

lemma zB_agree (hr : 1 ≤ r) (z z' : Qubits ((r + n) + w)) (h : Agree (eB hr) z z') :
    zB hr z = zB hr z' := by
  have h1 : ∀ a, a ≠ lastIdx hr → idx z a = idx z' a := fun a ha => h _ fun i hi => by
    have e := congrArg Fin.val hi
    rw [val_eB, Fin.val_castAdd, Fin.val_castAdd] at e
    have : (a : ℕ) ≠ r - 1 := fun h' => ha (Fin.ext h')
    have := a.isLt
    have := i.isLt
    omega
  have h2 : anc z = anc z' := funext fun b => h _ fun i hi => by
    have e := congrArg Fin.val hi
    rw [val_eB, Fin.val_natAdd] at e
    have := i.isLt
    omega
  have hiff : ((∀ a, a ≠ lastIdx hr → idx z a = 0) ∧ anc z = (fun _ => 0)) ↔
      ((∀ a, a ≠ lastIdx hr → idx z' a = 0) ∧ anc z' = (fun _ => 0)) := by
    rw [h2]
    exact and_congr_left' (forall_congr' fun a => imp_congr_right fun ha => by rw [h1 a ha])
  simp only [zB, hiff]

/-- `|0…0⟩` in the frame of the oracles' wires. -/
lemma ket_zero_eq (hr : 1 ≤ r) :
    (ket (fun _ => 0) : State ((r + n) + w)) =
      WithLp.toLp 2 fun z => (ket (fun _ => 0) : State (1 + n)) (z ∘ eB hr) * zB hr z := by
  ext z
  rw [ket_apply, PiLp.toLp_apply, ket_apply, zB, ite_zero_mul_ite_zero, one_mul]
  have hiff : z = (fun _ => 0) ↔ (z ∘ eB hr = fun _ => 0) ∧
      ((∀ a, a ≠ lastIdx hr → idx z a = 0) ∧ anc z = (fun _ => 0)) := by
    constructor
    · rintro rfl
      exact ⟨rfl, fun _ _ => rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      funext j
      induction j using Fin.addCases with
      | left y =>
        induction y using Fin.addCases with
        | left a =>
          by_cases ha : a = lastIdx hr
          · subst ha
            have := congrFun h1 (Fin.castAdd n 0)
            simpa using this
          · exact h2 a ha
        | right j =>
          have := congrFun h1 (Fin.natAdd 1 j)
          simpa using this
      | right b => exact congrFun h3 b
  simp only [hiff]

/-- `R_y(θ)` on the control wire of `|0⟩|0…0⟩`. -/
lemma act_ry (θ : ℝ) :
    act (embed (Fin.castAddEmb n) (op1 (ryMat θ))) (ket (fun _ => 0) : State (1 + n)) =
      (Real.cos (θ / 2) : ℂ) • tensor (ket ![0]) (ket fun _ => 0) +
        (Real.sin (θ / 2) : ℂ) • tensor (ket ![1]) (ket fun _ => 0) := by
  have hk : (ket (fun _ => 0) : State (1 + n)) = tensor (ket ![0]) (ket fun _ => 0) := by
    rw [tensor_ket]
    congr 1
    funext j
    induction j using Fin.addCases with
    | left c => fin_cases c; rfl
    | right j => simp
  rw [hk, embed_castAddEmb, act_reindex_kronecker, act_op1_ket, act_one,
    one_apply_eq_self, tensor_add_left, tensor_smul_left, tensor_smul_left]
  simp [ryMat]

/-- Steps 1–2: `R_y(θ)`, `O_x`, `O_b` in the frame of the oracles' wires. -/
lemma steps_B (hr : 1 ≤ r) (θ : ℝ) {Ox Ob : Op (1 + n)} {u v : State n}
    (hx1 : ∀ φ : State n, act Ox (tensor (ket fun _ => 1) φ) = tensor (ket fun _ => 1) φ)
    (hx0 : act Ox (tensor (ket fun _ => 0) (ket fun _ => 0)) = tensor (ket fun _ => 0) u)
    (hb0 : ∀ φ : State n, act Ob (tensor (ket fun _ => 0) φ) = tensor (ket fun _ => 0) φ)
    (hb1 : act Ob (tensor (ket fun _ => 1) (ket fun _ => 0)) = tensor (ket fun _ => 1) v) :
    act (embed (eB hr) Ob) (act (embed (eB hr) Ox)
      (act (embed ((Fin.castAddEmb n).trans (eB (w := w) hr)) (op1 (ryMat θ)))
        (ket (fun _ => 0) : State ((r + n) + w)))) =
      WithLp.toLp 2 fun z => ((Real.cos (θ / 2) : ℂ) • tensor (ket ![0]) u +
        (Real.sin (θ / 2) : ℂ) • tensor (ket ![1]) v) (z ∘ eB hr) * zB hr z := by
  have hζ := zB_agree (n := n) (w := w) hr
  have key : act Ob (act Ox ((Real.cos (θ / 2) : ℂ) • tensor (ket ![0]) (ket fun _ => 0) +
      (Real.sin (θ / 2) : ℂ) • tensor (ket ![1]) (ket fun _ => 0))) =
      (Real.cos (θ / 2) : ℂ) • tensor (ket ![0]) u + (Real.sin (θ / 2) : ℂ) • tensor (ket ![1]) v := by
    rw [vec_zero_eq, vec_one_eq, map_add, map_smul, map_smul, hx0, hx1, map_add, map_smul, map_smul,
      hb0, hb1]
  rw [ket_zero_eq hr, AE.embed_trans, APPROXREFL.act_embed_factor _ _ _ _ hζ, act_ry,
    APPROXREFL.act_embed_factor _ _ _ _ hζ, APPROXREFL.act_embed_factor _ _ _ _ hζ, key]

/-! ## The frame of `W`'s wires -/

/-- From the oracles' frame to `W`'s frame. -/
lemma frame_change (hr : 1 ≤ r) (c s : ℂ) (u v : State n) :
    (WithLp.toLp 2 fun z => (c • tensor (ket ![0]) u + s • tensor (ket ![1]) v : State (1 + n))
        (z ∘ eB hr) * zB hr z : State ((r + n) + w)) =
      c • (WithLp.toLp 2 fun z =>
          (tensor (ket fun _ => 0) (ket fun _ => 0) : State (r + w)) (z ∘ eW) * u (sys z)) +
        s • (WithLp.toLp 2 fun z =>
          (tensor (ket (lab1 hr)) (ket fun _ => 0) : State (r + w)) (z ∘ eW) * v (sys z)) := by
  ext z
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tensor_apply,
    Function.comp_apply, eB_castAdd, eB_natAdd, eW_castAdd, eW_natAdd, ket_apply]
  have e0 : (if (fun _ : Fin 1 => idx z (lastIdx hr)) = ![0] then (1 : ℂ) else 0) * zB hr z =
      (if idx z = (fun _ => 0) then 1 else 0) * (if anc z = (fun _ => 0) then 1 else 0) := by
    rw [zB, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
    simp only [fun1_eq_iff, idx_zero_iff hr, and_assoc, mul_one]
  have e1 : (if (fun _ : Fin 1 => idx z (lastIdx hr)) = ![1] then (1 : ℂ) else 0) * zB hr z =
      (if idx z = lab1 hr then 1 else 0) * (if anc z = (fun _ => 0) then 1 else 0) := by
    rw [zB, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero]
    simp only [fun1_eq_iff, idx_lab1_iff hr, and_assoc, mul_one]
  change (c * ((if (fun _ : Fin 1 => idx z (lastIdx hr)) = ![0] then (1 : ℂ) else 0) * u (sys z)) +
      s * ((if (fun _ : Fin 1 => idx z (lastIdx hr)) = ![1] then (1 : ℂ) else 0) * v (sys z))) *
        zB hr z =
    c * ((if idx z = (fun _ => 0) then 1 else 0) * (if anc z = (fun _ => 0) then 1 else 0) *
        u (sys z)) +
      s * ((if idx z = lab1 hr then 1 else 0) * (if anc z = (fun _ => 0) then 1 else 0) * v (sys z))
  rw [← e0, ← e1]
  ring

/-- Step 3: an operator `M` on `W`'s wires that acts as `W ⊗ I` on `|ψ⟩|0⟩`. -/
lemma step_W {M : Op (r + w)} {W : Op r}
    (hM : ∀ ψ, act M (tensor ψ (ket fun _ => 0)) = tensor (act W ψ) (ket fun _ => 0))
    (φ : State r) (u : State n) :
    act (embed (eW (n := n)) M) (WithLp.toLp 2 fun z =>
        (tensor φ (ket fun _ => 0) : State (r + w)) (z ∘ eW) * u (sys z)) =
      WithLp.toLp 2 fun z => (tensor (act W φ) (ket fun _ => 0) : State (r + w)) (z ∘ eW) *
        u (sys z) := by
  have hζ : ∀ z z' : Qubits ((r + n) + w), Agree eW z z' → u (sys z) = u (sys z') :=
    fun z z' h => congrArg u (funext fun j => h _ fun i => by
      induction i using Fin.addCases with
      | left a =>
        rw [eW_castAdd]
        intro hi
        have := congrArg Fin.val hi
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := a.isLt
        omega
      | right b =>
        rw [eW_natAdd]
        intro hi
        have := congrArg Fin.val hi
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        have := j.isLt
        omega)
  rw [APPROXREFL.act_embed_factor _ _ _ _ hζ, hM]

end Prep

end

end QCertBench.ODESOLVE
