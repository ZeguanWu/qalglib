import QCertBench.SSOORACLE.Start
import QCertBench.MCGATE.Main

/-!
# SSOORACLE: the exact uniform superposition over `[0, M)` (for Prep, issue SSO-17)

`svCirc n M` on `n` wires (wire `0` most significant, CIRCUIT's `toNat`) maps `|0⟩` to
`M^{-1/2} ∑_{toNat x < M} |x⟩` for `1 ≤ M ≤ 2^n` (`act_svCirc`), with no work qubit and only gates on
one or two qubits: `X` on the set bits of `M` above the lowest one `l₀`, `H` below `l₀`, and for each
further set bit `q'` with the previous set bit `q`: `R_y(θ)` on `q'` when bit `q` is `0`, then `H` on the
bits `q, …, q' − 1` when bit `q'` is `0` (the ancilla-free construction of Shukla and Vedula; a local
derivation, the source only says "exact"). Each "when bit `c` is `0`" is `g` followed by `ctrl g⁻¹`.

The proof follows the state stage by stage (`Psi`): after the stage of the set bit `q`, the labels that
agree with `M` above `q` carry `M^{-1/2}` if bit `q` is `1` and the bits below `q` are below `M mod 2^q`,
and `α_q = √((M − M mod 2^q)/M) 2^{-q/2}` if bit `q` is `0`.
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT

noncomputable section

/-! ## Gates on one target wire, pointwise -/

section Pointwise

variable {N : ℕ}

lemma act_fib_apply (t : Fin N) (F : Qubits N → Matrix (Fin 2) (Fin 2) ℂ) (φ : State N)
    (x : Qubits N) :
    act (EXACTUNIV.fib t F) φ x =
      ∑ b : Fin 2, F (Function.update x t 0) (x t) b * φ (Function.update x t b) := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)),
      Function.update x t a = Function.update x t b → a = b := fun a _ b _ h => by
    simpa using congrFun h t
  rw [act_apply, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image fun b : Fin 2 => Function.update x t b)),
    Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [EXACTUNIV.fib_apply, ite_eq_left, Function.update_idem, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj]
  · intro y _ hy
    rw [EXACTUNIV.fib_apply, ite_eq_right, zero_mul]
    intro hA
    exact hy (Finset.mem_image.2 ⟨y t, Finset.mem_univ _,
      (EXACTUNIV.eq_update_of_agree (EXACTUNIV.agreeOff_symm hA)).symm⟩)

lemma m2_H : MCGATE.m2 Gate.H = hadamardMat := by
  ext a b
  rfl

lemma m2_Ry (θ : ℝ) : MCGATE.m2 (Gate.Ry θ) = ryMat θ := by
  ext a b
  rfl

lemma act_oneC_apply (g : Gate 1) (t : Fin N) (φ : State N) (x : Qubits N) :
    act (MBU.gateOp (MBU.oneC g t)) φ x =
      ∑ b : Fin 2, MCGATE.m2 g (x t) b * φ (Function.update x t b) := by
  rw [MCGATE.gateOp_oneC_fib, act_fib_apply]

/-- **`g` on `t` when the wire `c` is `0`**: `g` on `t`, then `ctrl g'` from `c` (with `g' g = 1`). -/
def oc (g g' : Gate 1) (c t : Fin N) : Circuit Gate N :=
  MBU.oneC g t ++ MCGATE.ctrlC g' c t

lemma sum_one_mul (φ : State N) (x : Qubits N) (t : Fin N) :
    ∑ b : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x t) b * φ (Function.update x t b) = φ x := by
  rw [Finset.sum_eq_single (x t)]
  · rw [Matrix.one_apply_eq, one_mul, Function.update_eq_self]
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma act_oc_apply (g g' : Gate 1) {c t : Fin N} (h : c ≠ t)
    (hg : MCGATE.m2 g' * MCGATE.m2 g = 1) (φ : State N) (x : Qubits N) :
    act (MBU.gateOp (oc g g' c t)) φ x =
      if x c = 1 then φ x else ∑ b : Fin 2, MCGATE.m2 g (x t) b * φ (Function.update x t b) := by
  have hop : MBU.gateOp (oc g g' c t) =
      EXACTUNIV.fib t (fun y => if y c = 1 then 1 else MCGATE.m2 g) := by
    rw [oc, MBU.gateOp, Circuit.eval_append]
    show MBU.gateOp (MCGATE.ctrlC g' c t) * MBU.gateOp (MBU.oneC g t) = _
    rw [MCGATE.gateOp_ctrlC_fib g' h, MCGATE.gateOp_oneC_fib, EXACTUNIV.fib_mul]
    refine EXACTUNIV.fib_congr t fun y _ => ?_
    split_ifs
    · exact hg
    · exact one_mul _
  rw [hop, act_fib_apply, Function.update_of_ne h]
  split_ifs with hc
  · exact sum_one_mul φ x t
  · rfl

lemma hadamard_apply_zero (a : Fin 2) : hadamardMat a 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  fin_cases a <;> rfl

/-- `x` with the wires `ts` set to `0`. -/
def zeroOn (ts : List (Fin N)) (x : Qubits N) : Qubits N :=
  fun j => if j ∈ ts then 0 else x j

lemma update_zeroOn (ts : List (Fin N)) (t : Fin N) (x : Qubits N) :
    Function.update (zeroOn ts x) t 0 = zeroOn (t :: ts) x := by
  funext j
  by_cases hj : j = t
  · subst hj
    rw [Function.update_self, zeroOn, ite_eq_left List.mem_cons_self]
  · rw [Function.update_of_ne hj, zeroOn, zeroOn]
    simp only [List.mem_cons, hj, false_or]

lemma gateOp_flatMap_cons {α : Type*} (f : α → Circuit Gate N) (a : α) (l : List α) :
    MBU.gateOp ((a :: l).flatMap f) = MBU.gateOp (l.flatMap f) * MBU.gateOp (f a) := by
  rw [List.flatMap_cons, MBU.gateOp, Circuit.eval_append]

/-- **`H` on the wires `ts` when `c` is `0`**, on a state that vanishes where `c` is `0` and some wire
of `ts` is `1`. -/
lemma act_ocH_list (c : Fin N) : ∀ (ts : List (Fin N)), ts.Nodup → c ∉ ts → ∀ φ : State N,
    (∀ z : Qubits N, z c = 0 → (∃ t ∈ ts, z t = 1) → φ z = 0) → ∀ x : Qubits N,
    act (MBU.gateOp (ts.flatMap fun t => oc Gate.H Gate.H c t)) φ x =
      if x c = 1 then φ x else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ts.length * φ (zeroOn ts x)
  | [], _, _, φ, _, x => by
    have h1 : MBU.gateOp (([] : List (Fin N)).flatMap fun t => oc Gate.H Gate.H c t) = 1 := rfl
    rw [h1, act_one]
    split_ifs
    · rfl
    · rw [List.length_nil, pow_zero, one_mul]
      rfl
  | t :: ts, hnd, hc, φ, hφ, x => by
    rw [List.nodup_cons] at hnd
    have hct : c ≠ t := fun h => hc (h ▸ List.mem_cons_self)
    have hcts : c ∉ ts := fun h => hc (List.mem_cons_of_mem _ h)
    rw [gateOp_flatMap_cons, AA.act_mul_apply]
    set φ' := act (MBU.gateOp (oc Gate.H Gate.H c t)) φ with hφ'
    have hval : ∀ z : Qubits N, z c = 0 →
        φ' z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * φ (Function.update z t 0) := by
      intro z hz
      rw [hφ', act_oc_apply Gate.H Gate.H hct (by rw [m2_H]; exact hadamardMat_mul_self),
        ite_eq_right (by rw [hz]; decide), Fin.sum_univ_two, m2_H, hadamard_apply_zero,
        hφ (Function.update z t 1) (by rw [Function.update_of_ne hct]; exact hz)
          ⟨t, List.mem_cons_self, Function.update_self _ _ _⟩, mul_zero, add_zero]
    have hφ'0 : ∀ z : Qubits N, z c = 0 → (∃ t' ∈ ts, z t' = 1) → φ' z = 0 := by
      rintro z hz ⟨t', ht', hz1⟩
      have htt : t' ≠ t := fun h => hnd.1 (h ▸ ht')
      rw [hval z hz, hφ (Function.update z t 0) (by rw [Function.update_of_ne hct]; exact hz)
        ⟨t', List.mem_cons_of_mem _ ht', by rw [Function.update_of_ne htt]; exact hz1⟩, mul_zero]
    rw [act_ocH_list c ts hnd.2 hcts φ' hφ'0 x]
    split_ifs with hx
    · rw [hφ', act_oc_apply Gate.H Gate.H hct (by rw [m2_H]; exact hadamardMat_mul_self),
        ite_eq_left hx]
    · have hx0 : x c = 0 := by
        rcases EXACTUNIV.fin2_cases (x c) with h | h
        · exact h
        · exact absurd h hx
      have hz : zeroOn ts x c = 0 := by
        rw [zeroOn, ite_eq_right hcts]
        exact hx0
      rw [hval _ hz, List.length_cons, pow_succ, mul_assoc]
      rw [update_zeroOn]

/-- **`H` on the distinct wires `ts`**, on a state that vanishes where some wire of `ts` is `1`. -/
lemma act_H_list : ∀ (ts : List (Fin N)), ts.Nodup → ∀ φ : State N,
    (∀ z : Qubits N, (∃ t ∈ ts, z t = 1) → φ z = 0) → ∀ x : Qubits N,
    act (MBU.gateOp (ts.flatMap fun t => MBU.oneC Gate.H t)) φ x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ ts.length * φ (zeroOn ts x)
  | [], _, φ, _, x => by
    have h1 : MBU.gateOp (([] : List (Fin N)).flatMap fun t => MBU.oneC Gate.H t) = 1 := rfl
    rw [h1, act_one, List.length_nil, pow_zero, one_mul]
    rfl
  | t :: ts, hnd, φ, hφ, x => by
    rw [List.nodup_cons] at hnd
    rw [gateOp_flatMap_cons, AA.act_mul_apply]
    set φ' := act (MBU.gateOp (MBU.oneC Gate.H t)) φ with hφ'
    have hval : ∀ z : Qubits N,
        φ' z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * φ (Function.update z t 0) := by
      intro z
      rw [hφ', act_oneC_apply, Fin.sum_univ_two, m2_H, hadamard_apply_zero,
        hφ (Function.update z t 1) ⟨t, List.mem_cons_self, Function.update_self _ _ _⟩, mul_zero,
        add_zero]
    have hφ'0 : ∀ z : Qubits N, (∃ t' ∈ ts, z t' = 1) → φ' z = 0 := by
      rintro z ⟨t', ht', hz1⟩
      have htt : t' ≠ t := fun h => hnd.1 (h ▸ ht')
      rw [hval z, hφ (Function.update z t 0)
        ⟨t', List.mem_cons_of_mem _ ht', by rw [Function.update_of_ne htt]; exact hz1⟩, mul_zero]
    rw [act_H_list ts hnd.2 φ' hφ'0 x, hval, List.length_cons, pow_succ, mul_assoc]
    rw [update_zeroOn]

end Pointwise

/-! ## Bits by position -/

section Bits

variable {n : ℕ}

/-- The wire of position `p` (weight `2^p`, CIRCUIT's `toNat`). -/
def wr (p : ℕ) (h : p < n) : Fin n := ⟨n - 1 - p, by omega⟩

lemma wr_inj {p p' : ℕ} {h : p < n} {h' : p' < n} (e : wr p h = wr p' h') : p = p' := by
  have := congrArg Fin.val e
  simp only [wr] at this
  omega

lemma wr_pos (w : Fin n) : wr (n - 1 - (w : ℕ)) (by omega) = w := by
  apply Fin.ext
  simp only [wr]
  omega

/-- The bit of `x` at position `p`; `0` beyond the register. -/
def bt (x : Qubits n) (p : ℕ) : ℕ :=
  if h : p < n then ((x (wr p h) : Fin 2) : ℕ) else 0

lemma bt_wr (x : Qubits n) {p : ℕ} (h : p < n) : bt x p = ((x (wr p h) : Fin 2) : ℕ) := by
  rw [bt, dite_eq_left h]

lemma bt_le_one (x : Qubits n) (p : ℕ) : bt x p ≤ 1 := by
  unfold bt
  split_ifs
  · exact Nat.lt_succ_iff.mp (x _).isLt
  · omega

lemma bt_ge (x : Qubits n) {p : ℕ} (h : n ≤ p) : bt x p = 0 := by
  rw [bt, dite_eq_right (by omega)]

lemma bt_eq_one_iff (x : Qubits n) {p : ℕ} (h : p < n) : bt x p = 1 ↔ x (wr p h) = 1 := by
  rw [bt_wr x h]
  constructor
  · intro e
    exact Fin.ext e
  · intro e
    rw [e]
    rfl

lemma bt_eq_zero_iff (x : Qubits n) {p : ℕ} (h : p < n) : bt x p = 0 ↔ x (wr p h) = 0 := by
  rw [bt_wr x h]
  constructor
  · intro e
    exact Fin.ext e
  · intro e
    rw [e]
    rfl

lemma bt_update (x : Qubits n) {p : ℕ} (h : p < n) (b : Fin 2) (p' : ℕ) :
    bt (Function.update x (wr p h) b) p' = if p' = p then (b : ℕ) else bt x p' := by
  unfold bt
  by_cases hp' : p' < n
  · rw [dite_eq_left hp', dite_eq_left hp']
    by_cases e : p' = p
    · subst e
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h' => e (wr_inj h')), ite_eq_right e]
  · rw [dite_eq_right hp', dite_eq_right hp', ite_eq_right (fun (e : p' = p) => hp' (e ▸ h))]

/-- The value of the bits below position `q`. -/
def lo (q : ℕ) (x : Qubits n) : ℕ :=
  ∑ p ∈ Finset.range q, bt x p * 2 ^ p

lemma lo_succ (q : ℕ) (x : Qubits n) : lo (q + 1) x = lo q x + bt x q * 2 ^ q :=
  Finset.sum_range_succ _ _

lemma lo_lt (q : ℕ) (x : Qubits n) : lo q x < 2 ^ q := by
  induction q with
  | zero => simp [lo]
  | succ q ih =>
    rw [lo_succ, pow_succ]
    have h := Nat.mul_le_mul_right (2 ^ q) (bt_le_one x q)
    rw [one_mul] at h
    omega

lemma lo_add (q k : ℕ) (x : Qubits n) :
    lo (q + k) x = lo q x + ∑ i ∈ Finset.range k, bt x (q + i) * 2 ^ (q + i) := by
  rw [lo, lo, Finset.sum_range_add]

lemma toNat_eq_lo (x : Qubits n) : toNat x = lo n x := by
  unfold CIRCUIT.toNat
  rw [lo, Finset.sum_range]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => ?_
  have h1 : bt x ((Fin.revPerm ℓ : Fin n) : ℕ) = (x ℓ : ℕ) := by
    rw [bt_wr x (Fin.revPerm ℓ).isLt]
    congr 2
    apply Fin.ext
    simp only [wr, Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [h1, Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

/-- A set bit at position `p < q` makes the value below `q` at least `2^p`. -/
lemma pow_le_lo {x : Qubits n} {p q : ℕ} (hp : p < q) (h1 : bt x p = 1) : 2 ^ p ≤ lo q x := by
  rw [lo]
  calc 2 ^ p = bt x p * 2 ^ p := by rw [h1, one_mul]
    _ ≤ ∑ p ∈ Finset.range q, bt x p * 2 ^ p :=
      Finset.single_le_sum (f := fun p => bt x p * 2 ^ p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hp)

/-- The bits from `q + 1` to `q + k − 1` all `0`. -/
lemma lo_add_of_zero {x : Qubits n} {q k : ℕ} (hk : 0 < k)
    (h0 : ∀ p, q < p → p < q + k → bt x p = 0) : lo (q + k) x = lo q x + bt x q * 2 ^ q := by
  rw [lo_add, Finset.sum_eq_single 0]
  · rw [add_zero]
  · intro i hi hi0
    rw [h0 (q + i) (by omega) (by have := Finset.mem_range.1 hi; omega), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

end Bits

/-! ## The binary digits of `M` -/

section Digits

/-- Digit `p` of `M`. -/
def Mb (M p : ℕ) : ℕ := M / 2 ^ p % 2

lemma Mb_le_one (M p : ℕ) : Mb M p ≤ 1 :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ two_pos)

lemma mod_pow_succ' (M p : ℕ) : M % 2 ^ (p + 1) = M % 2 ^ p + Mb M p * 2 ^ p := by
  rw [pow_succ, Nat.mod_mul, Mb, mul_comm]

lemma mod_pow_zero_run (M a : ℕ) : ∀ k, (∀ p, a ≤ p → p < a + k → Mb M p = 0) →
    M % 2 ^ (a + k) = M % 2 ^ a
  | 0, _ => rfl
  | k + 1, h => by
    rw [← add_assoc, mod_pow_succ', h (a + k) (by omega) (by omega), zero_mul, add_zero]
    exact mod_pow_zero_run M a k fun p h1 h2 => h p h1 (by omega)

/-- Consecutive set bits `q < q'`: `M mod 2^{q'} = M mod 2^q + 2^q`. -/
lemma mod_pow_gap {M q q' : ℕ} (hqq : q < q') (hq : Mb M q = 1)
    (hgap : ∀ p, q < p → p < q' → Mb M p = 0) : M % 2 ^ q' = M % 2 ^ q + 2 ^ q := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = (q + 1) + k := ⟨q' - (q + 1), by omega⟩
  rw [mod_pow_zero_run M (q + 1) k fun p h1 h2 => hgap p (by omega) h2, mod_pow_succ', hq,
    one_mul]

lemma Mb_eq_zero_of_lt {M p : ℕ} (h : M < 2 ^ p) : Mb M p = 0 := by
  rw [Mb, Nat.div_eq_of_lt h]

lemma exists_Mb {M : ℕ} (hM : 1 ≤ M) : ∃ q, Mb M q = 1 := by
  refine ⟨Nat.log 2 M, ?_⟩
  have h1 := Nat.pow_log_le_self 2 (show M ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) M
  have hd : M / 2 ^ Nat.log 2 M = 1 := by
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at h2
      omega
    · rw [Nat.le_div_iff_mul_le (by positivity), one_mul]
      exact h1
  rw [Mb, hd]

end Digits

/-! ## The construction -/

section SV

variable {n : ℕ}

open Classical in
/-- The lowest set bit of `M` (`0` for `M = 0`). -/
def l0 (M : ℕ) : ℕ :=
  if h : ∃ q, Mb M q = 1 then Nat.find h else 0

/-- The highest set bit of `M` at or below `k` (`0` if none). -/
def anc (M k : ℕ) : ℕ :=
  Nat.findGreatest (fun q => Mb M q = 1) k

lemma Mb_l0 {M : ℕ} (hM : 1 ≤ M) : Mb M (l0 M) = 1 := by
  classical
  rw [l0, dite_eq_left (exists_Mb hM)]
  exact Nat.find_spec (exists_Mb hM)

lemma l0_le {M q : ℕ} (hM : 1 ≤ M) (hq : Mb M q = 1) : l0 M ≤ q := by
  classical
  rw [l0, dite_eq_left (exists_Mb hM)]
  exact Nat.find_min' _ hq

/-- `M − M mod 2^q`. -/
def hiM (M q : ℕ) : ℕ := M - M % 2 ^ q

/-- `M^{-1/2}`. -/
def mu (M : ℕ) : ℂ := ((Real.sqrt M)⁻¹ : ℝ)

/-- The amplitude of the moving block after the stage of `q`: `√((M − M mod 2^q)/M) 2^{-q/2}`. -/
def alp (M q : ℕ) : ℂ := ((Real.sqrt ((hiM M q : ℝ) / M) * ((Real.sqrt 2) ^ q)⁻¹ : ℝ) : ℂ)

/-- `cos(θ/2) = √(2^q / (M − M mod 2^q))`. -/
def cth (M q : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ q / (hiM M q : ℝ))

/-- The rotation angle of the stage after the set bit `q`. -/
def th (M q : ℕ) : ℝ := -2 * Real.arccos (cth M q)

open Classical in
/-- **The state after the stage of the set bit `q`.** -/
def Psi (M q : ℕ) (x : Qubits n) : ℂ :=
  if ∀ p, q < p → bt x p = Mb M p then
    (if bt x q = 1 then (if lo q x < M % 2 ^ q then mu M else 0) else alp M q) else 0

/-- The wires of the positions `a, …, b − 1`. -/
def hw (n a b : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun w : Fin n => a ≤ n - 1 - (w : ℕ) ∧ n - 1 - (w : ℕ) < b

/-- The stage of the set bit `q'` after the set bit `q`. -/
def stage (M q q' : ℕ) (hq : q < n) (hq' : q' < n) : Circuit Gate n :=
  oc (Gate.Ry (th M q)) (Gate.Ry (-th M q)) (wr q hq) (wr q' hq') ++
    (hw n q q').flatMap fun t => oc Gate.H Gate.H (wr q' hq') t

lemma anc_le (M k : ℕ) : anc M k ≤ k := Nat.findGreatest_le _

lemma anc_spec {M k m : ℕ} (hm : m ≤ k) (hP : Mb M m = 1) : Mb M (anc M k) = 1 :=
  Nat.findGreatest_spec (P := fun q => Mb M q = 1) hm hP

lemma le_anc {M k m : ℕ} (hm : m ≤ k) (hP : Mb M m = 1) : m ≤ anc M k :=
  Nat.le_findGreatest (P := fun q => Mb M q = 1) hm hP

lemma anc_eq {M k : ℕ} (h : Mb M k = 1) : anc M k = k :=
  Nat.findGreatest_eq (P := fun q => Mb M q = 1) h

lemma anc_greatest {M k p : ℕ} (h1 : anc M k < p) (h2 : p ≤ k) : ¬Mb M p = 1 :=
  Nat.findGreatest_is_greatest (P := fun q => Mb M q = 1) h1 h2

lemma anc_succ {M j : ℕ} (h : ¬Mb M (j + 1) = 1) : anc M (j + 1) = anc M j :=
  Nat.findGreatest_of_not (P := fun q => Mb M q = 1) h

/-- Position `k`: the stage of `k` if `k` is a set bit above the lowest one, else nothing. -/
def step (M k : ℕ) : Circuit Gate n :=
  if h : k < n ∧ Mb M k = 1 ∧ l0 M < k then
    stage M (anc M (k - 1)) k (by have := anc_le M (k - 1); omega) h.1
  else []

/-- The wires of the set bits above the lowest one. -/
def xw (n M : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun w : Fin n => l0 M < n - 1 - (w : ℕ) ∧ Mb M (n - 1 - (w : ℕ)) = 1

/-- `X` on the set bits above the lowest one, `H` below it. -/
def svInit (n M : ℕ) : Circuit Gate n :=
  (xw n M).map (fun i => (⟨Gate.X, AA.wire i⟩ : Instr Gate n)) ++
    (hw n 0 (l0 M)).flatMap fun t => MBU.oneC Gate.H t

/-- **The uniform superposition over `[0, M)`.** -/
def svCirc (n M : ℕ) : Circuit Gate n :=
  svInit n M ++ (List.range n).flatMap (step (n := n) M)

/-! ### Facts on the wire lists -/

lemma mem_hw {a b : ℕ} {w : Fin n} : w ∈ hw n a b ↔ a ≤ n - 1 - (w : ℕ) ∧ n - 1 - (w : ℕ) < b := by
  simp [hw]

lemma nodup_hw (a b : ℕ) : (hw n a b).Nodup :=
  (List.nodup_finRange n).filter _

lemma wr_mem_hw {a b p : ℕ} (hp : p < n) : wr p hp ∈ hw n a b ↔ a ≤ p ∧ p < b := by
  rw [mem_hw]
  simp only [wr]
  constructor <;> intro h <;> omega

lemma length_hw {a b : ℕ} (_hab : a ≤ b) (hb : b ≤ n) : (hw n a b).length = b - a := by
  rw [← List.toFinset_card_of_nodup (nodup_hw a b), ← Nat.card_Ico a b]
  refine Finset.card_bij (fun w _ => n - 1 - (w : ℕ)) (fun w hw' => ?_) (fun w₁ _ w₂ _ h => ?_)
    (fun p hp => ?_)
  · rw [List.mem_toFinset, mem_hw] at hw'
    exact Finset.mem_Ico.2 hw'
  · have h1 := w₁.isLt
    have h2 := w₂.isLt
    apply Fin.ext
    omega
  · rw [Finset.mem_Ico] at hp
    exact ⟨wr p (by omega), List.mem_toFinset.2 ((wr_mem_hw (by omega)).2 hp), by simp [wr]; omega⟩

lemma bt_zeroOn_hw {a b : ℕ} (x : Qubits n) (p : ℕ) :
    bt (zeroOn (hw n a b) x) p = if a ≤ p ∧ p < b then 0 else bt x p := by
  unfold bt
  by_cases hp : p < n
  · rw [dite_eq_left hp, dite_eq_left hp, zeroOn]
    by_cases h : a ≤ p ∧ p < b
    · rw [ite_eq_left ((wr_mem_hw hp).2 h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun hm => h ((wr_mem_hw hp).1 hm)), ite_eq_right h]
  · rw [dite_eq_right hp, dite_eq_right hp]
    split_ifs <;> rfl

/-! ### The amplitudes -/

lemma sqrt_two_pow (q : ℕ) : Real.sqrt ((2 : ℝ) ^ q) = Real.sqrt 2 ^ q := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]

lemma two_pow_le_hiM {M q : ℕ} (hq : Mb M q = 1) : 2 ^ q ≤ hiM M q := by
  have h1 := Nat.mod_le M (2 ^ (q + 1))
  rw [mod_pow_succ', hq, one_mul] at h1
  unfold hiM
  omega

lemma hiM_gap {M q q' : ℕ} (hqq : q < q') (hq : Mb M q = 1)
    (hgap : ∀ p, q < p → p < q' → Mb M p = 0) : hiM M q = 2 ^ q + hiM M q' := by
  have h1 := mod_pow_gap hqq hq hgap
  have h2 := Nat.mod_le M (2 ^ q')
  unfold hiM
  omega

lemma cth_nonneg (M q : ℕ) : 0 ≤ cth M q := Real.sqrt_nonneg _

lemma cth_le_one {M q : ℕ} (hq : Mb M q = 1) : cth M q ≤ 1 := by
  have h := two_pow_le_hiM hq
  have hpos : (0 : ℝ) < (hiM M q : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) h
  rw [cth, Real.sqrt_le_one, div_le_one hpos]
  exact_mod_cast h

lemma ry11 {M q : ℕ} (hq : Mb M q = 1) : ryMat (th M q) 1 1 = (cth M q : ℂ) := by
  have h : th M q / 2 = -Real.arccos (cth M q) := by
    rw [th]
    ring
  simp only [ryMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [h, Real.cos_neg, Real.cos_arccos (by linarith [cth_nonneg M q]) (cth_le_one hq)]

lemma ry01 {M q : ℕ} : ryMat (th M q) 0 1 = (Real.sqrt (1 - cth M q ^ 2) : ℂ) := by
  have h : th M q / 2 = -Real.arccos (cth M q) := by
    rw [th]
    ring
  simp only [ryMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [h, Real.sin_neg, Real.sin_arccos]
  push_cast
  ring

lemma cth_mul_alp {M q : ℕ} (hM : 1 ≤ M) (hq : Mb M q = 1) : (cth M q : ℂ) * alp M q = mu M := by
  have hh := two_pow_le_hiM hq
  have hpos : (0 : ℝ) < (hiM M q : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hh
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hR : Real.sqrt ((2 : ℝ) ^ q / (hiM M q : ℝ)) *
      (Real.sqrt ((hiM M q : ℝ) / M) * ((Real.sqrt 2) ^ q)⁻¹) = (Real.sqrt M)⁻¹ := by
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ q / (hiM M q : ℝ) * ((hiM M q : ℝ) / M) = 2 ^ q / M by field_simp,
      Real.sqrt_div (by positivity), sqrt_two_pow]
    have : (0 : ℝ) < Real.sqrt 2 ^ q := by positivity
    have : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.2 hMpos
    field_simp
  rw [cth, alp, mu]
  exact_mod_cast hR

lemma step_amp {M q q' : ℕ} (hqq : q < q') (hq : Mb M q = 1)
    (hgap : ∀ p, q < p → p < q' → Mb M p = 0) :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (q' - q) * ((Real.sqrt (1 - cth M q ^ 2) : ℝ) : ℂ) * alp M q =
      alp M q' := by
  have hh := two_pow_le_hiM hq
  have hg := hiM_gap hqq hq hgap
  have hpos : (0 : ℝ) < (hiM M q : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hh
  have hc : 1 - cth M q ^ 2 = (hiM M q' : ℝ) / (hiM M q : ℝ) := by
    rw [cth, Real.sq_sqrt (by positivity)]
    have : (hiM M q : ℝ) = 2 ^ q + (hiM M q' : ℝ) := by exact_mod_cast hg
    field_simp
    linarith
  have hR : (Real.sqrt 2)⁻¹ ^ (q' - q) * Real.sqrt (1 - cth M q ^ 2) *
      (Real.sqrt ((hiM M q : ℝ) / M) * ((Real.sqrt 2) ^ q)⁻¹) =
      Real.sqrt ((hiM M q' : ℝ) / M) * ((Real.sqrt 2) ^ q')⁻¹ := by
    rw [hc]
    have e1 : Real.sqrt ((hiM M q' : ℝ) / (hiM M q : ℝ)) * Real.sqrt ((hiM M q : ℝ) / M) =
        Real.sqrt ((hiM M q' : ℝ) / M) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    obtain ⟨k, rfl⟩ : ∃ k, q' = q + k := ⟨q' - q, by omega⟩
    rw [Nat.add_sub_cancel_left, ← e1, pow_add, inv_pow]
    ring
  rw [alp, alp]
  exact_mod_cast hR

/-! ### The stage lemma -/

lemma toLp_apply' (f : Qubits n → ℂ) (x : Qubits n) : (WithLp.toLp 2 f : State n) x = f x := rfl

lemma Psi_update_zero {M q q' : ℕ} (hq' : q' < n) (hqq : q < q') (hMq' : Mb M q' = 1)
    (z : Qubits n) : Psi M q (Function.update z (wr q' hq') 0) = 0 := by
  rw [Psi, ite_eq_right]
  intro h
  have := h q' hqq
  rw [bt_update, ite_eq_left rfl, hMq'] at this
  exact absurd this (by simp)

theorem act_stage {M q q' : ℕ} (hq : q < n) (hq' : q' < n) (hqq : q < q') (hM : 1 ≤ M)
    (hMq : Mb M q = 1) (hMq' : Mb M q' = 1) (hgap : ∀ p, q < p → p < q' → Mb M p = 0) :
    act (MBU.gateOp (stage M q q' hq hq')) (WithLp.toLp 2 (Psi M q)) = WithLp.toLp 2 (Psi M q') := by
  have hgm := mod_pow_gap hqq hMq hgap
  have hlt : M % 2 ^ q < 2 ^ q := Nat.mod_lt M (by positivity)
  have hne : wr q hq ≠ wr q' hq' := fun h => absurd (wr_inj h) (by omega)
  have hry : MCGATE.m2 (Gate.Ry (-th M q)) * MCGATE.m2 (Gate.Ry (th M q)) = 1 := by
    rw [m2_Ry, m2_Ry]
    have := ryMat_mul_neg (-th M q)
    rwa [neg_neg] at this
  set φ1 := act (MBU.gateOp (oc (Gate.Ry (th M q)) (Gate.Ry (-th M q)) (wr q hq) (wr q' hq')))
    (WithLp.toLp 2 (Psi M q)) with hφ1
  have hv : ∀ z : Qubits n, z (wr q hq) ≠ 1 →
      φ1 z = ryMat (th M q) (z (wr q' hq')) 1 * Psi M q (Function.update z (wr q' hq') 1) := by
    intro z hz
    rw [hφ1, act_oc_apply _ _ hne hry, ite_eq_right hz, Fin.sum_univ_two, m2_Ry, toLp_apply',
      toLp_apply', Psi_update_zero hq' hqq hMq', mul_zero, zero_add]
  have hv1 : ∀ z : Qubits n, z (wr q hq) = 1 → φ1 z = Psi M q z := by
    intro z hz
    rw [hφ1, act_oc_apply _ _ hne hry, ite_eq_left hz]
  -- agreement above `q` splits at `q'`
  have hagree : ∀ y : Qubits n, (∀ p, q < p → bt y p = Mb M p) ↔
      (∀ p, q' < p → bt y p = Mb M p) ∧ (∀ p, q < p → p < q' → bt y p = 0) ∧ bt y q' = 1 := by
    intro y
    constructor
    · intro h
      exact ⟨fun p hp => h p (by omega), fun p h1 h2 => (h p h1).trans (hgap p h1 h2),
        (h q' hqq).trans hMq'⟩
    · rintro ⟨h1, h2, h3⟩ p hp
      rcases lt_trichotomy p q' with h | h | h
      · rw [h2 p hp h, hgap p hp h]
      · rw [h, h3, hMq']
      · exact h1 p h
  have hbig : ∀ y : Qubits n, ¬(∀ p, q < p → p < q' → bt y p = 0) → M % 2 ^ q' ≤ lo q' y := by
    intro y hy
    obtain ⟨p, h1, h2, h3⟩ : ∃ p, q < p ∧ p < q' ∧ bt y p ≠ 0 := by
      by_contra hc
      exact hy fun p h1 h2 => by
        by_contra h3
        exact hc ⟨p, h1, h2, h3⟩
    have h4 : bt y p = 1 := by have := bt_le_one y p; omega
    have h5 := pow_le_lo h2 h4
    have h6 : 2 ^ (q + 1) ≤ 2 ^ p := Nat.pow_le_pow_right two_pos h1
    rw [pow_succ] at h6
    omega
  have hsupp : ∀ z : Qubits n, z (wr q' hq') = 0 → (∃ t ∈ hw n q q', z t = 1) → φ1 z = 0 := by
    rintro z hz ⟨t, ht, hzt⟩
    have hz' : bt z q' = 0 := (bt_eq_zero_iff z hq').2 hz
    by_cases hzq : z (wr q hq) = 1
    · rw [hv1 z hzq, Psi, ite_eq_right]
      intro h
      have := h q' hqq
      rw [hz', hMq'] at this
      exact absurd this (by norm_num)
    · rw [hv z hzq, Psi, ite_eq_right, mul_zero]
      intro h
      rw [mem_hw] at ht
      have hp1 : bt z (n - 1 - (t : ℕ)) = 1 := by
        rw [bt_wr z (by omega), wr_pos, hzt]
        rfl
      have hpq : n - 1 - (t : ℕ) ≠ q := by
        intro e
        apply hzq
        have ht' : wr q hq = t := Fin.ext (by simp only [wr]; omega)
        rw [ht']
        exact hzt
      have := h (n - 1 - (t : ℕ)) (by omega)
      rw [bt_update, ite_eq_right (by omega), hp1, hgap _ (by omega) ht.2] at this
      exact absurd this (by norm_num)
  ext x
  rw [stage, MBU.gateOp, Circuit.eval_append, AA.act_mul_apply]
  show act (MBU.gateOp ((hw n q q').flatMap fun t => oc Gate.H Gate.H (wr q' hq') t)) φ1 x =
    Psi M q' x
  rw [act_ocH_list (wr q' hq') (hw n q q') (nodup_hw q q')
    (fun h => absurd ((wr_mem_hw hq').1 h).2 (lt_irrefl _)) φ1 hsupp x]
  by_cases hx' : x (wr q' hq') = 1
  · rw [ite_eq_left hx']
    have hb' : bt x q' = 1 := (bt_eq_one_iff x hq').2 hx'
    by_cases hxq : x (wr q hq) = 1
    · have hb : bt x q = 1 := (bt_eq_one_iff x hq).2 hxq
      rw [hv1 x hxq]
      unfold Psi
      rw [ite_eq_left hb, ite_eq_left hb', hagree x]
      by_cases hA : ∀ p, q' < p → bt x p = Mb M p
      · by_cases hZ : ∀ p, q < p → p < q' → bt x p = 0
        · rw [ite_eq_left ⟨hA, hZ, hb'⟩, ite_eq_left hA]
          have hl := lo_add_of_zero (x := x) (q := q) (k := q' - q) (by omega)
            (fun p h1 h2 => hZ p h1 (by omega))
          rw [Nat.add_sub_cancel' hqq.le, hb, one_mul] at hl
          rw [hl, hgm]
          by_cases hc : lo q x < M % 2 ^ q
          · rw [ite_eq_left hc, ite_eq_left (show lo q x + 2 ^ q < M % 2 ^ q + 2 ^ q by omega)]
          · rw [ite_eq_right hc, ite_eq_right (show ¬(lo q x + 2 ^ q < M % 2 ^ q + 2 ^ q) by omega)]
        · rw [ite_eq_right (fun h => hZ h.2.1), ite_eq_left hA,
            ite_eq_right (show ¬(lo q' x < M % 2 ^ q') by have := hbig x hZ; omega)]
      · rw [ite_eq_right (fun h => hA h.1), ite_eq_right hA]
    · have hb : bt x q = 0 := by
        have := bt_le_one x q
        have : bt x q ≠ 1 := fun h => hxq ((bt_eq_one_iff x hq).1 h)
        omega
      rw [hv x hxq, hx', Function.update_eq_self_iff.2 hx'.symm, ry11 hMq]
      unfold Psi
      rw [ite_eq_right (show ¬(bt x q = 1) by omega), ite_eq_left hb', hagree x]
      by_cases hA : ∀ p, q' < p → bt x p = Mb M p
      · by_cases hZ : ∀ p, q < p → p < q' → bt x p = 0
        · rw [ite_eq_left ⟨hA, hZ, hb'⟩, ite_eq_left hA, cth_mul_alp hM hMq]
          have hl := lo_add_of_zero (x := x) (q := q) (k := q' - q) (by omega)
            (fun p h1 h2 => hZ p h1 (by omega))
          rw [Nat.add_sub_cancel' hqq.le, hb, zero_mul, add_zero] at hl
          rw [ite_eq_left (show lo q' x < M % 2 ^ q' by rw [hl, hgm]; have := lo_lt q x; omega)]
        · rw [ite_eq_right (fun h => hZ h.2.1), ite_eq_left hA,
            ite_eq_right (show ¬(lo q' x < M % 2 ^ q') by have := hbig x hZ; omega), mul_zero]
      · rw [ite_eq_right (fun h => hA h.1), ite_eq_right hA, mul_zero]
  · rw [ite_eq_right hx']
    have hx0 : x (wr q' hq') = 0 := by
      rcases EXACTUNIV.fin2_cases (x (wr q' hq')) with h | h
      · exact h
      · exact absurd h hx'
    set y := zeroOn (hw n q q') x with hy
    have hyq : y (wr q hq) ≠ 1 := by
      rw [hy, zeroOn, ite_eq_left ((wr_mem_hw hq).2 ⟨le_rfl, hqq⟩)]
      decide
    have hyq' : y (wr q' hq') = 0 := by
      rw [hy, zeroOn, ite_eq_right (fun h => absurd ((wr_mem_hw hq').1 h).2 (lt_irrefl _))]
      exact hx0
    rw [hv y hyq, hyq', ry01, length_hw hqq.le (by omega)]
    unfold Psi
    have hb' : bt x q' = 0 := (bt_eq_zero_iff x hq').2 hx0
    have hbu : ∀ p, bt (Function.update y (wr q' hq') 1) p =
        if p = q' then 1 else if q ≤ p ∧ p < q' then 0 else bt x p := by
      intro p
      rw [bt_update, hy, bt_zeroOn_hw]
      rfl
    rw [ite_eq_right (show ¬(bt (Function.update y (wr q' hq') 1) q = 1) by
        rw [hbu q, ite_eq_right (show ¬(q = q') by omega),
          ite_eq_left (show q ≤ q ∧ q < q' from ⟨le_rfl, hqq⟩)]
        norm_num),
      ite_eq_right (show ¬(bt x q' = 1) by omega)]
    by_cases hA : ∀ p, q' < p → bt x p = Mb M p
    · rw [ite_eq_left hA, ite_eq_left, ← step_amp hqq hMq hgap]
      · ring
      · intro p hp
        rw [hbu]
        rcases lt_trichotomy p q' with h | h | h
        · rw [ite_eq_right (show ¬(p = q') by omega),
            ite_eq_left (show q ≤ p ∧ p < q' from ⟨hp.le, h⟩), hgap p hp h]
        · rw [ite_eq_left h, h, hMq']
        · rw [ite_eq_right (show ¬(p = q') by omega),
            ite_eq_right (show ¬(q ≤ p ∧ p < q') by omega), hA p h]
    · rw [ite_eq_right hA, ite_eq_right, mul_zero, mul_zero]
      intro h
      apply hA
      intro p hp
      have := h p (by omega)
      rwa [hbu, ite_eq_right (show ¬(p = q') by omega),
        ite_eq_right (show ¬(q ≤ p ∧ p < q') by omega)] at this

/-! ### First and last stage -/

lemma Mb_pow_lt {n q : ℕ} (hq : q < n) : Mb (2 ^ n) q = 0 := by
  rw [Mb, Nat.pow_div hq.le two_pos]
  obtain ⟨k, hk⟩ : ∃ k, n - q = k + 1 := ⟨n - q - 1, by omega⟩
  rw [hk, pow_succ, Nat.mul_mod_left]

lemma l0_le_n {M : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) : l0 M ≤ n := by
  by_contra h
  have := Mb_l0 hM
  rw [Mb_eq_zero_of_lt (lt_of_le_of_lt hMn (Nat.pow_lt_pow_right one_lt_two (by omega)))] at this
  exact absurd this (by norm_num)

lemma Mb_high {M p : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) (hp : n ≤ p) (hlp : l0 M < p) :
    Mb M p = 0 := by
  rcases lt_or_eq_of_le hp with h | rfl
  · exact Mb_eq_zero_of_lt (lt_of_le_of_lt hMn (Nat.pow_lt_pow_right one_lt_two h))
  rcases lt_or_eq_of_le hMn with h | rfl
  · exact Mb_eq_zero_of_lt h
  · exfalso
    have h1 := Mb_l0 hM
    rw [Mb_pow_lt hlp] at h1
    exact absurd h1 (by norm_num)

lemma mod_l0 {M : ℕ} (hM : 1 ≤ M) : M % 2 ^ l0 M = 0 := by
  have := mod_pow_zero_run M 0 (l0 M) fun p _ hp => by
    have h1 := Mb_le_one M p
    by_contra h2
    have := l0_le hM (show Mb M p = 1 by omega)
    omega
  rw [zero_add] at this
  rw [this, pow_zero, Nat.mod_one]

lemma alp_eq_mu {M L : ℕ} (hM : 1 ≤ M) (hh : hiM M L = 2 ^ L) : alp M L = mu M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hR : Real.sqrt ((hiM M L : ℝ) / M) * ((Real.sqrt 2) ^ L)⁻¹ = (Real.sqrt M)⁻¹ := by
    rw [hh, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_div (by positivity), sqrt_two_pow]
    have : (0 : ℝ) < Real.sqrt 2 ^ L := by positivity
    have : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.2 hMpos
    field_simp
  rw [alp, mu]
  exact_mod_cast hR

theorem act_svInit {M : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) :
    act (MBU.gateOp (svInit n M)) (ket 0) = WithLp.toLp 2 (Psi M (l0 M)) := by
  have hl0n := l0_le_n hM hMn
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hnx : (xw n M).Nodup := (List.nodup_finRange n).filter _
  set y0 : Qubits n := fun j => if j ∈ xw n M then 1 - (0 : Qubits n) j else (0 : Qubits n) j
    with hy0
  have hmemx : ∀ {p : ℕ} (hp : p < n), wr p hp ∈ xw n M ↔ l0 M < p ∧ Mb M p = 1 := by
    intro p hp
    simp only [xw, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, wr]
    have : n - 1 - (n - 1 - p) = p := by omega
    rw [this]
  have hy0w : ∀ {p : ℕ} (hp : p < n), (y0 (wr p hp) : ℕ) = if l0 M < p then Mb M p else 0 := by
    intro p hp
    rw [hy0]
    dsimp only
    by_cases h : l0 M < p
    · rw [ite_eq_left h]
      by_cases h2 : Mb M p = 1
      · rw [ite_eq_left ((hmemx hp).2 ⟨h, h2⟩), h2]
        rfl
      · rw [ite_eq_right (fun hm => h2 ((hmemx hp).1 hm).2)]
        have := Mb_le_one M p
        show 0 = Mb M p
        omega
    · rw [ite_eq_right (fun hm => h ((hmemx hp).1 hm).1), ite_eq_right h]
      rfl
  have hsupp : ∀ z : Qubits n, (∃ t ∈ hw n 0 (l0 M), z t = 1) → (ket y0 : State n) z = 0 := by
    rintro z ⟨t, ht, hzt⟩
    rw [ket_apply, ite_eq_right]
    rintro rfl
    rw [mem_hw] at ht
    have := hy0w (p := n - 1 - (t : ℕ)) (by omega)
    rw [wr_pos, hzt, ite_eq_right (by omega)] at this
    exact absurd this (by norm_num)
  have hkey : ∀ x : Qubits n, zeroOn (hw n 0 (l0 M)) x = y0 ↔
      (∀ p, l0 M < p → bt x p = Mb M p) ∧ bt x (l0 M) = 0 := by
    intro x
    constructor
    · intro h
      have hx : ∀ p (hp : p < n), l0 M ≤ p →
          ((x (wr p hp) : Fin 2) : ℕ) = if l0 M < p then Mb M p else 0 := by
        intro p hp hlp
        have := congrFun h (wr p hp)
        rw [zeroOn, ite_eq_right (fun hm => by have := (wr_mem_hw hp).1 hm; omega)] at this
        rw [this, hy0w hp]
      constructor
      · intro p hlp
        by_cases hp : p < n
        · rw [bt_wr x hp, hx p hp hlp.le, ite_eq_left hlp]
        · rw [bt_ge x (by omega), Mb_high hM hMn (by omega) hlp]
      · by_cases hp : l0 M < n
        · rw [bt_wr x hp, hx _ hp le_rfl, ite_eq_right (lt_irrefl _)]
        · exact bt_ge x (by omega)
    · rintro ⟨h1, h2⟩
      funext j
      obtain ⟨p, hp, rfl⟩ : ∃ p, ∃ hp : p < n, wr p hp = j := ⟨n - 1 - (j : ℕ), _, wr_pos j⟩
      rw [zeroOn]
      by_cases hm : wr p hp ∈ hw n 0 (l0 M)
      · rw [ite_eq_left hm]
        have hlt := ((wr_mem_hw hp).1 hm).2
        apply Fin.ext
        rw [hy0w hp, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right hm]
        have hge : l0 M ≤ p := by
          by_contra hc
          exact hm ((wr_mem_hw hp).2 ⟨Nat.zero_le _, by omega⟩)
        apply Fin.ext
        rw [hy0w hp, ← bt_wr x hp]
        rcases lt_or_eq_of_le hge with h | h
        · rw [ite_eq_left h, h1 p h]
        · rw [ite_eq_right (by omega), ← h, h2]
  have halp : alp M (l0 M) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ l0 M := by
    rw [alp, hiM, mod_l0 hM, Nat.sub_zero, div_self (ne_of_gt hMpos), Real.sqrt_one, one_mul]
    push_cast
    rw [inv_pow]
  ext x
  show _ = Psi M (l0 M) x
  rw [svInit, MBU.gateOp, Circuit.eval_append, AA.act_mul_apply, AA.act_xList _ hnx]
  show act (MBU.gateOp ((hw n 0 (l0 M)).flatMap fun t => MBU.oneC Gate.H t)) (ket y0) x = _
  rw [act_H_list (hw n 0 (l0 M)) (nodup_hw 0 (l0 M)) (ket y0) hsupp x,
    length_hw (Nat.zero_le _) hl0n, Nat.sub_zero, ket_apply]
  unfold Psi
  rw [mod_l0 hM]
  by_cases hz : zeroOn (hw n 0 (l0 M)) x = y0
  · obtain ⟨h1, h2⟩ := (hkey x).1 hz
    rw [ite_eq_left hz, ite_eq_left h1, ite_eq_right (show ¬(bt x (l0 M) = 1) by omega), mul_one,
      halp]
  · rw [ite_eq_right hz, mul_zero]
    by_cases h1 : ∀ p, l0 M < p → bt x p = Mb M p
    · have h2 : bt x (l0 M) = 1 := by
        have := bt_le_one x (l0 M)
        by_contra h3
        exact hz ((hkey x).2 ⟨h1, by omega⟩)
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (Nat.not_lt_zero _)]
    · rw [ite_eq_right h1]

/-- **The last stage**: with the top set bit `L`, the state is `M^{-1/2}` on the labels below `M`. -/
lemma Psi_top {M L : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) (hL : Mb M L = 1)
    (htop : ∀ p, L < p → Mb M p = 0) (hLn : L ≤ n) (x : Qubits n) :
    Psi M L x = if toNat x < M then mu M else 0 := by
  have hML : M = M % 2 ^ L + 2 ^ L := by
    have h1 := mod_pow_zero_run M (L + 1) n fun p h1 _ => htop p (by omega)
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hMn (Nat.pow_lt_pow_right one_lt_two (by omega))),
      mod_pow_succ', hL, one_mul] at h1
    exact h1
  have hh : hiM M L = 2 ^ L := by
    unfold hiM
    omega
  have hlo : (∀ p, L < p → bt x p = Mb M p) → lo n x = lo L x + bt x L * 2 ^ L := by
    intro hA
    rcases lt_or_eq_of_le hLn with h | rfl
    · have := lo_add_of_zero (x := x) (q := L) (k := n - L) (by omega)
        (fun p h1 h2 => (hA p h1).trans (htop p h1))
      rwa [Nat.add_sub_cancel' h.le] at this
    · rw [bt_ge x le_rfl, zero_mul, add_zero]
  rw [toNat_eq_lo]
  unfold Psi
  by_cases hA : ∀ p, L < p → bt x p = Mb M p
  · rw [ite_eq_left hA, hlo hA]
    by_cases hb : bt x L = 1
    · rw [ite_eq_left hb, hb, one_mul]
      by_cases hc : lo L x < M % 2 ^ L
      · rw [ite_eq_left hc, ite_eq_left (show lo L x + 2 ^ L < M by omega)]
      · rw [ite_eq_right hc, ite_eq_right (show ¬(lo L x + 2 ^ L < M) by omega)]
    · have hb0 : bt x L = 0 := by
        have := bt_le_one x L
        omega
      rw [ite_eq_right hb, hb0, zero_mul, add_zero, alp_eq_mu hM hh,
        ite_eq_left (show lo L x < M by have := lo_lt L x; omega)]
  · rw [ite_eq_right hA]
    obtain ⟨p, hp, hne⟩ : ∃ p, L < p ∧ bt x p ≠ Mb M p := by
      by_contra hc
      exact hA fun p hp => by
        by_contra h
        exact hc ⟨p, hp, h⟩
    rw [htop p hp] at hne
    have h1 : bt x p = 1 := by
      have := bt_le_one x p
      omega
    have hpn : p < n := by
      by_contra h
      rw [bt_ge x (by omega)] at h1
      exact absurd h1 (by norm_num)
    have h2 := pow_le_lo hpn h1
    have h3 : 2 ^ (L + 1) ≤ 2 ^ p := Nat.pow_le_pow_right two_pos hp
    rw [pow_succ] at h3
    rw [ite_eq_right (show ¬(lo n x < M) by omega)]

/-- **The uniform superposition**: `svCirc n M |0⟩ = M^{-1/2} ∑_{toNat x < M} |x⟩` for `1 ≤ M ≤ 2^n`. -/
theorem act_svCirc {M : ℕ} (hM : 1 ≤ M) (hMn : M ≤ 2 ^ n) :
    act (MBU.gateOp (svCirc n M)) (ket 0) =
      WithLp.toLp 2 (fun x => if toNat x < M then mu M else 0) := by
  have hl0 := Mb_l0 hM
  have hsteps : ∀ k, k ≤ n →
      act (MBU.gateOp ((List.range k).flatMap (step (n := n) M))) (WithLp.toLp 2 (Psi M (l0 M))) =
        WithLp.toLp 2 (Psi M (max (l0 M) (anc M (k - 1)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : anc M (0 - 1) = 0 := Nat.findGreatest_zero (P := fun q => Mb M q = 1)
      rw [h0, Nat.max_zero]
      show act (1 : Op n) _ = _
      rw [act_one]
      rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, MBU.gateOp, Circuit.eval_append, AA.act_mul_apply]
      show act (MBU.gateOp ([k].flatMap (step M))) (act (MBU.gateOp _) _) = _
      rw [ih (by omega), List.flatMap_singleton, Nat.add_sub_cancel]
      unfold step
      split_ifs with h
      · have hq := anc_le M (k - 1)
        have hle : l0 M ≤ anc M (k - 1) := le_anc (by omega) hl0
        have hspec : Mb M (anc M (k - 1)) = 1 := anc_spec (by omega) hl0
        rw [max_eq_right hle, anc_eq h.2.1, max_eq_right h.2.2.le]
        refine act_stage _ _ (by omega) hM hspec h.2.1 fun p hp1 hp2 => ?_
        have := anc_greatest hp1 (show p ≤ k - 1 by omega)
        have := Mb_le_one M p
        omega
      · show act (1 : Op n) _ = _
        rw [act_one]
        show WithLp.toLp 2 (Psi M (max (l0 M) (anc M (k - 1)))) = _
        congr 2
        by_cases hk1 : Mb M k = 1
        · have hl : l0 M = k := le_antisymm (l0_le hM hk1) (by omega)
          rw [anc_eq hk1, hl, max_eq_left (by have := anc_le M (k - 1); omega),
            max_self]
        · rcases Nat.eq_zero_or_pos k with rfl | hpos
          · rfl
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [anc_succ hk1, Nat.add_sub_cancel]
  have hl0n := l0_le_n hM hMn
  set L := max (l0 M) (anc M (n - 1)) with hLdef
  have hfacts : Mb M L = 1 ∧ (∀ p, L < p → Mb M p = 0) ∧ L ≤ n := by
    by_cases hlt : l0 M < n
    · have hle : l0 M ≤ anc M (n - 1) := le_anc (by omega) hl0
      have hL : L = anc M (n - 1) := max_eq_right hle
      refine ⟨hL ▸ anc_spec (by omega) hl0, fun p hp => ?_, by
        have := anc_le M (n - 1); omega⟩
      by_cases hpn : p ≤ n - 1
      · have := anc_greatest (show anc M (n - 1) < p by omega) hpn
        have := Mb_le_one M p
        omega
      · exact Mb_high hM hMn (by omega) (by omega)
    · have hL : L = l0 M := max_eq_left (by have := anc_le M (n - 1); omega)
      refine ⟨hL ▸ hl0, fun p hp => ?_, by omega⟩
      exact Mb_eq_zero_of_lt (lt_of_le_of_lt hMn (Nat.pow_lt_pow_right one_lt_two (by omega)))
  rw [svCirc, MBU.gateOp, Circuit.eval_append, AA.act_mul_apply]
  show act (MBU.gateOp ((List.range n).flatMap (step M))) (act (MBU.gateOp (svInit n M)) _) = _
  rw [act_svInit hM hMn, hsteps n le_rfl, ← hLdef]
  ext x
  exact Psi_top hM hMn hfacts.1 hfacts.2.1 hfacts.2.2 x

end SV

end

end QCertBench.SSOORACLE
