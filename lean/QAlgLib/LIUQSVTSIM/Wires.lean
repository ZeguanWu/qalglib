import QAlgLib.CTMODEL.Main

/-!
# LIUQSVTSIM: clean registers and relabeled wires

`Jd d` is the isometry that puts a register on the wires `d` and `|0⟩` on all others; item `EXACTUNIV`'s
`J n m` is the case "first `n` wires" (`J_eq_Jd`). Placing an operator on `d` and adding the other wires
commute (`embed_mul_Jd`), and the isometries compose (`Jd_mul_Jd`). With them:
* `implementsWithin_regroup`: two registers of ancillas, one after the other, are one register, and the
  errors add (used for the workspace and for the ancillas of imperfect queries);
* `implementsWithin_relabel`: the circuit's own wire order against "data first, ancillas last".
-/

namespace QAlgLib.LIUQSVTSIM

open Matrix QAlgLib.CIRCUIT
open QAlgLib.EXACTUNIV (J)
open QAlgLib.CTMODEL (ImplementsWithin implementsWithin_iff_norm norm_J_le)
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {k n N : ℕ}

/-- The label that is `x` on the wires `d` and `0` on the others. -/
def fill (d : Fin k ↪ Fin N) (x : Qubits k) : Qubits N :=
  Function.extend d x 0

theorem fill_apply (d : Fin k ↪ Fin N) (x : Qubits k) (i : Fin k) : fill d x (d i) = x i :=
  d.injective.extend_apply _ _ _

theorem fill_of_ne (d : Fin k ↪ Fin N) (x : Qubits k) {j : Fin N} (hj : ∀ i, d i ≠ j) :
    fill d x j = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hj i hi)

theorem fill_comp (d : Fin k ↪ Fin N) (x : Qubits k) : fill d x ∘ d = x :=
  funext (fill_apply d x)

theorem agree_fill (d : Fin k ↪ Fin N) (x : Qubits k) : Agree d (fill d x) 0 :=
  fun _ hj => fill_of_ne d x hj

theorem eq_fill_iff (d : Fin k ↪ Fin N) (z : Qubits N) (x : Qubits k) :
    z = fill d x ↔ Agree d z 0 ∧ z ∘ d = x := by
  constructor
  · rintro rfl
    exact ⟨agree_fill d x, fill_comp d x⟩
  · rintro ⟨h1, h2⟩
    exact eq_of_agree_of_comp_eq (h1.trans (agree_fill d x).symm) (h2.trans (fill_comp d x).symm)

theorem fill_fill (d₀ : Fin k ↪ Fin n) (d : Fin n ↪ Fin N) (x : Qubits k) :
    fill d (fill d₀ x) = fill (d₀.trans d) x := by
  refine ((eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, ?_⟩)
  · by_cases h : ∃ i, d i = j
    · obtain ⟨i, rfl⟩ := h
      rw [fill_apply]
      exact fill_of_ne d₀ x fun l hl => hj l (congrArg d hl)
    · exact fill_of_ne d _ fun i hi => h ⟨i, hi⟩
  · funext i
    show fill d (fill d₀ x) (d (d₀ i)) = x i
    rw [fill_apply, fill_apply]

/-- `|x⟩` goes to `|x⟩` on the wires `d`, with `|0⟩` on all other wires. -/
def Jd (d : Fin k ↪ Fin N) : Matrix (Qubits N) (Qubits k) ℂ :=
  Matrix.of fun z x => if z = fill d x then 1 else 0

theorem Jd_apply (d : Fin k ↪ Fin N) (z : Qubits N) (x : Qubits k) :
    Jd d z x = if z = fill d x then 1 else 0 := rfl

theorem mul_Jd_apply {ι : Type*} (M : Matrix ι (Qubits N) ℂ) (d : Fin k ↪ Fin N) (i : ι)
    (x : Qubits k) : (M * Jd d) i x = M i (fill d x) := by
  rw [mul_apply, Finset.sum_eq_single (fill d x)]
  · rw [Jd_apply, ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [Jd_apply, ite_eq_right hy, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem conjTranspose_Jd_mul_apply {ι : Type*} (d : Fin k ↪ Fin N) (M : Matrix (Qubits N) ι ℂ)
    (x : Qubits k) (i : ι) : ((Jd d)ᴴ * M) x i = M (fill d x) i := by
  have h : (Jd d)ᴴ * M = (Mᴴ * Jd d)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, conjTranspose_apply, mul_Jd_apply, conjTranspose_apply, star_star]

theorem Jd_mul_apply {ι : Type*} (d : Fin k ↪ Fin N) (M : Matrix (Qubits k) ι ℂ) (z : Qubits N)
    (i : ι) : (Jd d * M) z i = if Agree d z 0 then M (z ∘ d) i else 0 := by
  rw [mul_apply]
  simp only [Jd_apply, eq_fill_iff, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (z ∘ d)]
    · rw [ite_eq_left ⟨h, rfl⟩]
    · intro y _ hy
      rw [ite_eq_right fun h' => hy h'.2.symm]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => h h'.1

/-- **An operator on the wires `d`** commutes with adding the other wires in `|0⟩`. -/
theorem embed_mul_Jd (d : Fin k ↪ Fin N) (U : Op k) : embed d U * Jd d = Jd d * U := by
  ext z x
  rw [mul_Jd_apply, Jd_mul_apply, embed_apply, fill_comp]
  have h : Agree d z (fill d x) ↔ Agree d z 0 :=
    ⟨fun h => h.trans (agree_fill d x), fun h => h.trans (agree_fill d x).symm⟩
  simp only [h]

theorem Jd_mul_Jd (d₀ : Fin k ↪ Fin n) (d : Fin n ↪ Fin N) : Jd d * Jd d₀ = Jd (d₀.trans d) := by
  ext z x
  rw [mul_Jd_apply, Jd_apply, Jd_apply, fill_fill]

theorem Jd_conjTranspose_mul_self (d : Fin k ↪ Fin N) : (Jd d)ᴴ * Jd d = 1 := by
  ext y x
  rw [mul_Jd_apply, conjTranspose_apply, Jd_apply, one_apply]
  by_cases h : y = x
  · rw [h, ite_eq_left rfl, ite_eq_left rfl, star_one]
  · rw [ite_eq_right fun h' => h (by rw [← fill_comp d y, ← h', fill_comp]), ite_eq_right h,
      star_zero]

/-- `Jd d (Jd d)†` projects the wires outside `d` onto `|0⟩`. -/
theorem Jd_mul_conjTranspose_apply (d : Fin k ↪ Fin N) (z z' : Qubits N) :
    (Jd d * (Jd d)ᴴ) z z' = if z = z' ∧ Agree d z 0 then 1 else 0 := by
  rw [Jd_mul_apply]
  by_cases h : Agree d z 0
  · have hz : fill d (z ∘ d) = z := ((eq_fill_iff _ _ _).2 ⟨h, rfl⟩).symm
    rw [ite_eq_left h, conjTranspose_apply, Jd_apply, hz]
    by_cases hzz : z = z'
    · rw [ite_eq_left hzz.symm, ite_eq_left ⟨hzz, h⟩, star_one]
    · rw [ite_eq_right fun e => hzz e.symm, ite_eq_right fun e => hzz e.1, star_zero]
  · rw [ite_eq_right h, ite_eq_right fun e => h e.2]

theorem norm_Jd_le (d : Fin k ↪ Fin N) : ‖Jd d‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Jd d)
  rw [Jd_conjTranspose_mul_self, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (Jd d)]

/-- `J n m` is the isometry for the first `n` wires. -/
theorem J_eq_Jd (n m : ℕ) : J n m = Jd (Fin.castAddEmb m) := by
  ext z x
  rw [CTMODEL.J_apply, Jd_apply]
  have h : Fin.append x (0 : Qubits m) = fill (Fin.castAddEmb m) x := by
    refine (eq_fill_iff _ _ _).2 ⟨fun j hj => ?_, funext fun i => Fin.append_left _ _ _⟩
    refine Fin.addCases (fun i hj => absurd rfl (hj i)) (fun i _ => ?_) j hj
    rw [Fin.append_right]
    rfl
  rw [h]

/-! ### Exact and approximate clean implementations -/

theorem implementsWithin_zero_iff {n m : ℕ} {V : Op (n + m)} {U : Op n} :
    ImplementsWithin V U 0 ↔ V * J n m = J n m * U := by
  rw [implementsWithin_iff_norm, norm_le_zero_iff, sub_eq_zero]

/-- The wires of `(n + m) + m'` as those of `n + (m + m')`, in the same order. -/
def assocW (n m m' : ℕ) : Fin ((n + m) + m') ↪ Fin (n + (m + m')) :=
  (finCongr (Nat.add_assoc n m m')).toEmbedding

theorem J_assoc (n m m' : ℕ) : J n (m + m') = Jd (assocW n m m') * (J (n + m) m' * J n m) := by
  rw [J_eq_Jd, J_eq_Jd, J_eq_Jd, Jd_mul_Jd, Jd_mul_Jd]
  congr 1

/-- **Two registers of ancillas**: if `X` implements `Y` to error `ε`, and `Y` implements `V` to error
`ε'`, then `X` implements `V` to error `ε + ε'`, with both registers as ancillas. -/
theorem implementsWithin_regroup {n m m' : ℕ} {X : Op ((n + m) + m')} {Y : Op (n + m)} {V : Op n}
    {ε ε' : ℝ} (h : ImplementsWithin X Y ε) (h' : ImplementsWithin Y V ε') :
    ImplementsWithin (embed (assocW n m m') X) V (ε + ε') := by
  rw [implementsWithin_iff_norm] at h h' ⊢
  have e : embed (assocW n m m') X * J n (m + m') - J n (m + m') * V =
      Jd (assocW n m m') * ((X * J (n + m) m' - J (n + m) m' * Y) * J n m +
        J (n + m) m' * (Y * J n m - J n m * V)) := by
    rw [J_assoc, ← Matrix.mul_assoc, embed_mul_Jd]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e]
  have h1 : ‖(X * J (n + m) m' - J (n + m) m' * Y) * J n m‖ ≤ ε :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_J_le n m)).trans h)
  have h2 : ‖J (n + m) m' * (Y * J n m - J n m * V)‖ ≤ ε' :=
    (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_J_le _ m')).trans h')
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_Jd_le _)).trans ?_)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **The circuit's own wires.** `E` acts on a register of `R` wires and `w` clean work wires, and
implements `M` on the register exactly; the data sit on the wires `sys` of the register, the other
wires of the register start in `|0⟩`, and `M` takes them to `V` up to `ε`. If `τ` puts the data on the
first `n` wires, then `E` relabeled by `τ` implements `V` to error `ε`. -/
theorem implementsWithin_relabel {n m R w : ℕ} (τ : Fin (R + w) ↪ Fin (n + m))
    (sys : Fin n ↪ Fin R) (hτ : (sys.trans (Fin.castAddEmb w)).trans τ = Fin.castAddEmb m)
    {E : Op (R + w)} {M : Op R} {V : Op n} {ε : ℝ} (h : E * J R w = J R w * M)
    (h' : ‖M * Jd sys - Jd sys * V‖ ≤ ε) : ImplementsWithin (embed τ E) V ε := by
  rw [implementsWithin_iff_norm]
  have hJ : J n m = Jd τ * (J R w * Jd sys) := by
    rw [J_eq_Jd, J_eq_Jd, Jd_mul_Jd, Jd_mul_Jd, hτ]
  have e : embed τ E * J n m - J n m * V = Jd τ * (J R w * (M * Jd sys - Jd sys * V)) := by
    rw [hJ, ← Matrix.mul_assoc, embed_mul_Jd, Matrix.mul_assoc, ← Matrix.mul_assoc E, h]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [e]
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_Jd_le _)).trans ?_)
  exact (l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_J_le R w)).trans h')

end

end QAlgLib.LIUQSVTSIM
