import QCertBench.SSOORACLE.Cx
import QCertBench.SSOHAM.AMat

/-!
# SSOORACLE: `U_x`, `U_y` and the padding (Eqs. (37)–(38), (43)–(47); issues SSO-15–SSO-18)

The entries of `A(s)` (`Amat_apply`), the padding `padF` (`isPad`: `d + 1` indices per row containing
every nonzero entry), and the stored values on the padding (`entryS_eq_Amat`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT QCertBench.Query
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

/-! ## The entries of `A(s)` -/

lemma Amat_apply (A : Op n) (s : ℝ) (β τ : Fin 2) (j i : Qubits n) :
    SSOHAM.Amat A s (Fin.append ![β] j) (Fin.append ![τ] i) =
      if τ = β then (-1 : ℂ) ^ (β : ℕ) * ((1 - s : ℝ) : ℂ) * (if j = i then 1 else 0)
      else (s : ℂ) * A j i := by
  rw [SSOHAM.Amat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, DENSITY.kron_apply,
    DENSITY.kron_apply]
  simp only [op1, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> rcases EXACTUNIV.fin2_cases τ with rfl | rfl <;>
    simp [PAULI.pauliZMat, pauliXMat]

lemma split_eq (J : Qubits (1 + n)) :
    J = Fin.append ![J (Fin.castAdd n 0)] (fun i => J (Fin.natAdd 1 i)) := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [Fin.append_left]
    rfl
  | right k => rw [Fin.append_right]

/-! ## The padding -/

/-- The labels `l < d`. -/
def lowSet (n d : ℕ) : Finset (Qubits n) := Finset.univ.filter fun l : Qubits n => toNat l < d

lemma card_lowSet {d : ℕ} (hd : d ≤ 2 ^ n) : (lowSet n d).card = d := by
  refine (Finset.card_bij (fun l _ => toNat l) (fun l hl => ?_) (fun l _ l' _ h => ?_)
    (fun k hk => ?_)).trans (Finset.card_range d)
  · rw [lowSet, Finset.mem_filter] at hl
    exact Finset.mem_range.2 hl.2
  · exact toNat_bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h
  · rw [Finset.mem_range] at hk
    obtain ⟨l, -, hl⟩ := toNat_bijOn.surjOn (Set.mem_Iio.2 (lt_of_lt_of_le hk hd))
    exact ⟨l, by rw [lowSet, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hl]; exact hk⟩, hl⟩

lemma padF_eq (d : ℕ) (pos : Qubits n → Qubits n → Qubits n) (β : Fin 2) (j : Qubits n) :
    padF d pos (Fin.append ![β] j) =
      insert (Fin.append ![β] j) ((lowSet n d).image fun l => Fin.append ![1 + β] (pos j l)) := by
  rw [padF, lowSet]
  congr 2
  funext l
  have h0 : (Fin.append ![β] j : Qubits (1 + n)) 0 = β := rfl
  have h1 : (fun i => (Fin.append ![β] j : Qubits (1 + n)) (Fin.natAdd 1 i)) = j := by
    funext i
    rw [Fin.append_right]
  rw [h0, h1]
  congr 2
  rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> rfl

lemma append_inj_right {a : Fin 2} {u v : Qubits n} (h : (Fin.append ![a] u : Qubits (1 + n)) =
    Fin.append ![a] v) : u = v := by
  funext i
  have := congrFun h (Fin.natAdd 1 i)
  rwa [Fin.append_right, Fin.append_right] at this

lemma pos_injOn {d : ℕ} {A : Op n} {pos : Qubits n → Qubits n → Qubits n} {P : Op (n + n)}
    (hP : Sparse.IsPositionOracle (s := d) A pos P) (j : Qubits n) :
    Set.InjOn (pos j) (lowSet n d : Set (Qubits n)) := by
  intro l hl l' hl' h
  have hl2 : toNat l < d := by simpa [lowSet] using hl
  have hl2' : toNat l' < d := by simpa [lowSet] using hl'
  have e1 := hP.2.1 j l hl2
  have e2 := hP.2.1 j l' hl2'
  rw [h, ← e2] at e1
  have hU := hP.1
  rw [mem_unitaryGroup_iff'] at hU
  have e3 := congrArg (act (star P)) e1
  rw [← AA.act_mul_apply, ← AA.act_mul_apply, hU, act_one_apply, act_one_apply] at e3
  have e4 := congrFun (congrArg (fun φ : State (n + n) => φ.ofLp) e3) (Fin.append j l)
  simp only [ket_apply, ite_true] at e4
  have e5 : Fin.append j l = Fin.append j l' := by
    by_contra hne
    rw [ite_eq_right hne] at e4
    exact one_ne_zero e4
  funext i
  have := congrFun e5 (Fin.natAdd n i)
  rwa [Fin.append_right, Fin.append_right] at this

/-- **The padding pads** (issue SSO-16). -/
theorem isPad {d : ℕ} (hdn : d ≤ 2 ^ n) {A : Op n} {pos : Qubits n → Qubits n → Qubits n}
    {P : Op (n + n)} (hP : Sparse.IsPositionOracle (s := d) A pos P) (s : ℝ) :
    SSOLCU.IsPad d A s (padF d pos) := by
  intro J
  obtain ⟨β, j, rfl⟩ : ∃ β j, J = Fin.append ![β] j := ⟨_, _, split_eq J⟩
  have hnot : Fin.append ![β] j ∉ (lowSet n d).image fun l => Fin.append ![1 + β] (pos j l) := by
    rw [Finset.mem_image]
    rintro ⟨l, -, hl⟩
    have h0 : (Fin.append ![1 + β] (pos j l) : Qubits (1 + n)) 0 = 1 + β := rfl
    have h1 : (Fin.append ![β] j : Qubits (1 + n)) 0 = β := rfl
    have := congrFun hl 0
    rw [h0, h1] at this
    rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> exact absurd this (by decide)
  refine ⟨?_, fun I hI => ?_⟩
  · rw [padF_eq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn, card_lowSet hdn]
    intro l hl l' hl' h
    exact pos_injOn hP j hl hl' (append_inj_right h)
  · obtain ⟨τ, i, rfl⟩ : ∃ τ i, I = Fin.append ![τ] i := ⟨_, _, split_eq I⟩
    rw [Amat_apply] at hI
    rw [padF_eq]
    split_ifs at hI with hτ hji
    · subst hτ hji
      exact Finset.mem_insert_self _ _
    · exact absurd (by rw [mul_zero]) hI
    · have hA : A j i ≠ 0 := fun h => hI (by rw [h, mul_zero])
      obtain ⟨d', hd', -, -, hall⟩ := hP.2.2 j
      obtain ⟨l, hl, rfl⟩ := hall i hA
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, ?_, ?_⟩)
      · rw [lowSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by omega⟩
      · congr 2
        rcases EXACTUNIV.fin2_cases β with rfl | rfl <;>
          rcases EXACTUNIV.fin2_cases τ with rfl | rfl <;> first | rfl | exact absurd rfl hτ

/-- **The stored values on the padding** are the entries of `A(s)`. -/
lemma entryS_eq_Amat {d : ℕ} {A : Op n} {pos : Qubits n → Qubits n → Qubits n} (s : ℝ)
    (β τ : Fin 2) (j i : Qubits n) (hI : Fin.append ![τ] i ∈ padF d pos (Fin.append ![β] j)) :
    entryS s β τ (A j i) = SSOHAM.Amat A s (Fin.append ![β] j) (Fin.append ![τ] i) := by
  rw [Amat_apply, entryS]
  rw [padF_eq, Finset.mem_insert] at hI
  rcases hI with h | h
  · have hτ : τ = β := congrFun h 0
    have hij : i = j := append_inj_right (hτ ▸ h)
    subst hτ hij
    simp
  · rw [Finset.mem_image] at h
    obtain ⟨l, -, hl⟩ := h
    have hτ : τ = 1 + β := (congrFun hl 0).symm
    have hne : τ ≠ β := by
      subst hτ
      rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> decide
    rw [ite_eq_right hne, ite_eq_right hne]


/-! ## `Y` relabelled, and `U_x` -/

lemma not_mem_image_pad {d : ℕ} (pos : Qubits n → Qubits n → Qubits n) (β : Fin 2) (j : Qubits n) :
    Fin.append ![β] j ∉ (lowSet n d).image fun l => Fin.append ![1 + β] (pos j l) := by
  rw [Finset.mem_image]
  rintro ⟨l, -, hl⟩
  have h0 : (Fin.append ![1 + β] (pos j l) : Qubits (1 + n)) 0 = 1 + β := rfl
  have h1 : (Fin.append ![β] j : Qubits (1 + n)) 0 = β := rfl
  have := congrFun hl 0
  rw [h0, h1] at this
  rcases EXACTUNIV.fin2_cases β with rfl | rfl <;> exact absurd this (by decide)

/-- **`Y|β, j⟩|0⟩ = (d+1)^{-1/2} ∑_{I ∈ F_{(β,j)}} |β, j⟩|I⟩|00⟩`** (Eqs. (43)–(44)). -/
theorem act_yOp_padF {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {A : Op n}
    {pos : Qubits n → Qubits n → Qubits n} {P : Op (n + n)}
    (hP : Sparse.IsPositionOracle (s := d) A pos P) (β : Fin 2) (j : Qubits n) :
    act (yOp d pos P) (ket (lab β 0 j 0)) =
      SSOLCU.nrm d • ∑ I ∈ padF d pos (Fin.append ![β] j),
        ket (Fin.append (Fin.append ![β] j) (Fin.append I (0 : Qubits 2))) := by
  rw [act_yOp hd hdn hP, padF_eq, Finset.sum_insert (not_mem_image_pad pos β j),
    Finset.sum_image (fun l hl l' hl' h => pos_injOn hP j hl hl' (append_inj_right h)), add_comm]
  rfl

lemma append_zero0 {a b : ℕ} : (Fin.append (0 : Qubits a) (0 : Qubits b) : Qubits (a + b)) = 0 := by
  funext k
  induction k using Fin.addCases with
  | left k => rw [Fin.append_left]; rfl
  | right k => rw [Fin.append_right]; rfl

lemma lab_zero (β : Fin 2) (j : Qubits n) :
    ket (lab β 0 j 0) = tensor (ket (Fin.append ![β] j)) (SSOLCU.zt n) := by
  rw [lab, append_zero_one, append_zero0, SSOLCU.zt, tensor_ket]

lemma upd_q4 (J I : Qubits (1 + n)) (b : Fin 2) :
    Function.update (Fin.append J (Fin.append I (0 : Qubits 2))) (q4 n) b =
      Fin.append J (Fin.append I ![0, b]) := by
  rw [q4, Sanity.update_append_right, Sanity.update_append_right]
  congr 2
  funext k
  fin_cases k <;> simp

lemma tensor_qb (J I : Qubits (1 + n)) (u v : ℂ) :
    tensor (ket J) (tensor (ket I) (tensor (ket (0 : Qubits 1)) (SSOLCU.qb u v))) =
      u • ket (Fin.append J (Fin.append I ![0, 0])) + v • ket (Fin.append J (Fin.append I ![0, 1])) := by
  rw [SSOLCU.qb, tensor_add_right', tensor_smul_right, tensor_smul_right, tensor_add_right',
    tensor_smul_right, tensor_smul_right, tensor_add_right', tensor_smul_right, tensor_smul_right]
  have e0 : (Fin.append (0 : Qubits 1) (0 : Qubits 1) : Qubits (1 + 1)) = ![0, 0] := by
    funext k
    fin_cases k <;> rfl
  have e1 : (Fin.append (0 : Qubits 1) (1 : Qubits 1) : Qubits (1 + 1)) = ![0, 1] := by
    funext k
    fin_cases k <;> rfl
  simp only [tensor_ket]
  rw [e0, e1]

lemma lab_vals (β τ : Fin 2) (j i : Qubits n) :
    let x : Qubits (Rg n) := Fin.append (Fin.append ![β] j) (Fin.append (Fin.append ![τ] i) (0 : Qubits 2))
    x (yb n) = β ∧ x (yt n) = τ ∧ jx x = j ∧ ix x = i ∧ x (q4 n) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [yb]
  · simp [yt]
  · funext k
    simp [jx, yj]
  · funext k
    simp [ix, yr]
  · simp [q4]



lemma zero2 : (0 : Qubits 2) = ![0, 0] := by
  funext k
  fin_cases k <;> rfl

/-- **`C` on a label of the padding**: `R(β, τ, c_{ji})|0⟩` on `q₄`. -/
lemma act_cOp_pad {p w : ℕ} {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ}
    {M : Circuit Gate (WC p w)} (hM : IsArith code s g CM M) {d : ℕ} {A : Op n}
    {pos : Qubits n → Qubits n → Qubits n} {Ov : Op (n + n + p)} (hO : IsValXor code A Ov)
    (β τ : Fin 2) (j i : Qubits n)
    (hI : Fin.append ![τ] i ∈ padF d pos (Fin.append ![β] j)) :
    act (cOp hM hO) (ket (Fin.append (Fin.append ![β] j) (Fin.append (Fin.append ![τ] i) (0 : Qubits 2)))) =
      tensor (ket (Fin.append ![β] j)) (tensor (ket (Fin.append ![τ] i)) (tensor (ket (0 : Qubits 1))
        (SSOLCU.qb (g (SSOHAM.Amat A s (Fin.append ![β] j) (Fin.append ![τ] i)))
          ((Real.sqrt (1 - ‖SSOHAM.Amat A s (Fin.append ![β] j) (Fin.append ![τ] i)‖) : ℝ) : ℂ)))) := by
  obtain ⟨hxb, hxt, hxj, hxi, hxq⟩ := lab_vals β τ j i
  have hcv : code.Valid (cval hO j i) ∧ code.dec (cval hO j i) = A j i :=
    (Classical.choose_spec hO.2).1 j i
  obtain ⟨-, h00, h10, -⟩ := RB_spec hM β τ hcv.1
  have hdec : code.dec (cval hO j i) = A j i := hcv.2
  show act (EXACTUNIV.fib (q4 n) fun y => RB hM (y (yb n)) (y (yt n)) (cval hO (jx y) (ix y)))
    (ket _) = _
  rw [act_fib_ket, Function.update_eq_self_iff.2 hxq.symm, hxq, hxb, hxt, hxj, hxi, upd_q4,
    tensor_qb, h00, h10, hdec, entryS_eq_Amat s β τ j i hI, ← zero2]

/-- **`U_x = C_x Y` satisfies Eq. (37)** with `F = padF` and `g = gX` (issues SSO-15, SSO-16). -/
theorem isUx {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {p w : ℕ} {code : Sparse.ValueCode p}
    {s : ℝ} {CM : ℕ} {Mx : Circuit Gate (WC p w)} (hMx : IsArith code s SSOLCU.gX CM Mx)
    {A : Op n} {pos : Qubits n → Qubits n → Qubits n} {Ov : Op (n + n + p)} {P : Op (n + n)}
    (hO : IsValXor code A Ov) (hP : Sparse.IsPositionOracle (s := d) A pos P) :
    SSOLCU.IsUx d A s (padF d pos) SSOLCU.gX (cOp hMx hO * yOp d pos P) := by
  intro J
  obtain ⟨β, j, rfl⟩ : ∃ β j, J = Fin.append ![β] j := ⟨_, _, split_eq J⟩
  rw [← lab_zero, AA.act_mul_apply, act_yOp_padF hd hdn hP, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨τ, i, rfl⟩ : ∃ τ i, I = Fin.append ![τ] i := ⟨_, _, split_eq I⟩
  exact act_cOp_pad hMx hO β τ j i hI



/-! ## `U_y` -/

/-- The swap of `q₃` and `q₄`. -/
def swapQ (y : Qubits (Rg n)) : Qubits (Rg n) :=
  Fin.append (fun i : Fin (1 + n) => y (Fin.castAdd (SSOLCU.L n) i))
    (Fin.append (fun i : Fin (1 + n) => y (Fin.natAdd (1 + n) (Fin.castAdd (1 + 1) i)))
      ![y (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) 1)), y (Fin.natAdd (1 + n) (Fin.natAdd (1 + n) 0))])

/-- `T`: the swap of `q₃`, `q₄`; `S ⊗ T` (SSO19 p. 8). -/
def tSwap (n : ℕ) : Op (Rg n) := EXACTUNIV.perm swapQ
def stOp (n : ℕ) : Op (Rg n) := SSOLCU.S n * tSwap n

lemma swapLab_append (a b : Qubits (1 + n)) (c : Qubits (1 + 1)) :
    SSOLCU.swapLab (Fin.append a (Fin.append b c)) = Fin.append b (Fin.append a c) := by
  unfold SSOLCU.swapLab
  simp only [Fin.append_left, Fin.append_right]

lemma swapQ_append (a b : Qubits (1 + n)) (c : Qubits (1 + 1)) :
    swapQ (Fin.append a (Fin.append b c)) = Fin.append a (Fin.append b ![c 1, c 0]) := by
  unfold swapQ
  simp only [Fin.append_left, Fin.append_right]

lemma act_stOp (y : Qubits (Rg n)) : act (stOp n) (ket y) = ket (SSOLCU.swapLab (swapQ y)) := by
  rw [stOp, AA.act_mul_apply, tSwap, MCGATE.act_perm_ket,
    show SSOLCU.S n = EXACTUNIV.perm SSOLCU.swapLab from rfl, MCGATE.act_perm_ket]

lemma tensor_qb' (I J : Qubits (1 + n)) (u v : ℂ) :
    tensor (ket I) (tensor (ket J) (tensor (SSOLCU.qb u v) (ket (0 : Qubits 1)))) =
      u • ket (Fin.append I (Fin.append J ![0, 0])) + v • ket (Fin.append I (Fin.append J ![1, 0])) := by
  rw [SSOLCU.qb, tensor_add_left, tensor_smul_left, tensor_smul_left, tensor_add_right',
    tensor_smul_right, tensor_smul_right, tensor_add_right', tensor_smul_right, tensor_smul_right]
  have e0 : (Fin.append (0 : Qubits 1) (0 : Qubits 1) : Qubits (1 + 1)) = ![0, 0] := by
    funext k
    fin_cases k <;> rfl
  have e1 : (Fin.append (1 : Qubits 1) (0 : Qubits 1) : Qubits (1 + 1)) = ![1, 0] := by
    funext k
    fin_cases k <;> rfl
  simp only [tensor_ket]
  rw [e0, e1]

/-- **`U_y = (S⊗T) C_y Y (S⊗T)` satisfies Eq. (38)** with `F = padF` (issue SSO-18). -/
theorem isUy {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 ^ n) {p w : ℕ} {code : Sparse.ValueCode p}
    {s : ℝ} {CM : ℕ} {My : Circuit Gate (WC p w)} (hMy : IsArith code s gY CM My)
    {A : Op n} (hA : A.IsHermitian) {pos : Qubits n → Qubits n → Qubits n} {Ov : Op (n + n + p)}
    {P : Op (n + n)} (hO : IsValXor code A Ov) (hP : Sparse.IsPositionOracle (s := d) A pos P) :
    SSOLCU.IsUy d A s (padF d pos) (stOp n * (cOp hMy hO * (yOp d pos P * stOp n))) := by
  intro J
  obtain ⟨β, j, rfl⟩ : ∃ β j, J = Fin.append ![β] j := ⟨_, _, split_eq J⟩
  have hH := SSOHAM.Amat_isHermitian hA s
  have hin : tensor (ket (0 : Qubits (1 + n))) (tensor (ket (Fin.append ![β] j))
      (ket (0 : Qubits (1 + 1)))) = ket (Fin.append 0 (Fin.append (Fin.append ![β] j) 0)) := by
    rw [tensor_ket, tensor_ket]
  have hlab : (ket (Fin.append (Fin.append ![β] j) (Fin.append (0 : Qubits (1 + n))
      (![(0 : Qubits (1 + 1)) 1, (0 : Qubits (1 + 1)) 0] : Qubits (1 + 1)))) : State (Rg n)) =
      ket (lab β 0 j 0) := by
    rw [lab, append_zero_one]
    congr 3
    funext k
    fin_cases k <;> rfl
  rw [hin, AA.act_mul_apply, AA.act_mul_apply, AA.act_mul_apply, act_stOp, swapQ_append,
    swapLab_append, hlab, act_yOp_padF hd hdn hP, map_smul, map_sum, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨τ, i, rfl⟩ : ∃ τ i, I = Fin.append ![τ] i := ⟨_, _, split_eq I⟩
  rw [act_cOp_pad hMy hO β τ j i hI, tensor_qb, map_add, map_smul, map_smul, act_stOp, act_stOp,
    swapQ_append, swapQ_append, swapLab_append, swapLab_append, tensor_qb', gY, ← hH.apply,
    norm_star, star_star]
  rfl



/-! ## Unitarity -/

lemma interp_mem_unitaryGroup {p : ℕ} {O : ∀ i, Op (size n p i)}
    (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ) :
    ∀ (k : ℕ) (g : QSym Box (size n p) access k), interp O k g ∈ unitaryGroup (Qubits k) ℂ := by
  rintro k (g | ⟨i, s⟩)
  · exact (gate_mat_mem_unitaryGroup_and_adjoint g).1
  · cases s with
    | fwd => exact hU i
    | inv _ => exact Unitary.star_mem (hU i)
    | ctrl _ => exact controlled_mem_unitaryGroup (hU i)
    | ctrlInv _ _ => exact controlled_mem_unitaryGroup (Unitary.star_mem (hU i))

lemma perm_mem_unitaryGroup {N : ℕ} (σ : Qubits N → Qubits N) (hσ : ∀ y, σ (σ y) = y) :
    EXACTUNIV.perm σ ∈ unitaryGroup (Qubits N) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, EXACTUNIV.perm, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ x)]
  · by_cases h : x = y
    · subst h
      simp
    · have hne : σ x ≠ σ y := fun e => h (by rw [← hσ x, e, hσ])
      simp [hne, h]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma split3 (y : Qubits (Rg n)) : ∃ (a b : Qubits (1 + n)) (c : Qubits (1 + 1)),
    y = Fin.append a (Fin.append b c) := by
  refine ⟨fun i => y (Fin.castAdd _ i), fun i => y (Fin.natAdd _ (Fin.castAdd _ i)),
    fun i => y (Fin.natAdd _ (Fin.natAdd _ i)), ?_⟩
  rw [Fin.append_castAdd_natAdd (f := fun i : Fin (SSOLCU.L n) => y (Fin.natAdd _ i)),
    Fin.append_castAdd_natAdd]

lemma isU_stOp : stOp n ∈ unitaryGroup (Qubits (Rg n)) ℂ := by
  refine mul_mem (perm_mem_unitaryGroup SSOLCU.swapLab fun y => ?_)
    (perm_mem_unitaryGroup swapQ fun y => ?_)
  · obtain ⟨a, b, c, rfl⟩ := split3 y
    rw [swapLab_append, swapLab_append]
  · obtain ⟨a, b, c, rfl⟩ := split3 y
    rw [swapQ_append, swapQ_append]
    congr 2
    funext k
    fin_cases k <;> rfl

lemma isU_yOp {d : ℕ} (hd : 1 ≤ d) {p : ℕ} {A : Op n} {pos : Qubits n → Qubits n → Qubits n}
    {O : ∀ i, Op (size n p i)} (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ)
    (hP : Sparse.IsPositionOracle (s := d) A pos (O .pos)) :
    yOp d pos (O .pos : Op (n + n)) ∈ unitaryGroup (Qubits (Rg n)) ℂ :=
  isU_of_cleanImpl (cleanImpl_yProg hd hP)
    (Circuit.eval_mem_unitaryGroup (interp O) (interp_mem_unitaryGroup hU) _)

lemma isU_cOp {p w : ℕ} {code : Sparse.ValueCode p} {s : ℝ} {g : ℂ → ℂ} {CM : ℕ}
    {M : Circuit Gate (WC p w)} (hM : IsArith code s g CM M) {A : Op n}
    {O : ∀ i, Op (size n p i)} (hU : ∀ i, O i ∈ unitaryGroup (Qubits (size n p i)) ℂ)
    (hO : IsValXor code A (O .val)) : cOp hM hO ∈ unitaryGroup (Qubits (Rg n)) ℂ :=
  isU_of_cleanImpl (cleanImpl_cProg hM hO)
    (Circuit.eval_mem_unitaryGroup (interp O) (interp_mem_unitaryGroup hU) _)


end

end QCertBench.SSOORACLE
