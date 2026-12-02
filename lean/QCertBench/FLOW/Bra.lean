import QCertBench.FLOW.Statement
import QCertBench.PATTERNSEM.Main
import QCertBench.OPENGRAPH.Main
import QCertBench.GRAPHSTATE.Main

/-!
# FLOW: the state during the run, and one factor of the pattern

`Bst α S w` is `(∏_{a∉S} ⟨+_{α_a}|_a) w` on the register of the live qubits `S`, written as a sum
over the full assignments `z` of `V` that agree with `x` on `S`. The run of DK06's pattern keeps this
form:
* `step_M_Bst`: the measurement of `i` with outcome `b` gives `Bst α (S ∖ {i}) (Z_i^b w)` (DK06's
  Eq. (1), `⟨b_α| = ⟨+_α| Z^b`, exactly);
* `step_Z_Bst`, `step_X_Bst`: a Pauli correction on a live qubit acts on `w`;
* `stab_apply`: item OPENGRAPH's `K_a E_G N_{I^c} = E_G N_{I^c}` (`corrOp_entPrep`) in coordinates;
* `corr_cancel`: so the corrections of `i`, `X^{b}_{f(i)} ∏_{k∈G(f(i))∖{i}} Z_k^{b}`, undo `Z_i^b`
  (DK06's stabilizer rereading, p. 3).
-/

namespace QCertBench.FLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.GRAPHSTATE QCertBench.PAULI QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Pauli actions on the full register, in coordinates -/

/-- `Z_i^b`: the phase `(-1)^{b z_i}`. -/
def pz (i : V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => (-1 : ℂ) ^ ((b : ℕ) * (z i : ℕ)) * w z

/-- `X_i^b`: the bit flip `z_i ↦ z_i + b`. -/
def px (i : V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => w (Function.update z i (z i + b))

/-- `∏_{k∈ks} Z_k^b`. -/
def pzl (ks : List V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => (ks.map fun k => (-1 : ℂ) ^ ((b : ℕ) * (z k : ℕ))).prod * w z

omit [Fintype V] [DecidableEq V] in
lemma pz_apply (i : V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    pz i b w z = (-1 : ℂ) ^ ((b : ℕ) * (z i : ℕ)) * w z :=
  rfl

omit [Fintype V] in
lemma px_apply (i : V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    px i b w z = w (Function.update z i (z i + b)) :=
  rfl

omit [Fintype V] [DecidableEq V] in
lemma pzl_apply (ks : List V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    pzl ks b w z = (ks.map fun k => (-1 : ℂ) ^ ((b : ℕ) * (z k : ℕ))).prod * w z :=
  rfl

omit [Fintype V] [DecidableEq V] in
lemma pzl_cons (k : V) (ks : List V) (b : Fin 2) (w : VState V) :
    pzl ks b (pz k b w) = pzl (k :: ks) b w := by
  ext z
  simp only [pzl_apply, pz_apply, List.map_cons, List.prod_cons]
  ring

/-! ### The state during the run -/

/-- **The state after measuring the qubits outside `S`** with outcome `+`: `(∏_{a∉S} ⟨+_{α_a}|_a) w`
on the register of `S`, as a sum over the full assignments that agree with `x` on `S`. -/
def Bst (α : V → ℝ) (S : Finset V) (w : VState V) : Reg S :=
  WithLp.toLp 2 fun x => ∑ z : VQubits V,
    if ∀ a : {a // a ∈ S}, z a.1 = x a then
      (∏ a ∈ Sᶜ, starRingEnd ℂ (ketPM (α a) 0 ![z a])) * w z
    else 0

lemma Bst_apply (α : V → ℝ) (S : Finset V) (w : VState V) (x : VQubits {a // a ∈ S}) :
    Bst α S w x = ∑ z : VQubits V,
      if ∀ a : {a // a ∈ S}, z a.1 = x a then
        (∏ a ∈ Sᶜ, starRingEnd ℂ (ketPM (α a) 0 ![z a])) * w z
      else 0 :=
  rfl

/-- With nothing measured, the state is `w`. -/
lemma Bst_univ_apply (α : V → ℝ) (w : VState V) (x : VQubits {a // a ∈ (Finset.univ : Finset V)}) :
    Bst α Finset.univ w x = w (fun a => x ⟨a, Finset.mem_univ a⟩) := by
  rw [Bst_apply, Finset.sum_eq_single (fun a => x ⟨a, Finset.mem_univ a⟩)]
  · simp
  · intro z _ hz
    rw [ite_eq_right]
    intro h
    exact hz (funext fun a => h ⟨a, Finset.mem_univ a⟩)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `⟨b_α| = ⟨+_α| Z^b` in coordinates (DK06's Eq. (1)): `conj ⟨c|b_α⟩ = conj ⟨c|+_α⟩ (-1)^{bc}`. -/
lemma star_ketPM (α : ℝ) (b c : Fin 2) :
    starRingEnd ℂ (ketPM α b ![c]) =
      starRingEnd ℂ (ketPM α 0 ![c]) * (-1 : ℂ) ^ ((b : ℕ) * (c : ℕ)) := by
  fin_cases c
  · simp [ketPM_apply_zero]
  · fin_cases b
    · simp [ketPM_apply_one]
    · simp [ketPM_apply_one, map_mul, map_neg]

/-- **A measurement** of the live qubit `i` in the `(X, Y)` plane at the angle `α_i`, with no
signals, outcome `b = σ i`: `⟨b_{α_i}|_i (∏_{a∉S} ⟨+|_a) w = (∏_{a∉S∖{i}} ⟨+|_a) Z_i^b w`. -/
lemma step_M_Bst (σ : V → Fin 2) (α : V → ℝ) {S : Finset V} {i : V} (hi : i ∈ S)
    (w : VState V) :
    step σ (Cmd.M i .XY (α i) Signal.zero Signal.zero) S (Bst α S w) =
      Bst α (S.erase i) (pz i (σ i) w) := by
  ext x
  rw [step_M_apply σ .XY (α i) _ _ hi]
  simp only [eval_zero, planeAngle_zero_zero, ketPlane_XY, Bst_apply, pz_apply]
  have hP : ∀ (c : Fin 2) (z : VQubits V),
      (∀ a : {a // a ∈ S}, z a.1 =
          (fun a : {a // a ∈ S} => if h : a.1 ∈ S.erase i then x ⟨a.1, h⟩ else c) a) ↔
        (∀ a : {a // a ∈ S.erase i}, z a.1 = x a) ∧ z i = c := by
    intro c z
    constructor
    · intro h
      refine ⟨fun a => ?_, ?_⟩
      · have := h ⟨a.1, Finset.mem_of_mem_erase a.2⟩
        simpa [a.2] using this
      · have := h ⟨i, hi⟩
        simpa using this
    · rintro ⟨h, hc⟩ a
      by_cases ha : a.1 ∈ S.erase i
      · simpa [ha] using h ⟨a.1, ha⟩
      · have : a.1 = i := by
          by_contra hne
          exact ha (Finset.mem_erase.2 ⟨hne, a.2⟩)
        simp [this, hc]
  have hcompl : (S.erase i)ᶜ = insert i Sᶜ := by
    ext a
    by_cases ha : a = i <;> simp [ha]
  have hi' : i ∉ Sᶜ := by simpa using hi
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hQ : ∀ a : {a // a ∈ S.erase i}, z a.1 = x a
  · rw [ite_eq_left hQ, Finset.sum_eq_single (z i)]
    · rw [ite_eq_left ((hP (z i) z).2 ⟨hQ, rfl⟩), hcompl, Finset.prod_insert hi', star_ketPM]
      ring
    · intro c _ hc
      rw [ite_eq_right]
      intro h
      exact hc ((hP c z).1 h).2.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hQ]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [ite_eq_right]
    intro h
    exact hQ ((hP c z).1 h).1

/-- **A `Z` correction** on a live qubit: `Z_j^v (∏_{a∉S} ⟨+|_a) w = (∏_{a∉S} ⟨+|_a) Z_j^v w`. -/
lemma step_Z_Bst (σ : V → Fin 2) (α : V → ℝ) {S : Finset V} {j : V} (hj : j ∈ S) (s : Signal V)
    (w : VState V) :
    step σ (Cmd.Z j s) S (Bst α S w) = Bst α S (pz j (s.eval σ) w) := by
  ext x
  rw [step_Z_apply σ s hj]
  simp only [Bst_apply, pz_apply, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ∀ a : {a // a ∈ S}, z a.1 = x a
  · rw [ite_eq_left h, ite_eq_left h, ← h ⟨j, hj⟩]
    ring
  · rw [ite_eq_right h, ite_eq_right h]

lemma fin2_add_self (v : Fin 2) : v + v = 0 := by
  fin_cases v <;> rfl

/-- **An `X` correction** on a live qubit: `X_j^v (∏_{a∉S} ⟨+|_a) w = (∏_{a∉S} ⟨+|_a) X_j^v w`. -/
lemma step_X_Bst (σ : V → Fin 2) (α : V → ℝ) {S : Finset V} {j : V} (hj : j ∈ S) (s : Signal V)
    (w : VState V) :
    step σ (Cmd.X j s) S (Bst α S w) = Bst α S (px j (s.eval σ) w) := by
  ext x
  rw [step_X_apply σ s hj]
  simp only [Bst_apply, px_apply]
  generalize s.eval σ = v
  let e : VQubits V → VQubits V := fun z => Function.update z j (z j + v)
  have he : ∀ z, e (e z) = z := by
    intro z
    funext a
    by_cases ha : a = j
    · subst ha
      simp [e, add_assoc, fin2_add_self]
    · simp [e, Function.update_of_ne ha]
  have hC : ∀ z : VQubits V,
      (∀ a : {a // a ∈ S}, z a.1 = Function.update x ⟨j, hj⟩ (x ⟨j, hj⟩ + v) a) ↔
        (∀ a : {a // a ∈ S}, e z a.1 = x a) := by
    intro z
    refine forall_congr' fun a => ?_
    by_cases ha : a.1 = j
    · have ha' : a = ⟨j, hj⟩ := Subtype.ext ha
      rw [ha']
      simp only [Function.update_self, e]
      constructor
      · intro h
        rw [h, add_assoc, fin2_add_self, add_zero]
      · intro h
        rw [← h, add_assoc, fin2_add_self, add_zero]
    · have ha' : a ≠ ⟨j, hj⟩ := fun h => ha (congrArg Subtype.val h)
      simp only [e, Function.update_of_ne ha, Function.update_of_ne ha']
  have hP : ∀ z : VQubits V, (∏ a ∈ Sᶜ, starRingEnd ℂ (ketPM (α a) 0 ![e z a])) =
      ∏ a ∈ Sᶜ, starRingEnd ℂ (ketPM (α a) 0 ![z a]) := by
    intro z
    refine Finset.prod_congr rfl fun a ha => ?_
    have hne : a ≠ j := by
      rintro rfl
      exact (Finset.mem_compl.1 ha) hj
    simp [e, Function.update_of_ne hne]
  refine Fintype.sum_equiv ⟨e, e, he, he⟩ _ _ fun z => ?_
  have hee : Function.update (e z) j (e z j + v) = z := he z
  simp only [Equiv.coe_fn_mk]
  rw [hee, hP, if_congr (hC z) rfl rfl]


omit [Fintype V] [DecidableEq V] in
lemma pzl_nil (b : Fin 2) (w : VState V) : pzl [] b w = w := by
  ext z
  simp [pzl_apply]

/-! ### The stabilizer `K_a` in coordinates -/

omit [Fintype V] in
lemma corrLabel_site (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (p q : Fin 2) :
    pauliMat (corrLabel G a b) p q =
      if b = a then (if q = p + 1 then 1 else 0)
      else if G.Adj a b then (if q = p then (-1 : ℂ) ^ (p : ℕ) else 0)
      else (if q = p then 1 else 0) := by
  unfold corrLabel
  split_ifs <;> fin_cases p <;> fin_cases q <;>
    simp_all [pauliMat, pauliXMat, pauliZMat]

/-- `(K_a w)(x) = (∏_{b∼a} (-1)^{x_b}) w(x with x_a flipped)`. -/
lemma vact_corrOp_apply (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) (w : VState V)
    (x : VQubits V) :
    vact (corrOp G a) w x =
      (∏ b ∈ G.neighborFinset a, (-1 : ℂ) ^ (x b : ℕ)) * w (Function.update x a (x a + 1)) := by
  rw [vact_apply, Finset.sum_eq_single (Function.update x a (x a + 1))]
  · congr 1
    rw [corrOp, VLocal.vPauli_apply, SimpleGraph.neighborFinset_eq_filter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [corrLabel_site]
    by_cases hb : b = a
    · subst hb
      simp
    · simp only [hb, ↓reduceIte, Function.update_of_ne hb]
  · intro z _ hz
    obtain ⟨b, hb⟩ : ∃ b, z b ≠ Function.update x a (x a + 1) b := Function.ne_iff.mp hz
    rw [corrOp, VLocal.vPauli_apply, Finset.prod_eq_zero (Finset.mem_univ b), zero_mul]
    rw [corrLabel_site]
    by_cases hba : b = a
    · subst hba
      simp only [Function.update_self] at hb
      simp [hb]
    · rw [Function.update_of_ne hba] at hb
      by_cases hab : G.Adj a b <;> simp [hba, hab, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The stabilizer at a non-input** (item OPENGRAPH's `corrOp_entPrep`, BKMP07 Eq. (1)), in
coordinates: `⟨x|E_G N_{I^c} ψ⟩ = (∏_{b∼a} (-1)^{x_b}) ⟨x ⊕ e_a|E_G N_{I^c} ψ⟩` for `a ∉ I`. -/
lemma entPrep_stab (og : OpenGraph V) [DecidableRel og.G.Adj] {a : V} (ha : a ∉ og.I)
    (ψ : VState {a // a ∈ og.I}) (x : VQubits V) :
    entPrep og ψ x =
      (∏ b ∈ og.G.neighborFinset a, (-1 : ℂ) ^ (x b : ℕ)) *
        entPrep og ψ (Function.update x a (x a + 1)) := by
  conv_lhs => rw [← corrOp_entPrep og a ha ψ]
  rw [vact_corrOp_apply]

/-- **The corrections of `i` undo `Z_i^b`** (DK06 p. 3, the stabilizer rereading): with `i ∼ a`,
`X_a^b ∏_{k∈G(a)∖{i}} Z_k^b Z_i^b w = w` for a vector `w` stabilized by `K_a`. -/
lemma corr_cancel (G : SimpleGraph V) [DecidableRel G.Adj] {i a : V} (hia : G.Adj i a)
    (b : Fin 2) (w : VState V)
    (hw : ∀ x, w x = (∏ k ∈ G.neighborFinset a, (-1 : ℂ) ^ (x k : ℕ)) *
      w (Function.update x a (x a + 1))) :
    px a b (pzl ((G.neighborFinset a).erase i).toList b (pz i b w)) = w := by
  ext x
  rw [px_apply, pzl_apply, pz_apply, Finset.prod_map_toList]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · simp
  · have hne : i ≠ a := G.ne_of_adj hia
    have hiN : i ∈ G.neighborFinset a := (G.mem_neighborFinset a i).2 hia.symm
    have hk : ∀ k ∈ (G.neighborFinset a).erase i,
        Function.update x a (x a + 1) k = x k := by
      intro k hk
      have hka : k ≠ a := by
        rintro rfl
        exact G.loopless.irrefl k ((G.mem_neighborFinset k k).1 (Finset.mem_of_mem_erase hk))
      exact Function.update_of_ne hka _ _
    simp only [Fin.isValue, Fin.val_one, one_mul]
    rw [Finset.prod_congr rfl fun k hk' => by rw [hk k hk'], Function.update_of_ne hne,
      hw x, ← Finset.mul_prod_erase _ _ hiN]
    ring

/-! ### Registers of equal live sets -/

omit [Fintype V] in
lemma castReg_castReg {S T U : Finset V} (h₁ : S = T) (h₂ : T = U) (v : Reg S) :
    castReg T U (castReg S T v) = castReg S U v := by
  subst h₁
  subst h₂
  rw [castReg_self, castReg_self]

omit [Fintype V] in
lemma run_castReg (σ : V → Fin 2) (l : List (Cmd V)) {T T' : Finset V} (h : T' = T)
    (v : Reg T') :
    run σ l T (castReg T' T v) = castReg (liveAfter l T') (liveAfter l T) (run σ l T' v) := by
  subst h
  rw [castReg_self, castReg_self]

omit [Fintype V] in
lemma liveAfter_Zs (s : Signal V) :
    ∀ (ks : List V) (T : Finset V), liveAfter (ks.map fun k => Cmd.Z k s) T = T
  | [], _ => rfl
  | _ :: ks, T => liveAfter_Zs s ks T

/-- The run of the `Z` corrections on live qubits. -/
lemma run_Zs_Bst (σ : V → Fin 2) (α : V → ℝ) (s : Signal V) :
    ∀ (ks : List V) (T : Finset V) (u : VState V), (∀ k ∈ ks, k ∈ T) →
      run σ (ks.map fun k => Cmd.Z k s) T (Bst α T u) =
        castReg T (liveAfter (ks.map fun k => Cmd.Z k s) T) (Bst α T (pzl ks (s.eval σ) u))
  | [], T, u, _ => by
    rw [List.map_nil, run_nil_apply, pzl_nil]
    exact (castReg_self T _).symm
  | k :: ks, T, u, h => by
    rw [List.map_cons, run_cons_apply, step_Z_Bst σ α (h k List.mem_cons_self) s u,
      run_Zs_Bst σ α s ks T _ fun k hk => h k (List.mem_cons_of_mem _ hk), pzl_cons]

/-- **The factor of qubit `i`**, `X^{s_i}_{f(i)} ∏_{k∈G(f(i))∖{i}} Z_k^{s_i} M_i^{α_i}`, on the
state `(∏_{a∉S} ⟨+|_a) w` with `w` stabilized by `K_{f(i)}`: it measures `i` with outcome `+`. -/
lemma run_qubitCmds_Bst (og : OpenGraph V) [DecidableRel og.G.Adj] (f : V → V) (α : V → ℝ)
    (σ : V → Fin 2) {S : Finset V} {i : V} (hi : i ∈ S) (hf : f i ∈ S.erase i)
    (hk : ∀ k ∈ (og.G.neighborFinset (f i)).erase i, k ∈ S.erase i)
    (hadj : og.G.Adj i (f i)) (w : VState V)
    (hw : ∀ x, w x = (∏ k ∈ og.G.neighborFinset (f i), (-1 : ℂ) ^ (x k : ℕ)) *
      w (Function.update x (f i) (x (f i) + 1))) :
    run σ (qubitCmds og f α i) S (Bst α S w) =
      castReg (S.erase i) (liveAfter (qubitCmds og f α i) S) (Bst α (S.erase i) w) := by
  have hL : ∀ k ∈ ((og.G.neighborFinset (f i)).erase i).toList, k ∈ S.erase i :=
    fun k hk' => hk k (Finset.mem_toList.1 hk')
  have hZ : liveAfter (((og.G.neighborFinset (f i)).erase i).toList.map
      fun k => Cmd.Z k (Signal.out i)) (S.erase i) = S.erase i :=
    liveAfter_Zs _ _ _
  rw [qubitCmds, run_cons_apply, step_M_Bst σ α hi, run_append,
    run_Zs_Bst σ α _ _ (S.erase i) _ hL, run_castReg σ _ hZ.symm, run_cons_apply, run_nil_apply,
    step_X_Bst σ α hf _, eval_out, castReg_castReg (by rw [hZ]) (liveAfter_append _ _ _).symm,
    corr_cancel og.G hadj (σ i) w hw]

end

end QCertBench.FLOW
