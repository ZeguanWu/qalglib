import QCertBench.GFLOW.Bra

/-!
# GFLOW: one factor of the pattern in the `(Y, Z)` plane

BKMP07 p. 9 for one measured qubit `i`: the factor `X^{s_i}_{g(i)∖{i}} Z^{s_i}_{Odd(g(i))}
M_i^{(Y,Z),α_i}` on the state `(∏_{a∉S} ⟨+_{λ(a),α_a}|_a) E_G N_{I^c} ψ` gives the same state with `i`
measured, times a phase that depends only on the outcome `s_i` (`run_gflowCmds`).
* the measurement gives `i^{s_i} X_i^{s_i}` (Eq. (4) with its phase, `step_M_braSt_YZ`);
* the corrections act on the live qubits (`run_Zs_braSt`, `run_Xs_braSt`);
* `X_{g(i)∖{i}} Z_{Odd(g(i))} X_i = ± X_{g(i)} Z_{Odd(g(i))}`, which is `K_{g(i)}` up to a sign, and
  `K_{g(i)}` fixes `E_G N_{I^c}` (Eq. (1), `entPrep_flipSet`), since `i ∈ g(i)` by (G5) and
  `g(i) ⊆ I^c` (`corr_cancel`).
-/

namespace QCertBench.GFLOW

open QCertBench.VREG QCertBench.PATTERN QCertBench.OPENGRAPH QCertBench.PATTERNSEM
  QCertBench.CIRCUIT

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Registers of equal live sets -/

omit [Fintype V] in
lemma run_castReg_eq (σ : V → Fin 2) (l : List (Cmd V)) {T T' : Finset V} (h : T' = T)
    (v : Reg T') :
    run σ l T (castReg T' T v) = castReg (liveAfter l T') (liveAfter l T) (run σ l T' v) := by
  subst h
  rw [castReg_self, castReg_self]

omit [Fintype V] in
lemma liveAfter_map_Z (s : Signal V) :
    ∀ (ks : List V) (T : Finset V), liveAfter (ks.map fun k => Cmd.Z k s) T = T
  | [], _ => rfl
  | _ :: ks, T => liveAfter_map_Z s ks T

omit [Fintype V] in
lemma liveAfter_map_X (s : Signal V) :
    ∀ (ks : List V) (T : Finset V), liveAfter (ks.map fun k => Cmd.X k s) T = T
  | [], _ => rfl
  | _ :: ks, T => liveAfter_map_X s ks T

lemma castReg_braSt (κ : V → State 1) {S T : Finset V} (h : S = T) (w : VState V) :
    castReg S T (braSt κ S w) = braSt κ T w := by
  subst h
  exact castReg_self S _

lemma braSt_smul (κ : V → State 1) (S : Finset V) (c : ℂ) (w : VState V) :
    braSt κ S (c • w) = c • braSt κ S w := by
  ext x
  simp only [braSt_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-! ### Lists of corrections -/

/-- `∏_{k∈ks} Z_k^b` on the full register. -/
def pzl (ks : List V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => (ks.map fun k => (-1 : ℂ) ^ ((b : ℕ) * (z k : ℕ))).prod * w z

omit [Fintype V] [DecidableEq V] in
lemma pzl_apply (ks : List V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    pzl ks b w z = (ks.map fun k => (-1 : ℂ) ^ ((b : ℕ) * (z k : ℕ))).prod * w z :=
  rfl

omit [Fintype V] [DecidableEq V] in
lemma pzl_cons (k : V) (ks : List V) (b : Fin 2) (w : VState V) :
    pzl ks b (WithLp.toLp 2 fun z => (-1 : ℂ) ^ ((b : ℕ) * (z k : ℕ)) * w z) =
      pzl (k :: ks) b w := by
  ext z
  simp only [pzl_apply, List.map_cons, List.prod_cons]
  ring

/-- The run of the `Z` corrections on live qubits. -/
lemma run_Zs_braSt (σ : V → Fin 2) (κ : V → State 1) (s : Signal V) :
    ∀ (ks : List V) (T : Finset V) (u : VState V), (∀ k ∈ ks, k ∈ T) →
      run σ (ks.map fun k => Cmd.Z k s) T (braSt κ T u) =
        castReg T (liveAfter (ks.map fun k => Cmd.Z k s) T) (braSt κ T (pzl ks (s.eval σ) u))
  | [], T, u, _ => by
    rw [List.map_nil, run_nil_apply]
    have : pzl [] (s.eval σ) u = u := by
      ext z
      simp [pzl_apply]
    rw [this]
    exact (castReg_self T _).symm
  | k :: ks, T, u, h => by
    rw [List.map_cons, run_cons_apply, step_Z_braSt σ κ (h k List.mem_cons_self) s u,
      run_Zs_braSt σ κ s ks T _ fun k hk => h k (List.mem_cons_of_mem _ hk), pzl_cons]

/-- `X_S^b` on the full register, by `flipSet`. -/
def pxs (S : Finset V) (b : Fin 2) (w : VState V) : VState V :=
  WithLp.toLp 2 fun z => w (flipSet S b z)

omit [Fintype V] in
lemma pxs_apply (S : Finset V) (b : Fin 2) (w : VState V) (z : VQubits V) :
    pxs S b w z = w (flipSet S b z) :=
  rfl

omit [Fintype V] in
lemma pxs_cons {k : V} {ks : List V} (hk : k ∉ ks.toFinset) (b : Fin 2) (u : VState V) :
    pxs ks.toFinset b (px k b u) = pxs (k :: ks).toFinset b u := by
  ext z
  rw [pxs_apply, px_apply, pxs_apply, List.toFinset_cons, flipSet_insert hk]

/-- The run of the `X` corrections on distinct live qubits. -/
lemma run_Xs_braSt (σ : V → Fin 2) (κ : V → State 1) (s : Signal V) :
    ∀ (ks : List V) (T : Finset V) (u : VState V), ks.Nodup → (∀ k ∈ ks, k ∈ T) →
      run σ (ks.map fun k => Cmd.X k s) T (braSt κ T u) =
        castReg T (liveAfter (ks.map fun k => Cmd.X k s) T)
          (braSt κ T (pxs ks.toFinset (s.eval σ) u))
  | [], T, u, _, _ => by
    rw [List.map_nil, run_nil_apply]
    have : pxs ([] : List V).toFinset (s.eval σ) u = u := by
      ext z
      have hz : flipSet (∅ : Finset V) (s.eval σ) z = z := by
        funext a
        simp [flipSet]
      rw [pxs_apply, List.toFinset_nil, hz]
    rw [this]
    exact (castReg_self T _).symm
  | k :: ks, T, u, hnd, h => by
    rw [List.map_cons, run_cons_apply, step_X_braSt σ κ (h k List.mem_cons_self) s u,
      run_Xs_braSt σ κ s ks T _ (List.nodup_cons.1 hnd).2
        fun k hk => h k (List.mem_cons_of_mem _ hk),
      pxs_cons (by simpa using (List.nodup_cons.1 hnd).1)]

/-! ### The corrections of `i` undo `X_i^b` -/

/-- **The corrections of `i` complete `X_i^b` to the stabilizer `K_{g(i)}`** (BKMP07 p. 9): with
`i ∈ g` (G5) and `g ⊆ I^c`, there is a sign `c`, `|c| = 1`, such that
`X^b_{g∖{i}} Z^b_{Odd(g)} X^b_i E_G N_{I^c} ψ = c^b E_G N_{I^c} ψ` for all `ψ`. -/
lemma corr_cancel (og : OpenGraph V) [DecidableRel og.G.Adj] {g : Finset V} {i : V}
    (hig : i ∈ g) (hI : ∀ a ∈ g, a ∉ og.I) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (b : Fin 2) (ψ : VState {a // a ∈ og.I}),
      pxs (g.erase i) b (pzl (oddNbhd og.G g).toList b (px i b (entPrep og ψ))) =
        c ^ (b : ℕ) • entPrep og ψ := by
  obtain ⟨ε, hε, hstab⟩ := entPrep_flipSet og g hI
  refine ⟨ε * (-1 : ℂ) ^ ((oddNbhd og.G g ∩ g.erase i).card), ?_, fun b ψ => ?_⟩
  · rw [norm_mul, hε, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  ext z
  have hie : i ∉ g.erase i := Finset.notMem_erase i g
  have hflip : Function.update (flipSet (g.erase i) b z) i (flipSet (g.erase i) b z i + b) =
      flipSet g b z := by
    rw [← flipSet_insert hie, Finset.insert_erase hig]
  have hprod : ((oddNbhd og.G g).toList.map fun k =>
      (-1 : ℂ) ^ ((b : ℕ) * (flipSet (g.erase i) b z k : ℕ))).prod =
      zSign (oddNbhd og.G g) (flipSet (g.erase i) b z) ^ (b : ℕ) := by
    rw [Finset.prod_map_toList, zSign, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_mul, mul_comm]
  rw [pxs_apply, pzl_apply, px_apply, hflip, hprod, PiLp.smul_apply, smul_eq_mul]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · simp [flipSet_zero]
  · rw [hstab, zSign_flipSet]
    have h := zSign_mul_self (oddNbhd og.G g) z
    simp only [Fin.isValue, Fin.val_one, pow_one, one_mul]
    linear_combination ((-1 : ℂ) ^ (oddNbhd og.G g ∩ g.erase i).card * ε *
      entPrep og ψ z) * h

/-! ### One factor of the pattern -/

/-- The bras of the gflow pattern: `κ_a = |+_{λ(a),α_a}⟩`. -/
def plusKets (lam : PlaneAssignment V) (α : V → ℝ) (a : V) : State 1 :=
  ketPlane (lam a) (α a) 0

/-- **The factor of qubit `i` in the `(Y, Z)` plane** (BKMP07 p. 9), on the state
`(∏_{a∉S} ⟨+_{λ(a),α_a}|_a) E_G N_{I^c} ψ`: it measures `i` with outcome `+`, up to a phase `c` that
depends only on the outcome `σ i` (not on `S` or `ψ`). The hypotheses: `i` is live, its
corrections act on live qubits other than `i`, (G5), and `g(i) ⊆ I^c`. -/
theorem run_gflowCmds (og : OpenGraph V) [DecidableRel og.G.Adj] (lam : PlaneAssignment V)
    (g : V → Finset V) (α : V → ℝ) (σ : V → Fin 2) {i : V} (hlam : lam i = .YZ)
    (hig : i ∈ g i) (hodd : i ∉ oddNbhd og.G (g i)) (hI : ∀ a ∈ g i, a ∉ og.I) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (S : Finset V), i ∈ S →
      (∀ k ∈ oddNbhd og.G (g i), k ∈ S) → (∀ k ∈ g i, k ∈ S) →
        ∀ ψ : VState {a // a ∈ og.I},
          run σ (gflowCmds og lam g α i) S (braSt (plusKets lam α) S (entPrep og ψ)) =
            c • castReg (S.erase i) (liveAfter (gflowCmds og lam g α i) S)
              (braSt (plusKets lam α) (S.erase i) (entPrep og ψ)) := by
  obtain ⟨c, hc, hcorr⟩ := corr_cancel og hig hI
  refine ⟨Complex.I ^ (σ i : ℕ) * c ^ (σ i : ℕ), ?_, fun S hi hZ hX ψ => ?_⟩
  · rw [norm_mul, norm_pow, norm_pow, Complex.norm_I, hc, one_pow, one_mul]
  have hκ : plusKets lam α i = ketPlane .YZ (α i) 0 := by
    rw [plusKets, hlam]
  have hZ' : ∀ k ∈ (oddNbhd og.G (g i)).toList, k ∈ S.erase i := by
    intro k hk
    have hk' := Finset.mem_toList.1 hk
    exact Finset.mem_erase.2 ⟨fun h => hodd (h ▸ hk'), hZ k hk'⟩
  have hX' : ∀ k ∈ ((g i).erase i).toList, k ∈ S.erase i := by
    intro k hk
    have hk' := Finset.mem_toList.1 hk
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hk').1, hX k (Finset.mem_erase.1 hk').2⟩
  have hLZ : liveAfter ((oddNbhd og.G (g i)).toList.map fun k => Cmd.Z k (Signal.out i))
      (S.erase i) = S.erase i := liveAfter_map_Z _ _ _
  have hLX : liveAfter (((g i).erase i).toList.map fun k => Cmd.X k (Signal.out i))
      (S.erase i) = S.erase i := liveAfter_map_X _ _ _
  rw [gflowCmds, hlam, run_cons_apply, step_M_braSt_YZ σ _ (α i) hi hκ, map_smul, run_append,
    run_Zs_braSt σ _ _ _ (S.erase i) _ hZ', run_castReg_eq σ _ hLZ.symm,
    run_Xs_braSt σ _ _ _ (S.erase i) _ (Finset.nodup_toList _) hX', Finset.toList_toFinset,
    eval_out, hcorr]
  simp only [braSt_smul, map_smul, smul_smul]
  rw [castReg_braSt, castReg_braSt, castReg_braSt, castReg_braSt]
  all_goals simp only [liveAfter_append, liveAfter_map_Z, liveAfter_map_X, nextLive, liveAfter]
