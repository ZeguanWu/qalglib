import QAlgLib.TANUCU.Statement
import QAlgLib.CTMODEL.Ancilla
import QAlgLib.RECURSIVECSD.Sanity

/-!
# TANUCU: sanity checks

* **Hypotheses.** `tanLemma43_hyps`: for all `c, k ≥ 1` there are `V_x ∈ U(2^k)` as Lemma 4.3 asks,
  with `W = −I`.
* **The conclusion is not trivial.** `not_implementsWithin_one`: for `W = −I` the empty circuit
  (`W̃ = I`, no gate, no ancilla) is at distance `2`, so it does not implement `W` to any error
  `ε < 2`. `implementsWithin_one`: for `ε ≥ 2` it implements every `W`, so there the printed lemma
  has no content.
* **The conclusion is the printed one.** `tanApprox_one_iff`: `TanApprox W ε ℓ 1 M` unfolded is
  "some `W̃ ∈ U(2^{n+1})` implements `W` to error `ε` and has an exact Clifford+T implementation using
  `ℓ` T gates and `M` ancillas".
* **The bound.** `one_le_ucuBound`: for `k ≥ 1` and `0 < ε < 1` it is at least `1`.
* **The block's form.** `tanLemma43_blockForm`: the claim gives item `CTMODEL`'s `EpsApprox W ε ℓ m`,
  with the qubit `n + 1` counted in `m`. This is how block `tanucu` and Yuan–Zhang–Zi
  (arXiv:2608.17846v2) Lemma II.2 state the lemma.
-/

namespace QAlgLib.TANUCU

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL QAlgLib.RECURSIVECSD
open scoped Matrix.Norms.L2Operator

noncomputable section

local notation "J" => EXACTUNIV.J

/-! ## The hypotheses -/

/-- `∑_x |x⟩⟨x| ⊗ (−I) = −I`. -/
lemma ucOp_neg_one (c k : ℕ) : ucOp (fun _ : Qubits c => (-1 : Op k)) = -1 := by
  ext x y
  obtain ⟨⟨p, a⟩, rfl⟩ := (Fin.appendEquiv c k).surjective x
  obtain ⟨⟨q, b⟩, rfl⟩ := (Fin.appendEquiv c k).surjective y
  simp only [ucOp_apply, Matrix.neg_apply, one_apply, (Fin.appendEquiv c k).injective.eq_iff,
    Prod.mk.injEq]
  by_cases h : p = q <;> simp [h]

/-- **The hypotheses of `TanLemma43` hold together for all `c, k ≥ 1`**, with `W = −I`. -/
theorem tanLemma43_hyps (c k : ℕ) (_hc : 1 ≤ c) (_hk : 1 ≤ k) :
    ∃ V : Qubits c → Op k, (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) ∧ ucOp V = -1 := by
  refine ⟨fun _ => -1, fun _ => ?_, ucOp_neg_one c k⟩
  rw [mem_unitaryGroup_iff]
  simp

/-! ## The conclusion -/

lemma norm_J (n m : ℕ) : ‖J n m‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (J n m)
  rw [J_conj_mul_J, CStarRing.norm_one] at h
  nlinarith [norm_nonneg (J n m)]

/-- **The empty circuit does not implement `W = −I`** to any error `ε < 2`. -/
theorem not_implementsWithin_one (n : ℕ) {ε : ℝ} (hε : ε < 2) :
    ¬ ImplementsWithin (1 : Op (n + 1)) (-1 : Op n) ε := by
  rw [implementsWithin_iff_norm, not_le]
  have e : (1 : Op (n + 1)) * J n 1 - J n 1 * (-1 : Op n) = (2 : ℂ) • J n 1 := by
    rw [Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add, two_smul]
  rw [e, norm_smul, norm_J, mul_one]
  simpa using hε

/-- **For `ε ≥ 2` the empty circuit implements every unitary `W`**, so the printed lemma has no
content there. -/
theorem implementsWithin_one {n : ℕ} {W : Op n} (hW : W ∈ unitaryGroup (Qubits n) ℂ) {ε : ℝ}
    (hε : 2 ≤ ε) : ImplementsWithin (1 : Op (n + 1)) W ε := by
  rw [implementsWithin_iff_norm, Matrix.one_mul]
  have h1 : ‖J n 1 * W‖ ≤ 1 := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [norm_J, one_mul]
    exact norm_le_one_of_unitary hW
  have h2 := norm_sub_le (J n 1) (J n 1 * W)
  rw [norm_J] at h2
  linarith

/-- **`TanApprox W ε ℓ 1 M` is the printed conclusion.** -/
theorem tanApprox_one_iff {n : ℕ} (W : Op n) (ε : ℝ) (ℓ M : ℕ) :
    TanApprox W ε ℓ 1 M ↔
      ∃ Wt : Op (n + 1), Wt ∈ unitaryGroup (Qubits (n + 1)) ℂ ∧ ImplementsWithin Wt W ε ∧
        HasExactImpl Wt ℓ M :=
  Iff.rfl

/-! ## The bound -/

/-- For `0 < ε < 1` the printed expression `k + log(1/ε)` is at least `k`. -/
lemma le_add_logb (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (k : ℝ) ≤ k + Real.logb 2 (1 / ε) := by
  have h : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  linarith

/-- **The bound is at least `1`** for `k ≥ 1` and `0 < ε < 1`. -/
theorem one_le_ucuBound (n k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ ucuBound n k ε := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := hk1.trans (le_add_logb k hε hε1)
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have hA : 0 ≤ (2 : ℝ) ^ (((n : ℝ) + k) / 2) * Real.sqrt (k + Real.logb 2 (1 / ε)) := by positivity
  rw [ucuBound]
  nlinarith [mul_le_mul h4 h zero_le_one (by linarith)]

/-! ## The block's form -/

/-- **Block `tanucu`, and Yuan–Zhang–Zi Lemma II.2**: one Clifford+T circuit on `n + m` qubits
`ε`-approximates `W`, with T-count and ancilla count both at most `C · ucuBound n k ε`. Here the qubit
`n + 1` of Lemma 4.3 is one of the `m` ancillas. -/
theorem tanLemma43_blockForm (H : TanLemma43) :
    ∃ C : ℝ, ∀ c k : ℕ, 1 ≤ c → 1 ≤ k →
      ∀ V : Qubits c → Op k, (∀ x, V x ∈ unitaryGroup (Qubits k) ℂ) →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          ∃ ℓ m : ℕ, EpsApprox (ucOp V) ε ℓ m ∧
            (ℓ : ℝ) ≤ C * ucuBound (c + k) k ε ∧ (m : ℝ) ≤ C * ucuBound (c + k) k ε := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C + 1, fun c k hc hk V hV ε hε hε1 => ?_⟩
  obtain ⟨ℓ, M, hA, hℓ, hM⟩ := hC c k hc hk V hV ε hε hε1
  have hB := one_le_ucuBound (c + k) k hk hε hε1
  refine ⟨ℓ, 1 + M, (ancillaCount_claim _ _ _ _ _).2 ⟨1, M, rfl, hA⟩, ?_, ?_⟩
  · linarith
  · push_cast
    linarith

end

end QAlgLib.TANUCU
