import QCertBench.QSVTGIBBS.Implement
import QCertBench.QSVTGIBBS.Budget
import QCertBench.QSVTGIBBS.Amplify

/-!
# QSVTGIBBS: the procedure (claim `Gibbs`)

* The projection onto `goodSub` keeps the labels with the ancillas in `0` (`good_eq_mask`), and
  `P_K((X ⊗ I)(|0⟩ ⊗ χ)) = |0⟩ ⊗ (block(X) ⊗ I)χ` (`good_kron_lift`): what the circuit prepares.
* With `B = 2(1 + ε) block(C)`, `‖B − e^{−β(H+I)/2}‖ ≤ η` (`Implement`); `Budget` gives the norm of the
  good part, at least `(√(𝒵/n) − η)/(2(1 + ε)) ≥ √z/(4(1 + ε))`, so `λ ≥ w = z/(16(1 + ε)²)`.
* `Amplify` with this `w` gives `L ≤ 4C(1 + ε) log(2/δ)/√z`, success `1 − δ²`, and a good part
  `c P_K A|0⟩` with `c ≠ 0`; normalized, it is a phase times `|0⟩ ⊗ (B ⊗ I)Φ/‖(B ⊗ I)Φ‖`, within
  `2η/√(𝒵/n)` of the purification (`Budget`).
-/

namespace QCertBench.QSVTGIBBS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ## The good part -/

section Good

variable {m s : ℕ}

/-- `v` with the labels whose ancillas are not `0` removed. -/
def mask (m s : ℕ) (v : State (m + s + s)) : State (m + s + s) :=
  WithLp.toLp 2 fun z => if anc m s z = 0 then v z else 0

lemma mask_apply (v : State (m + s + s)) (z : Qubits (m + s + s)) :
    mask m s v z = if anc m s z = 0 then v z else 0 := rfl

lemma mask_mem (v : State (m + s + s)) : mask m s v ∈ goodSub m s := by
  intro z hz
  rw [mask_apply, if_neg hz]

/-- The projection onto the good subspace is the mask. -/
lemma good_eq_mask (v : State (m + s + s)) : ROT2.good (goodSub m s) v = mask m s v := by
  unfold ROT2.good
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mask_mem v) fun w hw => ?_
  rw [PWGIBBS.inner_eq_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : anc m s z = 0
  · have : (v - mask m s v) z = 0 := by
      rw [PiLp.sub_apply, mask_apply, if_pos h, sub_self]
    rw [this, star_zero, zero_mul]
  · rw [hw z h, mul_zero]

lemma split3 (z : Qubits (m + s + s)) : ∃ a x r, z = Fin.append (Fin.append (a : Qubits m) (x : Qubits s)) (r : Qubits s) :=
  ⟨anc m s z, fun j => z (Fin.castAdd s (Fin.natAdd m j)), fun j => z (Fin.natAdd (m + s) j), by
    conv_lhs => rw [← append_split z]
    congr 1
    exact (append_split (fun i => z (Fin.castAdd s i))).symm⟩

/-- `((X ⊗ I)(|0⟩ ⊗ χ))(0, x, r) = ∑_{x'} X_{(0,x),(0,x')} χ(x', r)`. -/
lemma kron_lift_apply (X : Op (m + s)) (χ : State (s + s)) (x r : Qubits s) :
    act (kron X 1) (lift m s χ) (Fin.append (Fin.append (0 : Qubits m) x) r) =
      ∑ x' : Qubits s, X (Fin.append 0 x) (Fin.append 0 x') * χ (Fin.append x' r) := by
  rw [act_apply, sum_qubits_add]
  rw [Finset.sum_congr rfl fun u _ => Fintype.sum_eq_single r fun r' hr' => by
    rw [kron_apply, Matrix.one_apply, if_neg (Ne.symm hr'), mul_zero, zero_mul]]
  simp only [kron_apply, Matrix.one_apply_eq, mul_one]
  rw [sum_qubits_add, Fintype.sum_eq_single (0 : Qubits m) fun a' ha' => by
    simp [lift_append, ha']]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [lift_append, if_pos rfl]

/-- `((block(X) ⊗ I)χ)(x, r) = ∑_{x'} X_{(0,x),(0,x')} χ(x', r)`. -/
lemma kron_block_apply (X : Op (m + s)) (χ : State (s + s)) (x r : Qubits s) :
    act (kron (BLOCKENC.block X) 1) χ (Fin.append x r) =
      ∑ x' : Qubits s, X (Fin.append 0 x) (Fin.append 0 x') * χ (Fin.append x' r) := by
  rw [act_apply, sum_qubits_add]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Fintype.sum_eq_single r fun r' hr' => by
    rw [kron_apply, Matrix.one_apply, if_neg (Ne.symm hr'), mul_zero, zero_mul]]
  rw [kron_apply, Matrix.one_apply, if_pos rfl, mul_one, BLOCKENC.block_apply]

/-- **What the circuit prepares**: `P_K((X ⊗ I)(|0⟩ ⊗ χ)) = |0⟩ ⊗ (block(X) ⊗ I)χ`. -/
lemma good_kron_lift (X : Op (m + s)) (χ : State (s + s)) :
    ROT2.good (goodSub m s) (act (kron X 1) (lift m s χ)) =
      lift m s (act (kron (BLOCKENC.block X) 1) χ) := by
  rw [good_eq_mask]
  ext z
  obtain ⟨a, x, r, rfl⟩ := split3 z
  rw [mask_apply, anc_append, lift_append]
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl, if_pos rfl, kron_lift_apply, kron_block_apply]
  · rw [if_neg ha, if_neg ha]

end Good

/-! ## Normalization -/

section Norm

variable {N : ℕ}

lemma normalize_smul (c : ℂ) (v : State N) : normalize (c • v) = (c / (‖c‖ : ℂ)) • normalize v := by
  rw [normalize, normalize, norm_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  rw [mul_inv]
  ring

lemma normalize_ofReal_smul {r : ℝ} (hr : 0 < r) (v : State N) :
    normalize (((r : ℝ) : ℂ) • v) = normalize v := by
  rw [normalize_smul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    div_self (Complex.ofReal_ne_zero.2 hr.ne'), one_smul]

lemma normalize_lift {m s : ℕ} (χ : State (s + s)) :
    normalize (lift m s χ) = lift m s (normalize χ) := by
  rw [normalize, normalize, norm_lift, lift_smul]

end Norm

lemma kron_smul_left {s : ℕ} (c : ℂ) (A : Op s) : kron (c • A) (1 : Op s) = c • kron A 1 := by
  refine op_ext_append fun x x' y y' => ?_
  rw [Matrix.smul_apply, kron_apply, kron_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma kron_one_mem {k s : ℕ} {X : Op k} (hX : X ∈ unitaryGroup (Qubits k) ℂ) :
    kron X (1 : Op s) ∈ unitaryGroup (Qubits (k + s)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, kron_conjTranspose, kron_mul_kron,
    conjTranspose_one, Matrix.mul_one]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hX
  rw [hX, kron_one_one]

/-! ## The claim -/

/-- **The claim `Gibbs`.** -/
theorem gibbs : Gibbs := by
  obtain ⟨K, K', hImp⟩ := implement
  obtain ⟨C₁, hAmp⟩ := amplify
  refine ⟨4 * C₁, K, K', fun a s β ε hβ hε hε2 => ?_⟩
  obtain ⟨d, C, hd, hd', hU, hCU, hBE⟩ := hImp a s β ε hβ hε hε2
  refine ⟨d, C, hd, hd', hU, hCU, fun z δ hz hz1 hδ hδ1 => ?_⟩
  have h1ε : 0 < 1 + ε := by linarith
  set w := z / (16 * (1 + ε) ^ 2) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    nlinarith
  obtain ⟨l, hl, hcU, hcA, hcAi, hrun⟩ :=
    hAmp (1 + (1 + a) + s + s) w δ hw0 hw1 hδ hδ1.le
  have hsw : Real.sqrt w = Real.sqrt z / (4 * (1 + ε)) := by
    rw [hw, Real.sqrt_div hz.le, show (16 : ℝ) * (1 + ε) ^ 2 = (4 * (1 + ε)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hszpos : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hL : ((2 * l + 1 : ℕ) : ℝ) ≤ 4 * C₁ * (1 + ε) * Real.log (2 / δ) / Real.sqrt z := by
    rw [hsw] at hl
    calc ((2 * l + 1 : ℕ) : ℝ) ≤ C₁ * (Real.log (2 / δ) / (Real.sqrt z / (4 * (1 + ε)))) := hl
      _ = 4 * C₁ * (1 + ε) * Real.log (2 / δ) / Real.sqrt z := by
          field_simp
  refine ⟨l, hL, hcA, hcAi, hcU, fun hβ1 => ?_, fun εU H U P O hBEU hH hH1 hzZ hη hP hPprep hO => ?_⟩
  · -- the total use count
    have h1 := hd' hβ1
    have hL0 : (0 : ℝ) ≤ ((2 * l + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    calc ((2 * l + 1 : ℕ) : ℝ) * ((max d 2 : ℕ) : ℝ)
        ≤ (4 * C₁ * (1 + ε) * Real.log (2 / δ) / Real.sqrt z) *
            (K' * Real.sqrt β * Real.log (1 / ε)) :=
          mul_le_mul hL h1 (Nat.cast_nonneg _) (hL0.trans hL)
      _ =4 * C₁ * K' * (1 + ε) * Real.log (2 / δ) * (Real.sqrt β * Real.log (1 / ε)) /
            Real.sqrt z := by ring
  · -- the instance
    obtain ⟨hunit, -, -, hnorm⟩ := hBE εU H U hBEU hH hH1
    set X := Circuit.eval (QEVT.Sym.mat U) C with hX
    set η := ε + 8 * (1 + ε) * d * Real.sqrt εU with hηdef
    set B' : Op s := ((2 * (1 + ε) : ℝ) : ℂ) • BLOCKENC.block X with hB'
    set g := act (kron (BLOCKENC.block X) 1) (bell s) with hg
    have hB'n : ‖B' - gibbsMap H β‖ ≤ η := by rw [norm_sub_rev]; exact hnorm
    have hgood : ROT2.good (goodSub (1 + (1 + a)) s) (act (kron X 1 * P) (ket 0)) =
        lift (1 + (1 + a)) s g := by
      rw [act_mul', hPprep, good_kron_lift]
    have hZ : 0 < partZ H β / 2 ^ s := by
      obtain ⟨u, E, hE⟩ := exists_eigen hH
      exact div_pos (partZ_pos' hE β) (by positivity)
    have hsz : Real.sqrt z ≤ Real.sqrt (partZ H β / 2 ^ s) := Real.sqrt_le_sqrt hzZ
    have hηlt : η < Real.sqrt (partZ H β / 2 ^ s) := by linarith
    obtain ⟨hb1, hb2⟩ := budget s H hH β η B' hB'n
    obtain ⟨hlow, hdist⟩ := hb2 hηlt
    have hscale : act (kron B' 1) (bell s) = ((2 * (1 + ε) : ℝ) : ℂ) • g := by
      rw [hB', kron_smul_left, act_smul']
    have h2pos : (0 : ℝ) < 2 * (1 + ε) := by positivity
    have hnormB : ‖act (kron B' 1) (bell s)‖ = 2 * (1 + ε) * ‖g‖ := by
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg h2pos.le]
    have hgoodnorm : ‖ROT2.good (goodSub (1 + (1 + a)) s) (act (kron X 1 * P) (ket 0))‖ = ‖g‖ := by
      rw [hgood, norm_lift]
    refine ⟨hgood, ?_, ?_⟩
    · rw [hgoodnorm, ← hnormB, ← norm_ideal hH β]
      exact (abs_norm_sub_norm_le _ _).trans hb1
    · have hglow : Real.sqrt z / (4 * (1 + ε)) ≤ ‖g‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hlam : w ≤ ROT2.succProb (goodSub (1 + (1 + a)) s) (act (kron X 1 * P) (ket 0)) := by
        rw [ROT2.succProb, hgoodnorm]
        have hsw1 : Real.sqrt w ≤ ‖g‖ := by rw [hsw]; exact hglow
        calc w = Real.sqrt w ^ 2 := (Real.sq_sqrt hw0.le).symm
          _ ≤ ‖g‖ ^ 2 := by gcongr
      have hA : kron X 1 * P ∈ unitaryGroup (Qubits (1 + (1 + a) + s + s)) ℂ :=
        mul_mem (kron_one_mem hunit) hP
      obtain ⟨φ, c, hrun', hsucc, hc⟩ := hrun (kron X 1 * P) O _ hA hO hlam
      refine ⟨φ, hrun', hsucc, ?_⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        have h0 : ROT2.succProb (goodSub (1 + (1 + a)) s) φ = 0 := by
          rw [ROT2.succProb, hc, norm_zero]; ring
        nlinarith
      refine ⟨c / (‖c‖ : ℂ), normalize (act (kron B' 1) (bell s)), ?_, ?_, hdist⟩
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hc0)]
      · rw [hc, hgood, normalize_smul, normalize_lift, hscale,
          normalize_ofReal_smul h2pos]

end

end QCertBench.QSVTGIBBS
