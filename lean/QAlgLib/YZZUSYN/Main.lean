import QAlgLib.YZZUSYN.Circuit
import QAlgLib.YZZUSYN.Arith
import QAlgLib.BOOLORCL.Main
import QAlgLib.BLOCKFLAT.Sanity

/-!
# YZZUSYN: the main theorem

* `eq67to69`: (67)–(69) (p. 6), from Lemma IV.1 (item `BLOCKDIL`), the unitarity of `W` and (A3) (item `EXACTAMP`).
* `theoremV4`: Theorem V.4 = Theorem I.1 for `L ≤ d`, under the flagged single-qubit synthesis. The proof is the
  paper's, (98)–(110):
  1. (109): `b = 2^k`, the smallest power of two `≥ b⋆ = d^{1/2}L^{−1/4}` (`exists_k`, `Arith.lean`);
  2. (98): Lemma III.1 (item `BLOCKFLAT`) gives phase oracles `D₁`, `D₂` with `V = H_d D₁ U D₂ H_d`
     block-flattened, so `U = D₁ H_d V H_d D₂`;
  3. (99)–(105): the circuit for `V` with error `ε` (`vCircuit`, `Circuit.lean`);
  4. Lemma II.3 (item `BOOLORCL`) implements `D₁`, `D₂` exactly; `H_d` is Clifford; the five circuits compose with
     errors `0 + 0 + ε + 0 + 0` (block `ctmodel` (a), `programComposition_claim`);
  5. (106)–(110): the counts (`main_bounds`).
* `statement`: the item's statement.
-/

namespace QAlgLib.YZZUSYN

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## (67)–(69) -/

/-- **YZZ26 (67)–(69)** (p. 6). `‖J₀†WJ₀‖ = ‖V/ρ‖ = 1/ρ` by Lemma IV.1; `c = 1/ρ ≤ 1` because `W` is unitary and
`J₀` an isometry; `ρ = Dg ≤ D ≤ d`; and (A3) bounds every degree `Q` of Lemma V.1 at `c`. -/
theorem eq67to69 : Eq67to69 := by
  intro r k hk V hV
  have hρ1 := one_le_rho r k
  have hρ0 : 0 < BLOCKDIL.rho r k := by linarith
  obtain ⟨h50a, h50b⟩ := BLOCKDIL.lemmaIV1 r k hk V hV
  have hnorm : ‖((BLOCKDIL.rho r k : ℝ) : ℂ)⁻¹ • V‖ = (BLOCKDIL.rho r k)⁻¹ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      CStarRing.norm_of_mem_unitary hV.1, mul_one]
  have h67 : ‖(BLOCKDIL.cleanEmb r k)ᴴ * BLOCKDIL.dilW V * BLOCKDIL.cleanEmb r k‖ =
      ‖((BLOCKDIL.rho r k : ℝ) : ℂ)⁻¹ • V‖ := by
    rw [h50a, h50b]
  -- `c ≤ 1`, since `W` is unitary (p. 6)
  have hc1 : (BLOCKDIL.rho r k)⁻¹ ≤ 1 := by
    rw [← hnorm, ← h67]
    have hJ := BLOCKDIL.norm_cleanEmb_le r k
    have hJt : ‖(BLOCKDIL.cleanEmb r k)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hJ
    have hW : ‖BLOCKDIL.dilW V‖ ≤ 1 :=
      (CStarRing.norm_of_mem_unitary (BLOCKDIL.unitaryW r k hk V hV)).le
    calc ‖(BLOCKDIL.cleanEmb r k)ᴴ * BLOCKDIL.dilW V * BLOCKDIL.cleanEmb r k‖
        ≤ ‖(BLOCKDIL.cleanEmb r k)ᴴ * BLOCKDIL.dilW V‖ * ‖BLOCKDIL.cleanEmb r k‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(BLOCKDIL.cleanEmb r k)ᴴ‖ * ‖BLOCKDIL.dilW V‖ * ‖BLOCKDIL.cleanEmb r k‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  refine ⟨h67, hnorm, inv_pos.2 hρ0, hc1, rho_le_two_pow r k,
    pow_le_pow_right₀ one_le_two (Nat.le_add_right r k), fun Q P hQP => ?_⟩
  obtain ⟨hQ1, hQ2⟩ := Q_bounds hQP
  have hρD : BLOCKDIL.rho r k ≤ 2 ^ (r + k) :=
    (rho_le_two_pow r k).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right r k))
  have h := mul_le_mul_of_nonneg_left hρD Real.pi_pos.le
  exact ⟨hQ1, hQ2, by linarith⟩

/-! ## The pieces of (98) -/

/-- A Boolean phase oracle is its own inverse: `D² = I`. -/
lemma phaseOracle_mul_self {n : ℕ} {D : Op n} (h : BLOCKFLAT.IsPhaseOracle D) : D * D = 1 := by
  obtain ⟨σ, hσ, rfl⟩ := h
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  rcases hσ x with h | h <;> rw [h] <;> norm_num

/-- **A Boolean phase oracle is implemented exactly** with Lemma II.3's counts (item `BOOLORCL`). -/
lemma epsApprox_of_signOracle {n ℓ m : ℕ} {D : Op n} {σ : Qubits n → ℂ} (hD : D = diagonal σ)
    (h : HasExactImpl (BOOLORCL.signOracle σ) ℓ m) : EpsApprox D 0 ℓ m := by
  obtain ⟨C, hT, hC⟩ := h
  subst hD
  exact ⟨C, hT, (exactIsZeroError_claim _ _ C _).1 hC⟩

/-! ## The counts (106)–(110) -/

/-- **The T-count of the circuit for `V`** ((106)–(108)): `T(Ṽ) ≤ K₁ Q S₀ ≤ 288 K₁ n X`, with `S₀ = d√L + b²L`,
`K₁ = 6C₂ + C₃(3 + 6C₂)`, `Q ≤ 72 n √D` and `√D S₀ ≤ 4X`. -/
lemma tcount_bound {T Q dil a lg S₀ s N X C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hT : T ≤ Q * (C₂ * dil) + C₃ * (Q * (a + lg))) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 72 * N * s)
    (hdil : dil ≤ 6 * S₀) (ha : a ≤ (1 + 6 * C₂) * S₀) (hlg : lg ≤ 2 * S₀)
    (hS₀ : 0 ≤ S₀) (hN : 0 ≤ N) (hsS : s * S₀ ≤ 4 * X) :
    T ≤ 288 * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (N * X) := by
  have hK : 0 ≤ 6 * C₂ + C₃ * (3 + 6 * C₂) := by positivity
  have h1 : Q * (C₂ * dil) ≤ Q * (C₂ * (6 * S₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdil hC₂) hQ0
  have h2 : C₃ * (Q * (a + lg)) ≤ C₃ * (Q * ((1 + 6 * C₂) * S₀ + 2 * S₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ha hlg) hQ0) hC₃
  have h3 : Q * S₀ * (6 * C₂ + C₃ * (3 + 6 * C₂)) ≤
      72 * N * s * S₀ * (6 * C₂ + C₃ * (3 + 6 * C₂)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hS₀) hK
  have h4 : 72 * N * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (s * S₀) ≤
      72 * N * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (4 * X) :=
    mul_le_mul_of_nonneg_left hsS (by positivity)
  calc T ≤ Q * (C₂ * (6 * S₀)) + C₃ * (Q * ((1 + 6 * C₂) * S₀ + 2 * S₀)) := by linarith
    _ = Q * S₀ * (6 * C₂ + C₃ * (3 + 6 * C₂)) := by ring
    _ ≤ 72 * N * s * S₀ * (6 * C₂ + C₃ * (3 + 6 * C₂)) := h3
    _ = 72 * N * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (s * S₀) := by ring
    _ ≤ 72 * N * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (4 * X) := h4
    _ = 288 * (6 * C₂ + C₃ * (3 + 6 * C₂)) * (N * X) := by ring

/-- **The counts (106)–(110)**, with every quantity a real number: `D = 2^r`, `b = 2^k`, `d = Db`, `N = n`,
`X = d^{5/4}L^{5/8}`; `c`, `C₂`, `C₃` are the constants of Lemmas II.3, IV.2 and V.3. The T gates are those of
`D₁`, `Ṽ`, `D₂` (`ℓ₁ + T + ℓ₂ ≤ C nX`), the ancillas those of `D₁`, `Ṽ`, `D₂` (`a₁ + m_V + a₂ ≤ C d√L`). -/
lemma main_bounds {ℓ₁ ℓ₂ T a₁ a₂ mV c C₂ C₃ Q dil a lg N L D b X : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hℓ₁ : ℓ₁ ≤ c * √(D * b)) (hℓ₂ : ℓ₂ ≤ c * √(D * b))
    (ha₁ : a₁ ≤ c * √(D * b)) (ha₂ : a₂ ≤ c * √(D * b))
    (hT : T ≤ Q * (C₂ * dil) + C₃ * (Q * (a + lg))) (hmV : mV ≤ (1 + C₃) * a)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 72 * N * √D)
    (hdil : dil ≤ 6 * (D * b * √L + b ^ 2 * L)) (ha : a ≤ N + C₂ * dil) (hlg : lg ≤ L + 2)
    (hN : 1 ≤ N) (hNL : N + 1 < L) (hD1 : 1 ≤ D) (hb1 : 1 ≤ b)
    (hX0 : 0 ≤ X) (hX : X ^ 8 = D ^ 10 * (b ^ 2 * L) ^ 5)
    (h1 : D ^ 2 ≤ b ^ 2 * L) (h2 : b ^ 2 * L < 16 * D ^ 2) :
    ℓ₁ + T + ℓ₂ ≤ ((2 * |c| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) +
        (2 * |c| + 5 * ((1 + C₃) * (1 + 6 * C₂)))) * (N * X) ∧
      a₁ + mV + a₂ ≤ ((2 * |c| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) +
        (2 * |c| + 5 * ((1 + C₃) * (1 + 6 * C₂)))) * (D * b * √L) := by
  have hL0 : 0 ≤ L := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsL1 : 1 ≤ √L := Real.one_le_sqrt.2 (by linarith)
  have hs1 : 1 ≤ √D := Real.one_le_sqrt.2 hD1
  have hdb1 : 1 ≤ D * b := one_le_mul_of_one_le_of_one_le hD1 hb1
  have hK : 0 ≤ 6 * C₂ + C₃ * (3 + 6 * C₂) := by positivity
  have hK' : 0 ≤ (1 + C₃) * (1 + 6 * C₂) := by positivity
  have hca : 0 ≤ |c| := abs_nonneg c
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = D * b * √L + b ^ 2 * L := ⟨_, rfl⟩
  rw [← hS₀] at hdil
  have hdbL : 0 ≤ D * b * √L := by positivity
  -- the two cases of (110)
  have hkey := key_bounds hD0 hb0 hL0 (Real.sq_sqrt hD0) (Real.sqrt_nonneg _) hX0 hX h1 h2.le
  have hsS : √D * S₀ ≤ 4 * X := by
    calc √D * S₀ = √D * (D * b) * √L + √D * (b ^ 2 * L) := by rw [hS₀]; ring
      _ ≤ X + 3 * X := add_le_add hkey.1 hkey.2
      _ = 4 * X := by ring
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  have hLS : L ≤ S₀ := by
    have := le_mul_of_one_le_left hL0 hb2
    rw [hS₀]
    linarith
  have hS0 : 0 ≤ S₀ := by linarith
  have hS5 : S₀ ≤ 5 * (D * b * √L) := by
    have := b2L_le hD0 hb0 hL0 h2
    rw [hS₀]
    linarith
  have hlg2 : lg ≤ 2 * S₀ := by linarith
  have ha' : a ≤ (1 + 6 * C₂) * S₀ := by
    have := mul_le_mul_of_nonneg_left hdil hC₂
    linarith
  have hTb := tcount_bound hC₂ hC₃ hT hQ0 hQ hdil ha' hlg2 hS0 (by linarith) hsS
  -- `√d ≤ d√L ≤ X ≤ nX`
  have hsd : √(D * b) ≤ D * b * √L := by
    calc √(D * b) ≤ √((D * b) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D * b := Real.sqrt_sq (by positivity)
      _ ≤ D * b * √L := le_mul_of_one_le_right (by positivity) hsL1
  have hsdX : √(D * b) ≤ N * X := by
    have h3 := le_mul_of_one_le_left hdbL hs1
    have h4 : X ≤ N * X := le_mul_of_one_le_left hX0 hN
    have h5 : √D * (D * b * √L) = √D * (D * b) * √L := by ring
    linarith [hkey.1]
  have hNX : 0 ≤ N * X := by positivity
  have hc1 : c * √(D * b) ≤ |c| * √(D * b) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Real.sqrt_nonneg _)
  constructor
  · have h5 : |c| * √(D * b) ≤ |c| * (N * X) := mul_le_mul_of_nonneg_left hsdX hca
    have h6 : (2 * |c| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) * (N * X) ≤
        ((2 * |c| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) +
          (2 * |c| + 5 * ((1 + C₃) * (1 + 6 * C₂)))) * (N * X) :=
      mul_le_mul_of_nonneg_right (by linarith) hNX
    linarith
  · have h5 : |c| * √(D * b) ≤ |c| * (D * b * √L) := mul_le_mul_of_nonneg_left hsd hca
    have h7 : mV ≤ (1 + C₃) * ((1 + 6 * C₂) * S₀) :=
      hmV.trans (mul_le_mul_of_nonneg_left ha' (by linarith))
    have h8 : (1 + C₃) * ((1 + 6 * C₂) * S₀) ≤ (1 + C₃) * (1 + 6 * C₂) * (5 * (D * b * √L)) := by
      calc (1 + C₃) * ((1 + 6 * C₂) * S₀) = (1 + C₃) * (1 + 6 * C₂) * S₀ := by ring
        _ ≤ (1 + C₃) * (1 + 6 * C₂) * (5 * (D * b * √L)) := mul_le_mul_of_nonneg_left hS5 hK'
    have h9 : (2 * |c| + 5 * ((1 + C₃) * (1 + 6 * C₂))) * (D * b * √L) ≤
        ((2 * |c| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) +
          (2 * |c| + 5 * ((1 + C₃) * (1 + 6 * C₂)))) * (D * b * √L) :=
      mul_le_mul_of_nonneg_right (by linarith) hdbL
    linarith

/-! ## Theorem V.4 -/

/-- **YZZ26 Theorem V.4 = Theorem I.1** for `L ≤ d`, under the flagged single-qubit synthesis
(`FLAGGED.SingleQubitCliffordTApprox`, used by Lemmas II.2 and II.5 inside Lemmas IV.2 and V.3). -/
theorem theoremV4 (hCT : FLAGGED.SingleQubitCliffordTApprox) : TheoremV4 := by
  obtain ⟨C₂, C₃, hC₂, hC₃, hVc⟩ := vCircuit hCT
  obtain ⟨c₀, hc₀⟩ := BOOLORCL.signOracle_claim
  refine ⟨(2 * |c₀| + 288 * (6 * C₂ + C₃ * (3 + 6 * C₂))) +
    (2 * |c₀| + 5 * ((1 + C₃) * (1 + 6 * C₂))), ?_⟩
  intro n ε hε hε2 hLd U hU
  have hn := two_le_of_hyps hε hε2 hLd
  have hL3 := one_lt_bigL n hε hε2
  have hL1 : 1 ≤ bigL n ε := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  -- (109): the choice of `b = 2^k`
  obtain ⟨r, k, hr, hk, rfl, hDt, htD⟩ := exists_k hn hL1 hLd
  -- (98): Lemma III.1 (item `BLOCKFLAT`)
  obtain ⟨D₁, D₂, hD₁, hD₂, hVf⟩ := BLOCKDIL.exists_isBlockFlat hk hU
  -- (99)–(105): the circuit for `V`
  obtain ⟨Q, P, m₁, mV, Cv, hresp, hm₁, hCv, hCvT, hmV⟩ := hVc r k hr hk _ hVf ε hε hε2
  -- Lemma II.3 (item `BOOLORCL`): the phase oracles
  have hD₁u := hD₁.mem_unitaryGroup
  have hD₂u := hD₂.mem_unitaryGroup
  have hD₁sq := phaseOracle_mul_self hD₁
  have hD₂sq := phaseOracle_mul_self hD₂
  obtain ⟨σ₁, hσ₁, hD₁e⟩ := hD₁
  obtain ⟨σ₂, hσ₂, hD₂e⟩ := hD₂
  obtain ⟨ℓ₁, a₁, hℓ₁, ha₁, hx₁⟩ := hc₀ (r + k) σ₁ hσ₁
  obtain ⟨ℓ₂, a₂, hℓ₂, ha₂, hx₂⟩ := hc₀ (r + k) σ₂ hσ₂
  have hE₁ := epsApprox_of_signOracle hD₁e hx₁
  have hE₂ := epsApprox_of_signOracle hD₂e hx₂
  -- the Walsh transform is a Clifford circuit
  obtain ⟨Cw, hCwT, hCw⟩ := BLOCKDIL.walsh_clifford (r + k)
  have hEw : EpsApprox (COUNT.walsh (r + k)) 0 0 0 := BLOCKDIL.epsApprox_of_clifford hCwT hCw
  have hEV : EpsApprox (BLOCKFLAT.flattened D₁ U D₂) ε (tCount Cv) mV := ⟨Cv, rfl, hCv⟩
  -- `U = D₁ H_d V H_d D₂`, composed with errors `0 + 0 + ε + 0 + 0` (block `ctmodel` (a))
  have hcomp := (programComposition_claim (r + k) 5 (a₁ + mV + a₂) ![a₁, 0, mV, 0, a₂]
    ![ℓ₁, 0, tCount Cv, 0, ℓ₂]
    ![D₁, COUNT.walsh (r + k), BLOCKFLAT.flattened D₁ U D₂, COUNT.walsh (r + k), D₂]
    ![0, 0, ε, 0, 0] (fun i => by fin_cases i <;> simp <;> omega)).1
    (fun i => by
      fin_cases i
      exacts [hD₁u, BLOCKFLAT.walsh_unitary _, hVf.1, BLOCKFLAT.walsh_unitary _, hD₂u])
    (fun i => by
      fin_cases i
      exacts [hE₁, hEw, hEV, hEw, hE₂])
  have hprod : (List.ofFn ![D₁, COUNT.walsh (r + k), BLOCKFLAT.flattened D₁ U D₂,
      COUNT.walsh (r + k), D₂]).prod = U := by
    have hHH : ∀ X : Op (r + k), COUNT.walsh (r + k) * (COUNT.walsh (r + k) * X) = X := fun X => by
      rw [← Matrix.mul_assoc, BLOCKFLAT.walsh_mul_self, Matrix.one_mul]
    have h11 : ∀ X : Op (r + k), D₁ * (D₁ * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hD₁sq, Matrix.one_mul]
    simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      List.prod_cons, List.prod_nil, mul_one, BLOCKFLAT.flattened, Matrix.mul_assoc, hHH, h11, hD₂sq]
  have hsε : (∑ i, ![(0 : ℝ), 0, ε, 0, 0] i) = ε := by simp [Fin.sum_univ_five]
  have hsℓ : (∑ i, ![ℓ₁, 0, tCount Cv, 0, ℓ₂] i) = ℓ₁ + tCount Cv + ℓ₂ := by
    simp [Fin.sum_univ_five]
  rw [hprod, hsε, hsℓ] at hcomp
  -- the counts (106)–(110): `D = 2^r`, `b = 2^k`, `d = Db`
  have hN2 : (2 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast hn
  have hL0 : 0 ≤ bigL (r + k) ε := by linarith
  have hd : (2 : ℝ) ^ (r + k) = 2 ^ r * 2 ^ k := pow_add 2 r k
  have hD1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have hb1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hb2 : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
  -- `ρ` and `Q` ((67)–(69), (A3))
  have hρs := rho_le_sqrt r k (by omega)
  have hρD := rho_le_two_pow r k
  have hρ2 := BLOCKDIL.two_le_rho (k := k) hr
  have hQρ := (Q_bounds hresp).1
  have hQ3 := Q_le_three_rho hr hresp
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQd : (Q : ℝ) ≤ 2 * 2 ^ (r + k) := by
    have := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ 2 ^ r)
    rw [hd]
    linarith
  have hQs : (Q : ℝ) ≤ 72 * ((r + k : ℕ) : ℝ) * √((2 : ℝ) ^ r) := by linarith
  -- (100), (106): `δ = ε²/(36Q²)`, `k + log₂(1/δ) ≤ 6L`, so `T(W̃) = O(d√L + b²L)`
  obtain ⟨hδ0, hδ1, -, -⟩ := delta_facts hε hε2 (by linarith : (1 : ℝ) ≤ BLOCKDIL.rho r k) hQρ
  have hlogδ := logb_inv_delta_le (n := r + k) hε hQ0 hQd
  have hk' : (k : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k r
  have hlam0 := k_add_logb_nonneg k hδ0 (by linarith)
  have hlam6 : (k : ℝ) + Real.logb 2 (1 / (ε ^ 2 / (36 * (Q : ℝ) ^ 2))) ≤ 6 * bigL (r + k) ε := by
    linarith
  have hdil := dilCost_le (n := r + k) hL0 hlam0 hlam6
  rw [hd] at hdil
  -- (106): `log₂(Q/η) = O(L)`; `a = r + 1 + m₁`
  have hlg := logb_Q_le (n := r + k) hε hQ0 hQd
  have ha : ((r + 1 + m₁ : ℕ) : ℝ) ≤ ((r + k : ℕ) : ℝ) +
      C₂ * BLOCKDIL.dilCost (r + k) k (ε ^ 2 / (36 * (Q : ℝ) ^ 2)) := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r + k)
    have h2 : ((r + 1 + m₁ : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + m₁ := by rw [Nat.cast_add]
    linarith
  -- (110): `X = d^{5/4} L^{5/8}`
  have hX0 : 0 ≤ (2 : ℝ) ^ (5 * ((r + k : ℕ) : ℝ) / 4) * bigL (r + k) ε ^ ((5 : ℝ) / 8) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0 _)
  have hX8 : ((2 : ℝ) ^ (5 * ((r + k : ℕ) : ℝ) / 4) * bigL (r + k) ε ^ ((5 : ℝ) / 8)) ^ 8 =
      ((2 : ℝ) ^ r) ^ 10 * (((2 : ℝ) ^ k) ^ 2 * bigL (r + k) ε) ^ 5 := by
    rw [bigX_pow_eight _ hL0, hd]
    ring
  rw [hd] at hℓ₁ hℓ₂ ha₁ ha₂
  have hmb := main_bounds hC₂ hC₃ hℓ₁ hℓ₂ ha₁ ha₂ hCvT hmV hQ0.le hQs hdil ha hlg
    (by linarith) hL3 hD1 hb1 hX0 hX8 hDt htD
  refine ⟨ℓ₁ + tCount Cv + ℓ₂, a₁ + mV + a₂, hcomp, ?_, ?_⟩
  · have e : ((ℓ₁ + tCount Cv + ℓ₂ : ℕ) : ℝ) = (ℓ₁ : ℝ) + (tCount Cv : ℝ) + (ℓ₂ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add]
    rw [e]
    exact hmb.1.trans_eq (by ring)
  · have e : ((a₁ + mV + a₂ : ℕ) : ℝ) = (a₁ : ℝ) + (mV : ℝ) + (a₂ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add]
    rw [e, hd]
    exact hmb.2

/-! ## The statement -/

/-- **The statement of item `YZZUSYN`**: (67)–(69), and Theorem V.4 = Theorem I.1 for `L ≤ d` under the flagged
single-qubit synthesis. -/
theorem statement : Statement :=
  ⟨eq67to69, theoremV4⟩

end

end QAlgLib.YZZUSYN
