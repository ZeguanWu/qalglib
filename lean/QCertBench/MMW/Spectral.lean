import QCertBench.MMW.Chord

/-!
# MMW: functions of a Hermitian matrix through its spectral decomposition

For Hermitian `A = U diag(λ) U*` (Mathlib's spectral theorem) and a real function `f`,
`specFun hA f = U diag(f(λ_i)) U*`. It is linear and multiplicative in `f`; it gives `I`, `A`, `A²` and
`exp(cA)`; it is positive semidefinite exactly when `f ≥ 0` on the eigenvalues; and
`Tr(specFun hA f · Y) = Σ_i f(λ_i) w_i` with weights `w_i ≥ 0` for `Y ⪰ 0`, summing to `Tr Y`. These are
the tools of Kale07 §3.1 (Lemma 1, `Tr(e^A) = Σ_k e^{λ_k(A)}`) and Corollary 3's proof (`M • P ≥ λ_n(M)`
for a density matrix `P`).
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The unitary of eigenvectors of a Hermitian matrix, as a matrix. -/
def eU : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma eU_mul_star : eU hA * star (eU hA) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2

lemma star_mul_eU : star (eU hA) * eU hA = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 hA.eigenvectorUnitary.2

lemma spec_eq : A = eU hA * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (eU hA) := by
  have := hA.spectral_theorem
  simpa [eU, Unitary.conjStarAlgAut_apply, Function.comp_def] using this

/-- `f(A) = U diag(f(λ_i)) U*`. -/
def specFun (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  eU hA * diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star (eU hA)

lemma specFun_id : specFun hA (fun x => x) = A := (spec_eq hA).symm

lemma specFun_const (c : ℝ) : specFun hA (fun _ => c) = (c : ℂ) • 1 := by
  rw [specFun, ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, eU_mul_star]

lemma specFun_add (f g : ℝ → ℝ) :
    specFun hA (fun x => f x + g x) = specFun hA f + specFun hA g := by
  simp only [specFun, Complex.ofReal_add, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

lemma specFun_sub (f g : ℝ → ℝ) :
    specFun hA (fun x => f x - g x) = specFun hA f - specFun hA g := by
  simp only [specFun, Complex.ofReal_sub, ← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma specFun_smul (c : ℝ) (f : ℝ → ℝ) :
    specFun hA (fun x => c * f x) = (c : ℂ) • specFun hA f := by
  rw [specFun, specFun, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal']
  congr 3
  funext i
  push_cast
  ring

lemma specFun_mul (f g : ℝ → ℝ) :
    specFun hA (fun x => f x * g x) = specFun hA f * specFun hA g := by
  have h : specFun hA f * specFun hA g =
      eU hA * (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (star (eU hA) * eU hA) *
        diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ))) * star (eU hA) := by
    simp only [specFun, Matrix.mul_assoc]
  rw [h, star_mul_eU, Matrix.mul_one, diagonal_mul_diagonal, specFun]
  congr 2
  congr 1
  funext i
  push_cast
  rfl

lemma specFun_sq : specFun hA (fun x => x ^ 2) = A ^ 2 := by
  rw [sq]
  conv_rhs => rw [← specFun_id hA]
  rw [← specFun_mul]
  congr 1
  funext x
  ring

lemma exp_smul_eq_specFun (c : ℝ) :
    NormedSpace.exp ((c : ℂ) • A) = specFun hA (fun x => Real.exp (c * x)) := by
  set U := eU hA with hU
  set lam := hA.eigenvalues
  have hspec : A = U * diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := spec_eq hA
  let u : (Matrix ι ι ℂ)ˣ := ⟨U, star U, eU_mul_star hA, star_mul_eU hA⟩
  have hconj : ∀ d : ι → ℂ, NormedSpace.exp (U * diagonal d * star U) =
      U * diagonal (fun i => NormedSpace.exp (d i)) * star U := by
    intro d
    have := Matrix.exp_units_conj u (diagonal d)
    simp only [u, Units.inv_mk, Units.val_mk] at this
    rw [this, Matrix.exp_diagonal, Pi.exp_def]
  conv_lhs => rw [hspec]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_diagonal', hconj, specFun]
  congr 3
  funext i
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  push_cast
  rfl

lemma trace_specFun (f : ℝ → ℝ) :
    (specFun hA f).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [specFun, Matrix.trace_mul_comm, ← Matrix.mul_assoc, star_mul_eU, Matrix.one_mul,
    trace_diagonal]

lemma conj_specFun (f : ℝ → ℝ) :
    star (eU hA) * specFun hA f * eU hA = diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) := by
  rw [specFun]
  simp only [Matrix.mul_assoc]
  rw [star_mul_eU, Matrix.mul_one, ← Matrix.mul_assoc, star_mul_eU, Matrix.one_mul]

lemma specFun_psd (f : ℝ → ℝ) (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (specFun hA f).PosSemidef := by
  have hd : (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i => Complex.zero_le_real.2 (h i)
  simpa [specFun, Matrix.star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same (eU hA)

lemma nonneg_of_specFun_psd (f : ℝ → ℝ) (h : (specFun hA f).PosSemidef) (i : ι) :
    0 ≤ f (hA.eigenvalues i) := by
  have h2 := h.conjTranspose_mul_mul_same (eU hA)
  rw [← Matrix.star_eq_conjTranspose, conj_specFun] at h2
  have := h2.diag_nonneg (i := i)
  simpa using Complex.zero_le_real.1 (by simpa using this)

/-- The weights of `Y` in the eigenbasis of `A`: `w_i = Re (U* Y U)_{ii}`. -/
def eWeight (Y : Matrix ι ι ℂ) (i : ι) : ℝ := ((star (eU hA) * Y * eU hA) i i).re

lemma eWeight_nonneg {Y : Matrix ι ι ℂ} (hY : Y.PosSemidef) (i : ι) : 0 ≤ eWeight hA Y i := by
  have h2 := hY.conjTranspose_mul_mul_same (eU hA)
  rw [← Matrix.star_eq_conjTranspose] at h2
  exact (Complex.nonneg_iff.1 (h2.diag_nonneg (i := i))).1

lemma sum_eWeight (Y : Matrix ι ι ℂ) : ∑ i, eWeight hA Y i = Y.trace.re := by
  have h : (star (eU hA) * Y * eU hA).trace = Y.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eU_mul_star, Matrix.one_mul]
  rw [← h]
  simp only [eWeight, Matrix.trace, Matrix.diag, Complex.re_sum]

lemma ip_specFun (f : ℝ → ℝ) (Y : Matrix ι ι ℂ) :
    ip (specFun hA f) Y = ∑ i, f (hA.eigenvalues i) * eWeight hA Y i := by
  have h : (specFun hA f * Y).trace =
      (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * (star (eU hA) * Y * eU hA)).trace := by
    have e1 : specFun hA f * Y =
        eU hA * (diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * star (eU hA) * Y) := by
      simp only [specFun, Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [ip, h]
  simp only [Matrix.trace, Matrix.diag, diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul, eWeight]

lemma ip_eq_sum (Y : Matrix ι ι ℂ) :
    ip A Y = ∑ i, hA.eigenvalues i * eWeight hA Y i := by
  conv_lhs => rw [← specFun_id hA]
  exact ip_specFun hA _ Y

/-! ## Consequences -/

omit [DecidableEq ι] in
lemma ip_add (A B X : Matrix ι ι ℂ) : ip (A + B) X = ip A X + ip B X := by
  simp [ip, Matrix.add_mul, Matrix.trace_add]

omit [DecidableEq ι] in
lemma ip_sub (A B X : Matrix ι ι ℂ) : ip (A - B) X = ip A X - ip B X := by
  simp [ip, Matrix.sub_mul, Matrix.trace_sub]

omit [DecidableEq ι] in
lemma ip_real_smul (c : ℝ) (A X : Matrix ι ι ℂ) : ip ((c : ℂ) • A) X = c * ip A X := by
  simp [ip, Matrix.smul_mul, Matrix.trace_smul]

omit [DecidableEq ι] in
lemma ip_sum (s : Finset ℕ) (B : ℕ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ip (∑ t ∈ s, B t) X = ∑ t ∈ s, ip (B t) X := by
  simp [ip, Finset.sum_mul, Matrix.trace_sum]

lemma ip_one (X : Matrix ι ι ℂ) : ip 1 X = X.trace.re := by
  simp [ip]

omit [DecidableEq ι] in
lemma ip_comm (A X : Matrix ι ι ℂ) : ip A X = ip X A := by
  simp [ip, Matrix.trace_mul_comm A X]

/-- `Tr(XY) ≥ 0` for positive semidefinite `X`, `Y`. -/
lemma ip_nonneg {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ ip X Y := by
  rw [ip_eq_sum hX.1]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hX.eigenvalues_nonneg i) (eWeight_nonneg hX.1 hY i)

/-- `M • P ≥ λ_min(M)` for a density matrix `P` (Kale07, proof of Corollary 3). -/
lemma exists_eigenvalue_le_ip [Nonempty ι] {Y : Matrix ι ι ℂ} (hY : IsDensity Y) :
    ∃ i, hA.eigenvalues i ≤ ip A Y := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image hA.eigenvalues Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hsum : ∑ k, eWeight hA Y k = 1 := by rw [sum_eWeight, hY.2, Complex.one_re]
  rw [ip_eq_sum hA]
  calc hA.eigenvalues i = ∑ k, hA.eigenvalues i * eWeight hA Y k := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ ≤ ∑ k, hA.eigenvalues k * eWeight hA Y k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hi k (Finset.mem_univ k)) (eWeight_nonneg hA hY.1 k)

/-- Loewner bounds give bounds on the eigenvalues. -/
lemma eigenvalues_mem_of_inInterval {a b : ℝ} (h : InInterval A a b) (i : ι) :
    a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b := by
  have h1 : A - ((a : ℝ) : ℂ) • 1 = specFun hA (fun x => x - a) := by
    rw [specFun_sub, specFun_id, specFun_const]
  have h2 : ((b : ℝ) : ℂ) • 1 - A = specFun hA (fun x => b - x) := by
    rw [specFun_sub, specFun_id, specFun_const]
  obtain ⟨ha, hb⟩ := h
  rw [h1] at ha
  rw [h2] at hb
  have := nonneg_of_specFun_psd hA _ ha i
  have := nonneg_of_specFun_psd hA _ hb i
  constructor <;> linarith

/-- If every eigenvalue of `A` is at least `c`, then `A − cI ⪰ 0`. -/
lemma psd_sub_of_le_eigenvalues {c : ℝ} (h : ∀ i, c ≤ hA.eigenvalues i) :
    (A - ((c : ℝ) : ℂ) • 1).PosSemidef := by
  have h1 : A - ((c : ℝ) : ℂ) • 1 = specFun hA (fun x => x - c) := by
    rw [specFun_sub, specFun_id, specFun_const]
  rw [h1]
  exact specFun_psd hA _ fun i => by linarith [h i]

/-- `Tr exp(cA) = Σ_k e^{cλ_k} ≥ e^{cλ_i}` (Kale07, proof of Theorem 10). -/
lemma exp_eigenvalue_le_trace_exp (c : ℝ) (i : ι) :
    Real.exp (c * hA.eigenvalues i) ≤ (NormedSpace.exp ((c : ℂ) • A)).trace.re := by
  rw [exp_smul_eq_specFun, trace_specFun, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.single_le_sum (f := fun k => Real.exp (c * hA.eigenvalues k))
    (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ i)

end

end QCertBench.MMW
