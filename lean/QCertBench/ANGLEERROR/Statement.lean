import QCertBench.ANGLEERROR.Model

/-!
# ANGLEERROR: statement

Item `ANGLEERROR` (`items/ANGLEERROR/ITEM.md`), library block `angleerror` (optional target of family
MBSIM). The definitions are in `QCertBench.ANGLEERROR.Model`, whose header records the model; the
pattern is item KITAEVMBQC's. This file states; it proves nothing. `QCertBench.ANGLEERROR.Main`
proves `statement : Statement`.

Source: LQRSS22 = arXiv:2110.14642v2, Supplemental Material §VI, Eqs. (S98)–(S105) (SM pp. 15–16,
PDF pp. 22–23).

## What is stated (reading choices in `ITEM.md`)

* `ErrorStep`: one step of Fig. S3(a) with the error-prone angles (S98)–(S99), adapted to an incoming
  byproduct, realizes `U'_Σ (Ũ_ε† U_g U_ε) U_Σ†`, with the same byproduct `U'_Σ` as without errors.
* `ErrorLadder`: Eq. (S100): the `M`-step pattern with the same errors in every step realizes
  `U_Σ (Ũ_ε† U_g U_ε)^M`, the error-prone output up to the byproduct (and a factor independent of the
  input); nonzero inputs give nonzero outputs.
* `Protocol`: the symmetric measurement protocol gives condition (i), `Ũ_ε = U_ε`.
* `Symmetric`: (S103) as the telescoping identity gives it (issue MBS-7 (i)): if `Ũ_ε = U_ε`, then
  `(U_ε† U_g U_ε)^M = U_ε† U_g^M U_ε`, so `⟨ψ_I|ψ^ε_O⟩ = ⟨U_εψ_I|U_g^M|U_εψ_I⟩` (the perturbed input is
  `U_ε|ψ_I⟩`, not the printed `U_ε^M|ψ_I⟩`), and the pattern realizes `U_Σ U_ε† U_g^M U_ε`.
* `Eigenphases`: (S104)–(S105) in the eigenbasis of the realized Trotter step `U_g` (MBS-7 (ii)): such
  a basis exists; in the symmetric case the realized step `U_ε† U_g U_ε` has the eigenbasis
  `U_ε†|u_j⟩` with the same eigenphases, `⟨ψ_I|ψ^ε_O⟩ = ∑_j |d^ε_j|² e^{−iMϑ_j}` with
  `d^ε_j = ⟨u_j|U_εψ_I⟩ = ∑_{j'} ⟨u_j|U_ε|u_{j'}⟩ c_{j'}`, `c_{j'} = ⟨u_{j'}|ψ_I⟩`. The eigenphases do not
  depend on `ε`; only their weights do.

Not stated (`ITEM.md`): `e^{−iH_K t} = U_g^M` and the expansion in the eigenbasis of `H_K` (Trotter
error, MBS-4, MBS-7 (ii)); (S106), the time series Eq. (8) and "peak centers are intact" (MBS-7,
MBS-10); the asymmetric case "energy eigenvalues are not intact"; the tolerance of errors in `φ_M`;
that the symmetric condition *requires* the protocol (only the converse is stated).
-/

namespace QCertBench.ANGLEERROR

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.VREG QCertBench.CLUSTER
  QCertBench.GADGETTHM QCertBench.EXACTUNIV QCertBench.JORDANWIGNER QCertBench.ZZPATTERN
  QCertBench.KITAEVMBQC QCertBench.CLUSTER2DUNIV
open scoped InnerProductSpace

noncomputable section

/-- **One error-prone Trotter step** (SM p. 15, "Plugging Eqs. (S98) and (S99) in Eq. (S37), and
applying Pauli propagation to unitary gates and byproduct operators"): for `w > 0`, `μ ≥ 0`, `M ≥ 1`,
every error `ε`, every incoming byproduct `U_Σ = uSigma e` and every outcome string, the pattern of
Fig. S3(a) with the angles (S98)–(S99) realizes `U'_Σ Ũ_ε† U_g U_ε U_Σ†` (item CLUSTER2DUNIV's
`Realizes`, up to a factor independent of the input), with `U'_Σ` of (S44)–(S45) (`stepOut e s`) as
without errors. -/
def ErrorStep : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ), 0 < w → 0 ≤ μ → 1 ≤ M →
    ∀ (ε : Errs) (e : Exps) (s : Site 2 → Fin 2),
      Realizes kSites kGate (fun a => eDir (phiM w t M) (gMu w μ) ε e s a) (fun a => s a)
        (uSigma (stepOut e s) * errStep w μ t M ε * (uSigma e)ᴴ)

/-- **Eq. (S100)** (SM p. 15): for `w > 0`, `μ ≥ 0`, `M ≥ 1`, every error `ε` and every outcome string
`s`, the `M`-step pattern (item KITAEVMBQC's `ladder M`, `ladderGate M`) with the error-prone angles,
the same in every step, realizes `U_Σ (Ũ_ε† U_g U_ε)^M`: the output is
`|ψ^ε_O⟩ = (Ũ_ε† U_g U_ε)^M |ψ_I⟩` "up to the byproduct operator" `U_Σ` of the last step (`kExps s M`)
and a factor independent of the input; and every nonzero input gives a nonzero output. -/
def ErrorLadder : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ) (hM : 1 ≤ M), 0 < w → 0 ≤ μ → ∀ (ε : Errs) (s : Site 2 → Fin 2),
    Realizes (ladder M) (ladderGate M hM) (fun a => eLadderDir (phiM w t M) (gMu w μ) ε s a)
        (fun a => s a) (uSigma (kExps s M) * errStep w μ t M ε ^ M) ∧
      ∀ ψ : State 2, ψ ≠ 0 →
        gadgetOut (ladder M) (ladderGate M hM) (fun a => eLadderDir (phiM w t M) (gMu w μ) ε s a)
          (fun a => s a) ψ ≠ 0

/-- **The symmetric protocol gives condition (i)** (SM p. 15: "the symmetric condition (i) requires a
special measurement protocol: errors in any of the first three filled symbols in Figure S3(a) should
match the errors in the next three unfilled symbols in the reverse order"): errors matched in this
way, for each qubit, give `Ũ_ε = U_ε`. -/
def Protocol : Prop :=
  ∀ ε : Errs, SymmetricProtocol ε → uTilde ε = uEps ε

/-- **Eq. (S103), with the perturbed input that the telescoping identity gives** (issue MBS-7 (i)):
in the symmetric case `Ũ_ε = U_ε`, for one fixed Trotter step `U_g` and one fixed error unitary,
`(U_ε† U_g U_ε)^M = U_ε† U_g^M U_ε`; hence `⟨ψ_I|ψ^ε_O⟩ = ⟨U_εψ_I|U_g^M|U_εψ_I⟩` for every input
(the errors act as the perturbation `U_ε|ψ_I⟩` of the input), and for `w > 0`, `μ ≥ 0`, `M ≥ 1` the
`M`-step pattern with these errors realizes `U_Σ U_ε† U_g^M U_ε`. -/
def Symmetric : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ) (ε : Errs), uTilde ε = uEps ε →
    errStep w μ t M ε ^ M = (uEps ε)ᴴ * trotterStep 2 w μ t M ^ M * uEps ε ∧
    (∀ ψ : State 2, ⟪ψ, act (errStep w μ t M ε ^ M) ψ⟫_ℂ =
      ⟪act (uEps ε) ψ, act (trotterStep 2 w μ t M ^ M) (act (uEps ε) ψ)⟫_ℂ) ∧
    ∀ (hM : 1 ≤ M), 0 < w → 0 ≤ μ → ∀ s : Site 2 → Fin 2,
      Realizes (ladder M) (ladderGate M hM) (fun a => eLadderDir (phiM w t M) (gMu w μ) ε s a)
        (fun a => s a) (uSigma (kExps s M) * ((uEps ε)ᴴ * trotterStep 2 w μ t M ^ M * uEps ε))

/-- **Eqs. (S104)–(S105) in the eigenbasis of the realized Trotter step** (issue MBS-7 (i), (ii)): the
Trotter step `U_g` has an orthonormal eigenbasis `U_g|u_j⟩ = e^{−iϑ_j}|u_j⟩`; for every such basis
and every error with `Ũ_ε = U_ε`, the realized step `U_ε† U_g U_ε` has the orthonormal eigenbasis
`U_ε†|u_j⟩` with the same eigenphases `ϑ_j`, and for every input
`⟨ψ_I|ψ^ε_O⟩ = ∑_j |d^ε_j|² e^{−iMϑ_j}` with the modified coefficients
`d^ε_j = ⟨u_j|U_εψ_I⟩ = ∑_{j'} ⟨u_j|U_ε|u_{j'}⟩ c_{j'}`, `c_{j'} = ⟨u_{j'}|ψ_I⟩`: the eigenphases do not
depend on `ε`, only their weights do. -/
def Eigenphases : Prop :=
  ∀ (w μ t : ℝ) (M : ℕ),
    (∃ (u : OrthonormalBasis (Qubits 2) ℂ (State 2)) (ϑ : Qubits 2 → ℝ),
      IsPhaseBasis (trotterStep 2 w μ t M) u ϑ) ∧
    ∀ (u : OrthonormalBasis (Qubits 2) ℂ (State 2)) (ϑ : Qubits 2 → ℝ),
      IsPhaseBasis (trotterStep 2 w μ t M) u ϑ → ∀ ε : Errs, uTilde ε = uEps ε →
        (Orthonormal ℂ (fun j => act (uEps ε)ᴴ (u j)) ∧
          ∀ j, act (errStep w μ t M ε) (act (uEps ε)ᴴ (u j)) =
            Complex.exp (-((ϑ j : ℂ) * Complex.I)) • act (uEps ε)ᴴ (u j)) ∧
        ∀ ψ : State 2,
          ⟪ψ, act (errStep w μ t M ε ^ M) ψ⟫_ℂ =
              ∑ j, ((‖⟪u j, act (uEps ε) ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) *
                Complex.exp (-((((M : ℝ) * ϑ j : ℝ) : ℂ) * Complex.I)) ∧
            ∀ j, ⟪u j, act (uEps ε) ψ⟫_ℂ = ∑ j', ⟪u j, act (uEps ε) (u j')⟫_ℂ * ⟪u j', ψ⟫_ℂ

/-- The statement of item `ANGLEERROR` (block `angleerror`). -/
def Statement : Prop :=
  ErrorStep ∧ ErrorLadder ∧ Protocol ∧ Symmetric ∧ Eigenphases

end

end QCertBench.ANGLEERROR
