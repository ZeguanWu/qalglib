import QCertBench.LKSPREP.PrepWires

/-!
# LKSPREP: labels of the state-preparation register

`lab s y c u`: target `s`, angle `y`, control `c`, ancillas `0`, and `u` on the borrowed register and
the environment. Its value on each wire, how the steps change it, and the actions of the steps on
`|lab s y c u⟩`: `X` on the control, the ideal lookup, the rotation of one target wire, the phases.
-/

namespace QCertBench.LKSPREP

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU QCertBench.QROM Matrix
open QCertBench.GR QCertBench.CROT QCertBench.FIXEDPOINT

noncomputable section

section Labels

variable {n b k e : ℕ}

/-- The wire `t` of the borrowed register and environment. -/
def dW (n b k e : ℕ) (t : Fin (2 ^ k * b + e)) : Fin (allSize n b k e) :=
  Fin.natAdd (cleanSize n b k) t

/-- A label of the whole register. -/
def lab (s : Qubits n) (y : Qubits b) (c : Fin 2) (u : Qubits (2 ^ k * b + e)) :
    Qubits (allSize n b k e) :=
  Fin.append (Fin.append s (Fin.append y (Fin.append ![c] (0 : Qubits (n - k))))) u

lemma tgtW_eq (i : ℕ) (h : i < n) : tgtW n b k e i h =
    Fin.castAdd (2 ^ k * b + e) (Fin.castAdd (b + (1 + (n - k))) ⟨i, h⟩) := rfl

lemma angW_eq (j : Fin b) : angW n b k e j =
    Fin.castAdd (2 ^ k * b + e) (Fin.natAdd n (Fin.castAdd (1 + (n - k)) j)) := rfl

lemma ctrlW_eq : ctrlW n b k e =
    Fin.castAdd (2 ^ k * b + e) (Fin.natAdd n (Fin.natAdd b (Fin.castAdd (n - k) (0 : Fin 1)))) :=
  Fin.ext (by simp [ctrlW])

lemma ancW_eq (j : ℕ) (h : j < n - k) : ancW n b k e j h =
    Fin.castAdd (2 ^ k * b + e) (Fin.natAdd n (Fin.natAdd b (Fin.natAdd 1 ⟨j, h⟩))) :=
  Fin.ext (by simp [ancW]; omega)

lemma bufW_eq (t : ℕ) (h : t < 2 ^ k * b) : bufW n b k e t h = dW n b k e ⟨t, by omega⟩ := rfl

variable (s : Qubits n) (y : Qubits b) (c : Fin 2) (u : Qubits (2 ^ k * b + e))

@[simp] lemma lab_tgt (i : ℕ) (h : i < n) : lab s y c u (tgtW n b k e i h) = s ⟨i, h⟩ := by
  rw [tgtW_eq, lab, Fin.append_left, Fin.append_left]

@[simp] lemma lab_ang (j : Fin b) : lab s y c u (angW n b k e j) = y j := by
  rw [angW_eq, lab, Fin.append_left, Fin.append_right, Fin.append_left]

@[simp] lemma lab_ctrl : lab s y c u (ctrlW n b k e) = c := by
  rw [ctrlW_eq, lab, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
  rfl

@[simp] lemma lab_anc (j : ℕ) (h : j < n - k) : lab s y c u (ancW n b k e j h) = 0 := by
  rw [ancW_eq, lab, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_right]
  rfl

@[simp] lemma lab_dW (t : Fin (2 ^ k * b + e)) : lab s y c u (dW n b k e t) = u t := by
  rw [dW, lab, Fin.append_right]

/-- A label is determined by its values on the five kinds of wires. -/
lemma eq_lab {z : Qubits (allSize n b k e)} (h1 : ∀ i (h : i < n), z (tgtW n b k e i h) = s ⟨i, h⟩)
    (h2 : ∀ j, z (angW n b k e j) = y j) (h3 : z (ctrlW n b k e) = c)
    (h4 : ∀ j (h : j < n - k), z (ancW n b k e j h) = 0) (h5 : ∀ t, z (dW n b k e t) = u t) :
    z = lab s y c u := by
  funext t
  have ht := t.isLt
  by_cases t1 : (t : ℕ) < n
  · have e : t = tgtW n b k e t t1 := Fin.ext rfl
    rw [e, h1, lab_tgt]
  by_cases t2 : (t : ℕ) < n + b
  · have e : t = angW n b k e ⟨(t : ℕ) - n, by omega⟩ := Fin.ext (by simp [angW]; omega)
    rw [e, h2, lab_ang]
  by_cases t3 : (t : ℕ) = n + b
  · have e : t = ctrlW n b k e := Fin.ext t3
    rw [e, h3, lab_ctrl]
  by_cases t4 : (t : ℕ) < cleanSize n b k
  · have e : t = ancW n b k e ((t : ℕ) - (n + b + 1)) (by simp only [cleanSize] at t4; omega) :=
      Fin.ext (by simp [ancW]; omega)
    rw [e, h4, lab_anc]
  · have e : t = dW n b k e ⟨(t : ℕ) - cleanSize n b k, by simp only [allSize] at ht; omega⟩ :=
      Fin.ext (by simp [dW]; omega)
    rw [e, h5, lab_dW]

end Labels

end

end QCertBench.LKSPREP
