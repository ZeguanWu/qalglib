import QAlgLib.DFT.Statement
import QAlgLib.DFT.Quantum

/-!
# DFT: proof of each claim

Each claim of `QAlgLib.DFT.Statement` from the lemmas of `Basic` and `Quantum`.
-/

namespace QAlgLib.DFT

open Matrix

theorem entryMagnitude : EntryMagnitude :=
  norm_dft_apply

theorem twoIsHadamard : TwoIsHadamard :=
  dft_two

theorem columnsOrthonormal : ColumnsOrthonormal :=
  sum_star_dft_mul_dft

theorem unitary : Unitary :=
  dft_mem_unitaryGroup

theorem inverse : Inverse :=
  fun N => ⟨transpose_dft N, inv_dft N, conjTranspose_dft_apply N⟩

theorem vectorTransform : VectorTransform :=
  dft_mulVec_apply

theorem quantumOperation : QuantumOperation :=
  fun N => ⟨dft_single N, conjTranspose_dft_single N, norm_dft_apply_vec N⟩

end QAlgLib.DFT
