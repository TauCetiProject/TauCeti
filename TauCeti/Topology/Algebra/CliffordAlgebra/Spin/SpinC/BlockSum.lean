/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.BlockSum
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Real
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Prod

/-!
# Continuity of the block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)`

The block sum `TauCeti.realCliffordSpinCBlockSum m n` is continuous for the quotient topologies
(`TauCeti.continuous_realCliffordSpinCBlockSum`), and is packaged as a continuous homomorphism
(`TauCeti.realCliffordSpinCBlockSumContinuousMonoidHom`).

## Main declarations

* `TauCeti.continuous_realCliffordSpinCBlockSum`: continuity of the block sum.
* `TauCeti.realCliffordSpinCBlockSumContinuousMonoidHom`: the block sum as a continuous monoid
  homomorphism.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2 and Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- **The block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)` is continuous** for the quotient
topologies. -/
@[fun_prop]
theorem continuous_realCliffordSpinCBlockSum : Continuous (realCliffordSpinCBlockSum m n) :=
  (((realCliffordSplitIsometry m n 0 0).symm.toIsometry.continuous_spinCGroupMap _ _).comp
    (continuous_spinCGroupProd (realCliffordForm m 0) (realCliffordForm n 0) _ _)).congr
    fun x ↦ (realCliffordSpinCBlockSum_apply m n x).symm

/-- The block sum `Spinᶜ(m) × Spinᶜ(n) → Spinᶜ(m + n)` as a continuous monoid homomorphism. -/
@[expose] def realCliffordSpinCBlockSumContinuousMonoidHom :
    realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n →ₜ*
      realCliffordSpinCGroupZero (m + n) :=
  ⟨realCliffordSpinCBlockSum m n, continuous_realCliffordSpinCBlockSum m n⟩

/-- The underlying homomorphism of `realCliffordSpinCBlockSumContinuousMonoidHom` is the block
sum. -/
@[simp]
theorem coeMonoidHom_realCliffordSpinCBlockSumContinuousMonoidHom :
    (realCliffordSpinCBlockSumContinuousMonoidHom m n :
        realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n →*
          realCliffordSpinCGroupZero (m + n)) = realCliffordSpinCBlockSum m n :=
  (rfl)

/-- Evaluating `realCliffordSpinCBlockSumContinuousMonoidHom` applies the block sum. -/
@[simp]
theorem realCliffordSpinCBlockSumContinuousMonoidHom_apply
    (x : realCliffordSpinCGroupZero m × realCliffordSpinCGroupZero n) :
    realCliffordSpinCBlockSumContinuousMonoidHom m n x = realCliffordSpinCBlockSum m n x :=
  (rfl)

end TauCeti
