/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.ConnectedGraded
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Bialgebra
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HopfAlgebra
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# The Hopf algebra of quasisymmetric functions

Over a commutative ring `R`, the bialgebra `QSym_R` of quasisymmetric functions is connected graded
for its grading by the summands `QSymⁿ` (`TauCeti.QuasisymmetricFunction.isHomogeneous_comul`,
`TauCeti.QuasisymmetricFunction.algebraMap_summand_zero_surjective`). A connected graded bialgebra
is a Hopf algebra (`TauCeti.HopfAlgebra.ofConnectedGraded`), so `QSym_R` is one, with antipode given
by Takeuchi's formula (`TauCeti.HopfAlgebra.antipode_apply_of_mem`) and preserving degree.

The inclusion `ι : Λ_R → QSym_R` is a morphism of bialgebras between Hopf algebras, so it commutes
with the antipodes.

## Main results

* `TauCeti.QuasisymmetricFunction.instHopfAlgebra`: the Hopf algebra structure on `QSym_R`.
* `TauCeti.QuasisymmetricFunction.antipode_of_mem_summand`: the antipode preserves degree.
* `TauCeti.SymmetricFunction.antipode_toQuasisymmetricFunction`: `ι` commutes with the antipodes.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356v7, Section 5.1:
  the Hopf algebra `QSym`, a connected graded bialgebra (Proposition 5.1.7 for its coproduct), hence
  a Hopf algebra by Proposition 1.4.16.
-/

public section

open DirectSum

namespace TauCeti

namespace QuasisymmetricFunction

variable (R : Type*) [CommRing R]

/-- **The quasisymmetric functions form a Hopf algebra**: as a connected graded bialgebra, their
antipode is the convolution inverse of the identity, given by Takeuchi's formula
(`TauCeti.HopfAlgebra.antipode_apply_of_mem`). -/
noncomputable instance instHopfAlgebra : _root_.HopfAlgebra R (QuasisymmetricFunction R) :=
  TauCeti.HopfAlgebra.ofConnectedGraded (B := QuasisymmetricFunction R)
    (𝒜 := summand R fun n => stableQuasisymmetricSubmodule R n) (isHomogeneous_comul R)
    (algebraMap_summand_zero_surjective R)

variable {R} in
/-- **The antipode preserves degree**: it sends `QSymⁿ` to `QSymⁿ`. -/
theorem antipode_of_mem_summand {n : ℕ} (f : stableQuasisymmetricSubmodule R n) :
    HopfAlgebraStruct.antipode R (DirectSum.of _ n f : QuasisymmetricFunction R) ∈
      summand R (fun n => stableQuasisymmetricSubmodule R n) n :=
  TauCeti.HopfAlgebra.antipode_mem (B := QuasisymmetricFunction R)
    (𝒜 := summand R fun n => stableQuasisymmetricSubmodule R n) (isHomogeneous_comul R)
    (algebraMap_summand_zero_surjective R) (of_mem_summand n f)

end QuasisymmetricFunction

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- **The inclusion `ι : Λ_R → QSym_R` commutes with the antipodes**, being a morphism of
bialgebras between Hopf algebras. -/
@[simp]
theorem antipode_toQuasisymmetricFunction (x : SymmetricFunction R) :
    HopfAlgebraStruct.antipode R (toQuasisymmetricFunction R x) =
      toQuasisymmetricFunction R (HopfAlgebraStruct.antipode R x) := by
  rw [← toQuasisymmetricFunctionBialgHom_apply, ← toQuasisymmetricFunctionBialgHom_apply,
    BialgHomClass.map_antipode]

end SymmetricFunction

end TauCeti
