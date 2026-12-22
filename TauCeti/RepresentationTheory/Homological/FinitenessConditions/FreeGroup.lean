/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.RepresentationTheory.Homological.FinitenessConditions.Basic
import TauCeti.Algebra.MonoidAlgebra.FoxDerivative
import TauCeti.RepresentationTheory.Homological.Augmentation.Basic

/-!
# Free groups of finite rank are of type `FL`

Let `F` be the free group on a finite type `ι` and `R` a commutative ring. The augmentation ideal
of `R[F]` is a free `R[F]`-module with basis the elements `s - 1` for the generators `s`
(`TauCeti.MonoidAlgebra.basisKerAugmentationFreeGroup`, proved with Fox derivatives). So
`0 → R[F]^ι → R[F] → R → 0`, with first map `(cₛ) ↦ ∑ₛ cₛ (s - 1)` and second map the
augmentation, is a resolution of the trivial module `R` of length one by finitely generated free
`R[F]`-modules, and `F` is of type `FL` over `R`. In particular it is of type `FP` and of type
`FP_∞` (`TauCeti.IsOfTypeFL.isOfTypeFP`, `TauCeti.IsOfTypeFP.isOfTypeFPn`).

## Main results

* `TauCeti.isOfTypeFL_freeGroup`: the free group on a finite type is of type `FL` over every
  commutative ring.

## References

* R. Bieri and B. Eckmann, *Groups with homological duality generalizing Poincaré duality*,
  Invent. Math. 20 (1973), Proposition 5.1.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §6.
* R. H. Fox, *Free differential calculus. I. Derivation in the free group ring*, Annals of
  Mathematics 57 (1953), 547–560.
-/

public section

namespace TauCeti

universe u

variable (R : Type u) [CommRing R]

/-- **A free group of finite rank is of type `FL`** over every commutative ring: the trivial module
has the free resolution `0 → R[F]^ι → R[F] → R → 0`, whose first map sends the `s`-th basis vector
to `s - 1` (Bieri–Eckmann 1973, Proposition 5.1; Brown, *Cohomology of Groups*, VIII.6). -/
theorem isOfTypeFL_freeGroup (ι : Type u) [Finite ι] : IsOfTypeFL R (FreeGroup ι) := by
  -- The kernel of the augmentation is the augmentation ideal, free on the `s - 1`.
  let b := MonoidAlgebra.basisKerAugmentationFreeGroup R ι
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hK : Module.HasFiniteFreeResolutionLE (MonoidAlgebra R (FreeGroup ι)) 0
      (LinearMap.ker (Representation.augmentationToTrivial R (FreeGroup ι))) :=
    Module.hasFiniteFreeResolutionLE_zero.of_equiv
      (.ofEq _ _ (Representation.ker_augmentationToTrivial R (FreeGroup ι)).symm)
  exact (isOfTypeFL_iff R _).mpr <| Module.hasFiniteFreeResolution_iff.mpr
    ⟨1, .succ_of_surjective (Representation.augmentationToTrivial_surjective R _) hK⟩

end TauCeti
