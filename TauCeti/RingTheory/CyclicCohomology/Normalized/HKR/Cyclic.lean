/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex

/-!
# Cyclic homology of a commutative algebra in degree zero

For a commutative `R`-algebra `A`, the map `I : HH₀(A/R) → HC₀(A/R)` is an isomorphism, and
`HH₀(A/R) ≃ A` by `TauCeti.normalizedHochschildChains.hkrZeroEquiv`. Hence `HC₀(A/R) ≃ A`. Cyclic
homology is that of the normalized Hochschild mixed complex.

## Main definitions

* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv`: the isomorphism `HC₀(A/R) ≃ A`.

## Main results

* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv_homologyMap_toCyclic`: its value on
  the image of a class of `HH₀(A/R)`.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1.
-/

public section

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- **Cyclic homology of a commutative algebra in degree zero**: the `R`-linear isomorphism
`HC₀(A/R) ≃ A`, the composite of `HC₀(A/R) ≅ HH₀(A/R)` and `hkrZeroEquiv`. -/
def cyclicHomologyZeroEquiv : (mixedComplex R A).cyclic.homology 0 ≃ₗ[R] A :=
  (cyclicHomologyZeroIso R A).toLinearEquiv ≪≫ₗ hkrZeroEquiv R A

/-- `HC₀(A/R) ≃ A` sends the image in cyclic homology of a class of `HH₀(A/R)` to the
corresponding element of `A`. -/
@[simp]
theorem cyclicHomologyZeroEquiv_homologyMap_toCyclic
    (x : (mixedComplex R A).complex.homology 0) :
    cyclicHomologyZeroEquiv R A
        (HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0 x) =
      hkrZeroEquiv R A ((mixedComplexHomologyIso R A 0 rfl).hom x) := by
  simp [cyclicHomologyZeroEquiv]

end TauCeti.normalizedHochschildChains
