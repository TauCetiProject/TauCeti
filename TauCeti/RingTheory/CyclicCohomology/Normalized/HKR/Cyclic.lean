/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Naturality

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
* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv_symm_apply`: its inverse.
* `TauCeti.normalizedHochschildChains.cyclicHomologyZeroEquiv_homologyMap`: its naturality.

## References

* J.-L. Loday, *Cyclic Homology*, §2.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.normalizedHochschildChains

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A]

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

/-- The inverse of `HC₀(A/R) ≃ A` sends `a` to the image in cyclic homology of the class of the
zero-chain `a`. -/
@[simp]
theorem cyclicHomologyZeroEquiv_symm_apply (a : A) :
    (cyclicHomologyZeroEquiv R A).symm a =
      HomologicalComplex.homologyMap (mixedComplex R A).toCyclic 0
        ((mixedComplexHomologyIso R A 0 rfl).inv (antisymmetrizedClass R A 0 a Fin.elim0)) := by
  rw [LinearEquiv.symm_apply_eq, cyclicHomologyZeroEquiv_homologyMap_toCyclic,
    Iso.inv_hom_id_apply, hkrZeroEquiv_antisymmetrizedClass]

variable {R A} in
/-- Under `HC₀(A/R) ≃ A`, the map induced by `f` is `f`. -/
@[simp]
theorem cyclicHomologyZeroEquiv_homologyMap {A' : Type v} [CommRing A'] [Algebra R A']
    (f : A →ₐ[R] A') (x : (mixedComplex R A).cyclic.homology 0) :
    cyclicHomologyZeroEquiv R A'
        (HomologicalComplex.homologyMap (MixedComplex.cyclicMap (mixedComplexMap f)) 0 x) =
      f (cyclicHomologyZeroEquiv R A x) := by
  simp [cyclicHomologyZeroEquiv]

end TauCeti.normalizedHochschildChains
