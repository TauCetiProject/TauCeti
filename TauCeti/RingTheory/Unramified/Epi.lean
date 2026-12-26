/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Algebra.Epi

/-!
# Formal unramifiedness and the image of the base ring

Whether an `R`-algebra `T` is formally unramified depends only on the image of `R` in `T`, and
enlarging this image preserves formal unramifiedness.

An epi `R`-algebra `A` (`Algebra.IsEpi R A`) is formally unramified: two `R`-algebra maps out of
`A` into any commutative `R`-algebra agree as soon as they agree on the image of `R`, which they
always do. In particular a monomorphism of affine schemes is formally unramified.

## Main results

* `Algebra.FormallyUnramified.of_range_le`: if `T` is formally unramified over `R'` and the image
  of `R` in `T` contains that of `R'`, then `T` is formally unramified over `R`.
* `Algebra.FormallyUnramified.of_isEpi`: an epi algebra is formally unramified.
-/

public section

namespace Algebra.FormallyUnramified

/-- **Enlarging the image of the base.** If `T` is formally unramified over `R'` and the image of
`R` in `T` contains the image of `R'`, then `T` is formally unramified over `R`. No map between `R`
and `R'` is needed. -/
theorem of_range_le {R R' T : Type*} [CommRing R] [CommRing R'] [CommRing T] [Algebra R T]
    [Algebra R' T] [Algebra.FormallyUnramified R' T]
    (h : (algebraMap R' T).range ≤ (algebraMap R T).range) : Algebra.FormallyUnramified R T := by
  -- Factor `R → T` through its image `A`, over which `T` is unramified since `R' → T` factors
  -- through `A` as well.
  let A := (algebraMap R T).range
  let := (algebraMap R T).rangeRestrict.toAlgebra
  let := ((algebraMap R' T).codRestrict A fun r ↦ h ⟨r, rfl⟩).toAlgebra
  have : IsScalarTower R A T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R' A T := .of_algebraMap_eq fun _ ↦ rfl
  have : FormallyUnramified A T := .of_restrictScalars R' A T
  have : FormallyUnramified R A :=
    .of_surjective (Algebra.ofId R A) (algebraMap R T).rangeRestrict_surjective
  exact .comp R A T

/-- An epi algebra is formally unramified: algebra maps out of it are determined by the structure
map. -/
instance of_isEpi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsEpi R A] :
    Algebra.FormallyUnramified R A :=
  iff_comp_injective.mpr fun _ _ _ _ _ _ _ _ ↦ AlgHom.toRingHom_injective <|
    Algebra.IsEpi.ringHom_ext <| (AlgHom.comp_algebraMap _).trans (AlgHom.comp_algebraMap _).symm

end Algebra.FormallyUnramified
