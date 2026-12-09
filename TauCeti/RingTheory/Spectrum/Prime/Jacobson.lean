/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import TauCeti.Topology.JacobsonSpace

/-!
# Images of closed points of a Jacobson ring

For a ring homomorphism `f : R →+* S`, Mathlib's `PrimeSpectrum.vanishingIdeal_range_comap`
computes the vanishing ideal of the image of `Spec S → Spec R` as `(ker f).radical`. When `S` is a
Jacobson ring, the closed points of `Spec S` already suffice: their images have the same closure,
and hence the same vanishing ideal, as the whole image. This is the case `X = Spec S` of the
topological fact `Continuous.closure_image_closedPoints` for a Jacobson space `X`.

The main application is to generic fibres. Let `B` be a reduced algebra over a ring `R`, let
`ϖ ∈ R` act on `B` as a non-zero-divisor, and suppose `B[1/ϖ]` is a Jacobson ring, as happens for
complete Noetherian local algebras over a complete discrete valuation ring with uniformizer `ϖ`.
Then an element of `R` vanishing at the image of every closed point of `Spec B[1/ϖ]` maps to zero
in `B`: `PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker`. This is how
Zariski density statements in local deformation rings are reduced to points with values in finite
extensions of the coefficient field.

## Main results

* `PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum`: for `S` Jacobson, the images of
  the closed points of `Spec S` cut out `(ker f).radical`.
* `PrimeSpectrum.closure_range_comap_comp_toPrimeSpectrum`: their closure is `V(ker f)`.
* `PrimeSpectrum.vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker`: for `R → B → C` with
  `B` reduced, `B → C` injective and `C` Jacobson, the images of the closed points of `Spec C`
  cut out `ker (R → B)`.
* `TauCeti.krullDimLE_zero_of_finite_maximalSpectrum`: a Jacobson ring with finitely many maximal
  ideals has Krull dimension zero, since its closed points are dense in `Spec R`.

## References

* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras* (2020), proof of
  Proposition 2.11.
-/

public section

open Ideal

namespace PrimeSpectrum

variable {R S : Type*} [CommSemiring R] [CommRing S]

/-- The images in `Spec R` of the closed points of `Spec S`, for `S` a Jacobson ring, are dense in
the closure `V(ker f)` of the whole image, compare `PrimeSpectrum.closure_range_comap`. -/
theorem closure_range_comap_comp_toPrimeSpectrum [IsJacobsonRing S] (f : R →+* S) :
    closure (Set.range (comap f ∘ MaximalSpectrum.toPrimeSpectrum)) =
      zeroLocus (RingHom.ker f) := by
  rw [Set.range_comp, MaximalSpectrum.toPrimeSpectrum_range, ← closure_range_comap]
  exact (continuous_comap f).closure_image_closedPoints

/-- The images in `Spec R` of the closed points of `Spec S`, for `S` a Jacobson ring, have
vanishing ideal `(ker f).radical`: the closed points detect the whole image of `Spec S`, compare
`PrimeSpectrum.vanishingIdeal_range_comap`. -/
theorem vanishingIdeal_range_comap_comp_toPrimeSpectrum [IsJacobsonRing S] (f : R →+* S) :
    vanishingIdeal (Set.range (comap f ∘ MaximalSpectrum.toPrimeSpectrum)) =
      (RingHom.ker f).radical := by
  rw [← vanishingIdeal_closure, closure_range_comap_comp_toPrimeSpectrum,
    vanishingIdeal_zeroLocus_eq_radical]

/-- Let `R → B → C` be algebras with `B` reduced, `B → C` injective and `C` a Jacobson ring. Then
an element of `R` vanishing at the image of every closed point of `Spec C` maps to zero in `B`.

The typical case is the generic fibre `C = B[1/ϖ]` of a reduced algebra `B` on which `ϖ` is a
non-zero-divisor. Reducedness and the injectivity are both needed: for a discrete valuation ring
`O` with uniformizer `ϖ`, `R = O[x]` and `C = B[1/ϖ]`, the element `x ∈ R` vanishes at the image of
every closed point of `Spec C` but is nonzero in `B`, both for the nonreduced `B = O[x]/(x²)` and
for `B = O[x]/(ϖx)`, where `B → B[1/ϖ]` is not injective. -/
theorem vanishingIdeal_range_comap_comp_toPrimeSpectrum_eq_ker {B C : Type*} [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C] [IsReduced B]
    [IsJacobsonRing C] (h : Function.Injective (algebraMap B C)) :
    vanishingIdeal (Set.range (comap (algebraMap R C) ∘ MaximalSpectrum.toPrimeSpectrum)) =
      RingHom.ker (algebraMap R B) := by
  rw [vanishingIdeal_range_comap_comp_toPrimeSpectrum, IsScalarTower.algebraMap_eq R B C,
    RingHom.ker_comp_of_injective _ h, RingHom.ker_eq_comap_bot]
  exact (isRadical_bot.comap _).radical

end PrimeSpectrum

namespace TauCeti

/-- A Jacobson ring with finitely many maximal ideals has Krull dimension zero: the maximal ideals
are the closed points of `Spec R`, which in a Jacobson space are dense in every closed subset, so
finitely many of them make up all of `Spec R`. The Jacobson hypothesis is needed: a discrete
valuation ring has one maximal ideal and Krull dimension one. -/
theorem krullDimLE_zero_of_finite_maximalSpectrum (R : Type*) [CommRing R] [IsJacobsonRing R]
    [Finite (MaximalSpectrum R)] : Ring.KrullDimLE 0 R := by
  have hfin : (closedPoints (PrimeSpectrum R)).Finite :=
    (Set.finite_range MaximalSpectrum.toPrimeSpectrum).subset fun x hx ↦
      ⟨⟨x.asIdeal, (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx⟩, rfl⟩
  have := JacobsonSpace.discreteTopology hfin
  exact (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp this).2

end TauCeti
