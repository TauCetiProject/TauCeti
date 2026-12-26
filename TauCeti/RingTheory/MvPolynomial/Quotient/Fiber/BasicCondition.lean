/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quotient.Fiber.Basic
public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition

/-!
# Polynomial fibres over a basic condition

Let `c = (a, s)` be a basic condition on `Spec A` and `p` a prime of its carrier `V(a) ∩ D(s)`.
The algebra map `A →+* κ(p)` to the residue field factors through the coordinate ring
`(A ⧸ a)[1/s]` of `c` (`TauCeti.BasicCondition.toResidueField`). Consequently, specializing a
polynomial over `A` to `κ(p)` factors through its image over the coordinate ring, and the fibre
ideal at `p` of an ideal `I` of `A[σ]` is the extension to `κ(p)[σ]` of the extension of `I` to
the coordinate ring.

## Main statements

* `TauCeti.BasicCondition.map_toResidueField_map_coefficientMap`: specializing to `κ(p)` factors
  through the coordinate ring.
* `TauCeti.BasicCondition.fiberIdeal_eq_map_toResidueField`: the fibre ideal at `p` is the
  extension of the ideal over the coordinate ring.
-/

public section

open MvPolynomial

namespace TauCeti.BasicCondition

variable {σ A : Type*} [CommRing A] {c : BasicCondition A} {p : PrimeSpectrum A}

/-- Specializing a polynomial to the residue field of a prime of the condition factors through
the coordinate ring of the condition. -/
@[simp]
theorem map_toResidueField_map_coefficientMap (hp : p ∈ c.carrier) (f : MvPolynomial σ A) :
    map (c.toResidueField p hp) (map c.coefficientMap f) =
      map (algebraMap A p.asIdeal.ResidueField) f := by
  rw [map_map]
  exact congrArg (map · f) (RingHom.ext (toResidueField_coefficientMap c p hp))

/-- The fibre ideal at a prime of the condition is the extension of the ideal over the coordinate
ring along the map from the coordinate ring to the residue field. -/
theorem fiberIdeal_eq_map_toResidueField (hp : p ∈ c.carrier) (I : Ideal (MvPolynomial σ A)) :
    I.fiberIdeal p =
      (I.map (map c.coefficientMap)).map (map (c.toResidueField p hp)) := by
  rw [Ideal.map_map, Ideal.fiberIdeal_def]
  exact congrArg (I.map ·) (RingHom.ext fun f ↦ (map_toResidueField_map_coefficientMap hp f).symm)

end TauCeti.BasicCondition
