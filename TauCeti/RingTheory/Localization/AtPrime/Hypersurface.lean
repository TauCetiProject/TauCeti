/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.AtPrime.Quotient

/-!
# Local rings of a hypersurface after multiplying its equation

Multiplying the equation of a hypersurface by a factor that is a unit at a given point
preserves the local ring there. This allows additional coordinate hyperplanes to be
included in a local equation away from their zero loci.
-/

public section

namespace Localization.AtPrime

variable {R : Type*} [CommRing R] (I p : Ideal R) [p.IsPrime]
  (Q : Ideal (R ⧸ I)) [Q.IsPrime] [Q.LiesOver p]

/-- At any point of the hypersurface `f = 0` where `u` is invertible, the ambient
hypersurface `u * f = 0` has the same local ring, as an algebra over the original ring. -/
theorem exists_quotient_mul_algEquiv {f u : R}
    (hI : I = Ideal.span {f}) (hu : u ∉ p) :
    ∃ (Q' : Ideal (R ⧸ Ideal.span {u * f})) (_ : Q'.IsPrime) (_ : Q'.LiesOver p),
      Nonempty (Localization.AtPrime Q ≃ₐ[R] Localization.AtPrime Q') := by
  let J : Ideal R := Ideal.span {u * f}
  have hle : J ≤ I := by
    rw [hI, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  let Q' := Q.comap (Ideal.Quotient.factor hle)
  have hQ' : Q'.LiesOver p := ⟨Q.over_def p⟩
  have h : I.map (algebraMap R (Localization.AtPrime p)) =
      J.map (algebraMap R (Localization.AtPrime p)) := by
    have hu' := (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p u).2 hu
    simp only [hI, J, Ideal.map_span, Set.image_singleton, map_mul,
      Ideal.span_singleton_mul_left_unit hu']
  exact ⟨Q', inferInstance, hQ', ⟨((quotientEquiv I p Q).restrictScalars R).trans <|
    (Ideal.quotientEquivAlgOfEq R h).trans ((quotientEquiv J p Q').symm.restrictScalars R)⟩⟩

end Localization.AtPrime
