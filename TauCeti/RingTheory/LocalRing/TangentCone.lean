/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public import TauCeti.RingTheory.LocalRing.FormalCurve
import TauCeti.RingTheory.PowerSeries.AssociatedGraded

/-!
# Points of the tangent cone of a local algebra

For a local `k`-algebra `A` with maximal ideal `𝔪`, the tangent cone at its closed point
is the spectrum of the associated graded ring `gr_𝔪 A`. Restricting a `k`-point to degree
one gives a linear functional on `𝔪 / 𝔪²`. At a rational point this realizes the cone
inside the tangent space, via the surjection
`Ideal.AssociatedGraded.symmetricAlgebraHom`. Passing to the reduced cone leaves
the set of points unchanged.

A formal curve `φ : A → k⟦X⟧` induces a map on associated graded rings. Its composite
with evaluation at one sends the class of `a ∈ 𝔪ⁿ` to the coefficient of `X ^ n` in
`φ a`. In degree one this is exactly `AlgHom.curveDerivative`.
-/

public section

open Ideal.AssociatedGraded PowerSeries

namespace IsLocalRing

variable (k A : Type*) [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- The `k`-points of the tangent cone, viewed in the `k`-dual of the cotangent space
by restriction to degree one. -/
def tangentConePoints : Set (Module.Dual k (CotangentSpace A)) :=
  letI := Algebra.compHom (maximalIdeal A).AssociatedGraded (algebraMap k A)
  {v | ∃ f : (maximalIdeal A).AssociatedGraded →ₐ[k] k,
    ∀ c, f (ofCotangent (maximalIdeal A) c) = v c}

variable {k A} {v : Module.Dual k (CotangentSpace A)}

/-- Membership means the functional extends to a point of the associated graded ring. -/
theorem mem_tangentConePoints_iff :
    v ∈ tangentConePoints k A ↔
      letI := Algebra.compHom (maximalIdeal A).AssociatedGraded (algebraMap k A)
      ∃ f : (maximalIdeal A).AssociatedGraded →ₐ[k] k,
        ∀ c, f (ofCotangent (maximalIdeal A) c) = v c :=
  .rfl

/-- The same points are obtained from the reduced tangent cone,
whose coordinate ring is the associated graded ring modulo its nilradical. -/
theorem mem_tangentConePoints_iff_reduced :
    v ∈ tangentConePoints k A ↔
      let G := (maximalIdeal A).AssociatedGraded
      letI : CommRing G := inferInstanceAs (CommRing (maximalIdeal A).AssociatedGraded)
      letI := Algebra.compHom G (algebraMap k A)
      ∃ f : G ⧸ nilradical G →ₐ[k] k,
        ∀ c, f (Ideal.Quotient.mk _ (ofCotangent (maximalIdeal A) c)) = v c := by
  let := Algebra.compHom (maximalIdeal A).AssociatedGraded (algebraMap k A)
  rw [mem_tangentConePoints_iff]
  constructor
  · rintro ⟨f, hf⟩
    -- A point retracts the scalar map, which factors through the residue field.
    have : IsReduced k := by
      refine ⟨fun r hr ↦ ?_⟩
      have h : algebraMap k (maximalIdeal A).AssociatedGraded r = 0 := by
        rw [Algebra.compHom_algebraMap_apply, algebraMap_eq_zero_iff]
        exact (hr.map (algebraMap k A)).not_isUnit
      simpa using congrArg f h
    exact ⟨Ideal.Quotient.liftₐ _ f (fun a ha ↦ ((mem_nilradical.mp ha).map f).eq_zero), hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp (Ideal.Quotient.mkₐ k _), hf⟩

/-- A cotangent vector whose degree-one class is nilpotent vanishes at every point
of the tangent cone. -/
theorem apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent
    (hv : v ∈ tangentConePoints k A) {c : CotangentSpace A}
    (hc : IsNilpotent (ofCotangent (maximalIdeal A) c)) : v c = 0 := by
  obtain ⟨f, hf⟩ := mem_tangentConePoints_iff_reduced.mp hv
  rw [← hf, Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr hc), map_zero]

/-- A local algebra homomorphism induces a tangent map carrying points of the
source tangent cone to points of the target tangent cone. -/
theorem _root_.AlgHom.dualMap_cotangentSpaceMap_mem_tangentConePoints
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra k B] (φ : B →ₐ[k] A) [IsLocalHom φ]
    (hv : v ∈ tangentConePoints k A) :
    φ.cotangentSpaceMap.dualMap v ∈ tangentConePoints k B := by
  obtain ⟨f, hf⟩ := mem_tangentConePoints_iff.mp hv
  let := Algebra.compHom (maximalIdeal A).AssociatedGraded (algebraMap k A)
  let := Algebra.compHom (maximalIdeal B).AssociatedGraded (algebraMap k B)
  let g := Ideal.AssociatedGraded.map _ (maximalIdeal_comap (φ : B →+* A)).ge
  have hg (r : k) : g (algebraMap k (maximalIdeal B).AssociatedGraded r) =
      algebraMap k (maximalIdeal A).AssociatedGraded r := by
    simp [g, Algebra.compHom_algebraMap_apply]
  refine mem_tangentConePoints_iff.mpr ⟨f.comp { g with commutes' := hg }, fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal B).toCotangent_surjective c
  rw [LinearMap.dualMap_apply, AlgHom.cotangentSpaceMap_toCotangent, ← hf, AlgHom.comp_apply,
    ofCotangent_toCotangent, ofCotangent_toCotangent]
  exact congrArg f (map_mk _ _ _)

end IsLocalRing

open IsLocalRing

/-- **Formal curves give points of the tangent cone.** The derivative is the restriction
to degree one of the point obtained by evaluating the induced graded map at one. -/
theorem AlgHom.curveDerivative_mem_tangentConePoints {k A : Type*} [Field k] [CommRing A]
    [IsLocalRing A] [Algebra k A] (φ : A →ₐ[k] k⟦X⟧) :
    φ.curveDerivative ∈ tangentConePoints k A := by
  let := Algebra.compHom (maximalIdeal A).AssociatedGraded (algebraMap k A)
  have h : maximalIdeal A ≤ (Ideal.span {X}).comap (φ : A →+* k⟦X⟧) := by
    rw [← maximalIdeal_eq_span_X, maximalIdeal_comap]
  let f := (associatedGradedEvalOne k).comp (Ideal.AssociatedGraded.map _ h)
  have hf (r : k) : f (algebraMap k (maximalIdeal A).AssociatedGraded r) = algebraMap k k r := by
    simp [f, Algebra.compHom_algebraMap_apply]
  refine mem_tangentConePoints_iff.mpr ⟨{ f with commutes' := hf }, fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective c
  rw [ofCotangent_toCotangent, curveDerivative_toCotangent]
  exact (congrArg (associatedGradedEvalOne k) (map_mk _ h _)).trans
    (associatedGradedEvalOne_mk _)
