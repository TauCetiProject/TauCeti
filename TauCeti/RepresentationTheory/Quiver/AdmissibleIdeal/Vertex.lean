/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Augmentation
import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Local vertex corners in a bound quiver algebra

For a bound quiver algebra over a commutative ring, the coefficient of the trivial path at a
vertex defines a retraction from its corner to the base ring. The kernel consists of elements
supported in positive path lengths and lies in the Jacobson radical. Thus the corner is local
exactly when the base ring is local. In particular the vertex idempotents give a complete
orthogonal family with local corners over any field, even if there are infinitely many arrows.
Over a local coefficient ring, the endomorphism ring of each left vertex projective is local.

The argument combines `TauCeti.PathAlgebra.quotientTrivialCoeff` with
`IsIdempotentElem.mem_jacobson_corner_iff`. The trivial path coefficients also show that the left
projectives at distinct vertices are not isomorphic, already when the relations lie in the arrow
ideal.
-/

public section

namespace TauCeti.IsAdmissibleIdeal

open PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The corner of a bound quiver algebra at the image of a vertex idempotent is local if
and only if the coefficient ring is local. -/
theorem isLocalRing_corner_mk_vertexIdempotent_iff (h : IsAdmissibleIdeal I) (i : Q) :
    IsLocalRing (IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i)
      (Ideal.Quotient.mk I)).Corner ↔ IsLocalRing k := by
  classical
  let e := Ideal.Quotient.mk I (vertexIdempotent k i)
  have he : IsIdempotentElem e :=
    IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  let π := quotientTrivialCoeff h.le_arrowIdeal
  let φ := (Pi.evalAlgHom k (fun _ : Q ↦ k) i).comp π
  have hφ : φ e = 1 := by simp [φ, π, e]
  let f := he.restrictCorner φ hφ
  have hf : Function.LeftInverse f (algebraMap k he.Corner) := fun r ↦ by simp
  constructor
  · intro hloc
    have : IsLocalHom (algebraMap k he.Corner) := isLocalHom_of_leftInverse f hf
    exact (algebraMap k he.Corner).domain_isLocalRing
  · intro hloc
    have : IsLocalHom f.toRingHom := by
      refine Ring.isLocalHom_of_ker_le_jacobson hf.surjective fun x hx ↦ ?_
      rw [he.mem_jacobson_corner_iff]
      -- A corner element has no trivial coordinates away from its vertex.
      have hx₀ : π x.val i = 0 := by simpa [f, φ, RingHom.mem_ker] using hx
      have hxπ : π x.val = 0 := by
        rw [quotientTrivialCoeff_eq_single_of_vertexIdempotent_mul h.le_arrowIdeal i
          (he.mul_corner_val x), hx₀, Pi.single_zero]
      apply h.map_arrowIdeal_le_jacobson
      rw [← ker_quotientTrivialCoeff h.le_arrowIdeal, RingHom.mem_ker, RingHom.coe_coe]
      exact hxπ
    exact f.toRingHom.domain_isLocalRing

/-- Over a commutative local ring, the left projective at each vertex of a bound quiver
algebra has a local endomorphism ring. -/
theorem isLocalRing_end_span_vertexIdempotent [IsLocalRing k] (hI : IsAdmissibleIdeal I)
    (i : Q) : IsLocalRing (Module.End (pathAlgebra k Q ⧸ I)
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)})) := by
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) (Ideal.Quotient.mk I)
  have := (hI.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr inferInstance
  exact he.isLocalRing_end_of_isLocalRing_corner

end TauCeti.IsAdmissibleIdeal

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [CommRing k] [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- Distinct vertices give nonisomorphic left vertex projectives whenever the relations lie
in the arrow ideal over a nontrivial commutative ring. -/
theorem nonempty_linearEquiv_span_vertexIdempotent_iff [Nontrivial k]
    (hI : I ≤ arrowIdeal k Q) (i j : Q) :
    Nonempty ((Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k i)} :
        Ideal (pathAlgebra k Q ⧸ I)) ≃ₗ[pathAlgebra k Q ⧸ I]
      (Ideal.span {Ideal.Quotient.mk I (vertexIdempotent k j)} :
        Ideal (pathAlgebra k Q ⧸ I))) ↔ i = j := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ⟨LinearEquiv.refl _ _⟩⟩
  have he (v : Q) := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) v)
    (Ideal.Quotient.mk I)
  obtain ⟨a, b, hab, hba⟩ := ((he i).nonempty_linearEquiv_span_singleton_iff_exists_mul_eq
    (he j)).mp h
  -- The trivial coefficients commute, so the two idempotents have the same image.
  have hij := (congrArg (quotientTrivialCoeff hI) hab).symm.trans
    ((map_mul _ a b).trans ((mul_comm _ _).trans ((map_mul _ b a).symm.trans
      (congrArg (quotientTrivialCoeff hI) hba))))
  have hi := congrFun hij i
  rw [quotientTrivialCoeff_mk, quotientTrivialCoeff_mk, trivialCoeff_vertexIdempotent,
    trivialCoeff_vertexIdempotent, Pi.single_eq_same] at hi
  by_contra hne
  exact one_ne_zero (hi.trans (Pi.single_eq_of_ne hne 1))

end TauCeti.PathAlgebra
