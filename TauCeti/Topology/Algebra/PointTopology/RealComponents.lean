/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Presentation
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Topology.Algebra.PointTopology.Functoriality
import TauCeti.Topology.Algebra.PointTopology.WeilRestriction

/-!
# Connected components of real and complex points of affine schemes

The real points of an affine scheme of finite type have finitely many connected components in the
evaluation topology. More generally, so do the points with values in any finite-dimensional
commutative real algebra `B`, such as `ℂ` or a finite product of copies of `ℝ` and `ℂ`. For an
affine algebraic group this gives the finiteness of the component group of its real or complex
points, independently of a matrix embedding.

It suffices that the coordinate algebra becomes of finite type after base change to `B`.
The homeomorphism `baseChangeHomeomorph` identifies the original points with those after
base change. The points over `B` are the real points of the Weil restriction from `B` to `ℝ`, by
`Algebra.WeilRestriction.basePointsHomeomorph`. Over `ℝ`,
`Algebra.Presentation.pointsHomeomorphZeroSet` realizes the points as the zero set of a finite
presentation. The theorem `IsSemialgebraic.finite_image_connectedComponentIn` applies to this zero
set, including when it is singular or empty.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, §2.4.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.12.
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace TauCeti.PointTopology

/-- The real points of an algebra of finite type over `ℝ` have finitely many connected
components. -/
private theorem finite_connectedComponents_real (A : Type*) [CommRing A] [Algebra ℝ A]
    [Algebra.FiniteType ℝ A] : Finite (ConnectedComponents (A →ₐ[ℝ] ℝ)) := by
  have : Algebra.FinitePresentation ℝ A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let P := Algebra.Presentation.ofFinitePresentation ℝ A
  have h : IsSemialgebraic {y | (fun j ↦ eval y (P.relation j)) = 0} := by
    simpa only [Set.preimage_singleton] using
      (isSemialgebraic_singleton (R := ℝ) 0).preimage_eval P.relation
  have := finite_connectedComponents_iff_finite_image_connectedComponentIn.2
    h.finite_image_connectedComponentIn
  exact P.pointsHomeomorphZeroSet.symm.continuous.finite_connectedComponents_of_surjective
    P.pointsHomeomorphZeroSet.symm.surjective

/-- The case of `instFiniteConnectedComponentsPoints` in which `B` has the real module topology. -/
private theorem finite_connectedComponents_moduleTopology (k A B : Type*) [CommSemiring k]
    [CommSemiring A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra ℝ B] [Module.Finite ℝ B]
    [Algebra.FiniteType B (B ⊗[k] A)] :
    letI : TopologicalSpace B := moduleTopology ℝ B
    Finite (ConnectedComponents (A →ₐ[k] B)) := by
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
  have := finite_connectedComponents_real (Algebra.WeilRestriction ℝ B (B ⊗[k] A))
  let e := (Algebra.WeilRestriction.basePointsHomeomorph ℝ B (B ⊗[k] A)).trans
    (baseChangeHomeomorph k B A B)
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

/-- Finiteness of the set of connected components of the points passes along a continuous
isomorphism of value algebras, whose inverse need not be continuous. -/
private theorem finite_connectedComponents_of_algEquiv {k A B B' : Type*} [CommSemiring k]
    [Semiring A] [Algebra k A] [Semiring B] [Algebra k B] [_σ : TopologicalSpace B] [Semiring B']
    [Algebra k B'] [TopologicalSpace B'] (e : B ≃ₐ[k] B') (he : Continuous e)
    (_h : Finite (ConnectedComponents (A →ₐ[k] B))) : Finite (ConnectedComponents (A →ₐ[k] B')) :=
  (continuous_map_codomain e.toAlgHom he).finite_connectedComponents_of_surjective fun x ↦
    ⟨e.symm.toAlgHom.comp x, by ext; simp⟩

/-- **The points with values in a finite-dimensional commutative real algebra `B` have finitely many
connected components** whenever the coordinate algebra is of finite type after extension of scalars
to `B`. The cases `B = ℝ` and `B = ℂ` are the real and the complex points. The topology of `B` can
be any one for which addition and real scalar multiplication are continuous. -/
instance instFiniteConnectedComponentsPoints (k A B : Type*) [CommSemiring k] [CommSemiring A]
    [Algebra k A] [CommRing B] [Algebra k B] [Algebra ℝ B] [Module.Finite ℝ B]
    [TopologicalSpace B] [ContinuousAdd B] [ContinuousSMul ℝ B]
    [Algebra.FiniteType B (B ⊗[k] A)] : Finite (ConnectedComponents (A →ₐ[k] B)) := by
  -- The module topology is the finest topology on `B` compatible with the vector space structure,
  -- so the identity of `B` is continuous from the module topology to the given one.
  exact finite_connectedComponents_of_algEquiv (_σ := moduleTopology ℝ B) .refl
    (continuous_id_iff_le.2 (moduleTopology_le ℝ B))
    (finite_connectedComponents_moduleTopology k A B)

end TauCeti.PointTopology
