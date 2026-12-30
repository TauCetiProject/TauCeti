/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Topology.Algebra.PointTopology.Scheme.FiberProduct
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints

/-!
# The topological group of points of a group scheme

Let `A` be a group scheme over `Spec k` and let `R` be a local topological `k`-algebra with open
units and continuous inversion on the units, for instance `ℝ`, `ℂ` or a local field. The group of
`R`-points of `A` (`TauCeti.SchemePointTopology.Points`, with the group structure of
`TauCeti/Topology/Algebra/PointTopology/Scheme/Group.lean`) is a topological group for the point
topology `TauCeti.SchemePointTopology.topology`.

The product of two points `x` and `y` is the image under the multiplication `A ×ₖ A ⟶ A` of the
point of `A ×ₖ A` with projections `x` and `y`, and the points of `A ×ₖ A` are homeomorphic to
the pairs of points of `A` (`TauCeti.SchemePointTopology.pointsProdHomeomorphOfIsPullback`); the
inverse of a point is its image under the inversion of `A`
(`TauCeti.SchemePointTopology.inv_eq_map_inv`). Morphisms of schemes are continuous on
points (`TauCeti.SchemePointTopology.continuous_map`), so the product and the inverse are
continuous.

What does not mention inverses is stated for monoid schemes. For an affine group scheme, the
spectrum of a Hopf algebra `H`, `TauCeti/Topology/Algebra/PointTopology/Group.lean` has the
topological group of points in the model `WithConv (H →ₐ[k] R)`, for every topological semiring
`R`; this file is about the points of an arbitrary group scheme, as morphisms of schemes. For
`Spec H` the two models are isomorphic
(`TauCeti.SchemePointTopology.affineContinuousMulEquiv`).

## Main definitions

* `TauCeti.SchemePointTopology.affineContinuousMulEquiv`: for a bialgebra `H` over `k`, the algebra
  homomorphisms `H →ₐ[k] R` and the `R`-points of the monoid scheme `Spec H` are isomorphic
  topological monoids.

## Main results

* `TauCeti.SchemePointTopology.mul_eq_map_mul`: the product of points as the image under the
  multiplication of the corresponding point of `A ×ₖ A`.
* `TauCeti.SchemePointTopology.continuousMul_points`,
  `TauCeti.SchemePointTopology.continuousInv_points`,
  `TauCeti.SchemePointTopology.isTopologicalGroup_points`: the points of a monoid scheme have a
  continuous product, and the points of a group scheme are a topological group.
* `TauCeti.SchemePointTopology.continuous_mapMonoidHom`: a homomorphism of monoid schemes is
  continuous on points.
* `TauCeti.SchemePointTopology.map_affineContinuousMulEquiv`: the isomorphism
  `affineContinuousMulEquiv` is natural in the bialgebra.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. 58 (2012),
  Proposition 2.1 and Example 2.2, for the topology on the points and its compatibility with
  fibre products.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MonObj

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

section Monoid

variable {A : Over (Spec (.of k))} [MonObj A]

/-- The product of two points `x` and `y` of a monoid scheme `A` is the image under the
multiplication of the point of `A ×ₖ A` with projections `x` and `y`. -/
theorem mul_eq_map_mul (x y : Points (R := R) A.hom) :
    x * y = map μ[A].left (Over.w μ[A])
      ((pointsProdEquivOfIsPullback (IsPullback.of_hasPullback A.hom A.hom)
        (Over.tensorObj_hom A A).symm).symm (x, y)) :=
  Subtype.ext <| by
    rw [mul_val, map_val, pointsProdEquivOfIsPullback_symm_apply_val]
    congr 1
    apply pullback.hom_ext <;> simp

variable [TopologicalSpace R] [IsLocalRing R] [IsOpenUnits R]

/-- A homomorphism of monoid schemes is continuous on points, over a local ring with a topology
having continuous multiplication, open units and continuous inversion on the units. -/
@[continuity, fun_prop]
theorem continuous_mapMonoidHom [ContinuousMul R] {B : Over (Spec (.of k))} [MonObj B]
    (g : A ⟶ B) [IsMonHom g] : Continuous (mapMonoidHom (R := R) g) :=
  (continuous_map g.left (Over.w g)).congr fun x ↦ (mapMonoidHom_apply g x).symm

variable [IsTopologicalRing R]

/-- **The product of points of a monoid scheme is continuous**, over a local topological ring with
open units and continuous inversion on the units. -/
instance continuousMul_points : ContinuousMul (Points (R := R) A.hom) where
  continuous_mul := by
    simp only [mul_eq_map_mul]
    exact (continuous_map _ _).comp (continuous_pointsProdEquivOfIsPullback_symm _ _)

end Monoid

section Group

variable {A : Over (Spec (.of k))} [GrpObj A] [TopologicalSpace R] [IsLocalRing R] [IsOpenUnits R]

/-- **The inverse of points of a group scheme is continuous**, over a local ring with a topology
having continuous multiplication, open units and continuous inversion on the units. -/
instance continuousInv_points [ContinuousMul R] : ContinuousInv (Points (R := R) A.hom) where
  continuous_inv := by
    simp only [inv_eq_map_inv]
    exact continuous_map _ _

/-- **The points of a group scheme are a topological group**, over a local topological ring with
open units and continuous inversion on the units. -/
instance isTopologicalGroup_points [IsTopologicalRing R] :
    IsTopologicalGroup (Points (R := R) A.hom) where

end Group

section Affine

open scoped PointTopology

variable [TopologicalSpace R]

variable (H : Type u) [CommRing H] [Bialgebra k H]

omit [TopologicalSpace R] in
/-- Mathlib's isomorphism of monoids `Spec.mapMulEquiv`, in the model `Points` of the points of
`Spec H`, is the bijection `Spec.homEquivAlgHom`. -/
private theorem mapMulEquiv_trans_overHomMulEquiv_apply (x : WithConv (H →ₐ[k] R)) :
    (Spec.mapMulEquiv.trans (overHomMulEquiv R ((Spec (.of H)).asOver (Spec (.of k))))) x =
      Spec.homEquivAlgHom.symm x.ofConv :=
  Subtype.ext <| (congrArg Subtype.val (congrFun (coe_overHomMulEquiv _) _)).trans <|
    (overHomEquiv_apply_val (Spec.mapMulEquiv x)).trans <|
      (CommHopfAlgCat.mapMulEquiv_left x).trans (Spec.homEquivAlgHom_symm_apply_val x.ofConv).symm

/-- **The two models of the points of an affine monoid scheme**: for a bialgebra `H` over `k`, the
functor `Spec` is an isomorphism of topological monoids from the algebra homomorphisms `H →ₐ[k] R`
under convolution to the `R`-points of `Spec H`. -/
noncomputable def affineContinuousMulEquiv :
    WithConv (H →ₐ[k] R) ≃ₜ* Points (R := R) ((Spec (.of H)).asOver (Spec (.of k))).hom where
  toHomeomorph := (PointTopology.isHomeomorph_ofConv (k := k) (A := H) (R := R)).homeomorph.trans
    (affineHomeomorph H)
  map_mul' x y := by
    have h (z : WithConv (H →ₐ[k] R)) := (mapMulEquiv_trans_overHomMulEquiv_apply H z).trans
      (affineHomeomorph_apply H z.ofConv).symm
    exact (h _).symm.trans ((map_mul _ x y).trans (congrArg₂ (· * ·) (h x) (h y)))

variable {H}

/-- The isomorphism `affineContinuousMulEquiv` is Mathlib's bijection `Spec.homEquivAlgHom`. -/
@[simp]
theorem affineContinuousMulEquiv_apply (x : WithConv (H →ₐ[k] R)) :
    affineContinuousMulEquiv H x = Spec.homEquivAlgHom.symm x.ofConv :=
  affineHomeomorph_apply H x.ofConv

/-- The isomorphism `affineContinuousMulEquiv` is Mathlib's isomorphism of monoids
`Spec.mapMulEquiv`, in the model `Points` of the points of `Spec H`. -/
theorem overHomEquiv_mapMulEquiv (x : WithConv (H →ₐ[k] R)) :
    overHomEquiv R ((Spec (.of H)).asOver (Spec (.of k))) (Spec.mapMulEquiv x) =
      affineContinuousMulEquiv H x :=
  (congrFun (coe_overHomMulEquiv _) _).symm.trans <|
    (mapMulEquiv_trans_overHomMulEquiv_apply H x).trans (affineContinuousMulEquiv_apply x).symm

/-- The inverse of `affineContinuousMulEquiv` is Mathlib's bijection `Spec.homEquivAlgHom`. -/
@[simp]
theorem affineContinuousMulEquiv_symm_apply
    (x : Points (R := R) ((Spec (.of H)).asOver (Spec (.of k))).hom) :
    (affineContinuousMulEquiv H).symm x = WithConv.toConv (Spec.homEquivAlgHom x) := by
  rw [ContinuousMulEquiv.symm_apply_eq, affineContinuousMulEquiv_apply, WithConv.ofConv_toConv]
  exact (Equiv.symm_apply_apply _ _).symm

/-- **Naturality in the bialgebra**: the morphism `f = Spec φ` acts on points by composition of
algebra homomorphisms with `φ`. -/
theorem map_affineContinuousMulEquiv {H' : Type u} [CommRing H'] [Bialgebra k H']
    (φ : H →ₐc[k] H') (f : (Spec (.of H')).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver _)
    (hf : f.left = Spec.map (CommRingCat.ofHom (φ : H →+* H'))) (x : WithConv (H' →ₐ[k] R)) :
    map f.left (Over.w f) (affineContinuousMulEquiv H' x) =
      affineContinuousMulEquiv H (φ.mapDomain x) := by
  have hφ : (φ.mapDomain x).ofConv.toRingHom = x.ofConv.toRingHom.comp (φ : H →+* H') := by
    ext
    simp
  refine Subtype.ext ?_
  rw [map_val, hf, affineContinuousMulEquiv_apply, affineContinuousMulEquiv_apply,
    Spec.homEquivAlgHom_symm_apply_val, Spec.homEquivAlgHom_symm_apply_val, hφ,
    CommRingCat.ofHom_comp]
  -- A term, not `rw`: the composite passes through the scheme underlying `(Spec H').asOver _`,
  -- which is `Spec H'` by definition only.
  exact (Spec.map_comp _ _).symm

end Affine

end TauCeti.SchemePointTopology
