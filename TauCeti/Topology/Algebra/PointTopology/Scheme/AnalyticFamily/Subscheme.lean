/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily

/-!
# Analytic families of points of subschemes

A family of points of a scheme `X` is analytic when the values of the regular functions along it
are analytic (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`), and its image under a morphism
`g : X ⟶ Y` is then analytic (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.map`). For an
immersion `g` the converse holds: a family of points of a locally closed subscheme is analytic
exactly when it is analytic as a family of points of the ambient scheme. Near a point, every
regular function on `X` is the restriction of a regular function on `Y`: for a closed immersion,
restriction of sections over an affine open is surjective, and an open immersion identifies the
sections over an open of `X` with those over its image. An immersion is a closed immersion into
an open subscheme (`AlgebraicGeometry.Scheme.Hom.liftCoborder`).

So the analyticity of a family of points of a locally closed subscheme of an affine scheme
`Spec A` is that of the coordinates `z ↦ φ z a`, `a ∈ A`
(`TauCeti.SchemePointTopology.isAnalyticFamilyAt_homEquivAlgHom_symm_iff`).

## Main results

* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.of_map_of_surjective_app`: analyticity descends
  along `g` near a point at which the sections of `X` over an affine neighbourhood are
  restrictions of sections of `Y`.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.of_map_of_isClosedImmersion`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.of_map_of_isOpenImmersion`,
  `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.of_map_of_isImmersion`: analyticity descends
  along closed, open and locally closed immersions.
* `TauCeti.SchemePointTopology.isAnalyticFamilyAt_map_iff`: for an immersion, a family of points
  is analytic exactly when its image is.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise II.3.11(b): a closed subscheme of an affine scheme `Spec A` is `Spec A/𝔞`, so the
  regular functions on it are restrictions.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X Y : Scheme.{u}} {f : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ : P → Points (R := 𝕜) f} {w : P}

namespace IsAnalyticFamilyAt

/-- **Descending analyticity along a morphism.** Let `g : X ⟶ Y` be a morphism over the base and
`W` an open of `Y` such that `g⁻¹(W)` is an affine neighbourhood of the point `φ w` on which every
section of `X` is the restriction of a section of `Y` over `W`. If the image of the family `φ` in
`Y` is analytic at `w`, then so is `φ`. -/
theorem of_map_of_surjective_app (g : X ⟶ Y) (hg : g ≫ fY = f)
    (hφ : IsAnalyticFamilyAt (fun z ↦ SchemePointTopology.map g hg (φ z)) w) {W : Y.Opens}
    (hW : IsAffineOpen (g ⁻¹ᵁ W)) (hw : (φ w).val (closedPoint 𝕜) ∈ g ⁻¹ᵁ W)
    (hsurj : Function.Surjective (g.app W)) : IsAnalyticFamilyAt φ w := by
  refine (isAnalyticFamilyAt_iff_of_isAffineOpen hW hw).2 fun s ↦ ?_
  obtain ⟨t, rfl⟩ := hsurj s
  have hw' : (SchemePointTopology.map g hg (φ w)).val (closedPoint 𝕜) ∈ W := by
    simp only [map_val]
    exact hw
  simpa only [map_val, Scheme.Hom.sectionValue_comp] using isAnalyticFamilyAt_iff.1 hφ W hw' t

/-- **Analyticity descends along closed immersions.** A family of points of a closed subscheme is
analytic at `w` if its image in the ambient scheme is: on an affine open of the ambient scheme,
every regular function on the subscheme is a restriction. -/
theorem of_map_of_isClosedImmersion (g : X ⟶ Y) (hg : g ≫ fY = f) [IsClosedImmersion g]
    (hφ : IsAnalyticFamilyAt (fun z ↦ SchemePointTopology.map g hg (φ z)) w) :
    IsAnalyticFamilyAt φ w := by
  obtain ⟨W, hW, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := g ((φ w).val (closedPoint 𝕜))) (U := ⊤) trivial
  exact hφ.of_map_of_surjective_app g hg (hW.preimage g) hw (g.app_surjective W hW)

/-- **Analyticity descends along open immersions.** A family of points of an open subscheme is
analytic at `w` if its image in the ambient scheme is: the regular functions on an open of the
subscheme are those on its image. -/
theorem of_map_of_isOpenImmersion (g : X ⟶ Y) (hg : g ≫ fY = f) [IsOpenImmersion g]
    (hφ : IsAnalyticFamilyAt (fun z ↦ SchemePointTopology.map g hg (φ z)) w) :
    IsAnalyticFamilyAt φ w := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  refine hφ.of_map_of_surjective_app g hg (W := g ''ᵁ U) ?_ ?_
    (ConcreteCategory.bijective_of_isIso (g.app (g ''ᵁ U))).2
  · rwa [Scheme.Hom.preimage_image_eq]
  · rwa [Scheme.Hom.preimage_image_eq]

/-- **Analyticity descends along immersions.** A family of points of a locally closed subscheme
is analytic at `w` if its image in the ambient scheme is. The immersion is a closed immersion
into an open subscheme, along both of which analyticity descends. -/
theorem of_map_of_isImmersion (g : X ⟶ Y) (hg : g ≫ fY = f) [IsImmersion g]
    (hφ : IsAnalyticFamilyAt (fun z ↦ SchemePointTopology.map g hg (φ z)) w) :
    IsAnalyticFamilyAt φ w := by
  have hc : g.liftCoborder ≫ g.coborderRange.ι ≫ fY = f := by
    rw [g.liftCoborder_ι_assoc, hg]
  refine of_map_of_isClosedImmersion g.liftCoborder hc
    (of_map_of_isOpenImmersion g.coborderRange.ι (fY := fY) rfl ?_)
  convert hφ using 2 with z
  exact Subtype.ext (by rw [map_val, map_val, map_val, Category.assoc, g.liftCoborder_ι])

end IsAnalyticFamilyAt

/-- **Analytic families of points of a locally closed subscheme.** For an immersion `g : X ⟶ Y`
over the base, a family of points of `X` is analytic at `w` exactly when its image in `Y` is. -/
@[simp]
theorem isAnalyticFamilyAt_map_iff (g : X ⟶ Y) (hg : g ≫ fY = f) [IsImmersion g] :
    IsAnalyticFamilyAt (fun z ↦ map g hg (φ z)) w ↔ IsAnalyticFamilyAt φ w :=
  ⟨IsAnalyticFamilyAt.of_map_of_isImmersion g hg, fun h ↦ h.map g hg⟩

end TauCeti.SchemePointTopology
