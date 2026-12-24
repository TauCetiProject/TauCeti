/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SectionValue
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.HomogeneousCoordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Subscheme

/-!
# Analytic families of points from analytic homogeneous coordinates

Let `L` be an invertible sheaf on a scheme `X` over `k`, with global sections `s i` without common
zero whose projective map is an immersion, and `𝕜` a nontrivially normed field with a `k`-algebra
structure. A family `φ` of `𝕜`-points of `X` is analytic at `w` as soon as it has homogeneous
coordinates `v z` that depend analytically on `z`. This complements
`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`, by
which the ratios of the homogeneous coordinates of an analytic family are analytic. The values of
the functions on a chart at points with given coordinates are computed in
`TauCeti/AlgebraicGeometry/LineBundle/ProjectiveMap/SectionValue.lean`.

## Main results

* `TauCeti.SchemePointTopology.isAnalyticFamilyAt_of_isHomogeneousCoordinates`: a family of
  points with analytic homogeneous coordinates for an embedding into projective space is
  analytic.

## References

Adapted from `New.HasGermAt.of_isHomogeneousCoords` in
`src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing MvPolynomial TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.SchemePointTopology

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜]
  [Algebra k 𝕜] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace 𝕜 P] {φ : P → Points (R := 𝕜) f} {w : P}
  {L : TauCeti.AlgebraicGeometry.InvertibleSheaf X} {I : Type u} {s : I → Γ(L.obj, ⊤)}
  {v : P → I → 𝕜}

variable (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- **Analytic homogeneous coordinates give an analytic family.** Let `L` be an invertible sheaf
on `X` over `k` with global sections `s i` without common zero, whose projective map is an
immersion. A family `φ` of points of `X` with homogeneous coordinates `v z` that are analytic at
`w` is analytic at `w`. -/
theorem isAnalyticFamilyAt_of_isHomogeneousCoordinates
    [IsImmersion (L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs)]
    (hv : ∀ z, (φ z).val.IsHomogeneousCoordinates L.obj s fun i ↦
      (Scheme.ΓSpecIso (.of 𝕜)).inv (v z i))
    (hva : ∀ i, AnalyticAt 𝕜 (fun z ↦ v z i) w) : IsAnalyticFamilyAt φ w := by
  set g := L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs
  rw [← isAnalyticFamilyAt_map_iff g (L.projectiveMap_appTop_toSpecCoeff s hs f)]
  -- a chart `D₊(Xᵢ)` containing the image of `φ w`
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hs.ge (TopologicalSpace.Opens.mem_top ((φ w).val (closedPoint 𝕜))))
  have hwi : v w i ≠ 0 := ((hv w).preimage_nonvanishingLocus_eq_top_iff i).1
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hi)
  have hpre := L.projectiveMap_preimage_basicOpen s
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs i
  refine (isAnalyticFamilyAt_iff_of_isAffineOpen (Proj.isAffineOpen_basicOpen_X k i) ?_).2
    fun t ↦ ?_
  · rw [← hpre] at hi
    simp only [map_val]
    exact hi
  -- every function on the chart is a polynomial in the ratios `Xⱼ / Xᵢ`
  obtain ⟨a, rfl⟩ : ∃ a, Proj.awayToSection _ (MvPolynomial.X i) a = t := by
    simpa only [Proj.basicOpenIsoAway_hom] using (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway (homogeneousSubmodule I k) (MvPolynomial.X i)
        (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos).hom).2 t
  have ha : a ∈ (aeval (R := k) (TauCeti.MvPolynomial.awayXRatio i)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, TauCeti.MvPolynomial.adjoin_range_awayXRatio]
    trivial
  obtain ⟨p, rfl⟩ := ha
  refine (AnalyticAt.aeval_mvPolynomial (fun j ↦ (hva j).div (hva i) hwi) p).congr ?_
  filter_upwards [(hva i).continuousAt.eventually_ne hwi] with z hz
  simpa only [map_val, Pi.div_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    (sectionValue_projectiveMap_awayToSection_aeval hs (φ z).property (hv z) hz p).symm

end TauCeti.SchemePointTopology
