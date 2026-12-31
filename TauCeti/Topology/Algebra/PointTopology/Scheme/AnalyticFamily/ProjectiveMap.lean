/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Polynomial
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.SectionValue
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Subscheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Projective.Space

/-!
# Analytic families of points from analytic homogeneous coordinates

Let `L` be an invertible sheaf on a scheme `X` over `k`, with global sections `s i` without common
zero whose projective map is an immersion, and `𝕜` a nontrivially normed field with a `k`-algebra
structure. A family `φ` of `𝕜`-points of `X` is analytic at `w` as soon as it has, near `w`,
homogeneous coordinates `v z` that depend analytically on `z`. This complements
`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`, by
which the ratios of the homogeneous coordinates of an analytic family are analytic. The values of
the functions on a chart at points with given coordinates are computed in
`TauCeti/AlgebraicGeometry/LineBundle/ProjectiveMap/SectionValue.lean`.

For projective space `Proj (Sym (ι → 𝕜))` itself the criterion is stated with the points
`TauCeti.SchemePointTopology.projPoint v` given by coordinate vectors `v`.

## Main results

* `TauCeti.SchemePointTopology.isAnalyticFamilyAt_of_isHomogeneousCoordinates`: a family of
  points with analytic homogeneous coordinates for an embedding into projective space is
  analytic.
* `AnalyticAt.isAnalyticFamilyAt_of_eventually_eq_projPoint`: a family of points
  `projPoint (v z)` of projective space with `v` analytic is analytic.

## References

Adapted from `New.HasGermAt.of_isHomogeneousCoords` in
`src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing MvPolynomial TauCeti.AlgebraicGeometry
open Filter Topology

universe u v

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
immersion. A family `φ` of points of `X` with homogeneous coordinates `v z` for `z` near `w`, that
are analytic at `w`, is analytic at `w`. -/
theorem isAnalyticFamilyAt_of_isHomogeneousCoordinates
    [IsImmersion (L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs)]
    (hv : ∀ᶠ z in 𝓝 w, (φ z).val.IsHomogeneousCoordinates L.obj s fun i ↦
      (Scheme.ΓSpecIso (.of 𝕜)).inv (v z i))
    (hva : ∀ i, AnalyticAt 𝕜 (fun z ↦ v z i) w) : IsAnalyticFamilyAt φ w := by
  set g := L.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom hs
  rw [← isAnalyticFamilyAt_map_iff g (L.projectiveMap_appTop_toSpecCoeff s hs f)]
  -- a chart `D₊(Xᵢ)` containing the image of `φ w`
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hs.ge (TopologicalSpace.Opens.mem_top ((φ w).val (closedPoint 𝕜))))
  have hwi : v w i ≠ 0 := (hv.self_of_nhds.preimage_nonvanishingLocus_eq_top_iff i).1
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
  filter_upwards [hv, (hva i).continuousAt.eventually_ne hwi] with z hvz hz
  simpa only [map_val, Pi.div_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    (sectionValue_projectiveMap_awayToSection_aeval hs (φ z).property hvz hz p).symm

section ProjEval

variable {K : Type*} [NontriviallyNormedField K]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace K P] {w : P}

/-- A polynomial evaluated at coordinates depending analytically on a parameter is analytic in the
parameter. The coordinates and coefficients lie in a commutative normed algebra `R` over the field
`K` of the parameters, for instance `R = ℂ` and `K = ℝ`. -/
theorem _root_.AnalyticAt.projEval {R : Type*} [NormedCommRing R] [NormedAlgebra K R]
    {ι : Type*} [Fintype ι] {v : P → ι → R}
    (hv : AnalyticAt K v w) (s : _root_.SymmetricAlgebra R (ι → R)) :
    AnalyticAt K (fun z ↦ projEval (v z) s) w := by
  induction s using _root_.SymmetricAlgebra.induction with
  | algebraMap r => simpa only [AlgHom.commutes] using analyticAt_const
  | ι m =>
    simp only [projEval_ι]
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_pi_iff.1 hv i)
  | mul a b ha hb => simpa only [map_mul] using ha.fun_mul hb
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb

end ProjEval

section ProjPoint

open HomogeneousLocalization TauCeti.SymmetricAlgebra

variable {K : Type (max u v)} [NontriviallyNormedField K]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace K P] {w : P}

/-- **Points with analytic homogeneous coordinates.** A family of points of projective space which,
near `w`, has homogeneous coordinates `v z` depending analytically on `z` is analytic at `w`. -/
theorem _root_.AnalyticAt.isAnalyticFamilyAt_of_eventually_eq_projPoint
    {ι : Type v} [Fintype ι] {v : P → ι → K} {φ : P → Points (R := K) (projToSpec K (ι → K))}
    (hv : AnalyticAt K v w)
    (hφ : ∀ᶠ z in 𝓝 w, ∃ hz : v z ≠ 0, φ z = projPoint (v z) hz) : IsAnalyticFamilyAt φ w := by
  classical
  obtain ⟨k, hk : v w k ≠ 0⟩ := Function.ne_iff.mp hφ.self_of_nhds.1
  have hvk : AnalyticAt K (fun z ↦ v z k) w := analyticAt_pi_iff.1 hv k
  let A := Away (SymmetricAlgebra.homogeneousSubmodule K (ι → K)) (projCoord K k)
  -- the evaluation on the chart, extended by a constant to the parameters with `v z k = 0`
  let a (z : P) : A →ₐ[K] K :=
    if hz : v z k ≠ 0 then projChartEval (v z) (IsUnit.mk0 _ hz)
    else projChartEval (v w) (IsUnit.mk0 _ hk)
  have haz (z : P) (hz : v z k ≠ 0) : a z = projChartEval (v z) (IsUnit.mk0 _ hz) :=
    dite_eq_left hz
  have ha : IsAnalyticFamilyAt (f := Spec.algebraMap K A)
      (fun z ↦ Spec.homEquivAlgHom.symm (a z)) w := by
    refine isAnalyticFamilyAt_homEquivAlgHom_symm_iff.2 fun t ↦ ?_
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective _ (projCoord_mem k) t
    refine ((hv.projEval b).div (hvk.pow n) (pow_ne_zero n hk)).congr ?_
    filter_upwards [hvk.continuousAt.eventually_ne hk] with z hz
    rw [Pi.div_apply, Pi.pow_apply, haz z hz, div_eq_mul_inv, ← Ring.inverse_eq_inv]
    exact (projChartEval_awayMk (v z) (IsUnit.mk0 _ hz) hb).symm
  refine (ha.map _ (awayι_projCoord_projToSpec.{u, v} k)).congr ?_
  filter_upwards [hφ, hvk.continuousAt.eventually_ne hk] with z ⟨hz, h⟩ hzk
  rw [h, projPoint_eq_chartPoint.{u, v} hzk, chartPoint_eq_map_comp_homEquivAlgHom_symm,
    Function.comp_apply, haz z hzk]

end ProjPoint

end TauCeti.SchemePointTopology
