/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
public import TauCeti.Topology.Algebra.PointTopology.Scheme.FiberProduct
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.FiberProduct

/-!
# Points of a base change

Let `K` be a `k`-algebra, `Y` a scheme over `Spec k`, and `P` the base change of `Y` to `Spec K`:
a fibre product of `Y ⟶ Spec k ⟵ Spec K`, given as an `IsPullback` square with projection
`q : P ⟶ Y`. For a `K`-algebra `R`, the `R`-points of `P` over `Spec K` are the `R`-points of `Y`
over `Spec k`: a point of `P` gives one of `Y` by composition with `q`, and a point of `Y` together
with the structure morphism `Spec R ⟶ Spec K` gives one of `P`
(`TauCeti.SchemePointTopology.pointsBaseChangeEquiv`). For instance the complex points of a scheme
`Y` over `ℤ`, the morphisms `Spec ℂ ⟶ Y`, are the complex points of the complex scheme
`Spec ℂ × Y`.

Over a local topological ring `R` with open units and continuous inversion on the units, this
bijection is a homeomorphism (`TauCeti.SchemePointTopology.pointsBaseChangeHomeomorph`). The
input is that the `R`-points of a scheme over `Spec K` form a subspace of its `R`-points over
`Spec k` (`TauCeti.SchemePointTopology.isEmbedding_restrictBase`): near a point, both topologies
are induced by the values of the regular functions on an affine open neighbourhood
(`TauCeti.SchemePointTopology.nhds_eq_comap_sectionValue`). Over `Spec k`, the points of `P` are
the pairs of points of `Y` and of `Spec K`
(`TauCeti.SchemePointTopology.pointsProdHomeomorphOfIsPullback`), and those over `Spec K` are the
pairs whose second entry is the structure morphism.

A regular function `s` on `Y` takes at the image of a point `x` of `P` the value of its pull-back
`q^* s` at `x` (`TauCeti.SchemePointTopology.sectionValue_pointsBaseChangeEquiv`), so the bijection
sends analytic families of points of `P` to analytic families of points of `Y`
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.pointsBaseChangeEquiv`). Conversely, a family of
points of a fibre product of schemes `X₁` and `X₂` over a scheme `B` is analytic as soon as its
projections to `X₁` and `X₂` are
(`TauCeti.SchemePointTopology.isAnalyticFamilyAt_iff_of_isPullback`). Over `Spec k`, the base
change `P` is such a fibre product of `Y` and `Spec K`, and the projection of a family of points
of `P` to `Spec K` is constant. So a family of points of `P` is analytic exactly when the
corresponding family of points of `Y` is
(`TauCeti.SchemePointTopology.isAnalyticFamilyAt_pointsBaseChangeEquiv_iff`).

## Main definitions

* `TauCeti.SchemePointTopology.restrictBase`: an `R`-point over `Spec K` as an `R`-point over
  `Spec k`.
* `TauCeti.SchemePointTopology.pointsBaseChangeEquiv`: the `R`-points of the base change `P` of `Y`
  to `Spec K` are the `R`-points of `Y`.
* `TauCeti.SchemePointTopology.pointsBaseChangeHomeomorph`: the same bijection, as a homeomorphism.

## Main results

* `TauCeti.SchemePointTopology.isEmbedding_restrictBase`: the points over `Spec K` form a subspace
  of the points over `Spec k`.
* `TauCeti.SchemePointTopology.sectionValue_pointsBaseChangeEquiv`: the values of regular functions
  at corresponding points.
* `TauCeti.SchemePointTopology.isAnalyticFamilyAt_pointsBaseChangeEquiv_iff`: a family of points
  of `P` is analytic exactly when the corresponding family of points of `Y` is.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter

universe u

namespace TauCeti.SchemePointTopology

section RestrictBase

variable {k K R : Type u} [CommRing k] [CommRing K] [CommRing R] [Algebra k K] [Algebra k R]
  [Algebra K R] [IsScalarTower k K R] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- An `R`-point of a scheme over `Spec K` is an `R`-point over `Spec k`, for the structure
morphism followed by `Spec K ⟶ Spec k`. -/
def restrictBase (x : Points (R := R) f) : Points (R := R) (f ≫ Spec.algebraMap k K) :=
  ⟨x.val, by rw [← Category.assoc, x.property, Spec.algebraMap_comp_algebraMap]⟩

/-- An `R`-point over `Spec K`, seen over `Spec k`, has the same underlying morphism. -/
@[simp]
theorem restrictBase_val (x : Points (R := R) f) :
    (restrictBase (k := k) f x).val = x.val :=
  (rfl)

/-- Seeing points over `Spec K` as points over `Spec k` is injective. -/
theorem restrictBase_injective : Function.Injective (restrictBase (k := k) (R := R) f) :=
  fun x y h ↦ Subtype.ext <| by
    rw [← restrictBase_val (k := k) f x, ← restrictBase_val (k := k) f y, h]

variable [TopologicalSpace R] [ContinuousMul R] [IsLocalRing R] [IsOpenUnits R]

/-- **Points over a smaller base.** The `R`-points of a scheme over `Spec K` carry the subspace
topology of its `R`-points over `Spec k`: near a point, both topologies are induced by the values
of the regular functions on an affine open neighbourhood. -/
theorem isEmbedding_restrictBase : IsEmbedding (restrictBase (k := k) (R := R) f) := by
  refine ⟨isInducing_iff_nhds.mpr fun x ↦ ?_, restrictBase_injective f⟩
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x.val (closedPoint R))
    (U := ⊤) trivial
  rw [nhds_eq_comap_sectionValue hU hx,
    nhds_eq_comap_sectionValue (x := restrictBase (k := k) f x) hU hx, comap_comap]
  simp only [Function.comp_def, restrictBase_val]

end RestrictBase

section BaseChange

variable {k K R : Type u} [CommRing k] [CommRing K] [CommRing R] [Algebra k K] [Algebra k R]
  [Algebra K R] [IsScalarTower k K R] {Y P : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
  {π : P ⟶ Spec (.of K)} {q : P ⟶ Y} (hP : IsPullback q π g (Spec.algebraMap k K))

/-- **Points of a base change.** If `P` is the base change to `Spec K` of a scheme `Y` over
`Spec k`, with projection `q : P ⟶ Y`, then the `R`-points of `P` over `Spec K` are the `R`-points
of `Y` over `Spec k`, through composition with `q`, for every `K`-algebra `R`. The inverse pairs a
point of `Y` with the structure morphism `Spec R ⟶ Spec K`. -/
noncomputable def pointsBaseChangeEquiv : Points (R := R) π ≃ Points (R := R) g where
  toFun x := ⟨x.val ≫ q, by
    rw [Category.assoc, hP.w, ← Category.assoc, x.property, Spec.algebraMap_comp_algebraMap]⟩
  invFun y := ⟨hP.lift y.val (Spec.algebraMap K R) (by
    rw [y.property, Spec.algebraMap_comp_algebraMap]), hP.lift_snd _ _ _⟩
  left_inv x := Subtype.ext (hP.hom_ext (hP.lift_fst _ _ _) (by rw [hP.lift_snd, x.property]))
  right_inv y := Subtype.ext (hP.lift_fst _ _ _)

/-- The point of `Y` of a point of the base change is its composite with the projection. -/
@[simp]
theorem pointsBaseChangeEquiv_apply_val (x : Points (R := R) π) :
    (pointsBaseChangeEquiv hP x).val = x.val ≫ q :=
  (rfl)

/-- The point of the base change of a point `y` of `Y` is the morphism into the fibre product
given by `y` and the structure morphism `Spec R ⟶ Spec K`. -/
@[simp]
theorem pointsBaseChangeEquiv_symm_apply_val (y : Points (R := R) g) :
    ((pointsBaseChangeEquiv hP).symm y).val = hP.lift y.val (Spec.algebraMap K R) (by
      rw [y.property, Spec.algebraMap_comp_algebraMap]) :=
  (rfl)

/-- The point of the base change of a point `y` of `Y`, composed with the projection `q : P ⟶ Y`,
is `y`. -/
theorem pointsBaseChangeEquiv_symm_apply_val_comp (y : Points (R := R) g) :
    ((pointsBaseChangeEquiv hP).symm y).val ≫ q = y.val :=
  hP.lift_fst _ _ _

/-- A regular function `s` on an open `U` of `Y` takes at the point of `Y` of a point `x` of the
base change the value of its pull-back to `q ⁻¹ U` at `x`. -/
theorem sectionValue_pointsBaseChangeEquiv (x : Points (R := R) π) {U : Y.Opens} (s : Γ(Y, U)) :
    (pointsBaseChangeEquiv hP x).val.sectionValue s = x.val.sectionValue (q.app U s) := by
  rw [pointsBaseChangeEquiv_apply_val, Scheme.Hom.sectionValue_comp]

variable [TopologicalSpace R] [IsLocalRing R] [IsOpenUnits R]

/-- Over a local ring with a topology having continuous multiplication, open units and continuous
inversion on the units, composition with the projection `P ⟶ Y` is continuous on points: over
`Spec k`, it is the action of the projection. -/
@[continuity, fun_prop]
theorem continuous_pointsBaseChangeEquiv [ContinuousMul R] :
    Continuous (pointsBaseChangeEquiv (R := R) hP) := by
  have h : ⇑(pointsBaseChangeEquiv (R := R) hP) = map q hP.w ∘ restrictBase (k := k) π := by
    funext x
    exact Subtype.ext (by rw [Function.comp_apply, map_val, restrictBase_val,
      pointsBaseChangeEquiv_apply_val])
  rw [h]
  exact (continuous_map q hP.w).comp (isEmbedding_restrictBase π).continuous

variable [IsTopologicalRing R]

/-- Over a local topological ring with open units and continuous inversion on the units, the
inverse base change bijection is continuous: over `Spec k`, it pairs a point of `Y` with the point
`Spec R ⟶ Spec K`, which is continuous by the description of the points of a product. -/
@[continuity, fun_prop]
theorem continuous_pointsBaseChangeEquiv_symm :
    Continuous (pointsBaseChangeEquiv (R := R) hP).symm := by
  have h : restrictBase (k := k) π ∘ (pointsBaseChangeEquiv (R := R) hP).symm =
      (pointsProdHomeomorphOfIsPullback hP hP.w).symm ∘
        fun y ↦ (y, ⟨Spec.algebraMap K R, Spec.algebraMap_comp_algebraMap k K R⟩) := by
    funext y
    exact Subtype.ext (by rw [Function.comp_apply, restrictBase_val,
      pointsBaseChangeEquiv_symm_apply_val, Function.comp_apply,
      coe_pointsProdHomeomorphOfIsPullback_symm, pointsProdEquivOfIsPullback_symm_apply_val])
  refine (isEmbedding_restrictBase (k := k) π).continuous_iff.mpr ?_
  rw [h]
  exact (pointsProdHomeomorphOfIsPullback hP hP.w).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

/-- Over a local topological ring with open units and continuous inversion on the units, the
`R`-points of the base change `P` of `Y` to `Spec K` are homeomorphic to the `R`-points of `Y`,
through composition with the projection `P ⟶ Y`. -/
noncomputable def pointsBaseChangeHomeomorph : Points (R := R) π ≃ₜ Points (R := R) g where
  toEquiv := pointsBaseChangeEquiv hP
  continuous_toFun := continuous_pointsBaseChangeEquiv hP
  continuous_invFun := continuous_pointsBaseChangeEquiv_symm hP

/-- The base change homeomorphism is the base change bijection. -/
@[simp]
theorem coe_pointsBaseChangeHomeomorph :
    ⇑(pointsBaseChangeHomeomorph (R := R) hP) = pointsBaseChangeEquiv hP :=
  (rfl)

/-- The inverse base change homeomorphism is the inverse base change bijection. -/
@[simp]
theorem coe_pointsBaseChangeHomeomorph_symm :
    ⇑(pointsBaseChangeHomeomorph (R := R) hP).symm = (pointsBaseChangeEquiv hP).symm :=
  (rfl)

end BaseChange

section Analytic

variable {k K 𝕜 : Type u} [CommRing k] [CommRing K] [NontriviallyNormedField 𝕜] [Algebra k K]
  [Algebra k 𝕜] [Algebra K 𝕜] [IsScalarTower k K 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {w : E}

/-- A family of `𝕜`-points of a scheme over `Spec K` is analytic exactly when it is analytic as a
family of points over `Spec k`: both conditions are about the values of the same regular
functions. -/
@[simp]
theorem isAnalyticFamilyAt_restrictBase_iff {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}
    {φ : E → Points (R := 𝕜) f} :
    IsAnalyticFamilyAt (fun z ↦ restrictBase (k := k) f (φ z)) w ↔ IsAnalyticFamilyAt φ w := by
  simp only [isAnalyticFamilyAt_iff, restrictBase_val]

variable {Y P : Scheme.{u}} {g : Y ⟶ Spec (.of k)} {π : P ⟶ Spec (.of K)} {q : P ⟶ Y}
  (hP : IsPullback q π g (Spec.algebraMap k K)) {φ : E → Points (R := 𝕜) π}

/-- An analytic family of `𝕜`-points of the base change `P` of `Y` to `Spec K` gives an analytic
family of `𝕜`-points of `Y`: the regular functions on `Y` pull back to `P`. -/
theorem IsAnalyticFamilyAt.pointsBaseChangeEquiv (hφ : IsAnalyticFamilyAt φ w) :
    IsAnalyticFamilyAt (fun z ↦ pointsBaseChangeEquiv hP (φ z)) w := by
  refine isAnalyticFamilyAt_iff.mpr fun U hU s ↦ ?_
  rw [pointsBaseChangeEquiv_apply_val, Scheme.Hom.comp_apply (φ w).val q (closedPoint 𝕜)] at hU
  simpa only [sectionValue_pointsBaseChangeEquiv] using
    isAnalyticFamilyAt_iff.mp hφ (q ⁻¹ᵁ U) ((Scheme.Hom.mem_preimage q).mpr hU) (q.app U s)

/-- **Analytic families of points of a base change.** A family `φ` of `𝕜`-points of the base change
`P` of `Y` to `Spec K` is analytic at `w` exactly when the family of `𝕜`-points of `Y` given by its
composite with the projection `q : P ⟶ Y` is. So analyticity of a family of points of `P` can be
tested on `Y`. -/
@[simp]
theorem isAnalyticFamilyAt_pointsBaseChangeEquiv_iff :
    IsAnalyticFamilyAt (fun z ↦ pointsBaseChangeEquiv hP (φ z)) w ↔
      IsAnalyticFamilyAt φ w := by
  -- over `Spec k`, `P` is a fibre product of `Y` and `Spec K`, and the projection of `φ` to
  -- `Spec K` is the constant point `Spec 𝕜 ⟶ Spec K`
  have hq : (fun z ↦ map q hP.w (restrictBase (k := k) π (φ z))) =
      fun z ↦ pointsBaseChangeEquiv hP (φ z) :=
    funext fun z ↦ Subtype.ext (by rw [map_val, restrictBase_val, pointsBaseChangeEquiv_apply_val])
  have hπ : (fun z ↦ map π rfl (restrictBase (k := k) π (φ z))) =
      fun _ ↦ ⟨Spec.algebraMap K 𝕜, Spec.algebraMap_comp_algebraMap k K 𝕜⟩ :=
    funext fun z ↦ Subtype.ext (by rw [map_val, restrictBase_val, (φ z).property])
  rw [← isAnalyticFamilyAt_restrictBase_iff (k := k) (φ := φ),
    isAnalyticFamilyAt_iff_of_isPullback hP hP.w rfl, hq, hπ,
    and_iff_left (isAnalyticFamilyAt_const _ _)]

/-- A family `ψ` of `𝕜`-points of `Y` gives an analytic family of `𝕜`-points of the base change `P`
exactly when it is analytic. -/
@[simp]
theorem isAnalyticFamilyAt_pointsBaseChangeEquiv_symm_iff {ψ : E → Points (R := 𝕜) g} :
    IsAnalyticFamilyAt (fun z ↦ (pointsBaseChangeEquiv hP).symm (ψ z)) w ↔
      IsAnalyticFamilyAt ψ w := by
  rw [← isAnalyticFamilyAt_pointsBaseChangeEquiv_iff hP]
  simp only [Equiv.apply_symm_apply]

end Analytic

end TauCeti.SchemePointTopology
