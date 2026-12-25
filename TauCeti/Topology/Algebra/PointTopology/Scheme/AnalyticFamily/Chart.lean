/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.Topology.Algebra.PointTopology.Smooth.Chart

/-!
# Analytic charts on smooth schemes

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `X` a scheme over `Spec K`, with
its `K`-points in the point topology. A regular function `t` on an open `U` has *nonzero
differential* at a `K`-point `x` in `U` if some tangent vector at `x`, that is a point `y` with
values in the dual numbers `K[ε]` reducing to `x` modulo `ε`, has nonzero `ε`-part at `t`.

Let `z i` be regular functions on an open `U`, smooth of relative dimension the number of the
`z i`, whose differentials at `x` are linearly independent: every nontrivial linear combination of
the `z i` has nonzero differential at `x`. Then the `z i` are analytic coordinates at `x`: their
values form a chart of the `K`-points, a homeomorphism from an open neighbourhood of `x` onto an
open subset of `K` to the power the number of the `z i`, whose inverse is an analytic family of
points (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`). In particular every regular function near
`x` is analytic in the coordinates `z i`. Étale coordinates on `U`
(`AlgebraicGeometry.Scheme.Hom.IsEtaleCoordinates`), the functions defining a formally étale
morphism from `U` to affine space, have independent differentials at every point of `U`, by their
lifting property along `K[ε] → K`. So if `X` is locally of finite presentation over `Spec K`, the
étale coordinate map is a chart near every `K`-point of `U`. On a scheme smooth of relative
dimension `n` every point has `n` étale coordinates on an open neighbourhood, hence such a chart.

Let now `X` be smooth of relative dimension one. There a single function `t` with nonzero
differential at `x` gives a chart.

* The function `t` is an analytic coordinate at `x`: its values form a chart of the `K`-points, a
  homeomorphism from an open neighbourhood of `x` onto an open subset of `K`, whose inverse is an
  analytic family of points (`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`). In particular every
  regular function near `x` is analytic in the coordinate `t`.
* Every point has such a function, because smoothness gives a nonvanishing partial derivative.
  This holds in every positive relative dimension, and over every local ring `K`.

Over `ℂ` this says that the algebraic uniformizers are holomorphic coordinates on the complex
points of `X`. In every relative dimension, the sections on an affine open neighbourhood of `x` form
a standard smooth `K`-algebra, and the chart is the analytic implicit function theorem for its
submersive presentation
(`Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply_pi`).

Charts of this kind make the points an analytic manifold. For any atlas on the `𝕜`-points of a
scheme whose charts are values of regular functions and whose inverses are analytic families of
points, the transition maps are analytic: the value of a regular function along an analytic family
of points is analytic. For the same reason analytic families of points are the analytic maps into
the charted space, holomorphic over `ℂ`, and morphisms of schemes are analytic on points.

## Main results

* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue_pi`: regular functions with
  independent differentials at `x`, as many as the relative dimension, are analytic coordinates at
  `x`.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_of_isEtaleCoordinates`: on a scheme
  locally of finite presentation over `Spec K`, étale coordinates on `U` are analytic coordinates
  at every `K`-point of `U`.
* `TauCeti.SchemePointTopology.exists_isEtaleCoordinates_openPartialHomeomorph`: on a scheme smooth
  of relative dimension `n`, every point lies in the source of a chart given by `n` étale
  coordinates, whose inverse is an analytic family.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`: a regular function with
  nonzero differential at `x` is an analytic coordinate at `x`.
* `TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero`: on a scheme smooth of positive
  relative dimension over a local ring, every point has a regular function with nonzero
  differential there.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_isAnalyticFamilyAt`: every point lies
  in the source of a chart given by a regular function, whose inverse is an analytic family.
* `TauCeti.SchemePointTopology.isManifold_of_analyticAt_comp`: an atlas whose charts are analytic
  along analytic families, with analytic families as inverses, is analytic.
* `TauCeti.SchemePointTopology.isManifold_of_eq_sectionValue_pi_of_isAnalyticFamilyAt`,
  `TauCeti.SchemePointTopology.isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt`: an atlas of
  charts given by tuples of regular functions, or by single regular functions, with analytic
  families as inverses, is analytic.
* `TauCeti.SchemePointTopology.IsAnalyticFamilyAt.mdifferentiableAt`: for such charts, an analytic
  family of points is differentiable as a map into the charted space.
* `TauCeti.SchemePointTopology.contMDiffAt_iff_isAnalyticFamilyAt_of_analyticAt_comp`,
  `TauCeti.SchemePointTopology.contMDiff_map_of_analyticAt_comp`: for an atlas modelled on a normed
  space, whose charts are analytic along analytic families, with analytic families as inverses,
  analytic families of points are the analytic maps into the charted space, and morphisms of schemes
  are analytic on points.
* `TauCeti.SchemePointTopology.contMDiffAt_iff_isAnalyticFamilyAt_of_eq_sectionValue`: for
  charts given by regular functions, analytic families of points are the analytic maps into the
  charted space.
* `TauCeti.SchemePointTopology.contMDiff_map_of_eq_sectionValue`: for charts given by regular
  functions, morphisms of schemes are analytic on points.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TrivSqZeroExt

open scoped DualNumber TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

section IsLocalRing

variable {K : Type u} [CommRing K] [IsLocalRing K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- **Smoothness gives a nonvanishing differential.** On a scheme smooth of positive relative
dimension over `Spec K`, for a local ring `K`, every `K`-point `x` has a regular function `t` on an
open neighbourhood with nonzero differential at `x`: some point `y` with values in the dual numbers
`K[ε]`, reducing to `x` modulo `ε`, has nonzero `ε`-part at `t`. -/
theorem exists_sectionValue_snd_ne_zero {n : ℕ} [SmoothOfRelativeDimension n f] (hn : n ≠ 0)
    (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Γ(X, U)) (y : Points (R := K[ε]) f), x.val (closedPoint K) ∈ U ∧
      mapAlgHom (fstHom K K K) y = x ∧ (y.val.sectionValue t).snd ≠ 0 := by
  obtain ⟨W, hW, hxW, -, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension f n
      (U := ⊤) trivial
  let := f.sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension n K Γ(X, W) := hstd
  have hi : hW.fromSpec ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(X, W)) :=
    f.fromSpec_toSpec hW
  obtain ⟨a, rfl⟩ : x ∈ Set.range (chartPoint f (.of K Γ(X, W)) hW.fromSpec hi) := by
    rwa [mem_range_chartPoint_iff_closedPoint, hW.opensRange_fromSpec]
  obtain ⟨t, b, rfl, hbt⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_snd_ne_zero hn a
  refine ⟨W, t, chartPoint f (.of K Γ(X, W)) hW.fromSpec hi b, hxW,
    mapAlgHom_chartPoint f _ _ hi _ b, ?_⟩
  rwa [chartPoint_val, Scheme.Hom.sectionValue_specMap_comp_fromSpec]

end IsLocalRing

section Manifold

open scoped ContDiff Manifold

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of k)}

/-- **Charts analytic along analytic families form an analytic atlas.** Suppose every chart of an
atlas on the `𝕜`-points of `X`, modelled on a normed space `E`, is analytic along every analytic
family of points that passes through its source, and its inverse is an analytic family of points at
every point of its target. Then the transition maps are analytic, so the `𝕜`-points form an analytic
manifold. -/
theorem isManifold_of_analyticAt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [ChartedSpace E (Points (R := 𝕜) f)]
    (hs : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ (φ : E → Points (R := 𝕜) f) (w : E),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    (han : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w) :
    IsManifold 𝓘(𝕜, E) ω (Points (R := 𝕜) f) := by
  refine isManifold_of_contDiffOn 𝓘(𝕜, E) ω _ fun e e' he he' ↦ ?_
  simp only [mfld_simps]
  exact AnalyticOnNhd.contDiffOn (fun w hw ↦ hs e' he' e.symm w (han e he w hw.left) hw.right)
    (e.symm.trans e').open_source.uniqueDiffOn

section NormedSpace

variable {E E' P : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [ChartedSpace E (Points (R := 𝕜) f)]

-- Along an analytic family of points, the preferred chart at its value is analytic.
private theorem IsAnalyticFamilyAt.analyticAt_extChartAt_comp
    (hs : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ (φ : P → Points (R := 𝕜) f) (w : P),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    {φ : P → Points (R := 𝕜) f} {w : P} (hφ : IsAnalyticFamilyAt φ w) :
    AnalyticAt 𝕜 (extChartAt 𝓘(𝕜, E) (φ w) ∘ φ) w := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, Function.comp_def]
  exact hs _ (chart_mem_atlas E (φ w)) φ w hφ (mem_chart_source E (φ w))

/-- **Analytic families of points are analytic maps** into the `𝕜`-points of `X`, for an atlas
modelled on a complete normed space whose charts are analytic along every analytic family of points
that passes through their sources. -/
theorem IsAnalyticFamilyAt.contMDiffAt [CompleteSpace E]
    (hs : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ (φ : P → Points (R := 𝕜) f) (w : P),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    {φ : P → Points (R := 𝕜) f} {w : P} (hφ : IsAnalyticFamilyAt φ w) :
    ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ω φ w := by
  rw [contMDiffAt_iff_target, contMDiffAt_iff_contDiffAt]
  exact ⟨hφ.continuousAt, (hφ.analyticAt_extChartAt_comp hs).contDiffAt⟩

/-- **Analytic families of points are the analytic maps** into the `𝕜`-points of `X`, for an atlas
modelled on a complete normed space whose charts are analytic along every analytic family of points
that passes through their sources, and whose inverses are analytic families of points. -/
theorem contMDiffAt_iff_isAnalyticFamilyAt_of_analyticAt_comp [CompleteSpace E]
    (hs : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ (φ : P → Points (R := 𝕜) f) (w : P),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    (han : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w)
    {φ : P → Points (R := 𝕜) f} {w : P} :
    ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ω φ w ↔ IsAnalyticFamilyAt φ w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.contMDiffAt hs⟩
  rw [contMDiffAt_iff_target, contMDiffAt_iff_contDiffAt, extChartAt_coe, modelWithCornersSelf_coe,
    Function.id_comp] at h
  obtain ⟨hφ, h⟩ := h
  have hw := mem_chart_source E (φ w)
  -- near `w` the family is the inverse of the chart along an analytic function
  refine ((han _ (chart_mem_atlas E (φ w)) _ ((chartAt E (φ w)).map_source hw)).comp_analyticAt
    (g := chartAt E (φ w) ∘ φ) h.analyticAt).congr ?_
  filter_upwards [hφ ((chartAt E (φ w)).open_source.mem_nhds hw)] with z hz
  exact (chartAt E (φ w)).left_inv hz

/-- **Morphisms are analytic on points**, for atlases on the `𝕜`-points of `X` and `Y` modelled on
normed spaces, the second complete, whose charts are analytic along every analytic family of points
that passes through their sources, when the inverses of the charts on the points of `X` are analytic
families of points. -/
theorem contMDiff_map_of_analyticAt_comp [CompleteSpace E'] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
    [ChartedSpace E' (Points (R := 𝕜) g)]
    (hs : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ (φ : E → Points (R := 𝕜) f) (w : E),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    (han : ∀ e ∈ atlas E (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w)
    (hs' : ∀ e ∈ atlas E' (Points (R := 𝕜) g), ∀ (φ : E → Points (R := 𝕜) g) (w : E),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w)
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E') ω (map (R := 𝕜) φ hφ) := fun x ↦ by
  have : IsManifold 𝓘(𝕜, E) ω (Points (R := 𝕜) f) := isManifold_of_analyticAt_comp hs han
  have hx := mem_chart_source E x
  have hc := han _ (chart_mem_atlas E x) _ ((chartAt E x).map_source hx)
  -- near `x` the map is the image of the analytic inverse of a chart, after that chart
  have h := ((hc.map φ hφ).contMDiffAt hs').comp x
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with z hz
  simp only [Function.comp_apply, (chartAt E x).left_inv hz]

end NormedSpace

section Pi

variable {ι : Type*} [Fintype ι] [ChartedSpace (ι → 𝕜) (Points (R := 𝕜) f)]

/-- **Charts by tuples of regular functions with analytic inverses form an analytic atlas.** Suppose
every chart `e` of an atlas on the `𝕜`-points of `X`, modelled on `𝕜` to the power `ι`, is on its
source the tuple of values `z ↦ (s i (z))ᵢ` of regular functions `s i` on an open `U` containing the
underlying points of the source, and its inverse is an analytic family of points at every point of
its target. Then the transition maps are analytic, so the `𝕜`-points form an analytic manifold:
along the analytic inverse of one chart, the values of the regular functions giving another chart
are analytic. -/
theorem isManifold_of_eq_sectionValue_pi_of_isAnalyticFamilyAt
    (hs : ∀ e ∈ atlas (ι → 𝕜) (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : ι → Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ ∀ i, e z i = z.val.sectionValue (s i))
    (han : ∀ e ∈ atlas (ι → 𝕜) (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w) :
    IsManifold 𝓘(𝕜, ι → 𝕜) ω (Points (R := 𝕜) f) := by
  refine isManifold_of_analyticAt_comp (fun e he φ w hφ hw ↦ ?_) han
  obtain ⟨U, s, hes⟩ := hs e he
  exact hφ.analyticAt_comp_of_eqOn_sectionValue_pi e.open_source hw (hes _ hw).left
    fun p hp ↦ funext (hes p hp).right

end Pi

variable [ChartedSpace 𝕜 (Points (R := 𝕜) f)]

-- Along an analytic family of points, a chart given by a regular function is analytic.
private theorem analyticAt_comp_of_eq_sectionValue
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∀ (φ : E → Points (R := 𝕜) f) (w : E),
      IsAnalyticFamilyAt φ w → φ w ∈ e.source → AnalyticAt 𝕜 (fun z ↦ e (φ z)) w := by
  intro e he φ w hφ hw
  obtain ⟨U, s, hes⟩ := hs e he
  exact hφ.analyticAt_comp_of_eqOn_sectionValue e.open_source hw (hes _ hw).left
    fun p hp ↦ (hes p hp).right

/-- **Charts by regular functions with analytic inverses form an analytic atlas.** Suppose every
chart `e` of an atlas on the `𝕜`-points of `X` is, on its source, the value `z ↦ s(z)` of a regular
function `s` on an open `U` containing the underlying points of the source, and its inverse is an
analytic family of points at every point of its target. Then the transition maps are analytic, so
the `𝕜`-points form an analytic manifold: along the analytic inverse of one chart, the values of
the regular function giving another chart are analytic. -/
theorem isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    (han : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w) :
    IsManifold 𝓘(𝕜) ω (Points (R := 𝕜) f) :=
  isManifold_of_analyticAt_comp (analyticAt_comp_of_eq_sectionValue hs) han

/-- **Analytic families of points are differentiable maps.** For an atlas on the `𝕜`-points of `X`
whose charts are, on their sources, values of regular functions on opens containing the underlying
points of the sources, a family of points parametrised by a normed space and analytic at `w` is
differentiable at `w` as a map into the charted space; over `ℂ` it is holomorphic. -/
theorem IsAnalyticFamilyAt.mdifferentiableAt
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {φ : E → Points (R := 𝕜) f} {w : E}
    (hφ : IsAnalyticFamilyAt φ w) : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜) φ w := by
  rw [mdifferentiableAt_iff_target, mdifferentiableAt_iff_differentiableAt]
  exact ⟨hφ.continuousAt,
    (hφ.analyticAt_extChartAt_comp (analyticAt_comp_of_eq_sectionValue hs)).differentiableAt⟩

variable [CompleteSpace 𝕜]

/-- **Analytic families of points are the analytic maps** into the `𝕜`-points of `X`, for an atlas
whose charts are values of regular functions and whose inverses are analytic families of points. -/
theorem contMDiffAt_iff_isAnalyticFamilyAt_of_eq_sectionValue
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    (han : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {φ : E → Points (R := 𝕜) f} {w : E} :
    ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜) ω φ w ↔ IsAnalyticFamilyAt φ w :=
  contMDiffAt_iff_isAnalyticFamilyAt_of_analyticAt_comp (analyticAt_comp_of_eq_sectionValue hs) han

/-- **Morphisms are analytic on points**, for atlases on the `𝕜`-points of `X` and `Y` whose charts
are values of regular functions, when the inverses of the charts on the points of `X` are analytic
families of points. -/
theorem contMDiff_map_of_eq_sectionValue {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
    [ChartedSpace 𝕜 (Points (R := 𝕜) g)]
    (hs : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∃ (U : X.Opens) (s : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    (han : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) f), ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w)
    (hs' : ∀ e ∈ atlas 𝕜 (Points (R := 𝕜) g), ∃ (U : Y.Opens) (s : Γ(Y, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue s)
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    ContMDiff 𝓘(𝕜) 𝓘(𝕜) ω (map (R := 𝕜) φ hφ) :=
  contMDiff_map_of_analyticAt_comp (analyticAt_comp_of_eq_sectionValue hs) han
    (analyticAt_comp_of_eq_sectionValue hs') φ hφ

end Manifold

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)}

omit [CompleteSpace K] in
/-- A tangent vector at a point of an affine open chart, that is a point with values in the dual
numbers `K[ε]` reducing to it modulo `ε`, is a point of that chart: the spectrum of `K[ε]` is one
point. -/
private theorem exists_chartPoint_eq_of_mapAlgHom_fstHom_eq {A : CommAlgCat.{u} K}
    {i : Spec (.of A) ⟶ X} (hi : i ≫ f = Spec.algebraMap K A) [IsOpenImmersion i] {a : A →ₐ[K] K}
    {y : Points (R := K[ε]) f} (hy : mapAlgHom (fstHom K K K) y = chartPoint f A i hi a) :
    ∃ b : A →ₐ[K] K[ε], (fstHom K K K).comp b = a ∧ chartPoint f A i hi b = y := by
  have : Subsingleton (Spec (.of K[ε])) := Ring.KrullDimLE.subsingleton_primeSpectrum K[ε]
  obtain ⟨b, rfl⟩ : y ∈ Set.range (chartPoint f A i hi) := by
    have hmem := (mem_range_chartPoint_iff_closedPoint f A i hi _).mp ⟨a, rfl⟩
    rw [← hy, mapAlgHom_val, Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom
      (fstHom K K K).toRingHom)) y.val (closedPoint K)] at hmem
    rwa [mem_range_chartPoint_iff_closedPoint, Subsingleton.elim (closedPoint K[ε])
      (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom) (closedPoint K))]
  rw [mapAlgHom_chartPoint] at hy
  exact ⟨b, chartPoint_injective f A i hi hy, rfl⟩

/-- **Regular functions with independent differentials are analytic coordinates.** Let `z i` be
regular functions on an open `U` of `X` that is smooth over `Spec K` of relative dimension the
number of the `z i`, and `x` a `K`-point in `U` at which every nontrivial linear combination of the
`z i` has nonzero differential: some point `y` with values in the dual numbers `K[ε]`, reducing to
`x` modulo `ε`, has nonzero `ε`-part at it. Then `p ↦ (z i (p))ᵢ` is a chart at `x`, a homeomorphism
from an open neighbourhood of `x` in the points of `U` onto an open subset of `K` to the power `ι`,
and its inverse is an analytic family of points at every point of the target. -/
theorem exists_openPartialHomeomorph_sectionValue_pi {ι : Type*} [Fintype ι] {U : X.Opens}
    [SmoothOfRelativeDimension (Nat.card ι) (U.ι ≫ f)] {x : Points (R := K) f}
    (hxU : x.val (closedPoint K) ∈ U) {z : ι → Γ(X, U)}
    (hz : ∀ c : ι → K, c ≠ 0 → ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      ∑ i, c i * (y.val.sectionValue (z i)).snd ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) (ι → K), x ∈ e.source ∧
      (∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i)) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  -- an affine open `W` of `U` around `x` whose sections form a standard smooth `K`-algebra
  obtain ⟨W, hW, hxW, -, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isAffineOpen_isStandardSmoothOfRelativeDimension (U.ι ≫ f)
      (Nat.card ι) (U := ⊤) (x := ⟨x.val (closedPoint K), hxU⟩) trivial
  let := (U.ι ≫ f).sectionsAlgebra W
  have : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) K Γ(U, W) := hstd
  have hj : hW.fromSpec ≫ U.ι ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(U, W)) :=
    (U.ι ≫ f).fromSpec_toSpec hW
  have hi : (hW.fromSpec ≫ U.ι) ≫ f = Spec.algebraMap K (CommAlgCat.of K Γ(U, W)) := by
    rw [Category.assoc, hj]
  -- the values of `z i` at the points of `W` are those of its restriction `t i` to `W`
  have hWU : W ≤ U.ι ⁻¹ᵁ U := fun p _ ↦ p.property
  let t (i : ι) : Γ(U, W) := U.toScheme.presheaf.map (homOfLE hWU).op (U.ι.app U (z i))
  have hval {R : Type u} [CommRing R] [Algebra K R] (a : Γ(U, W) →ₐ[K] R) (i : ι) :
      (chartPoint f (.of K Γ(U, W)) (hW.fromSpec ≫ U.ι) hi a).val.sectionValue (z i) =
        a (t i) := by
    rw [← map_chartPoint U.ι rfl (.of K Γ(U, W)) hW.fromSpec hj, map_val,
      Scheme.Hom.sectionValue_comp, sectionValue_chartPoint (U.ι ≫ f) hW hWU hj]
  obtain ⟨a, rfl⟩ :
      x ∈ Set.range (chartPoint f (.of K Γ(U, W)) (hW.fromSpec ≫ U.ι) hi) := by
    rw [mem_range_chartPoint_iff_closedPoint, Scheme.Hom.opensRange_comp, hW.opensRange_fromSpec]
    exact ⟨_, hxW, rfl⟩
  obtain ⟨e, hae, he, han⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_openPartialHomeomorph_apply_pi (x := a)
      (t := t) fun c hc ↦ by
    obtain ⟨y, hy, hyc⟩ := hz c hc
    obtain ⟨b, hb, rfl⟩ := exists_chartPoint_eq_of_mapAlgHom_fstHom_eq hi hy
    exact ⟨b, hb, by simpa only [hval] using hyc⟩
  -- transport the chart of the affine points of `W` along the open embedding into `X(K)`
  have hc := isOpenEmbedding_chartPoint (R := K) f (.of K Γ(U, W)) (hW.fromSpec ≫ U.ι) hi
  refine ⟨e.liftOpenEmbedding hc, ?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source]
    exact Set.mem_image_of_mem _ hae
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_source] at hp
    obtain ⟨a, -, rfl⟩ := hp
    refine ⟨?_, fun i ↦ by rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, he, hval]⟩
    have h := (mem_range_chartPoint_iff_closedPoint f (.of K Γ(U, W)) _ hi _).mp ⟨a, rfl⟩
    rw [Scheme.Hom.opensRange_comp] at h
    obtain ⟨q, -, hq⟩ := h
    exact hq ▸ q.property
  · rw [OpenPartialHomeomorph.liftOpenEmbedding_target] at hw
    rw [OpenPartialHomeomorph.liftOpenEmbedding_symm, chartPoint_eq_map_comp_homEquivAlgHom_symm]
    exact (isAnalyticFamilyAt_homEquivAlgHom_symm_iff.mpr fun a ↦
      han.analyticAt_symm_apply hw a).map _ hi

/-- **Étale coordinates are analytic coordinates.** Let `X` be locally of finite presentation over
`Spec K`, `z i` étale coordinates on an open `U` of `X`, that is, the functions defining an étale
morphism from `U` to affine space, and `x` a `K`-point in `U`. Then `p ↦ (z i (p))ᵢ` is a chart at
`x`, a homeomorphism from an open neighbourhood of `x` in the points of `U` onto an open subset of
`K` to the power `ι`, and its inverse is an analytic family of points at every point of the
target: every regular function near `x` is analytic in the coordinates `z i`. -/
theorem exists_openPartialHomeomorph_of_isEtaleCoordinates [LocallyOfFinitePresentation f]
    {ι : Type u} [Fintype ι] {U : X.Opens} {z : ι → Γ(X, U)} (hz : f.IsEtaleCoordinates U z)
    {x : Points (R := K) f} (hxU : x.val (closedPoint K) ∈ U) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) (ι → K), x ∈ e.source ∧
      (∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i)) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  classical
  have := hz.smoothOfRelativeDimension
  refine exists_openPartialHomeomorph_sectionValue_pi hxU fun c hc ↦ ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  -- the point over `x` at which `z j` has `ε`-part `1` and the other coordinates have `ε`-part `0`
  obtain ⟨y, ⟨hyx, hyf, hyz⟩, -⟩ := hz.existsUnique_lift
    (CommRingCat.ofHom (fstHom K K K).toRingHom) fst_surjective
    (by rw [CommRingCat.hom_ofHom]; exact kerIdeal_sq K K) x.val (Spec.algebraMap K K[ε])
    (x.property.trans (Spec.map_algHom_comp_map_algebraMap (fstHom K K K)).symm)
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hxU)
    (fun i ↦ inl (x.val.sectionValue (z i)) + inr (Pi.single j 1 i)) fun i ↦ by simp
  refine ⟨⟨y, hyf⟩, Subtype.ext (by rw [mapAlgHom_val]; exact hyx), ?_⟩
  -- only the `j`-th summand survives, and it is `c j`
  have hsnd (i : ι) : (y.sectionValue (z i)).snd = (Pi.single j 1 : ι → K) i := by
    rw [hyz, snd_add, snd_inl, snd_inr, zero_add]
  rw [Fintype.sum_eq_single j fun i hi ↦ by rw [hsnd, Pi.single_eq_of_ne hi, mul_zero], hsnd,
    Pi.single_eq_same, mul_one]
  exact hj

/-- **Analytic charts of a smooth scheme.** On a scheme `X` smooth of relative dimension `n` over
`Spec K`, every `K`-point `x` lies in the source of a chart given by `n` étale coordinates `z i` on
an open neighbourhood `U` of the underlying point of `x`: a homeomorphism `p ↦ (z i (p))ᵢ` from an
open neighbourhood of `x` onto an open subset of `Kⁿ`, whose inverse is an analytic family of points
at every point of the target. -/
theorem exists_isEtaleCoordinates_openPartialHomeomorph (n : ℕ) [SmoothOfRelativeDimension n f]
    (x : Points (R := K) f) :
    ∃ (U : X.Opens) (z : ULift.{u} (Fin n) → Γ(X, U))
      (e : OpenPartialHomeomorph (Points (R := K) f) (ULift.{u} (Fin n) → K)),
      f.IsEtaleCoordinates U z ∧ x ∈ e.source ∧
      (∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i)) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨U, z, -, hxU, hz⟩ :=
    SmoothOfRelativeDimension.exists_isEtaleCoordinates f n (x.val (closedPoint K))
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_of_isEtaleCoordinates hz hxU
  exact ⟨U, z, e, hz, he⟩

variable [SmoothOfRelativeDimension 1 f]

/-- **An algebraic uniformizer is an analytic coordinate.** Let `X` be smooth of relative
dimension one over `Spec K`, and `t` a regular function on an open `U` with nonzero differential
at a `K`-point `x`: some point `y` with values in the dual numbers `K[ε]`, reducing to `x` modulo
`ε`, has nonzero `ε`-part at `t`. Then `z ↦ t(z)` is a chart at `x`, a homeomorphism from an open
neighbourhood of `x` onto an open subset of `K`, and its inverse is an analytic family of points at
every point of the target: every regular function is analytic in the coordinate `t`. The underlying
points of the source lie in `U`; for `x` this holds since at a point outside `U` the value of `t` is
`0`. -/
theorem exists_openPartialHomeomorph_sectionValue {x : Points (R := K) f} {U : X.Opens}
    {t : Γ(X, U)} (ht : ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      (y.val.sectionValue t).snd ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) K, x ∈ e.source ∧
      (∀ z ∈ e.source, z.val (closedPoint K) ∈ U ∧ e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨y, rfl, hyt⟩ := ht
  -- `y` factors through `U`, since the value of `t` at `y` is not the junk value `0`, so `x` does
  have hyU : y.val ⁻¹ᵁ U = ⊤ := by
    by_contra h
    rw [Scheme.Hom.sectionValue_of_preimage_ne_top _ h] at hyt
    exact hyt (snd_zero (R := K) (M := K))
  have hx : (mapAlgHom (fstHom K K K) y).val (closedPoint K) ∈ U := by
    rw [mapAlgHom_val, Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom
      (fstHom K K K).toRingHom)) y.val (closedPoint K), ← Scheme.Hom.mem_preimage, hyU]
    trivial
  have : SmoothOfRelativeDimension (Nat.card Unit) (U.ι ≫ f) := by
    rw [Nat.card_unique, ← zero_add 1]
    infer_instance
  obtain ⟨e, hxe, he, han⟩ := exists_openPartialHomeomorph_sectionValue_pi hx
    (z := fun _ : Unit ↦ t) fun c hc ↦ ⟨y, rfl, by
      rw [Fintype.sum_unique]
      exact mul_ne_zero (fun h ↦ hc (funext fun _ ↦ h)) hyt⟩
  let u := ContinuousLinearEquiv.funUnique Unit K K
  exact ⟨e.transHomeomorph u.toHomeomorph, hxe,
    fun p hp ↦ ⟨(he p hp).left, (he p hp).right ()⟩, fun w hw ↦
      (han (u.symm w) hw).comp_analyticAt ((u.symm : K →L[K] Unit → K).analyticAt w)⟩

/-- **Analytic charts on a smooth curve.** On a scheme smooth of relative dimension one over
`Spec K`, every `K`-point `x` lies in the source of a chart given by a regular function `t` on an
open `U` containing the underlying points of the source: a homeomorphism `z ↦ t(z)` from an open
neighbourhood of `x` onto an open subset of `K`, whose inverse is an analytic family of points at
every point of the target. -/
theorem exists_openPartialHomeomorph_isAnalyticFamilyAt (x : Points (R := K) f) :
    ∃ (U : X.Opens) (t : Γ(X, U)) (e : OpenPartialHomeomorph (Points (R := K) f) K),
      x ∈ e.source ∧
        (∀ z ∈ e.source, z.val (closedPoint K) ∈ U ∧ e z = z.val.sectionValue t) ∧
          ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨U, t, y, -, hy, hyt⟩ := exists_sectionValue_snd_ne_zero one_ne_zero x
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_sectionValue ⟨y, hy, hyt⟩
  exact ⟨U, t, e, he⟩

end TauCeti.SchemePointTopology
