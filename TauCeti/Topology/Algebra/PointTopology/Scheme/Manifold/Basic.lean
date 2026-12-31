/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.FiberProduct
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The analytic manifold of points of a smooth scheme

Let `K` be a complete nontrivially normed field, such as `ℂ`, and `X` a scheme over `Spec K`,
smooth of relative dimension `n`. Its set `X(K)` of `K`-points, with the point topology, is an
analytic manifold modelled on `Kⁿ`. An *étale chart* is a homeomorphism from an open subset of
`X(K)` onto an open subset of `Kⁿ` given by the values of `n` étale coordinates on a Zariski open
subset of `X` (`TauCeti.SchemePointTopology.IsEtaleChart`). By the analytic inverse function theorem
étale charts exist around every point and their inverses are analytic families of points, so the
transition maps are analytic. The atlas consists of all étale charts, so it involves no choice.

For `K = ℂ` this is the complex manifold `X(ℂ)`: for a complete field `C^ω` means analytic, and
analytic maps between complex manifolds are the holomorphic ones. Neither separatedness nor
quasi-compactness of `X` is assumed.

A map from a manifold to `X(K)` is analytic if and only if it is an analytic family of points in
the charts of the source, that is, regular functions pull back to analytic functions. So regular
functions on `X` are analytic functions, morphisms of smooth schemes over `K` induce analytic maps,
and the points of a fibre product over `Spec K` are the product manifold.

## Main definitions

* `TauCeti.SchemePointTopology.IsEtaleChart`: a chart of `X(K)` given by étale coordinates.
* `TauCeti.SchemePointTopology.instChartedSpacePoints`: the atlas of étale charts on `X(K)`.
* `TauCeti.SchemePointTopology.pointsProdDiffeomorphOfIsPullback`: the points of a fibre product
  over `Spec K` are diffeomorphic to the product of the manifolds of points.

## Main results

* `TauCeti.SchemePointTopology.exists_isEtaleChart_of_isEtaleCoordinates`: étale coordinates give an
  étale chart around every `K`-point of their domain.
* `TauCeti.SchemePointTopology.IsEtaleChart.isAnalyticFamilyAt_symm`: the inverse of an étale chart
  is an analytic family of points.
* `TauCeti.SchemePointTopology.instIsManifoldPoints`: `X(K)` is an analytic manifold.
* `TauCeti.SchemePointTopology.contMDiffAt_iff_isAnalyticFamilyAt`,
  `TauCeti.SchemePointTopology.contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm`: analytic maps
  to `X(K)` are analytic families of points.
* `TauCeti.SchemePointTopology.contMDiff_map`: morphisms of smooth schemes are analytic on points.
* `AlgebraicGeometry.Scheme.Hom.contMDiff_pointsMap_restrictScalars`: they are also analytic for the
  underlying manifolds over a subfield of `K`.
* `TauCeti.SchemePointTopology.contMDiffAt_sectionValue`: regular functions are analytic.
* `TauCeti.SchemePointTopology.contMDiff_homEquivAlgHom_apply`: elements of `A` are analytic
  functions on the points of `Spec A`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Proposition 3.1(iii)–(iv), for the complex case.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter

open scoped ContDiff Manifold TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {K : Type u} [NontriviallyNormedField K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)} {n : ℕ}

/-! ### Étale charts -/

/-- A chart `e` on the `K`-points of `X` with values in `Kⁿ` is an **étale chart** if it is given by
étale coordinates: there are `n` étale coordinates `z i` on an open `U` of `X` such that the source
of `e` consists of points of `U` and `e p` is the tuple of values `z i (p)`. -/
def IsEtaleChart (e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)) : Prop :=
  ∃ (U : X.Opens) (z : Fin n → Γ(X, U)),
    f.IsEtaleCoordinates U (fun i : ULift.{u} (Fin n) ↦ z i.down) ∧
      ∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i)

/-- The defining property of an étale chart. -/
theorem isEtaleChart_iff {e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)} :
    IsEtaleChart e ↔ ∃ (U : X.Opens) (z : Fin n → Γ(X, U)),
      f.IsEtaleCoordinates U (fun i : ULift.{u} (Fin n) ↦ z i.down) ∧
        ∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i) :=
  Iff.rfl

/-- The restriction of an étale chart to an open subset is an étale chart. -/
theorem IsEtaleChart.restrOpen {e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)}
    (he : IsEtaleChart e) {s : Set (Points (R := K) f)} (hs : IsOpen s) :
    IsEtaleChart (e.restrOpen s hs) := by
  obtain ⟨U, z, hz, he⟩ := he
  exact ⟨U, z, hz, fun p hp ↦ he p (e.restrOpen_source s hs ▸ hp).1⟩

/-- An étale chart is analytic along every analytic family of points through its source. -/
theorem IsEtaleChart.analyticAt_comp {e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)}
    (he : IsEtaleChart e) {P : Type*} [NormedAddCommGroup P] [NormedSpace K P]
    {φ : P → Points (R := K) f} {w : P} (hφ : IsAnalyticFamilyAt φ w) (hw : φ w ∈ e.source) :
    AnalyticAt K (fun v ↦ e (φ v)) w := by
  obtain ⟨U, z, -, he⟩ := he
  exact hφ.analyticAt_comp_of_eqOn_sectionValue_pi e.open_source hw (he _ hw).1
    fun p hp ↦ funext (he p hp).2

variable [CompleteSpace K]

/-- **Étale coordinates give étale charts.** Let `X` be locally of finite presentation over
`Spec K`, `z i` étale coordinates on an open `U` of `X` and `x` a `K`-point in `U`. Then the values
of the `z i` are an étale chart on a neighbourhood of `x`, whose inverse is an analytic family of
points. -/
theorem exists_isEtaleChart_of_isEtaleCoordinates [LocallyOfFinitePresentation f] {U : X.Opens}
    {z : Fin n → Γ(X, U)} (hz : f.IsEtaleCoordinates U fun i : ULift.{u} (Fin n) ↦ z i.down)
    {x : Points (R := K) f} (hxU : x.val (closedPoint K) ∈ U) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K), IsEtaleChart e ∧ x ∈ e.source ∧
      (∀ p ∈ e.source, p.val (closedPoint K) ∈ U ∧ ∀ i, e p i = p.val.sectionValue (z i)) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  obtain ⟨e, hxe, he, han⟩ := exists_openPartialHomeomorph_of_isEtaleCoordinates hz hxU
  let L : (ULift.{u} (Fin n) → K) ≃L[K] (Fin n → K) :=
    (LinearEquiv.funCongrLeft K K Equiv.ulift.symm).toContinuousLinearEquiv
  have he' : ∀ p ∈ (e.transHomeomorph L.toHomeomorph).source, p.val (closedPoint K) ∈ U ∧
      ∀ i, e.transHomeomorph L.toHomeomorph p i = p.val.sectionValue (z i) :=
    fun p hp ↦ ⟨(he p hp).1, fun i ↦ (he p hp).2 ⟨i⟩⟩
  exact ⟨e.transHomeomorph L.toHomeomorph, ⟨U, z, hz, he'⟩, hxe, he', fun w hw ↦
    (han (L.symm w) hw).comp_analyticAt (L.symm.toContinuousLinearMap.analyticAt w)⟩

/-- **The inverse of an étale chart is an analytic family of points**, at every point of its
target. -/
theorem IsEtaleChart.isAnalyticFamilyAt_symm [LocallyOfFinitePresentation f]
    {e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)} (he : IsEtaleChart e)
    {w : Fin n → K} (hw : w ∈ e.target) : IsAnalyticFamilyAt e.symm w := by
  obtain ⟨U, z, hz, he⟩ := he
  have hp := e.map_target hw
  -- a chart `e₀` at `e.symm w` with the same coordinates, whose inverse is an analytic family
  obtain ⟨e₀, -, hp₀, he₀, han⟩ := exists_isEtaleChart_of_isEtaleCoordinates hz (he _ hp).1
  have heq (p) (h : p ∈ e.source) (h₀ : p ∈ e₀.source) : e₀ p = e p :=
    funext fun i ↦ ((he₀ p h₀).2 i).trans ((he p h).2 i).symm
  have hw₀ : e₀ (e.symm w) = w := (heq _ hp hp₀).trans (e.right_inv hw)
  refine IsAnalyticFamilyAt.congr (φ := e₀.symm) (hw₀ ▸ han _ (e₀.map_source hp₀)) ?_
  -- near `w` the two inverses agree
  filter_upwards [e.open_target.mem_nhds hw,
    (e.continuousAt_symm hw).preimage_mem_nhds (e₀.open_source.mem_nhds hp₀)] with v hv hv₀
  have hv' : e₀ (e.symm v) = v := (heq _ (e.map_target hv) hv₀).trans (e.right_inv hv)
  exact (congrArg e₀.symm hv').symm.trans (e₀.left_inv hv₀)

/-- On a scheme smooth of relative dimension `n` over `Spec K`, every `K`-point has an étale
chart. -/
theorem exists_isEtaleChart (n : ℕ) [SmoothOfRelativeDimension n f] (x : Points (R := K) f) :
    ∃ e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K), IsEtaleChart e ∧ x ∈ e.source := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨U, z, -, hxU, hz⟩ :=
    SmoothOfRelativeDimension.exists_isEtaleCoordinates f n (x.val (closedPoint K))
  obtain ⟨e, he, hx, -⟩ :=
    exists_isEtaleChart_of_isEtaleCoordinates (z := fun i ↦ z ⟨i⟩) hz hxU
  exact ⟨e, he, hx⟩

/-! ### The manifold structure -/

variable [SmoothOfRelativeDimension n f]

/-- **The atlas of étale charts.** The `K`-points of a scheme smooth of relative dimension `n` over
`Spec K` are a charted space modelled on `Kⁿ`, whose atlas consists of all étale charts. -/
noncomputable instance instChartedSpacePoints :
    ChartedSpace (Fin n → K) (Points (R := K) f) where
  atlas := {e | IsEtaleChart e}
  chartAt x := (exists_isEtaleChart n x).choose
  mem_chart_source x := (exists_isEtaleChart n x).choose_spec.2
  chart_mem_atlas x := (exists_isEtaleChart n x).choose_spec.1

/-- The atlas on the points of a smooth scheme consists of the étale charts. -/
@[simp]
theorem mem_atlas_points_iff {e : OpenPartialHomeomorph (Points (R := K) f) (Fin n → K)} :
    e ∈ atlas (Fin n → K) (Points (R := K) f) ↔ IsEtaleChart e :=
  Iff.rfl

/-- The preferred charts on the points of a smooth scheme are étale charts. -/
theorem isEtaleChart_chartAt (x : Points (R := K) f) : IsEtaleChart (chartAt (Fin n → K) x) :=
  mem_atlas_points_iff.1 (chart_mem_atlas _ x)

variable (n f) in
/-- **The points of a smooth scheme are an analytic manifold.** For `K = ℂ` they are a complex
manifold: the transition maps are holomorphic. -/
instance instIsManifoldPoints : IsManifold 𝓘(K, Fin n → K) ω (Points (R := K) f) :=
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  isManifold_of_analyticAt_comp (fun _ he _ _ hφ hw ↦ IsEtaleChart.analyticAt_comp he hφ hw)
    fun _ he _ hw ↦ IsEtaleChart.isAnalyticFamilyAt_symm he hw

/-! ### Analytic maps to the points -/

/-- **Analytic families of points are the analytic maps to the manifold of points**, for families
parametrised by a normed space. -/
theorem contMDiffAt_iff_isAnalyticFamilyAt {P : Type*} [NormedAddCommGroup P] [NormedSpace K P]
    {φ : P → Points (R := K) f} {w : P} :
    ContMDiffAt 𝓘(K, P) 𝓘(K, Fin n → K) ω φ w ↔ IsAnalyticFamilyAt φ w := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have hchart := isEtaleChart_chartAt (n := n) (φ w)
  have hw := mem_chart_source (Fin n → K) (φ w)
  rw [contMDiffAt_iff_target, contMDiffAt_iff_contDiffAt]
  refine ⟨fun ⟨hc, h⟩ ↦ ?_, fun h ↦ ⟨h.continuousAt, (hchart.analyticAt_comp h hw).contDiffAt⟩⟩
  -- near `w`, `φ` is its coordinate expression followed by the inverse of the chart
  refine IsAnalyticFamilyAt.congr (IsAnalyticFamilyAt.comp_analyticAt
    (φ := (chartAt (Fin n → K) (φ w)).symm)
    (hchart.isAnalyticFamilyAt_symm (OpenPartialHomeomorph.map_source _ hw)) h.analyticAt) ?_
  filter_upwards [hc.preimage_mem_nhds ((chartAt (Fin n → K) (φ w)).open_source.mem_nhds hw)]
    with v hv
  exact OpenPartialHomeomorph.left_inv _ hv

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace K E] [TopologicalSpace H]
  {I : ModelWithCorners K E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **Analytic maps to the manifold of points.** A map from a manifold without boundary to the
points of a smooth scheme is analytic at `x` if and only if, in the chart at `x`, it is an analytic
family of points: regular functions pull back to analytic functions. -/
theorem contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm {φ : M → Points (R := K) f} {x : M} :
    ContMDiffAt I 𝓘(K, Fin n → K) ω φ x ↔
      IsAnalyticFamilyAt (φ ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [contMDiffAt_iff_source, I.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_isAnalyticFamilyAt]

/-- An analytic map from a manifold to the points of a smooth scheme, followed by the map of points
of a morphism `g` over `Spec K` to a smooth scheme, is analytic. -/
theorem _root_.ContMDiffAt.schemePointsMap {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of K)}
    [SmoothOfRelativeDimension m fY] {φ : M → Points (R := K) f} {x : M}
    (hφ : ContMDiffAt I 𝓘(K, Fin n → K) ω φ x) (g : X ⟶ Y) (hg : g ≫ fY = f) :
    ContMDiffAt I 𝓘(K, Fin m → K) ω (fun y ↦ map g hg (φ y)) x :=
  contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.2
    ((contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 hφ).map g hg)

end Manifold

/-- **Morphisms of smooth schemes are analytic on points.** Over `ℂ` they are holomorphic. -/
theorem contMDiff_map {m : ℕ} {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of K)}
    [SmoothOfRelativeDimension m fY] (g : X ⟶ Y) (hg : g ≫ fY = f) :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ω (map (R := K) g hg) :=
  fun _ ↦ contMDiffAt_id.schemePointsMap g hg

/-- A morphism of smooth schemes over `K` is analytic on points also for the underlying manifolds
over a subfield `𝕜` of `K`. For `K = ℂ` and `𝕜 = ℝ` it is real analytic. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.contMDiff_pointsMap_restrictScalars {m n : ℕ}
    {X Y : Scheme.{u}} (g : X ⟶ Y) {fX : X ⟶ Spec (.of K)} {fY : Y ⟶ Spec (.of K)}
    (hg : g ≫ fY = fX) [SmoothOfRelativeDimension m fX] [SmoothOfRelativeDimension n fY]
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 K] :
    ContMDiff 𝓘(𝕜, Fin m → K) 𝓘(𝕜, Fin n → K) ω (map (R := K) g hg) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_map (n := m) (m := n) g hg).restrictScalars 𝕜

/-- **Regular functions are analytic on points.** The value of a regular function `s` on an open `U`
is an analytic function at every point of `U`. -/
theorem contMDiffAt_sectionValue {U : X.Opens} (s : Γ(X, U)) {x : Points (R := K) f}
    (hx : x.val (closedPoint K) ∈ U) :
    ContMDiffAt 𝓘(K, Fin n → K) 𝓘(K) ω (fun p ↦ p.val.sectionValue s) x := by
  have h := contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1
    (contMDiffAt_id (I := 𝓘(K, Fin n → K)) (n := ω) (x := x))
  rw [contMDiffAt_iff_source, ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  refine (isAnalyticFamilyAt_iff.1 h U ?_ s).contDiffAt
  rwa [Function.comp_apply, extChartAt_to_inv]

/-- **Elements of `A` are analytic functions on the points of `Spec A`.** -/
theorem contMDiff_homEquivAlgHom_apply {A : Type u} [CommRing A] [Algebra K A]
    [SmoothOfRelativeDimension n (Spec.algebraMap K A)] (a : A) :
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K) ω
      (fun y : Points (R := K) (Spec.algebraMap K A) ↦ Spec.homEquivAlgHom y a) := fun x ↦
  (contMDiffAt_sectionValue (U := ⊤) ((Scheme.ΓSpecIso (.of A)).inv a) (x := x)
    trivial).congr_of_eventuallyEq (.of_forall fun y ↦ by
      obtain ⟨p, rfl⟩ := Spec.homEquivAlgHom.symm.surjective y
      simp)

/-! ### Products -/

section Prod

variable {m d : ℕ} {Y Z : Scheme.{u}} {fY : Y ⟶ Spec (.of K)} {fZ : Z ⟶ Spec (.of K)}
  [SmoothOfRelativeDimension m fY] [SmoothOfRelativeDimension d fZ] {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}

variable (n m d) in
/-- **The points of a fibre product are the product manifold.** For a fibre product `Z` of smooth
schemes `X` and `Y` over `Spec K`, the two projections identify the manifold `Z(K)` with
`X(K) × Y(K)`. -/
noncomputable def pointsProdDiffeomorphOfIsPullback (hP : IsPullback p₁ p₂ f fY)
    (hp₁ : p₁ ≫ f = fZ) :
    Points (R := K) fZ ≃ₘ^ω⟮𝓘(K, Fin d → K), 𝓘(K, Fin n → K).prod 𝓘(K, Fin m → K)⟯
      Points (R := K) f × Points (R := K) fY where
  toEquiv := pointsProdEquivOfIsPullback hP hp₁
  contMDiff_toFun := by
    have h := (contMDiff_map (n := d) (m := n) (K := K) p₁ hp₁).prodMk
      (contMDiff_map (n := d) (m := m) p₂ (hP.w.symm.trans hp₁))
    exact h.congr fun x ↦ pointsProdEquivOfIsPullback_apply hP hp₁ x
  contMDiff_invFun x := contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.2 <|
    IsAnalyticFamilyAt.pair hP hp₁
      (contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 contMDiffAt_fst)
      (contMDiffAt_iff_isAnalyticFamilyAt_extChartAt_symm.1 contMDiffAt_snd)

/-- The identification of the points of a fibre product with the product manifold is given by the
bijection `pointsProdEquivOfIsPullback`. -/
@[simp]
theorem coe_pointsProdDiffeomorphOfIsPullback (hP : IsPullback p₁ p₂ f fY) (hp₁ : p₁ ≫ f = fZ) :
    ⇑(pointsProdDiffeomorphOfIsPullback (K := K) n m d hP hp₁) =
      pointsProdEquivOfIsPullback hP hp₁ :=
  (rfl)

/-- The inverse of the identification of the points of a fibre product with the product manifold is
given by the inverse of the bijection `pointsProdEquivOfIsPullback`. -/
@[simp]
theorem coe_pointsProdDiffeomorphOfIsPullback_symm (hP : IsPullback p₁ p₂ f fY)
    (hp₁ : p₁ ≫ f = fZ) :
    ⇑(pointsProdDiffeomorphOfIsPullback (K := K) n m d hP hp₁).symm =
      (pointsProdEquivOfIsPullback hP hp₁).symm :=
  (rfl)

end Prod

end TauCeti.SchemePointTopology
