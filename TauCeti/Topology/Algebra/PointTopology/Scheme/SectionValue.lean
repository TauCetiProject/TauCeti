/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts

/-!
# The point topology and the values of regular functions

Let `X` be a scheme over `k` and `R` a local topological `k`-algebra with continuous
multiplication and `IsOpenUnits R` (the units are open and inversion is continuous on them), for
instance `ℂ` or a local field, so that the `R`-points `X(R)` carry the point topology
(`TauCeti.SchemePointTopology.topology`) and the affine charts are open embeddings. A regular
function `s` on an open `U` of `X` has a value `s(x)` in `R` at each point `x` of `X(R)` that lies
in `U`;
`AlgebraicGeometry.Scheme.Hom.sectionValue` extends it by `0` to the points outside `U`, and the
results below use this convention.

This file shows that near a point `x` of an affine open `U`, the point topology is the topology of
convergence of the values of the regular functions on `U`: a filter converges to `x` exactly when
the values of every regular function on `U` converge to its value at `x`. Consequently, for every
regular function `s` on an open `U`, the map `x ↦ s(x)` is continuous on the points of `U`, which
form an open set (`TauCeti.SchemePointTopology.isOpen_setOf_apply_closedPoint_mem`).

## Main results

* `TauCeti.SchemePointTopology.nhds_eq_comap_sectionValue`: the neighbourhood filter of a point of
  an affine open `U` is induced by the values of the regular functions on `U`.
* `TauCeti.SchemePointTopology.tendsto_nhds_iff_of_isAffineOpen`,
  `TauCeti.SchemePointTopology.continuousAt_iff_of_isAffineOpen`: convergence to a point of an
  affine open `U`, and continuity at a parameter with value in `U`, are tested on the values of the
  regular functions on `U`.
* `TauCeti.SchemePointTopology.continuousOn_sectionValue`: the value of a regular function on `U`
  is continuous on the points of `U`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Prop. 3.1 and its
  proof, pp. 3–4, for the topology on the points of a scheme.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter

open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] [TopologicalSpace R]
  [ContinuousMul R] [IsLocalRing R] [IsOpenUnits R] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {U : X.Opens}

/-- **The point topology near a point of an affine open.** For a point `x` of an affine open `U`,
the neighbourhood filter of `x` in the point topology is induced by the values of the regular
functions on `U`: by the map `y ↦ (s(y))_s` to the product of copies of `R` indexed by the regular
functions `s` on `U`. The values at points outside `U` are `0` by the convention of
`AlgebraicGeometry.Scheme.Hom.sectionValue`; through the function `1`, this is what forces a
filter converging in the induced topology to end up in `U`. -/
theorem nhds_eq_comap_sectionValue (hU : IsAffineOpen U) {x : Points (R := R) f}
    (hx : x.val (closedPoint R) ∈ U) :
    𝓝 x = comap (fun (y : Points (R := R) f) (s : Γ(X, U)) ↦ y.val.sectionValue s)
      (𝓝 fun s ↦ x.val.sectionValue s) := by
  -- The affine chart of `U`, as a chart over `k`.
  let := f.sectionsAlgebra U
  have hbase : hU.fromSpec ≫ f = Spec.algebraMap k Γ(X, U) := f.fromSpec_toSpec hU
  let c := chartPoint (R := R) f (CommAlgCat.of k Γ(X, U)) hU.fromSpec hbase
  have hc : IsOpenEmbedding c := isOpenEmbedding_chartPoint f _ _ hbase
  have hrange (y : Points (R := R) f) : y ∈ Set.range c ↔ y.val (closedPoint R) ∈ U := by
    rw [mem_range_chartPoint_iff_closedPoint, hU.opensRange_fromSpec]
  -- In the chart, the values of the regular functions are the coordinates.
  have hval : (fun (y : Points (R := R) f) (s : Γ(X, U)) ↦ y.val.sectionValue s) ∘ c =
      fun a : Γ(X, U) →ₐ[k] R ↦ (a : Γ(X, U) → R) := by
    funext a s
    simp only [Function.comp_apply, c, chartPoint_val]
    rw [Scheme.Hom.sectionValue_specMap_comp_fromSpec]
    simp
  obtain ⟨a, rfl⟩ := (hrange x).2 hx
  have ha : (fun s : Γ(X, U) ↦ (c a).val.sectionValue s) = ⇑a := congrFun hval a
  -- A point at which the value of `1` is a unit is a point of `U`.
  have hmem : Set.range c ∈ comap (fun (y : Points (R := R) f) (s : Γ(X, U)) ↦
      y.val.sectionValue s) (𝓝 ⇑a) := by
    refine mem_comap.2 ⟨(fun v : Γ(X, U) → R ↦ v 1) ⁻¹' Set.range (Units.val : Rˣ → R), ?_,
      fun y hy ↦ (hrange y).2 <|
        Scheme.Hom.apply_closedPoint_mem_of_sectionValue_ne_zero _ (IsUnit.ne_zero hy)⟩
    exact ((IsOpenUnits.isOpenEmbedding_unitsVal (M := R)).isOpen_range.preimage
      (continuous_apply 1)).mem_nhds ⟨1, by simp⟩
  -- `𝓝 (c a)` is the image under `c` of the filter induced from the product through `c`.
  have hnhds : 𝓝 (c a) = Filter.map c ((comap (fun (y : Points (R := R) f) (s : Γ(X, U)) ↦
      y.val.sectionValue s) (𝓝 ⇑a)).comap c) := by
    rw [← hc.map_nhds_eq, PointTopology.isEmbedding_coeFn.isInducing.nhds_eq_comap, ← hval,
      comap_comap]
  rw [ha, hnhds]
  exact map_comap_of_mem hmem

/-- Convergence to a point of an affine open `U`, for the point topology, is convergence of the
values of every regular function on `U`. The values at points outside `U` are `0` by the
convention of `AlgebraicGeometry.Scheme.Hom.sectionValue`; through the function `1`, this is what
forces a convergent family to end up in `U`. -/
theorem tendsto_nhds_iff_of_isAffineOpen (hU : IsAffineOpen U) {x : Points (R := R) f}
    (hx : x.val (closedPoint R) ∈ U) {α : Type*} {l : Filter α} {φ : α → Points (R := R) f} :
    Tendsto φ l (𝓝 x) ↔ ∀ s : Γ(X, U),
      Tendsto (fun a ↦ (φ a).val.sectionValue s) l (𝓝 (x.val.sectionValue s)) := by
  rw [nhds_eq_comap_sectionValue hU hx, tendsto_comap_iff, tendsto_pi_nhds, Function.comp_def]

/-- A map to the points of a scheme, with a value in an affine open `U` at `a`, is continuous at
`a` exactly when the values of every regular function on `U` along the map are continuous at
`a`. The values are those of `AlgebraicGeometry.Scheme.Hom.sectionValue`, which is `0` at the
parameters where the map leaves `U`, so no hypothesis that the map stays in `U` near `a` is
needed. -/
theorem continuousAt_iff_of_isAffineOpen (hU : IsAffineOpen U) {T : Type*} [TopologicalSpace T]
    {φ : T → Points (R := R) f} {a : T} (ha : (φ a).val (closedPoint R) ∈ U) :
    ContinuousAt φ a ↔ ∀ s : Γ(X, U), ContinuousAt (fun t ↦ (φ t).val.sectionValue s) a :=
  tendsto_nhds_iff_of_isAffineOpen hU ha

/-- The value of a regular function on an open `U` is continuous at every point of `U`, for the
point topology. -/
theorem continuousAt_sectionValue (s : Γ(X, U)) {x : Points (R := R) f}
    (hx : x.val (closedPoint R) ∈ U) :
    ContinuousAt (fun y : Points (R := R) f ↦ y.val.sectionValue s) x := by
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := x.val (closedPoint R))
    (U := U) hx
  have hWU' : W ≤ U := hWU
  have hres (y : Points (R := R) f) (hy : y.val (closedPoint R) ∈ W) :
      y.val.sectionValue (X.presheaf.map (homOfLE hWU').op s) = y.val.sectionValue s :=
    Scheme.Hom.sectionValue_res _ _ (Scheme.preimage_eq_top_of_closedPoint_mem _ hy) s
  have h : ContinuousAt (fun y : Points (R := R) f ↦
      y.val.sectionValue (X.presheaf.map (homOfLE hWU').op s)) x :=
    (tendsto_nhds_iff_of_isAffineOpen hW hxW).1 tendsto_id _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_apply_closedPoint_mem f
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range W).mem_nhds hxW] with y hy
    using (hres y hy).symm

/-- The value of a regular function on an open `U` is continuous on the points of `U`, for the
point topology. -/
theorem continuousOn_sectionValue (s : Γ(X, U)) :
    ContinuousOn (fun y : Points (R := R) f ↦ y.val.sectionValue s)
      {y | y.val (closedPoint R) ∈ U} :=
  fun _ hx ↦ (continuousAt_sectionValue s hx).continuousWithinAt

end TauCeti.SchemePointTopology
