/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.Constructions.OpenCone
import TauCeti.Topology.Connected.Clopen
import TauCeti.Topology.ConnectedComponents

/-!
# Decompositions with conical charts

Let `τ : X → ι` be a function on a topological space, thought of as the *type* of a point, for
instance the orbit type of a point of the orbit space of a group action. A **conical chart** of `τ`
at `x` (`TauCeti.IsConicalChartAt`) is a homeomorphism `χ` from an open neighbourhood of `x` onto an
open subset of `B × C(L)`, the product of a space `B` with the open cone over a space `L`, the
*link*, for which the points of the type of `x` are those over the apex, and the type of the other
points is constant along the rays of the cone and in the direction of `B`: it depends only on the
point of the link. The function `τ` is a **cone-charted decomposition** of `X`
(`TauCeti.IsConeChartedDecomposition`) when it takes finitely many values near every point and has
a conical chart at every point, with `B` a Euclidean space and `L` compact. This is modelled on the
locally cone-like stratified spaces, or CS sets, of Siebenmann, but is weaker: `X` is not assumed
Hausdorff, there is no closed filtration of `X` by dimension, and the link is only a compact space,
not itself filtered or stratified by cones over smaller links as in the inductive definition of a
CS set, nor is the chart required to respect such a structure on the link.

The **strata** are the connected components of the sets of points of a given type
(`TauCeti.stratum`). They partition `X`. For a cone-charted decomposition they satisfy the
following conditions of a decomposition in the sense of Sjamaar–Lerman, which also asks `X` to be
Hausdorff and paracompact and the pieces to be manifolds:

* each stratum is locally closed (`TauCeti.IsConeChartedDecomposition.isLocallyClosed_stratum`);
* the strata form a locally finite family
  (`TauCeti.IsConeChartedDecomposition.locallyFinite_stratum`);
* **the frontier condition**: a stratum which meets the closure of another one is contained in it
  (`TauCeti.IsConeChartedDecomposition.stratum_subset_closure_stratum`), so the closure of a stratum
  is a union of strata (`TauCeti.IsConeChartedDecomposition.closure_stratum_eq_biUnion`).

**Proof.** A chart at `x` gives arbitrarily small neighbourhoods `W ≅ D × {height < δ}` of `x`, with
`D` connected. The points of `W` of the type of `x` are the connected set `D × {apex}`, and every
other point of `W` lies on a connected set `D × (0, δ) × {l}` of points of the same type, whose
closure contains `D × {apex}`. The frontier condition follows. Such a set also meets the compact set
`{b} × {δ / 2} × L`, whose points have fewer types near them than `x`; so the local finiteness of
the strata follows by induction on the number of types near a point.

## Main definitions

* `TauCeti.stratum τ x`: the stratum of `x`, the component of `x` in the points of its type.
* `TauCeti.IsConicalChartAt τ x χ`: `χ` is a conical chart of `τ` at `x`.
* `TauCeti.IsConeChartedDecomposition τ`: `τ` is a cone-charted decomposition.

## References

* L. C. Siebenmann, *Deformation of homeomorphisms on stratified sets*, Comment. Math. Helv. 47
  (1972), 123–163, §1 (locally cone-like stratified sets).
* G. Friedman, *Singular Intersection Homology*, New Mathematical Monographs 33, Cambridge
  University Press, 2020, Section 2.3 (CS sets and the frontier condition).
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definitions 1.1 and 1.7.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace TauCeti

universe u v w

variable {X : Type u} {ι : Type v}

/-! ### Strata -/

section Stratum

variable [TopologicalSpace X] {τ : X → ι} {x y : X}

/-- The **stratum** of a point `x` for a function `τ : X → ι`, the type of a point: the connected
component of `x` in the set of points of the same type as `x`. -/
def stratum (τ : X → ι) (x : X) : Set X :=
  connectedComponentIn (τ ⁻¹' {τ x}) x

theorem stratum_def (τ : X → ι) (x : X) :
    stratum τ x = connectedComponentIn (τ ⁻¹' {τ x}) x :=
  (rfl)

@[simp]
theorem mem_stratum_self (τ : X → ι) (x : X) : x ∈ stratum τ x :=
  mem_connectedComponentIn rfl

/-- The points of a stratum have the same type. -/
theorem apply_eq_of_mem_stratum (hy : y ∈ stratum τ x) : τ y = τ x :=
  connectedComponentIn_subset _ _ hy

/-- The strata are connected. -/
theorem isConnected_stratum (τ : X → ι) (x : X) : IsConnected (stratum τ x) :=
  isConnected_connectedComponentIn_iff.2 rfl

/-- A preconnected set of points of the type of `x` which contains `x` lies in the stratum of
`x`. -/
theorem _root_.IsPreconnected.subset_stratum {A : Set X} (hA : IsPreconnected A) (hx : x ∈ A)
    (hτ : ∀ y ∈ A, τ y = τ x) : A ⊆ stratum τ x :=
  hA.subset_connectedComponentIn hx hτ

/-- Every point of a stratum has the same stratum. -/
theorem stratum_eq_of_mem (hy : y ∈ stratum τ x) : stratum τ y = stratum τ x := by
  rw [stratum_def, apply_eq_of_mem_stratum hy]
  exact (connectedComponentIn_eq hy).symm

/-- A point lies in the stratum of `x` exactly when the two strata are equal. -/
theorem mem_stratum_iff : y ∈ stratum τ x ↔ stratum τ y = stratum τ x :=
  ⟨stratum_eq_of_mem, fun h ↦ h ▸ mem_stratum_self τ y⟩

/-- **The strata partition the space.** -/
theorem isPartition_range_stratum (τ : X → ι) : Setoid.IsPartition (range (stratum τ)) := by
  refine ⟨?_, fun x ↦ ⟨stratum τ x, ⟨mem_range_self x, mem_stratum_self τ x⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact (hx ▸ mem_stratum_self τ x : x ∈ (∅ : Set X))
  · rintro _ ⟨⟨y, rfl⟩, hxy⟩
    exact (stratum_eq_of_mem hxy).symm

end Stratum

/-! ### Conical charts -/

section Chart

variable [TopologicalSpace X] {τ : X → ι} {x : X}
  {B : Type*} [TopologicalSpace B] {L : Type w} [TopologicalSpace L]

/-- A **conical chart** at `x` for a function `τ : X → ι`, the type of a point: a homeomorphism `χ`
from an open neighbourhood of `x` onto an open subset of `B × C(L)`, with `C(L)` the open cone over
`L`, such that the points of the type of `x` are those over the apex, and the type of the other
points depends only on the point of the link `L` under them. -/
structure IsConicalChartAt (τ : X → ι) (x : X)
    (χ : OpenPartialHomeomorph X (B × OpenCone L)) : Prop where
  /-- The chart is defined at `x`. -/
  mem_source : x ∈ χ.source
  /-- The points of the type of `x` are those over the apex. -/
  snd_apply_eq_apex_iff {y : X} (hy : y ∈ χ.source) : (χ y).2 = OpenCone.apex L ↔ τ y = τ x
  /-- Two points over the same ray of the cone have the same type. -/
  apply_eq_apply {y z : X} (hy : y ∈ χ.source) (hz : z ∈ χ.source) {l : L} {s t : ℝ≥0}
    (hs : 0 < s) (ht : 0 < t) (hyl : (χ y).2 = OpenCone.mk l s)
    (hzl : (χ z).2 = OpenCone.mk l t) : τ y = τ z

namespace IsConicalChartAt

variable {χ : OpenPartialHomeomorph X (B × OpenCone L)}

/-- A conical chart at `x` sends `x` to a point over the apex. -/
theorem snd_apply_eq_apex (hχ : IsConicalChartAt τ x χ) : (χ x).2 = OpenCone.apex L :=
  (hχ.snd_apply_eq_apex_iff hχ.mem_source).2 rfl

/-- The points of the source of a conical chart at `x` of another type than `x` form an open set. -/
theorem isOpen_source_sdiff (hχ : IsConicalChartAt τ x χ) :
    IsOpen (χ.source \ τ ⁻¹' {τ x}) := by
  have : χ.source \ τ ⁻¹' {τ x} =
      χ.source ∩ χ ⁻¹' ((fun p : B × OpenCone L ↦ p.2.height) ⁻¹' {0}ᶜ) := by
    ext y
    refine and_congr_right fun hy ↦ ?_
    simp [← hχ.snd_apply_eq_apex_iff hy]
  rw [this]
  exact χ.isOpen_inter_preimage (isOpen_compl_singleton.preimage (by fun_prop))

/-- Changing the first factor of a conical chart by a homeomorphism gives a conical chart. -/
theorem transHomeomorph_prodCongr {B' : Type*} [TopologicalSpace B']
    (hχ : IsConicalChartAt τ x χ) (e : B ≃ₜ B') :
    IsConicalChartAt τ x (χ.transHomeomorph (e.prodCongr (Homeomorph.refl (OpenCone L)))) where
  mem_source := hχ.mem_source
  snd_apply_eq_apex_iff hy := hχ.snd_apply_eq_apex_iff hy
  apply_eq_apply hy hz _ _ _ hs ht hyl hzl := hχ.apply_eq_apply hy hz hs ht hyl hzl

/-- The point of the source of a conical chart at `x` with given coordinates has the type of `x`
exactly when it lies over the apex. -/
theorem apply_symm_eq_iff (hχ : IsConicalChartAt τ x χ) {p : B × OpenCone L} (hp : p ∈ χ.target) :
    τ (χ.symm p) = τ x ↔ p.2 = OpenCone.apex L := by
  rw [← hχ.snd_apply_eq_apex_iff (χ.map_target hp), χ.right_inv hp]

/-- The target of a conical chart at `x` contains arbitrarily small products `D × {height < δ}`
around the image of `x`, with `D` open and connected. -/
private theorem exists_prod_subset [LocallyConnectedSpace B] [CompactSpace L]
    (hχ : IsConicalChartAt τ x χ) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ (D : Set B) (δ : ℝ≥0), IsOpen D ∧ (χ x).1 ∈ D ∧ IsPreconnected D ∧ 0 < δ ∧
      D ×ˢ {c : OpenCone L | c.height < δ} ⊆ χ.target ∩ χ.symm ⁻¹' N := by
  have hN' : χ.target ∩ χ.symm ⁻¹' N ∈ 𝓝 ((χ x).1, OpenCone.apex L) := by
    rw [← hχ.snd_apply_eq_apex]
    refine inter_mem (χ.open_target.mem_nhds (χ.map_source hχ.mem_source))
      ((χ.continuousAt_symm (χ.map_source hχ.mem_source)).preimage_mem_nhds ?_)
    rwa [χ.left_inv hχ.mem_source]
  obtain ⟨D₀, hD₀, c, hc, hDc⟩ := mem_nhds_prod_iff.1 hN'
  obtain ⟨D, hDD₀, hDo, hxD, hDconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› _ _ hD₀
  obtain ⟨δ, hδ, hδc⟩ := (OpenCone.hasBasis_nhds_apex L).mem_iff.1 hc
  exact ⟨D, δ, hDo, hxD, hDconn.isPreconnected, hδ, (prod_mono hDD₀ hδc).trans hDc⟩

/-- In a product `D × {height < δ}` in the target of a conical chart at `x`, with `D` connected, the
points `D × (0, δ) × {l}` over a point `l` of the link form a connected set of points of one type,
whose closure contains the points `D × {apex}` of the type of `x`. -/
private theorem image_prod_ray (hχ : IsConicalChartAt τ x χ) {D : Set B} {δ : ℝ≥0}
    (hD : IsPreconnected D) (hδ : 0 < δ)
    (hP : D ×ˢ {c : OpenCone L | c.height < δ} ⊆ χ.target) (l : L) :
    D ×ˢ (OpenCone.mk l '' Ioo 0 δ) ⊆ D ×ˢ {c : OpenCone L | c.height < δ} ∧
      IsPreconnected (χ.symm '' (D ×ˢ (OpenCone.mk l '' Ioo 0 δ))) ∧
      (∀ y ∈ χ.symm '' (D ×ˢ (OpenCone.mk l '' Ioo 0 δ)),
        ∀ z ∈ χ.symm '' (D ×ˢ (OpenCone.mk l '' Ioo 0 δ)), τ y = τ z) ∧
      χ.symm '' (D ×ˢ {OpenCone.apex L}) ⊆
        closure (χ.symm '' (D ×ˢ (OpenCone.mk l '' Ioo 0 δ))) := by
  have hray : D ×ˢ (OpenCone.mk l '' Ioo 0 δ) ⊆ D ×ˢ {c : OpenCone L | c.height < δ} :=
    prod_mono_right (image_subset_iff.2 fun t ht ↦ by simpa using ht.2)
  have hmk : Continuous (OpenCone.mk l) := by fun_prop
  have hcont := χ.continuousOn_symm.mono (hray.trans hP)
  refine ⟨hray, (hD.prod (isPreconnected_Ioo.image _ hmk.continuousOn)).image _ hcont, ?_, ?_⟩
  · rintro _ ⟨⟨b, _⟩, ⟨hb, t, ht, rfl⟩, rfl⟩ _ ⟨⟨b', _⟩, ⟨hb', t', ht', rfl⟩, rfl⟩
    have hp : (b, OpenCone.mk l t) ∈ D ×ˢ (OpenCone.mk l '' Ioo 0 δ) := ⟨hb, t, ht, rfl⟩
    have hp' : (b', OpenCone.mk l t') ∈ D ×ˢ (OpenCone.mk l '' Ioo 0 δ) := ⟨hb', t', ht', rfl⟩
    exact hχ.apply_eq_apply (χ.map_target (hP (hray hp))) (χ.map_target (hP (hray hp'))) ht.1 ht'.1
      (by rw [χ.right_inv (hP (hray hp))]) (by rw [χ.right_inv (hP (hray hp'))])
  · -- The apex is the limit of the points `(l, t)` as `t` tends to `0`.
    rintro _ ⟨⟨b, _⟩, ⟨hb, rfl⟩, rfl⟩
    have hbP : (b, OpenCone.apex L) ∈ χ.target := hP ⟨hb, by simpa using hδ⟩
    refine ((χ.continuousAt_symm hbP).continuousWithinAt).mem_closure_image ?_
    rw [closure_prod_eq, ← OpenCone.mk_zero l]
    refine ⟨subset_closure hb, image_closure_subset_closure_image hmk (mem_image_of_mem _ ?_)⟩
    rw [closure_Ioo hδ.ne]
    exact left_mem_Icc.2 hδ.le

/-- **Conical neighbourhoods.** A conical chart at `x` with compact link gives arbitrarily small
open neighbourhoods `W` of `x` in which the points of the type of `x` form a connected closed set,
and in which every point `y` of another type lies on a connected set `A` of points of its type,
whose closure contains all points of `W` of the type of `x`. All these sets `A` meet one compact set
`C` of points of other types than `x`. -/
theorem exists_isOpen_subset_of_mem_nhds [LocallyConnectedSpace B] [CompactSpace L]
    (hχ : IsConicalChartAt τ x χ) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ W ⊆ N, IsOpen W ∧ x ∈ W ∧ IsOpen (W \ τ ⁻¹' {τ x}) ∧
      IsPreconnected (W ∩ τ ⁻¹' {τ x}) ∧
      ∃ C ⊆ W, IsCompact C ∧ (∀ y ∈ C, τ y ≠ τ x) ∧
        ∀ y ∈ W, τ y ≠ τ x → ∃ A ⊆ W, IsPreconnected A ∧ y ∈ A ∧ (∀ z ∈ A, τ z = τ y) ∧
          (A ∩ C).Nonempty ∧ W ∩ τ ⁻¹' {τ x} ⊆ closure A := by
  obtain ⟨D, δ, hDo, hxD, hD, hδ, hPN⟩ := hχ.exists_prod_subset hN
  set P : Set (B × OpenCone L) := D ×ˢ {c | c.height < δ}
  have hPt : P ⊆ χ.target := hPN.trans inter_subset_left
  have hW : IsOpen (χ.symm '' P) := χ.symm.isOpen_image_of_subset_source
    (hDo.prod (isOpen_Iio.preimage OpenCone.continuous_height)) hPt
  have hcont : ContinuousOn χ.symm P := χ.continuousOn_symm.mono hPt
  have hδ2 : δ / 2 < δ := half_lt_self hδ
  have hmid (l : L) : ((χ x).1, OpenCone.mk l (δ / 2)) ∈ P := ⟨hxD, by simpa using hδ2⟩
  have hapex : D ×ˢ {OpenCone.apex L} ⊆ P :=
    prod_mono_right (singleton_subset_iff.2 (by simpa using hδ))
  -- The points of the type of `x` are the image of `D × {apex}`.
  have htype : χ.symm '' P ∩ τ ⁻¹' {τ x} = χ.symm '' (D ×ˢ {OpenCone.apex L}) := by
    refine Subset.antisymm ?_ fun _ ⟨p, hp, hpz⟩ ↦
      hpz ▸ ⟨mem_image_of_mem _ (hapex hp), (hχ.apply_symm_eq_iff (hPt (hapex hp))).2 hp.2⟩
    rintro _ ⟨⟨p, hp, rfl⟩, hz⟩
    exact mem_image_of_mem _ ⟨hp.1, (hχ.apply_symm_eq_iff (hPt hp)).1 hz⟩
  refine ⟨χ.symm '' P, image_subset_iff.2 (hPN.trans inter_subset_right), hW, ?_, ?_, ?_,
    range fun l ↦ χ.symm ((χ x).1, OpenCone.mk l (δ / 2)), ?_, ?_, ?_, ?_⟩
  · refine ⟨((χ x).1, OpenCone.apex L), hapex ⟨hxD, rfl⟩, ?_⟩
    rw [← hχ.snd_apply_eq_apex]
    exact χ.left_inv hχ.mem_source
  · have hWs : χ.symm '' P ⊆ χ.source := image_subset_iff.2 fun p hp ↦ χ.map_target (hPt hp)
    rw [← inter_eq_left.2 hWs, inter_sdiff_assoc]
    exact hW.inter hχ.isOpen_source_sdiff
  · exact htype ▸ (hD.prod isPreconnected_singleton).image _ (hcont.mono hapex)
  · exact range_subset_iff.2 fun l ↦ mem_image_of_mem _ (hmid l)
  · exact isCompact_range (hcont.comp_continuous (by fun_prop) hmid)
  · rintro _ ⟨l, rfl⟩
    rw [Ne, hχ.apply_symm_eq_iff (hPt (hmid l)), OpenCone.mk_eq_apex_iff]
    exact (half_pos hδ).ne'
  · rintro _ ⟨⟨b, c⟩, hp, rfl⟩ hne
    -- The point lies on `D × (0, δ) × {l}` for a point `l` of the link.
    rw [Ne, hχ.apply_symm_eq_iff (hPt hp)] at hne
    obtain ⟨l, r, hr, rfl⟩ := (OpenCone.eq_apex_or_exists_pos c).resolve_left hne
    obtain ⟨hray, hconn, hconst, hcl⟩ := hχ.image_prod_ray hD hδ hPt l
    have hy := mem_image_of_mem χ.symm (show (b, OpenCone.mk l r) ∈ D ×ˢ (OpenCone.mk l '' Ioo 0 δ)
      from ⟨hp.1, r, ⟨hr, by simpa using hp.2⟩, rfl⟩)
    exact ⟨_, image_mono hray, hconn, hy, fun z hz ↦ hconst z hz _ hy,
      ⟨χ.symm ((χ x).1, OpenCone.mk l (δ / 2)),
        mem_image_of_mem _ ⟨hxD, δ / 2, ⟨half_pos hδ, hδ2⟩, rfl⟩, l, rfl⟩, htype ▸ hcl⟩

end IsConicalChartAt

end Chart

/-! ### Cone-charted decompositions -/

section Stratification

variable [TopologicalSpace X]

/-- A function `τ : X → ι`, the type of a point, is a **cone-charted decomposition** of the space
`X` when it takes only finitely many values near every point, and every point has a conical chart
onto an open subset of `ℝⁿ × C(L)`, the product of a Euclidean space with the open cone over a
compact space `L`: the points of the type of `x` are those over the apex, and the type of the others
depends only on the point of the link `L` under them (`TauCeti.IsConicalChartAt`). This is weaker
than a CS set of Siebenmann: `X` need not be Hausdorff, and the link is not stratified. The strata
are the connected components of the sets of points of a given type (`TauCeti.stratum`). -/
structure IsConeChartedDecomposition (τ : X → ι) : Prop where
  /-- Every point has a neighbourhood with finitely many types. -/
  exists_finite_image (x : X) : ∃ U ∈ 𝓝 x, (τ '' U).Finite
  /-- Every point has a conical chart. -/
  exists_isConicalChartAt (x : X) : ∃ (n : ℕ) (L : Type w) (_ : TopologicalSpace L),
    CompactSpace L ∧ ∃ χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n) × OpenCone L),
      IsConicalChartAt τ x χ

namespace IsConeChartedDecomposition

variable {τ : X → ι}

/-- Every point has arbitrarily small conical neighbourhoods. See
`TauCeti.IsConicalChartAt.exists_isOpen_subset_of_mem_nhds`. -/
private theorem exists_isOpen_subset (h : IsConeChartedDecomposition.{u, v, w} τ) {x : X}
    {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ W ⊆ N, IsOpen W ∧ x ∈ W ∧ IsOpen (W \ τ ⁻¹' {τ x}) ∧
      IsPreconnected (W ∩ τ ⁻¹' {τ x}) ∧
      ∃ C ⊆ W, IsCompact C ∧ (∀ y ∈ C, τ y ≠ τ x) ∧
        ∀ y ∈ W, τ y ≠ τ x → ∃ A ⊆ W, IsPreconnected A ∧ y ∈ A ∧ (∀ z ∈ A, τ z = τ y) ∧
          (A ∩ C).Nonempty ∧ W ∩ τ ⁻¹' {τ x} ⊆ closure A := by
  obtain ⟨n, L, _, _, χ, hχ⟩ := h.exists_isConicalChartAt x
  exact hχ.exists_isOpen_subset_of_mem_nhds hN

/-- **The points of a given type form a locally closed set.** -/
theorem isLocallyClosed_preimage_singleton (h : IsConeChartedDecomposition.{u, v, w} τ) (i : ι) :
    IsLocallyClosed (τ ⁻¹' {i}) := by
  refine isLocallyClosed_iff_isLocallyClosedAt.2 fun x hx ↦
    isLocallyClosedAt_iff_exists_inter_closure_subset.2 ?_
  obtain rfl : τ x = i := hx
  obtain ⟨n, L, _, _, χ, hχ⟩ := h.exists_isConicalChartAt x
  refine ⟨χ.source, χ.open_source.mem_nhds hχ.mem_source, fun y ⟨hy, hyc⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨z, ⟨-, hzne⟩, hzx⟩ := mem_closure_iff.1 hyc _ hχ.isOpen_source_sdiff ⟨hy, hne⟩
  exact hzne hzx

/-- **The strata of a cone-charted decomposition are locally closed.** -/
theorem isLocallyClosed_stratum (h : IsConeChartedDecomposition.{u, v, w} τ) (x : X) :
    IsLocallyClosed (stratum τ x) := by
  rw [stratum_def, ← closure_connectedComponentIn_inter_self]
  exact isClosed_closure.isLocallyClosed.inter (h.isLocallyClosed_preimage_singleton _)

/-- **The strata of a cone-charted decomposition are open in the sets of points of a given
type.** -/
theorem stratum_mem_nhdsWithin (h : IsConeChartedDecomposition.{u, v, w} τ) (x : X) :
    stratum τ x ∈ 𝓝[τ ⁻¹' {τ x}] x := by
  obtain ⟨W, -, hW, hxW, -, hconn, -⟩ := h.exists_isOpen_subset (x := x) univ_mem
  exact mem_of_superset (mem_nhdsWithin.2 ⟨W, hW, hxW, Subset.rfl⟩)
    (hconn.subset_stratum ⟨hxW, rfl⟩ fun _ hy ↦ hy.2)

/-- **The frontier condition.** In a cone-charted decomposition, a stratum which meets the closure
of another stratum is contained in it. -/
theorem stratum_subset_closure_stratum (h : IsConeChartedDecomposition.{u, v, w} τ) {x y : X}
    (hxy : (stratum τ y ∩ closure (stratum τ x)).Nonempty) :
    stratum τ y ⊆ closure (stratum τ x) := by
  obtain ⟨z, hzy, hzx⟩ := hxy
  rw [← stratum_eq_of_mem hzy]
  refine isClosed_closure.connectedComponentIn_subset_of_mem_nhdsWithin (fun p ⟨hpz, hp⟩ ↦ ?_) hzx
  -- Near `p`, the points of the type of `p` lie in the closure of the stratum of `x`.
  obtain ⟨W, -, hW, hpW, -, hconn, C, -, -, -, hray⟩ := h.exists_isOpen_subset (x := p) univ_mem
  rw [← show τ p = τ z from hpz]
  refine mem_of_superset (mem_nhdsWithin.2 ⟨W, hW, hpW, Subset.rfl⟩) ?_
  obtain ⟨q, hqW, hqx⟩ := mem_closure_iff.1 hp W hW hpW
  rw [← stratum_eq_of_mem hqx]
  by_cases hq : τ q = τ p
  · refine (hconn.subset_stratum ⟨hqW, hq⟩ fun r hr ↦ ?_).trans subset_closure
    exact Eq.trans hr.2 hq.symm
  · obtain ⟨A, -, hA, hqA, hAτ, -, hAcl⟩ := hray q hqW hq
    exact hAcl.trans (closure_mono (hA.subset_stratum hqA hAτ))

/-- **The closure of a stratum is a union of strata.** -/
theorem closure_stratum_eq_biUnion (h : IsConeChartedDecomposition.{u, v, w} τ) (x : X) :
    closure (stratum τ x) = ⋃ y ∈ closure (stratum τ x), stratum τ y :=
  Subset.antisymm (fun y hy ↦ mem_iUnion₂.2 ⟨y, hy, mem_stratum_self τ y⟩)
    (iUnion₂_subset fun y hy ↦ h.stratum_subset_closure_stratum ⟨y, mem_stratum_self τ y, hy⟩)

/-- A point of a cone-charted decomposition with at most `n` types near it has a neighbourhood
meeting finitely many strata. The number of types near a point is larger than near the other points
of a conical neighbourhood, which gives the induction. -/
private theorem exists_finite_strata (h : IsConeChartedDecomposition.{u, v, w} τ) (n : ℕ) :
    ∀ (x : X), ∀ U ∈ 𝓝 x, (τ '' U).Finite → (τ '' U).ncard ≤ n →
      ∃ W ∈ 𝓝 x, (stratum τ '' W).Finite := by
  induction n with
  | zero =>
    intro x U hU hfin hcard
    have hxU : τ x ∈ τ '' U := mem_image_of_mem τ (mem_of_mem_nhds hU)
    exact absurd ((ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)) (nonempty_of_mem hxU).ne_empty
  | succ n ih =>
    intro x U hU hfin hcard
    obtain ⟨W, hWU, hW, hxW, hWo, hconn, C, hCW, hC, hCx, hray⟩ := h.exists_isOpen_subset hU
    refine ⟨W, hW.mem_nhds hxW, ?_⟩
    -- Near a point of the compact set `C` the type of `x` does not occur.
    have hCfin : ∃ V, C ⊆ V ∧ (stratum τ '' V).Finite := by
      refine hC.induction_on (p := fun s ↦ ∃ V, s ⊆ V ∧ (stratum τ '' V).Finite)
        ⟨∅, Subset.rfl, by simp⟩ (fun s t hst ⟨V, htV, hV⟩ ↦ ⟨V, hst.trans htV, hV⟩)
        (fun s t ⟨V, hsV, hV⟩ ⟨V', htV', hV'⟩ ↦
          ⟨V ∪ V', union_subset_union hsV htV', by rw [image_union]; exact hV.union hV'⟩)
        fun y hy ↦ ?_
      have hsub : τ '' (W \ τ ⁻¹' {τ x}) ⊆ τ '' U \ {τ x} := by
        rintro _ ⟨z, ⟨hzW, hzx⟩, rfl⟩
        exact ⟨mem_image_of_mem τ (hWU hzW), hzx⟩
      have hle : (τ '' (W \ τ ⁻¹' {τ x})).ncard ≤ n := by
        refine (ncard_le_ncard hsub hfin.sdiff).trans ?_
        have := ncard_sdiff_singleton_add_one
          (mem_image_of_mem τ (mem_of_mem_nhds hU) : τ x ∈ τ '' U) hfin
        omega
      obtain ⟨V, hV, hVfin⟩ :=
        ih y _ (hWo.mem_nhds ⟨hCW hy, hCx y hy⟩) (hfin.sdiff.subset hsub) hle
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, V, Subset.rfl, hVfin⟩
    obtain ⟨V, hCV, hV⟩ := hCfin
    refine (hV.insert (stratum τ x)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyx : τ y = τ x
    · exact .inl (stratum_eq_of_mem
        (hconn.subset_stratum ⟨hxW, rfl⟩ (fun _ hz ↦ hz.2) ⟨hy, hyx⟩))
    · obtain ⟨A, -, hA, hyA, hAτ, ⟨z, hzA, hzC⟩, -⟩ := hray y hy hyx
      exact .inr ⟨z, hCV hzC, stratum_eq_of_mem (hA.subset_stratum hyA hAτ hzA)⟩

/-- **The strata of a cone-charted decomposition form a locally finite family.** -/
theorem locallyFinite_stratum (h : IsConeChartedDecomposition.{u, v, w} τ) :
    LocallyFinite fun S : range (stratum τ) ↦ (S : Set X) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := h.exists_finite_image x
  obtain ⟨W, hW, hWfin⟩ := h.exists_finite_strata _ x U hU hfin le_rfl
  refine ⟨W, hW, (hWfin.preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro ⟨_, y, rfl⟩ ⟨z, hzy, hzW⟩
  exact ⟨z, hzW, stratum_eq_of_mem hzy⟩

end IsConeChartedDecomposition

end Stratification

end TauCeti
