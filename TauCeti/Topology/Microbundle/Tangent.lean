/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Microbundle.Basic
public import TauCeti.Topology.OpenPartialHomeomorph.Diagonal
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# The tangent microbundle of a topological manifold

For a manifold `M` without boundary, charted on a topological additive group `H` such as `ℝⁿ`,
the diagonal `M → M × M` together with the first projection is a microbundle with fibre model
`H`: in a chart `φ` of `M` the map `(x, y) ↦ (x, -φ x + φ y)` is a local product structure. No
differentiability is involved. This is the **tangent microbundle** of `M`.

## Main definitions

* `TauCeti.Microbundle.tangent`: the tangent microbundle.
* `TauCeti.Microbundle.tangentEquivPullback`: naturality under open embeddings.
* `TauCeti.Microbundle.tangentEquivTrivial`: the tangent microbundle of `H` itself is trivial.

## References

* J. Milnor, *Microbundles, Part I*, Topology 3 (1964), 53–80, §2.
* Ported from `Novikov/TopologicalPontryagin.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

namespace Microbundle

variable (H M : Type*) [TopologicalSpace H] [AddGroup H] [IsTopologicalAddGroup H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Around every diagonal point, the diagonal coordinates of a chart cover the first projection and
send the diagonal to `M × {0}`. -/
private theorem exists_chart_tangent (x : M) :
    ∃ e : OpenPartialHomeomorph (M × M) (M × H),
      (x, x) ∈ e.source ∧ (∀ z ∈ e.source, (e z).1 = z.1) ∧
        ∀ y, (y, y) ∈ e.source → e (y, y) = (y, 0) := by
  refine ⟨(chartAt H x).diagonalCoordinates, ?_, fun z hz => ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.diagonalCoordinates_source]
    exact ⟨mem_chart_source H x, mem_chart_source H x⟩
  · rw [OpenPartialHomeomorph.diagonalCoordinates_source] at hz
    rw [(chartAt H x).diagonalCoordinates_apply hz.1]
  · rw [OpenPartialHomeomorph.diagonalCoordinates_source] at hy
    rw [(chartAt H x).diagonalCoordinates_apply hy.1, neg_add_cancel]

/-- The **tangent microbundle** of a manifold `M` without boundary charted on `H`: the diagonal
as zero section and the first projection. -/
def tangent : Microbundle M (M × M) H where
  zeroSection := ⟨fun x => (x, x), by fun_prop⟩
  proj := ⟨Prod.fst, continuous_fst⟩
  proj_zeroSection _ := rfl
  exists_chart := by exact exists_chart_tangent H M

variable {H M}

@[simp]
theorem tangent_zeroSection_apply (x : M) : (tangent H M).zeroSection x = (x, x) := (rfl)

@[simp]
theorem tangent_proj_apply (z : M × M) : (tangent H M).proj z = z.1 := (rfl)

section Naturality

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The map `(x, y) ↦ (x, (f x, f y))` from `M × M` into the total space of the pullback of the
tangent microbundle of `N`. -/
private def tangentPullbackMap (f : C(M, N)) (z : M × M) :
    (f : M → N).Pullback (tangent H N).proj :=
  ⟨(z.1, (f z.1, f z.2)), (tangent_proj_apply (H := H) (f z.1, f z.2)).symm⟩

omit [ChartedSpace H M] in
private theorem tangentPullbackMap_val (f : C(M, N)) (z : M × M) :
    (tangentPullbackMap (H := H) f z).val = (z.1, (f z.1, f z.2)) :=
  (rfl)

omit [ChartedSpace H M] in
private theorem mem_range_tangentPullbackMap {f : C(M, N)}
    (w : (f : M → N).Pullback (tangent H N).proj) :
    w ∈ range (tangentPullbackMap (H := H) f) ↔ w.snd.2 ∈ range f := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Function.Pullback.snd, tangentPullbackMap_val]
    exact mem_range_self _
  · rintro ⟨y, hy⟩
    have hw : f w.fst = w.snd.1 := by
      rw [Function.Pullback.fst, Function.Pullback.snd]
      exact w.property.trans (tangent_proj_apply _)
    refine ⟨(w.fst, y), Subtype.ext ?_⟩
    rw [tangentPullbackMap_val]
    exact Prod.ext rfl (Prod.ext hw hy)

omit [ChartedSpace H M] in
private theorem isOpenEmbedding_tangentPullbackMap {f : C(M, N)} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (tangentPullbackMap (H := H) f) := by
  have hc : Continuous (tangentPullbackMap (H := H) f) := by
    refine IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr ?_
    simp only [Function.comp_def, tangentPullbackMap_val]
    fun_prop
  have h : Function.Pullback.snd ∘ tangentPullbackMap (H := H) f = Prod.map f f :=
    funext fun z => congrArg Prod.snd (tangentPullbackMap_val f z)
  exact (hf.isLocalHomeomorph.pullback_snd (tangent H N).proj.continuous).isOpenEmbedding_of_comp
    (h ▸ hf.prodMap hf) hc

omit [ChartedSpace H M] in
private theorem leftInverse_tangentPullbackMap {f : C(M, N)} (hf : IsOpenEmbedding f) :
    Function.LeftInverse
      (fun w : (f : M → N).Pullback (tangent H N).proj =>
        (w.fst, Function.extend f id (fun _ => w.fst) w.snd.2))
      (tangentPullbackMap (H := H) f) := fun z => by
  refine Prod.ext rfl ?_
  dsimp only
  rw [Function.Pullback.snd, tangentPullbackMap_val]
  exact hf.injective.extend_apply id _ z.2

/-- The tangent microbundle is natural under open embeddings: that of `M` is equivalent to the
pullback of that of `N`, through `(x, y) ↦ (x, (f x, f y))` on all of `M × M`. -/
def tangentEquivPullback (f : C(M, N)) (hf : IsOpenEmbedding f) :
    Equivalence (tangent H M) ((tangent H N).pullback f) where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.ofContinuousOpen
    { toFun := tangentPullbackMap f
      invFun := fun w => (w.fst, Function.extend f id (fun _ => w.fst) w.snd.2)
      source := univ
      target := range (tangentPullbackMap f)
      map_source' := fun z _ => mem_range_self z
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => leftInverse_tangentPullbackMap hf z
      right_inv' := fun _ hw => (leftInverse_tangentPullbackMap hf).rightInvOn_range hw }
    (isOpenEmbedding_tangentPullbackMap hf).continuous.continuousOn
    (isOpenEmbedding_tangentPullbackMap hf).isOpenMap isOpen_univ
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection x := Subtype.ext <| by
    rw [OpenPartialHomeomorph.coe_ofContinuousOpen, PartialEquiv.coe_mk,
      tangentPullbackMap_val, pullback_zeroSection_apply_val, tangent_zeroSection_apply,
      tangent_zeroSection_apply]
  proj_map z _ := by
    rw [OpenPartialHomeomorph.coe_ofContinuousOpen, PartialEquiv.coe_mk, pullback_proj_apply,
      tangent_proj_apply, Function.Pullback.fst, tangentPullbackMap_val]
  map_of_notMem_source z hz := (hz (mem_univ z)).elim
  symm_of_notMem_target w hw := by
    have hw' : w.snd.2 ∉ range f := fun h => hw ((mem_range_tangentPullbackMap (H := H) w).2 h)
    rw [OpenPartialHomeomorph.coe_ofContinuousOpen_symm, PartialEquiv.coe_symm_mk,
      tangent_zeroSection_apply, pullback_proj_apply]
    refine Prod.ext rfl ?_
    dsimp only
    exact Function.extend_apply' _ _ _ hw'

variable (f : C(M, N)) (hf : IsOpenEmbedding f)

@[simp]
theorem tangentEquivPullback_source :
    (tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph.source = univ := by
  simp [tangentEquivPullback, OpenPartialHomeomorph.ofContinuousOpen_toPartialHomeomorph]

private theorem coe_tangentEquivPullback :
    ⇑(tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph = tangentPullbackMap f := by
  simp only [tangentEquivPullback, OpenPartialHomeomorph.coe_ofContinuousOpen]

@[simp]
theorem tangentEquivPullback_apply_val (z : M × M) :
    ((tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph z).val =
      (z.1, (f z.1, f z.2)) := by
  rw [coe_tangentEquivPullback, tangentPullbackMap_val]

@[simp]
theorem tangentEquivPullback_apply_fst (z : M × M) :
    ((tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph z).fst = z.1 := by
  rw [Function.Pullback.fst, tangentEquivPullback_apply_val]

@[simp]
theorem tangentEquivPullback_apply_snd (z : M × M) :
    ((tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph z).snd = (f z.1, f z.2) := by
  rw [Function.Pullback.snd, tangentEquivPullback_apply_val]

private theorem tangentEquivPullback_symm_apply (w : (f : M → N).Pullback (tangent H N).proj) :
    (tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph.symm w =
      (w.fst, Function.extend f id (fun _ => w.fst) w.snd.2) := by
  simp only [tangentEquivPullback, OpenPartialHomeomorph.coe_ofContinuousOpen_symm,
    PartialEquiv.coe_symm_mk]

@[simp]
theorem tangentEquivPullback_symm_apply_fst (w : (f : M → N).Pullback (tangent H N).proj) :
    ((tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph.symm w).1 = w.fst := by
  rw [tangentEquivPullback_symm_apply]

/-- On the image, the inverse of `tangentEquivPullback` takes the second coordinate to the point
of `M` mapping to it. -/
@[simp]
theorem apply_tangentEquivPullback_symm_snd {w : (f : M → N).Pullback (tangent H N).proj}
    (hw : w.snd.2 ∈ range f) :
    f ((tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph.symm w).2 = w.snd.2 := by
  obtain ⟨y, hy⟩ := hw
  rw [tangentEquivPullback_symm_apply, ← hy]
  dsimp only
  exact congrArg f (hf.injective.extend_apply id _ y)

@[simp]
theorem mem_tangentEquivPullback_target (w : (f : M → N).Pullback (tangent H N).proj) :
    w ∈ (tangentEquivPullback (H := H) f hf).toOpenPartialHomeomorph.target ↔
      w.snd.2 ∈ range f := by
  rw [← OpenPartialHomeomorph.image_source_eq_target, tangentEquivPullback_source, image_univ,
    coe_tangentEquivPullback]
  exact mem_range_tangentPullbackMap w

end Naturality

variable (H)

/-- The tangent microbundle of the group `H`, charted on itself, is trivial, through
`(x, y) ↦ (x, -x + y)`. -/
def tangentEquivTrivial : Equivalence (tangent H H) (trivial H H) :=
  .ofHomeomorph (Homeomorph.shearAddRight H).symm
    (fun x => by
      rw [tangent_zeroSection_apply, trivial_zeroSection_apply,
        Homeomorph.shearAddRight_symm_coe]
      exact Prod.ext rfl (neg_add_cancel x))
    fun z => by
      rw [trivial_proj_apply, tangent_proj_apply, Homeomorph.shearAddRight_symm_coe]

@[simp]
theorem tangentEquivTrivial_apply (z : H × H) :
    (tangentEquivTrivial H).toOpenPartialHomeomorph z = (z.1, -z.1 + z.2) := by
  simp [tangentEquivTrivial, Homeomorph.shearAddRight_symm_coe]

@[simp]
theorem tangentEquivTrivial_symm_apply (w : H × H) :
    (tangentEquivTrivial H).toOpenPartialHomeomorph.symm w = (w.1, w.1 + w.2) := by
  simp [tangentEquivTrivial, Homeomorph.shearAddRight_coe]

@[simp]
theorem tangentEquivTrivial_source :
    (tangentEquivTrivial H).toOpenPartialHomeomorph.source = univ := by
  simp [tangentEquivTrivial]

@[simp]
theorem tangentEquivTrivial_target :
    (tangentEquivTrivial H).toOpenPartialHomeomorph.target = univ := by
  simp [tangentEquivTrivial]

end Microbundle

end TauCeti
