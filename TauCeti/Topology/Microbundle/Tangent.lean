/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Microbundle.Basic

/-!
# The tangent microbundle of a topological manifold

For a manifold `M` without boundary, charted on a topological additive group `H` such as `ℝⁿ`,
the diagonal `M → M × M` together with the first projection is a microbundle with fibre model
`H`: in a chart `φ` of `M` the map `(x, y) ↦ (x, φ y - φ x)` is a local product structure. No
differentiability is involved. This is the **tangent microbundle** of `M`.

## Main definitions

* `TauCeti.Microbundle.tangent`: the tangent microbundle.
* `TauCeti.Microbundle.tangentEquivComap`: naturality under open embeddings.
* `TauCeti.Microbundle.tangentEquivTrivial`: the tangent microbundle of `H` itself is trivial.

## References

* J. Milnor, *Microbundles, Part I*, Topology 3 (1964), 53–80, §2.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

namespace Microbundle

variable (H M : Type*) [TopologicalSpace H] [AddGroup H] [IsTopologicalAddGroup H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- A chart `φ` of `M` gives the local product structure `(x, y) ↦ (x, -φ x + φ y)` of `M × M`
around the diagonal. -/
theorem exists_chart_diagonal (x : M) :
    ∃ e : OpenPartialHomeomorph (M × M) (M × H),
      (x, x) ∈ e.source ∧ (∀ z ∈ e.source, (e z).1 = z.1) ∧
        ∀ y, (y, y) ∈ e.source → e (y, y) = (y, 0) := by
  set φ := chartAt H x
  -- read both factors in `φ`, shear by `(u, v) ↦ (u, -u + v)`, and undo `φ` on the first factor
  set e := ((φ.prod φ).transHomeomorph (Homeomorph.shearAddRight H).symm).trans
    (φ.symm.prod (OpenPartialHomeomorph.refl H)) with he
  have hsource : e.source = φ.source ×ˢ φ.source := by
    ext z
    rw [he, OpenPartialHomeomorph.trans_source]
    exact ⟨fun h => h.1, fun h => ⟨h, φ.map_source h.1, mem_univ _⟩⟩
  have happly (z : M × M) (hz : z.1 ∈ φ.source) : e z = (z.1, -φ z.1 + φ z.2) := by
    change (φ.symm (φ z.1), -φ z.1 + φ z.2) = _
    rw [φ.left_inv hz]
  refine ⟨e, hsource ▸ ⟨mem_chart_source H x, mem_chart_source H x⟩, fun z hz => ?_,
    fun y hy => ?_⟩
  · rw [hsource] at hz
    rw [happly z hz.1]
  · rw [hsource] at hy
    rw [happly (y, y) hy.1, neg_add_cancel]

/-- The **tangent microbundle** of a manifold `M` without boundary charted on `H`: the diagonal
as zero section and the first projection. -/
@[expose] def tangent : Microbundle M (M × M) H where
  zeroSection := ⟨fun x => (x, x), by fun_prop⟩
  proj := ⟨Prod.fst, continuous_fst⟩
  proj_zeroSection _ := rfl
  exists_chart := exists_chart_diagonal H M

variable {H M}

@[simp]
theorem tangent_zeroSection_apply (x : M) : (tangent H M).zeroSection x = (x, x) := rfl

@[simp]
theorem tangent_proj_apply (z : M × M) : (tangent H M).proj z = z.1 := rfl

section Naturality

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The map `(x, y) ↦ (x, (x, f y))` from `M × M` into the total space of the pullback of the
tangent microbundle of `N`. -/
private def tangentComapMap (f : C(M, N)) (z : M × M) : (tangent H N).ComapTotal f :=
  ⟨(z.1, (f z.1, f z.2)), rfl⟩

omit [ChartedSpace H M] in
private theorem isOpenEmbedding_tangentComapMap {f : C(M, N)} (hf : IsOpenEmbedding f) :
    IsOpenEmbedding (tangentComapMap (H := H) f) := by
  have hc : Continuous (tangentComapMap (H := H) f) :=
    Continuous.subtype_mk (by fun_prop) _
  refine .of_continuous_injective_isOpenMap hc (fun z w h => ?_) fun s hs => ?_
  · have h' := congrArg Subtype.val h
    exact Prod.ext (Prod.mk.inj h').1 (hf.injective (Prod.mk.inj (Prod.mk.inj h').2).2)
  have himage : tangentComapMap (H := H) f '' s =
      Subtype.val ⁻¹' (Prod.map id (Prod.snd) ⁻¹' (Prod.map id f '' s)) := by
    ext ⟨⟨x, u, v⟩, h⟩
    constructor
    · rintro ⟨z, hz, h'⟩
      obtain ⟨rfl, h''⟩ := Prod.mk.inj (congrArg Subtype.val h')
      exact ⟨z, hz, Prod.ext rfl (Prod.mk.inj h'').2⟩
    · rintro ⟨z, hz, h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      have hu : f z.1 = u := h
      exact ⟨z, hz, Subtype.ext (Prod.ext rfl (Prod.ext hu rfl))⟩
  rw [himage]
  exact ((((IsOpenEmbedding.id.prodMap hf).isOpenMap s hs).preimage
    (continuous_id.prodMap continuous_snd)).preimage continuous_subtypeVal)

/-- The tangent microbundle is natural under open embeddings: that of `M` is equivalent to the
pullback of that of `N`. -/
def tangentEquivComap (f : C(M, N)) (hf : IsOpenEmbedding f) :
    Equivalence (tangent H M) ((tangent H N).comap f) :=
  open Classical in
  if h : Nonempty M then
    haveI : Nonempty (M × M) := inferInstance
    { toOpenPartialHomeomorph :=
        (isOpenEmbedding_tangentComapMap (H := H) hf).toOpenPartialHomeomorph _
      zeroSection_mem_source := fun _ => by
        rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
        exact mem_univ _
      map_zeroSection := fun _ => by
        simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
        rfl
      proj_map := fun _ _ => by
        simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
        rfl }
  else
    haveI : IsEmpty M := not_nonempty_iff.mp h
    haveI : IsEmpty ((tangent H N).ComapTotal f) := ⟨fun z => isEmptyElim z.val.1⟩
    { toOpenPartialHomeomorph := (Homeomorph.empty (X := M × M)
        (Y := (tangent H N).ComapTotal f)).toOpenPartialHomeomorph
      zeroSection_mem_source := fun x => isEmptyElim x
      map_zeroSection := fun x => isEmptyElim x
      proj_map := fun z _ => isEmptyElim z.1 }

@[simp]
theorem tangentEquivComap_apply_val (f : C(M, N)) (hf : IsOpenEmbedding f) (z : M × M) :
    ((tangentEquivComap (H := H) f hf).toOpenPartialHomeomorph z).val = (z.1, (f z.1, f z.2)) := by
  rw [tangentEquivComap, dite_eq_left (⟨z.1⟩ : Nonempty M)]
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  rfl

end Naturality

variable (H)

/-- The tangent microbundle of the group `H`, charted on itself, is trivial, through
`(x, y) ↦ (x, -x + y)`. -/
@[expose] def tangentEquivTrivial : Equivalence (tangent H H) (trivial H H) where
  toOpenPartialHomeomorph := (Homeomorph.shearAddRight H).symm.toOpenPartialHomeomorph
  zeroSection_mem_source _ := mem_univ _
  map_zeroSection x := Prod.ext rfl (neg_add_cancel x)
  proj_map _ _ := rfl

end Microbundle

end TauCeti
