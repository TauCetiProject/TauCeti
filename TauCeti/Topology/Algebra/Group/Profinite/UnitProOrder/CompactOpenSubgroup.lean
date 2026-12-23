/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Preimages and conjugates of compact open subgroups of invertible pro-order

Let `U₀` be a compact open subgroup of a totally disconnected topological group `G` whose pro-order
is invertible in a semiring `A`. Its preimages under embeddings of topological groups, in particular
its trace on any subgroup of `G`, again have invertible pro-order. The same holds for its images
under continuous automorphisms of `G`, in particular for its conjugates `g U₀ g⁻¹`.

## Main results

* `TauCeti.HasUnitProOrder.comap`: the preimage under an embedding of topological groups.
* `TauCeti.HasUnitProOrder.comap_subtype`: the trace on a subgroup.
* `TauCeti.HasUnitProOrder.smul_compactOpenSubgroup`: the image under a continuous automorphism.
-/

public section

open Topology

namespace TauCeti

variable {A G : Type*} [Semiring A] [Group G] [TopologicalSpace G]

section Comap

variable [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {U₀ : OpenSubgroup G}

/-- The preimage of a compact open subgroup of invertible pro-order under an embedding of
topological groups has invertible pro-order. -/
theorem HasUnitProOrder.comap {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (h : HasUnitProOrder A U₀) (hU₀ : IsCompact (U₀ : Set G)) {f : Γ →* G} (hf : IsEmbedding f) :
    HasUnitProOrder A (U₀.comap f hf.continuous) := by
  have : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀
  have : IsTopologicalGroup U₀ := inferInstanceAs (IsTopologicalGroup (U₀ : Subgroup G))
  let φ : U₀.comap f hf.continuous →* U₀ :=
    { toFun x := ⟨f x, x.property⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' x y := Subtype.ext (map_mul f x.val y.val) }
  have hφ : IsEmbedding φ :=
    .of_comp ((hf.continuous.comp continuous_subtypeVal).subtype_mk _) continuous_subtypeVal
      (hf.comp .subtypeVal)
  exact (h.subgroup φ.range).of_equiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨φ, hφ.continuous⟩ hφ).symm

/-- The trace of a compact open subgroup of invertible pro-order on any subgroup has invertible
pro-order. -/
theorem HasUnitProOrder.comap_subtype (h : HasUnitProOrder A U₀)
    (hU₀ : IsCompact (U₀ : Set G)) (H : Subgroup G) :
    HasUnitProOrder A (U₀.comap H.subtype continuous_subtypeVal) :=
  h.comap hU₀ (f := H.subtype) .subtypeVal

end Comap

/-- The image of a compact open subgroup of invertible pro-order under a continuous automorphism of
the ambient group has invertible pro-order. For `φ = ContinuousAut.conj g` this is the conjugate
`g U g⁻¹`. -/
theorem HasUnitProOrder.smul_compactOpenSubgroup {U : CompactOpenSubgroup G}
    (h : HasUnitProOrder A U.toOpenSubgroup) (φ : ContinuousAut G) :
    HasUnitProOrder A (φ • U).toOpenSubgroup := by
  have key : HasUnitProOrder A (U.toSubgroup.map φ.toMulEquiv.toMonoidHom) :=
    HasUnitProOrder.of_equiv (U := U.toSubgroup) h (φ.subgroupMap U.toSubgroup)
  rw [← ContinuousAut.smul_compactOpenSubgroup_toSubgroup] at key
  exact key

end TauCeti
