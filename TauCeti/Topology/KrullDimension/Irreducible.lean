/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.Order.KrullDimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Krull dimension of closed subsets containing no irreducible component

If `Y` is an irreducible topological space and `Z ⊆ Y` is a closed subset different from `Y`,
then `topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`. Every chain of irreducible closed
subsets of `Z` is a chain of irreducible closed subsets of `Y` whose members lie in `Z`, and the
whole space `Y`, which is irreducible and closed, strictly contains all of them, so it extends
the chain by one. When the Krull dimension of `Z` is finite this is the strict inequality
`topologicalKrullDim Z < topologicalKrullDim Y`; this holds in particular when the Krull
dimension of `Y` is finite.

The argument only uses that the closure of the image of `Z` is not all of `Y`, so it is stated
for an inducing map `f : X → Y` with non-dense range. The set-level form concerns a closed subset
`Z` of an ambient space strictly contained in an irreducible subset `Y`. Irreducibility of `Y` is
not needed either: for an arbitrary space `Y`, it is enough that the closure of the range of `f`
contain no irreducible component of `Y`, since the closure of the image of the last member of a
chain lies in some irreducible component, which then extends the chain. This is the form that
applies to a closed subset of a reducible space containing no generic point of an irreducible
component, such as the centre of a modification of a locally Noetherian scheme. A nowhere dense
closed subset need not qualify: with infinitely many components, a component can itself be
nowhere dense. On a quasi-sober space the condition can be checked pointwise: a closed subset
contains no irreducible component as soon as each of its points is a specialization of a point
outside it.

In the other extreme, an irreducible `T₀` space has Krull dimension zero exactly when it has at
most one point: in dimension zero the closure of every point is a maximal irreducible closed
subset, hence the whole space, and in a `T₀` space two points with the same closure coincide.

## Main declarations

* `Topology.IsInducing.topologicalKrullDim_add_one_le_of_forall_not_subset`: if `f : X → Y` is
  inducing and no irreducible component of `Y` lies in the closure of its range, then
  `topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`.
* `Topology.IsInducing.topologicalKrullDim_add_one_le`: if `f : X → Y` is inducing with
  non-dense range and `Y` is irreducible, then `topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`.
* `Topology.IsInducing.topologicalKrullDim_lt`: the strict inequality for such a map, when the
  Krull dimension of the source is finite.
* `IsOpen.topologicalKrullDim_compl_add_one_le`: an open set `U` meeting every irreducible
  component of `X` satisfies `dim (X ∖ U) + 1 ≤ dim X`.
* `IsClosed.topologicalKrullDim_add_one_le`: a proper closed subset `Z` of an
  irreducible space `Y` satisfies `topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`.
* `IsClosed.topologicalKrullDim_lt`: the strict inequality, when the Krull dimension
  of `Z` is finite.
* `IsIrreducible.topologicalKrullDim_add_one_le`, `IsIrreducible.topologicalKrullDim_lt`: the
  same statements for a closed subset strictly contained in an irreducible subset of an ambient
  space.
* `IsClosed.topologicalKrullDim_add_one_le_of_forall_exists_specializes`: a closed subset `Z` of
  a quasi-sober space `Y` each of whose points has a generalization outside `Z` satisfies
  `topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`.
* `IsIrreducible.eq_of_le_topologicalKrullDim`: a closed subset of dimension at least `n` of an
  irreducible subset of dimension at most `n` is the whole subset.
* `Specializes.eq_of_le_topologicalKrullDim_closure`: in a `T₀` space, a proper specialization of a
  point whose closure has dimension at most `n` has a closure of dimension less than `n`.
* `TauCeti.mem_genericPoints_of_le_topologicalKrullDim_closure`: in a space of dimension at most
  `n`, a point whose closure has dimension at least `n` is a generic point of an irreducible
  component.
* `Topology.IsClosedEmbedding.topologicalKrullDim_closure_singleton`: a closed embedding preserves
  the dimension of the closure of a point.
* `TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton`: an irreducible `T₀` space has Krull
  dimension zero if and only if it is a subsingleton.
* `TauCeti.isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints`: in a `T₀`
  space of dimension at most one, every point other than the generic points of the irreducible
  components is closed.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter I, Exercise 1.10(d).
-/

public section

open Order Set Topology TopologicalSpace

namespace Topology.IsInducing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `f : X → Y` is inducing and the closure of its range contains no irreducible component of
`Y`, then `topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`: the closure of the image of an
irreducible closed subset of `X` lies in an irreducible component of `Y`, which is strictly
larger. -/
theorem topologicalKrullDim_add_one_le_of_forall_not_subset {f : X → Y} (hf : IsInducing f)
    (hf' : ∀ C ∈ irreducibleComponents Y, ¬C ⊆ closure (range f)) :
    topologicalKrullDim X + 1 ≤ topologicalKrullDim Y := by
  refine Order.krullDim_add_one_le_of_strictMono _
    (IrreducibleCloseds.map_strictMono_of_isInducing hf) fun T hT ↦ ?_
  obtain ⟨C, hC, hTC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (T.map f hf.continuous).isIrreducible
  have hle : T.map f hf.continuous ≤ ⟨C, hC.1, isClosed_of_mem_irreducibleComponents C hC⟩ :=
    SetLike.coe_subset_coe.mp (by rwa [IrreducibleCloseds.coe_mk])
  have hCT := SetLike.coe_subset_coe.mpr (hT hle)
  rw [IrreducibleCloseds.coe_mk, IrreducibleCloseds.coe_map] at hCT
  exact hf' C hC (hCT.trans (closure_mono (image_subset_range f T)))

/-- If `f : X → Y` is inducing with non-dense range and `Y` is irreducible, then
`topologicalKrullDim X + 1 ≤ topologicalKrullDim Y`. -/
theorem topologicalKrullDim_add_one_le [IrreducibleSpace Y] {f : X → Y} (hf : IsInducing f)
    (hf' : ¬DenseRange f) : topologicalKrullDim X + 1 ≤ topologicalKrullDim Y := by
  refine hf.topologicalKrullDim_add_one_le_of_forall_not_subset fun C hC hCf ↦ hf' ?_
  rw [irreducibleComponents_eq_singleton, mem_singleton_iff] at hC
  rw [DenseRange, dense_iff_closure_eq, ← univ_subset_iff, ← hC]
  exact hCf

/-- If `f : X → Y` is inducing with non-dense range, `Y` is irreducible and `X` has finite
Krull dimension, then `topologicalKrullDim X < topologicalKrullDim Y`. -/
theorem topologicalKrullDim_lt [IrreducibleSpace Y] {f : X → Y} (hf : IsInducing f)
    (hf' : ¬DenseRange f) (hX : topologicalKrullDim X ≠ ⊤) :
    topologicalKrullDim X < topologicalKrullDim Y := by
  have := (IrreducibleSpace.isIrreducible_univ Y).nonempty.to_subtype
  exact TauCeti.topologicalKrullDim_lt_of_add_one_le hX (hf.topologicalKrullDim_add_one_le hf')

end Topology.IsInducing

/-- If an open set `U` meets every irreducible component of `X`, then its complement satisfies
`topologicalKrullDim (X ∖ U) + 1 ≤ topologicalKrullDim X`. -/
theorem IsOpen.topologicalKrullDim_compl_add_one_le {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (h : ∀ C ∈ irreducibleComponents X, (C ∩ U).Nonempty) :
    topologicalKrullDim ↥Uᶜ + 1 ≤ topologicalKrullDim X := by
  refine IsInducing.subtypeVal.topologicalKrullDim_add_one_le_of_forall_not_subset
    fun C hC hCU ↦ ?_
  rw [Subtype.range_coe, hU.isClosed_compl.closure_eq] at hCU
  obtain ⟨x, hxC, hxU⟩ := h C hC
  exact hCU hxC hxU

namespace IsClosed

variable {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y] {Z : Set Y}

/-- A proper closed subset `Z` of an irreducible space `Y` satisfies
`topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`. -/
theorem topologicalKrullDim_add_one_le (hZ : IsClosed Z) (hZY : Z ≠ univ) :
    topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y :=
  IsInducing.subtypeVal.topologicalKrullDim_add_one_le fun h ↦
    hZY <| hZ.closure_eq ▸ dense_iff_closure_eq.mp (denseRange_subtypeVal.mp h)

/-- A proper closed subset `Z` of an irreducible space `Y` has strictly smaller Krull dimension
than `Y`, provided the Krull dimension of `Z` is finite. -/
theorem topologicalKrullDim_lt (hZ : IsClosed Z) (hZY : Z ≠ univ)
    (hZd : topologicalKrullDim Z ≠ ⊤) : topologicalKrullDim Z < topologicalKrullDim Y :=
  IsInducing.subtypeVal.topologicalKrullDim_lt (fun h ↦
    hZY <| hZ.closure_eq ▸ dense_iff_closure_eq.mp (denseRange_subtypeVal.mp h)) hZd

end IsClosed

namespace IsIrreducible

variable {X : Type*} [TopologicalSpace X] {Y Z : Set X}

/-- A closed subset `Z` of a topological space strictly contained in an irreducible subset `Y`
satisfies `topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`. The set `Y` need not be closed. -/
theorem topologicalKrullDim_add_one_le (hY : IsIrreducible Y) (hZ : IsClosed Z) (hZY : Z ⊂ Y) :
    topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y :=
  haveI := Subtype.irreducibleSpace hY
  (IsEmbedding.inclusion hZY.subset).isInducing.topologicalKrullDim_add_one_le fun h ↦
    hZY.not_subset <| hZ.closure_eq ▸ (denseRange_inclusion_iff _).mp h

/-- A closed subset `Z` of a topological space strictly contained in an irreducible subset `Y`
has strictly smaller Krull dimension than `Y`, provided the Krull dimension of `Z` is finite. The
set `Y` need not be closed. -/
theorem topologicalKrullDim_lt (hY : IsIrreducible Y) (hZ : IsClosed Z) (hZY : Z ⊂ Y)
    (hZd : topologicalKrullDim Z ≠ ⊤) : topologicalKrullDim Z < topologicalKrullDim Y :=
  haveI := Subtype.irreducibleSpace hY
  (IsEmbedding.inclusion hZY.subset).isInducing.topologicalKrullDim_lt (fun h ↦
    hZY.not_subset <| hZ.closure_eq ▸ (denseRange_inclusion_iff _).mp h) hZd

/-- A closed subset `Z` of a topological space contained in an irreducible subset `Y` of dimension
at most `n` is equal to `Y` if its dimension is at least `n`. -/
theorem eq_of_le_topologicalKrullDim {n : ℕ} (hY : IsIrreducible Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) (hYn : topologicalKrullDim Y ≤ n) (hZn : n ≤ topologicalKrullDim Z) : Z = Y := by
  refine hZY.eq_or_ssubset.resolve_right fun h ↦ ?_
  have h1 : (n : WithBot ℕ∞) + 1 ≤ topologicalKrullDim Z + 1 := by gcongr
  exact absurd (h1.trans ((hY.topologicalKrullDim_add_one_le hZ h).trans hYn))
    (not_le.mpr (by exact_mod_cast n.lt_succ_self))

end IsIrreducible

namespace IsClosed

variable {Y : Type*} [TopologicalSpace Y] [QuasiSober Y] {Z : Set Y}

/-- A closed subset `Z` of a quasi-sober space `Y` each of whose points is a specialization of a
point outside `Z` satisfies `topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y`. Such a `Z`
contains no irreducible component of `Y`: the generic point of a component inside `Z` would
have a generalization outside `Z`, whose closure is a strictly larger irreducible set. -/
theorem topologicalKrullDim_add_one_le_of_forall_exists_specializes (hZ : IsClosed Z)
    (h : ∀ z ∈ Z, ∃ y ∉ Z, y ⤳ z) : topologicalKrullDim Z + 1 ≤ topologicalKrullDim Y := by
  refine IsInducing.subtypeVal.topologicalKrullDim_add_one_le_of_forall_not_subset
    fun C hC hCZ ↦ ?_
  rw [Subtype.range_coe, hZ.closure_eq] at hCZ
  obtain ⟨c, hc⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  obtain ⟨y, hyZ, hyc⟩ := h c (hCZ hc.mem)
  -- The closure of `y` is irreducible and contains `C = closure {c}`, so by maximality of `C` it
  -- equals `C`, and then `y ∈ C ⊆ Z`.
  have hCy : C ⊆ closure {y} := hc.def ▸ specializes_iff_closure_subset.mp hyc
  exact hyZ (hCZ (hC.2 isIrreducible_singleton.closure hCy (subset_closure rfl)))

end IsClosed

/-- In a `T₀` space, let `y` specialize to `x`. If the closure of `y` has dimension at most `n` and
the closure of `x` has dimension at least `n`, then `y = x`. -/
theorem Specializes.eq_of_le_topologicalKrullDim_closure {X : Type*} [TopologicalSpace X]
    [T0Space X] {n : ℕ} {x y : X} (h : y ⤳ x) (hy : topologicalKrullDim (closure {y}) ≤ n)
    (hx : n ≤ topologicalKrullDim (closure {x})) : y = x :=
  (inseparable_iff_closure_eq.mpr (isIrreducible_singleton.closure.eq_of_le_topologicalKrullDim
    isClosed_closure h.closure_subset hy hx)).eq.symm

/-- A closed embedding preserves the dimension of the closure of a point. -/
theorem Topology.IsClosedEmbedding.topologicalKrullDim_closure_singleton {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsClosedEmbedding f)
    (x : X) : topologicalKrullDim (closure {f x}) = topologicalKrullDim (closure {x}) := by
  rw [← Set.image_singleton, hf.isClosedMap.closure_image_eq_of_continuous hf.continuous]
  exact (hf.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq.symm

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]

/-- An irreducible `T₀` space has Krull dimension zero if and only if it has at most one point. -/
theorem topologicalKrullDim_eq_zero_iff_subsingleton [T0Space X] :
    topologicalKrullDim X = 0 ↔ Subsingleton X := by
  let top : IrreducibleCloseds X := ⟨univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  constructor
  · intro h
    have hmax := krullDim_nonpos_iff_forall_isMax.mp h.le
    have hclosure (x : X) : closure {x} = univ := by
      let Z : IrreducibleCloseds X :=
        ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      exact univ_subset_iff.mp (hmax Z (b := top) (subset_univ _))
    exact ⟨fun x y ↦ (inseparable_iff_closure_eq.mpr ((hclosure x).trans (hclosure y).symm)).eq⟩
  · intro _
    have : Nonempty (IrreducibleCloseds X) := ⟨top⟩
    -- A subsingleton space is discrete, so its Krull dimension is at most zero.
    exact (topologicalKrullDim_zero_of_discreteTopology X).antisymm krullDim_nonneg

omit [IrreducibleSpace X] in
/-- In a `T₀` space of dimension at most one, a point `x` that is not the generic point of an
irreducible component is closed. Otherwise `closure {x}` would lie strictly between the closure of
a proper specialization of `x` and an irreducible set strictly containing it, a chain of length
two. -/
theorem isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints [T0Space X]
    (hdim : topologicalKrullDim X ≤ 1) {x : X} (hx : x ∉ genericPoints X) :
    IsClosed ({x} : Set X) := by
  have hirr : IsIrreducible (closure {x}) := isIrreducible_singleton.closure
  -- As `closure {x}` is not an irreducible component, an irreducible set strictly contains it.
  obtain ⟨T, hT, hxT, hTx⟩ : ∃ T, IsIrreducible T ∧ closure {x} ⊆ T ∧ ¬ T ⊆ closure {x} := by
    by_contra! h
    exact hx ⟨hirr, fun T hT hxT ↦ h T hT hxT⟩
  refine closure_subset_iff_isClosed.mp fun y hy ↦ ?_
  by_contra hyx
  have hyx' : closure {y} ⊂ closure {x} := by
    refine ssubset_of_subset_of_ne (closure_minimal (singleton_subset_iff.mpr hy) isClosed_closure)
      fun h ↦ hyx (inseparable_iff_closure_eq.mpr h).eq
  have h₀ : 0 ≤ topologicalKrullDim (closure {y}) :=
    topologicalKrullDim_nonneg_iff.mpr ⟨⟨y, subset_closure rfl⟩⟩
  have h₁ := hirr.topologicalKrullDim_add_one_le isClosed_closure hyx'
  have h₂ := hT.topologicalKrullDim_add_one_le isClosed_closure
    (ssubset_of_subset_not_subset hxT hTx)
  have h : (0 : WithBot ℕ∞) + 1 + 1 ≤ 1 := calc
    (0 : WithBot ℕ∞) + 1 + 1 ≤ topologicalKrullDim (closure {y}) + 1 + 1 := by gcongr
    _ ≤ topologicalKrullDim (closure {x}) + 1 := by gcongr
    _ ≤ 1 := h₂.trans ((topologicalKrullDim_subspace_le X T).trans hdim)
  exact absurd h (by decide)

omit [IrreducibleSpace X] in
/-- In a space of dimension at most `n`, a point whose closure has dimension at least `n` is the
generic point of an irreducible component. -/
theorem mem_genericPoints_of_le_topologicalKrullDim_closure {n : ℕ}
    (hX : topologicalKrullDim X ≤ n) {x : X} (hx : n ≤ topologicalKrullDim (closure {x})) :
    x ∈ genericPoints X := by
  have h : closure {x} = irreducibleComponent x :=
    isIrreducible_irreducibleComponent.eq_of_le_topologicalKrullDim isClosed_closure
      (isClosed_irreducibleComponent.closure_subset_iff.mpr
        (singleton_subset_iff.mpr mem_irreducibleComponent))
      ((topologicalKrullDim_subspace_le X _).trans hX) hx
  -- This is the definition of `genericPoints X`.
  exact (h ▸ irreducibleComponent_mem_irreducibleComponents x :
    closure {x} ∈ irreducibleComponents X)

end TauCeti
