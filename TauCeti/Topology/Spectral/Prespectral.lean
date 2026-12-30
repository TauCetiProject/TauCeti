/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.InductiveDimension.Classes

/-!
# Prespectral spaces and generalizations

A space is *prespectral* when its compact open sets form a basis of the topology. A locally compact
zero-dimensional space is prespectral: inside a compact neighbourhood of a point, the point has a
clopen neighbourhood, which is compact as a closed subset of a compact set. In particular this
applies to *l-spaces* (Hausdorff, locally compact and totally disconnected), the spaces of `p`-adic
representation theory.

The generalizations of a point are the intersection of its compact open neighbourhoods.
This gives a criterion for a continuous map to factor through the generalizations.

## Main results

* `IsCompact.exists_isCompact_open_superset`: every compact subset of a prespectral space
  lies in a compact open subset.

* `PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace`: locally compact
  zero-dimensional spaces are prespectral.

* `TauCeti.prespectralSpace_prod`: the product of two prespectral spaces is prespectral.

* `TauCeti.setOfPred_specializes_eq_sInter` identifies the generalizations of a point with
  the intersection of its compact open neighbourhoods.
* `Continuous.existsUnique_lift_setOfPred_specializes_iff` characterizes continuous maps
  that lift uniquely to this subset.
-/

public section

open Set Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Every compact subset of a prespectral space lies in a compact open subset. -/
theorem IsCompact.exists_isCompact_open_superset [PrespectralSpace X] {s : Set X}
    (hs : IsCompact s) : ∃ U : Opens X, s ⊆ U ∧ IsCompact (U : Set X) := by
  obtain ⟨W, hc, ho, hW, -⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hs isOpen_univ (Set.subset_univ s)
  exact ⟨⟨W, ho⟩, hW, hc⟩

/-- A locally compact zero-dimensional space is prespectral: its compact open sets form a basis. -/
theorem PrespectralSpace.of_locallyCompactSpace_of_zeroDimensionalSpace [LocallyCompactSpace X]
    [ZeroDimensionalSpace X] : PrespectralSpace X := by
  refine PrespectralSpace.of_isTopologicalBasis (B := {s : Set X | IsClopen s ∧ IsCompact s})
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.1.isOpen) fun x U hx hU => ?_)
    fun _ hs => hs.2
  obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hx
  obtain ⟨s, hs, hxs, hsL⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxL
  exact ⟨s, ⟨hs, hL.of_isClosed_subset hs.isClosed (hsL.trans interior_subset)⟩, hxs,
    hsL.trans (interior_subset.trans hLU)⟩

namespace TauCeti

variable {Y : Type*} [TopologicalSpace Y]

/-- The product of two prespectral spaces is prespectral. -/
instance prespectralSpace_prod [PrespectralSpace X] [PrespectralSpace Y] :
    PrespectralSpace (X × Y) := by
  have hB := (PrespectralSpace.isTopologicalBasis (X := X)).prod
    (PrespectralSpace.isTopologicalBasis (X := Y))
  refine .of_isTopologicalBasis hB ?_
  rintro _ ⟨U, ⟨-, hUc⟩, V, ⟨-, hVc⟩, rfl⟩
  exact hUc.prod hVc

/-- The generalizations of a point of a prespectral space are exactly the points in
every compact open neighbourhood of that point. -/
theorem setOfPred_specializes_eq_sInter [PrespectralSpace X] (x : X) :
    {y : X | y ⤳ x} = ⋂₀ {U : Set X | IsOpen U ∧ IsCompact U ∧ x ∈ U} := by
  ext y
  simpa only [mem_ofPred_eq, mem_sInter, and_assoc] using
    (PrespectralSpace.isTopologicalBasis (X := X)).nhds_hasBasis.specializes_iff
      (x := y) (y := x)

/-- A continuous map to a prespectral space factors uniquely by a continuous map through
the generalizations of `x` if and only if its range lies in every compact open neighbourhood
of `x`. -/
theorem _root_.Continuous.existsUnique_lift_setOfPred_specializes_iff
    [PrespectralSpace X] {f : Y → X}
    (hf : Continuous f) (x : X) :
    (∃! g : Y → {y : X | y ⤳ x}, Continuous g ∧ Subtype.val ∘ g = f) ↔
      ∀ U : Set X, IsOpen U → IsCompact U → x ∈ U → range f ⊆ U := by
  constructor
  · rintro ⟨g, ⟨_, rfl⟩, _⟩ U hU _ hx
    rintro _ ⟨z, rfl⟩
    exact (g z).property.mem_open hU hx
  · intro h
    have hs : range f ⊆ {y : X | y ⤳ x} := by
      rw [setOfPred_specializes_eq_sInter]
      exact subset_sInter fun U hU ↦ h U hU.1 hU.2.1 hU.2.2
    refine ⟨_, ⟨hf.subtype_mk fun z ↦ hs (mem_range_self z), rfl⟩, ?_⟩
    intro g hg
    exact funext fun z ↦ Subtype.ext (congrFun hg.2 z)

end TauCeti
