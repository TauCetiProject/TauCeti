/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Retraction.Exhaustion
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Inward flows and the interior homotopy bridge

The second open-stage bridge of the A3 exhaustion asks for
`IsSimplyConnected (L n) → IsSimplyConnected (interior (L n))`. This file records the exact
homotopy data that discharges it: an **inward flow** on a set `L` consists of a continuous push
`push : C(L, interior L)` together with a homotopy from the identity on `L` to
`inclusion ∘ push` that keeps trajectories starting in `interior L` inside `interior L`. Such
data are produced by a boundary collar or by an inward gradient flow of a defining function of a
compact regular domain.

From inward-flow data we construct a homotopy equivalence `interior L ≃ₕ L`, hence transfer
simple connectivity by `TauCeti.isSimplyConnected_interior_of_homotopyEquiv`.

## Main results

* `TauCeti.InwardFlowData`: the explicit inward-flow homotopy interface on `L`.
* `TauCeti.InwardFlowData.homotopyEquiv`: an inward flow gives `interior L ≃ₕ L`.
* `TauCeti.InwardFlowData.isSimplyConnected_interior`: simple connectivity passes from `L` to
  `interior L` under inward-flow data.
-/

public section

open Set Topology
open scoped unitInterval

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

/-- The inclusion of `interior L` into `L`. -/
@[expose]
def interiorInclusion (L : Set X) : C(↥(interior L), ↥L) where
  toFun x := ⟨x.val, interior_subset x.property⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk fun x => interior_subset x.property

/-- Explicit inward-flow homotopy data for a set `L`: a continuous inward push
`push : C(L, interior L)` and a homotopy from `id_L` to `inclusion ∘ push` that preserves the
interior for trajectories starting in the interior. This is the homotopy data produced by a collar
or inward gradient flow for a compact regular domain. -/
structure InwardFlowData (L : Set X) where
  /-- The inward push from `L` into its interior. -/
  push : C(↥L, ↥(interior L))
  /-- A homotopy from the identity on `L` to `inclusion ∘ push`. -/
  homotopy : ContinuousMap.Homotopy (ContinuousMap.id ↥L) ((interiorInclusion L).comp push)
  /-- The homotopy keeps trajectories starting in the interior inside the interior. -/
  homotopy_mapsTo : ∀ (x : ↥L) (t : I), (x : X) ∈ interior L →
    ((homotopy (t, x)) : X) ∈ interior L

namespace InwardFlowData

variable {L : Set X} (h : InwardFlowData L)

/-- The homotopy on `interior L` obtained by restricting the inward flow to trajectories starting
in the interior. -/
noncomputable def interiorHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(interior L))
      (h.push.comp (interiorInclusion L)) where
  toFun p :=
    let t : I := p.fst
    let x : ↥(interior L) := p.snd
    ⟨h.homotopy (t, ⟨x.val, interior_subset x.property⟩),
      h.homotopy_mapsTo ⟨x.val, interior_subset x.property⟩ t x.property⟩
  continuous_toFun := by
    have hmap : Continuous (fun p : I × ↥(interior L) =>
        (p.fst, (⟨p.snd.val, interior_subset p.snd.property⟩ : ↥L))) :=
      continuous_fst.prodMk
        ((continuous_subtypeVal.comp continuous_snd).subtype_mk fun p =>
          interior_subset p.snd.property)
    have hX : Continuous (fun p : I × ↥(interior L) =>
        (h.homotopy (p.fst, (⟨p.snd.val, interior_subset p.snd.property⟩ : ↥L)) : X)) :=
      continuous_subtypeVal.comp (h.homotopy.continuous.comp hmap)
    exact hX.subtype_mk fun p =>
      h.homotopy_mapsTo (⟨p.snd.val, interior_subset p.snd.property⟩ : ↥L) p.fst p.snd.property
  map_zero_left x := by
    apply Subtype.ext
    change (h.homotopy (0, (⟨x.val, interior_subset x.property⟩ : ↥L)) : X) = x.val
    exact congrArg Subtype.val
      (h.homotopy.map_zero_left (⟨x.val, interior_subset x.property⟩ : ↥L))
  map_one_left x := by
    apply Subtype.ext
    change (h.homotopy (1, (⟨x.val, interior_subset x.property⟩ : ↥L)) : X) =
      (h.push (⟨x.val, interior_subset x.property⟩ : ↥L) : X)
    exact congrArg Subtype.val
      (h.homotopy.map_one_left (⟨x.val, interior_subset x.property⟩ : ↥L))

/-- Inward-flow data give a homotopy equivalence `interior L ≃ₕ L`. -/
noncomputable def homotopyEquiv : ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L) where
  toFun := interiorInclusion L
  invFun := h.push
  left_inv := ⟨h.interiorHomotopy.symm⟩
  right_inv := ⟨h.homotopy.symm⟩

/-- The homotopy equivalence as a nonempty existence statement. -/
theorem nonempty_homotopyEquiv (h : InwardFlowData L) :
    Nonempty (ContinuousMap.HomotopyEquiv (↥(interior L)) (↥L)) :=
  ⟨InwardFlowData.homotopyEquiv (h := h)⟩

/-- Simple connectivity passes from `L` to `interior L` under inward-flow data. -/
theorem isSimplyConnected_interior (h : InwardFlowData L) (hL : IsSimplyConnected L) :
    IsSimplyConnected (interior L) :=
  isSimplyConnected_interior_of_homotopyEquiv (nonempty_homotopyEquiv (L := L) h) hL

end InwardFlowData

end TauCeti
