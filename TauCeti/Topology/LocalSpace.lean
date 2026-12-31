/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic

/-!
# Local spaces

A topological space is local if it has a point to which all points specialize. The only open
neighbourhood of such a point is the whole space. So a space is local exactly when every open cover
of it has the whole space as a member; in particular the empty space, which has an empty cover, is
not local. A compact T0 space is local exactly when it has a unique closed point.

The main example is the prime spectrum of a local ring, where all points specialize to the closed
point (`IsLocalRing.specializes_closedPoint`).

## Main declarations

* `TauCeti.IsLocalSpace`: local spaces;
* `TauCeti.IsLocalSpace.connectedSpace`: the connectedness instance for local spaces;
* `TauCeti.isLocalSpace_iff_forall_univ_mem`: the characterization by open covers;
* `SpecializingMap.isLocalSpace`: locality from a subsingleton fibre over a common specialization;
* `Continuous.isLocalSpace_of_surjective` and `Homeomorph.isLocalSpace_iff`: transport of locality.
* `TauCeti.isLocalSpace_iff_existsUnique_isClosed_singleton`: the characterization by closed points.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Definition 4.1 and Proposition 4.2.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space is local if it has a point to which all points specialize. -/
class IsLocalSpace : Prop where
  exists_forall_specializes : ∃ x : X, ∀ y : X, y ⤳ x

variable (X) in
/-- A space is local exactly when it has a point to which all points specialize. -/
lemma isLocalSpace_iff : IsLocalSpace X ↔ ∃ x : X, ∀ y : X, y ⤳ x :=
  ⟨fun h ↦ h.exists_forall_specializes, fun h ↦ ⟨h⟩⟩

/-- The continuous surjective image of a local space is local. -/
theorem _root_.Continuous.isLocalSpace_of_surjective {Y : Type*} [TopologicalSpace Y]
    [IsLocalSpace X] {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f) :
    IsLocalSpace Y := by
  obtain ⟨x, hx⟩ := IsLocalSpace.exists_forall_specializes (X := X)
  refine (isLocalSpace_iff Y).mpr ⟨f x, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hs y
  exact (hx z).map hf

/-- A nonempty space is local if a specializing map has a subsingleton fibre over a point
to which every point of the target specializes. -/
theorem _root_.SpecializingMap.isLocalSpace {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : SpecializingMap f) [Nonempty X] {y : Y} (hy : ∀ y', y' ⤳ y)
    (hfib : (f ⁻¹' {y}).Subsingleton) : IsLocalSpace X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨z, _, hz⟩ := hf (hy (f x))
  refine (isLocalSpace_iff X).mpr ⟨z, fun w ↦ ?_⟩
  obtain ⟨v, hw, hv⟩ := hf (hy (f w))
  have hvz : v = z := hfib hv hz
  exact hvz ▸ hw

/-- Locality is invariant under homeomorphism. -/
theorem _root_.Homeomorph.isLocalSpace_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsLocalSpace X ↔ IsLocalSpace Y :=
  ⟨fun _ ↦ e.continuous.isLocalSpace_of_surjective e.surjective,
    fun _ ↦ e.symm.continuous.isLocalSpace_of_surjective e.symm.surjective⟩

/-- A local space is not empty. -/
instance (priority := 100) IsLocalSpace.nonempty [IsLocalSpace X] : Nonempty X :=
  (IsLocalSpace.exists_forall_specializes (X := X)).nonempty

variable (X) in
/-- **Local spaces and open covers.** A space is local exactly when every open cover of it has the
whole space as a member. -/
theorem isLocalSpace_iff_forall_univ_mem :
    IsLocalSpace X ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ → univ ∈ 𝒰 := by
  rw [isLocalSpace_iff]
  refine ⟨fun ⟨x, hx⟩ 𝒰 h𝒰 hc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨U, hU, hxU⟩ := mem_sUnion.1 (hc ▸ mem_univ x)
    exact eq_univ_of_forall (fun y ↦ (hx y).mem_open (h𝒰 U hU) hxU) ▸ hU
  · -- The proper open subsets do not cover the space, and a point outside them is as required.
    by_contra! hX
    refine (h {U | IsOpen U ∧ U ≠ univ} (fun U hU ↦ hU.1) (eq_univ_of_forall fun x ↦ ?_)).2 rfl
    obtain ⟨y, hy⟩ := hX x
    obtain ⟨U, hU, hxU, hyU⟩ := not_specializes_iff_exists_open.1 hy
    exact ⟨U, ⟨hU, fun h ↦ hyU (h ▸ mem_univ y)⟩, hxU⟩

/-- In a local T0 space the closed points are precisely the common specializations.
This pointwise criterion requires no compactness. -/
theorem IsLocalSpace.isClosed_singleton_iff [IsLocalSpace X] [T0Space X] {x : X} :
    IsClosed ({x} : Set X) ↔ ∀ y : X, y ⤳ x := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := IsLocalSpace.exists_forall_specializes (X := X)
    have e : z = x := (hz x).mem_closed h rfl
    exact e ▸ hz
  · exact fun h ↦ isClosed_of_closure_subset fun y hy ↦
      (h y).antisymm (specializes_iff_mem_closure.2 hy) |>.eq

variable (X) in
/-- **Local spaces and closed points.** A compact T0 space is local exactly when it has a unique
closed point. -/
theorem isLocalSpace_iff_existsUnique_isClosed_singleton [CompactSpace X] [T0Space X] :
    IsLocalSpace X ↔ ∃! x : X, IsClosed ({x} : Set X) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_forall_specializes
    exact ⟨x, IsLocalSpace.isClosed_singleton_iff.2 hx, fun y hy ↦
      ((hx y).mem_closed hy rfl).symm⟩
  · rintro ⟨x, _, hx⟩
    refine ⟨x, fun y ↦ ?_⟩
    obtain ⟨z, hz, hz'⟩ := isClosed_closure.exists_closed_singleton
      (closure_nonempty_iff.2 (singleton_nonempty y))
    exact specializes_iff_mem_closure.2 (hx z hz' ▸ hz)

/-- A local space is connected. -/
instance (priority := 100) IsLocalSpace.connectedSpace [IsLocalSpace X] : ConnectedSpace X := by
  obtain ⟨s, hs⟩ := IsLocalSpace.exists_forall_specializes (X := X)
  refine { toNonempty := ⟨s⟩, isPreconnected_univ := ?_ }
  exact isPreconnected_of_forall s fun x _ ↦
    ⟨closure {x}, Set.subset_univ _, specializes_iff_mem_closure.mp (hs x),
      subset_closure (Set.mem_singleton x), isPreconnected_singleton.closure⟩

end TauCeti
