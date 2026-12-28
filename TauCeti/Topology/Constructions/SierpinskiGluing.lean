/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Taut

/-!
# Gluing two-point spaces along a generic point

If every point of a compact set has a finite neighborhood relative to that set, the set is finite.
A space in which every point has a finite neighborhood is quasi-separated.

Suppose every pair `{η, x}` is open, including the singleton obtained when `x = η`.
A compact subset lies in finitely many of these two-point charts, so it is finite.
Thus the space is quasi-separated. If the space is infinite and `η` is generic,
the compact open singleton `{η}` has noncompact closure, so the space is not taut.
-/

public section

open Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- A compact set is finite if each of its points has a finite neighborhood relative to the set. -/
theorem IsCompact.finite_of_finite_nhdsWithin {s : Set X} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, U.Finite) : s.Finite := by
  choose U hU hfin using h
  obtain ⟨t, ht⟩ := hs.elim_nhdsWithin_subcover' U hU
  exact (t.finite_toSet.biUnion (t := fun x : s ↦ U x x.property)
    fun x _ ↦ hfin x x.property).subset ht

/-- A space in which every point has a finite neighborhood is quasi-separated. -/
theorem TauCeti.quasiSeparatedSpace_of_finite_nhds (h : ∀ x : X, ∃ U ∈ 𝓝 x, U.Finite) :
    QuasiSeparatedSpace X where
  inter_isCompact _ V _ hU _ _ :=
    ((hU.finite_of_finite_nhdsWithin fun x _ ↦ by
      obtain ⟨W, hW, hf⟩ := h x
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, hf⟩).inter_of_left V).isCompact

variable {η : X}

/-- A compact set is finite if every point in it lies in an open pair with a fixed point. -/
theorem IsCompact.finite_of_isOpen_pair {s : Set X} (hs : IsCompact s)
    (ho : ∀ x ∈ s, IsOpen ({η, x} : Set X)) : s.Finite := by
  exact hs.finite_of_finite_nhdsWithin fun x hx ↦
    ⟨{η, x}, mem_nhdsWithin_of_mem_nhds ((ho x hx).mem_nhds (mem_insert_of_mem _ rfl)),
      (finite_singleton x).insert η⟩

/-- A space covered by open pairs with one common point is quasi-separated. -/
theorem TauCeti.quasiSeparatedSpace_of_isOpen_pair (ho : ∀ x : X, IsOpen ({η, x} : Set X)) :
    QuasiSeparatedSpace X :=
  TauCeti.quasiSeparatedSpace_of_finite_nhds fun x ↦
    ⟨{η, x}, (ho x).mem_nhds (mem_insert_of_mem _ rfl), (finite_singleton x).insert η⟩

/-- In an infinite space with open two-point charts around a common generic point,
the closure of the open singleton at that point obstructs tautness. -/
theorem TauCeti.not_tautSpace_of_isOpen_pair [Infinite X]
    (ho : ∀ x : X, IsOpen ({η, x} : Set X)) (hη : closure ({η} : Set X) = univ) :
    ¬ TauCeti.TautSpace X := by
  intro h
  have hηo : IsOpen ({η} : Set X) := by simpa using ho η
  have hc := TauCeti.TautSpace.isCompact_closure_of_isOpen hηo isCompact_singleton
  rw [hη] at hc
  exact infinite_univ (hc.finite_of_isOpen_pair fun x _ ↦ ho x)
