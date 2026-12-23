/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sober

/-!
# Open sets over strict generizations

For a specializing map, if the points of the complement over `s` have no strict
generizations in the complement, then the open set contains every fibre over a
strict generization of `s`. For a closed map, an open set containing the generic
fibre contains the preimage of a dense open.
-/

public section

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- For a specializing map, isolation among generizations outside `U` over `s`
forces every point over a strict generization of `s` to belong to `U`. -/
theorem SpecializingMap.mem_of_strict_specializes (hf : SpecializingMap f)
    {U : Set X} (hU : IsOpen U) {s : Y}
    (h : ∀ y, f y = s → y ∉ U → ∀ x, x ⤳ y → x ≠ y → x ∈ U)
    {x : X} (hx : f x ⤳ s) (hne : f x ≠ s) : x ∈ U := by
  obtain ⟨y, hxy, hy⟩ := hf hx
  by_contra hn
  exact hn (h y hy (fun hm ↦ hn (hxy.mem_open hU hm)) x hxy (fun e ↦ hne (e ▸ hy)))

variable [QuasiSober Y] [IrreducibleSpace Y]

/-- For a specializing map, an open set contains the generic fibre if points outside
it over one non-generic point have no strict generizations outside it. -/
theorem SpecializingMap.preimage_genericPoint_subset_of_isolated (hf : SpecializingMap f)
    {U : Set X} (hU : IsOpen U) {s : Y} (hs : s ≠ genericPoint Y)
    (h : ∀ y, f y = s → y ∉ U → ∀ x, x ⤳ y → x ≠ y → x ∈ U) :
    f ⁻¹' {genericPoint Y} ⊆ U := by
  intro x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact hf.mem_of_strict_specializes hU h (hx.symm ▸ genericPoint_specializes s) (hx ▸ hs.symm)

/-- For a closed map to an irreducible quasi-sober space, the largest set whose
preimage lies in an open containing the generic fibre is dense and open. -/
theorem IsClosedMap.isOpen_and_dense_kernImage (hf : IsClosedMap f)
    {U : Set X} (hU : IsOpen U) (hg : f ⁻¹' {genericPoint Y} ⊆ U) :
    IsOpen (Set.kernImage f U) ∧ Dense (Set.kernImage f U) := by
  have ho := isClosedMap_iff_kernImage.mp hf hU
  exact ⟨ho, ho.dense ⟨genericPoint Y, Set.singleton_subset_iff.mp
    (Set.subset_kernImage_iff.mpr hg)⟩⟩
