/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sober

/-!
# Specializing maps and density of the kernel image

For a specializing map, let `U` be stable under generalization. If points outside
`U` over `s` have no strict generizations outside `U`, then `U` contains every
fibre over a strict generization of `s`.

For any map to an irreducible quasi-sober space, the kernel image of a set
containing the generic fibre is dense.
-/

public section

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- For a specializing map and a set `U` stable under generalization, isolation among
generizations outside `U` over `s` forces every point over a strict generization of `s`
to belong to `U`. -/
theorem SpecializingMap.mem_of_strict_specializes (hf : SpecializingMap f)
    {U : Set X} (hU : StableUnderGeneralization U) {s : Y}
    (h : ∀ y, f y = s → y ∉ U → ∀ x, x ⤳ y → x ≠ y → x ∈ U)
    {x : X} (hx : f x ⤳ s) (hne : f x ≠ s) : x ∈ U := by
  obtain ⟨y, hxy, hy⟩ := hf hx
  by_contra hn
  exact hn (h y hy (fun hm ↦ hn (hU hxy hm)) x hxy (fun e ↦ hne (e ▸ hy)))

variable [QuasiSober Y] [IrreducibleSpace Y]

/-- For a specializing map, a set stable under generalization contains the
generic fibre if points outside it over one non-generic point have no strict
generizations outside it. -/
theorem SpecializingMap.preimage_genericPoint_subset_of_isolated (hf : SpecializingMap f)
    {U : Set X} (hU : StableUnderGeneralization U) {s : Y} (hs : s ≠ genericPoint Y)
    (h : ∀ y, f y = s → y ∉ U → ∀ x, x ⤳ y → x ≠ y → x ∈ U) :
    f ⁻¹' {genericPoint Y} ⊆ U := by
  intro x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  exact hf.mem_of_strict_specializes hU h (hx.symm ▸ genericPoint_specializes s) (hx ▸ hs.symm)

omit [TopologicalSpace X] in
/-- If a set contains the generic fibre, the largest set whose preimage lies in it
is dense in the base. -/
theorem Set.dense_kernImage_of_preimage_genericPoint_subset
    {U : Set X} (hg : f ⁻¹' {genericPoint Y} ⊆ U) : Dense (Set.kernImage f U) :=
  fun y ↦ closure_mono (Set.subset_kernImage_iff.mpr hg) (genericPoint_specializes y).mem_closure
