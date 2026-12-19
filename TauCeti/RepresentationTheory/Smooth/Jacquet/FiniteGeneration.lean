/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Finite generation by compact translates

Let `G` be a topological group, `P` a subgroup of `G`, and `C` a compact subset with `G = P C`.
For a smooth representation `ρ` of `G`, the orbit `{ρ c v | c ∈ C}` of a vector `v` is finite.
Hence finitely many generators of a representation over `G` give finitely many `C`-translates
that generate the same representation over `P`. Jacquet restriction uses this reduction.

## Main results

* `Representation.finite_image_orbit`: for a smooth representation and a compact set `C`, the
  set `{ρ c v | c ∈ C}` is finite, for every vector `v`.
* `Representation.finite_iUnion_image_and_span_eq_top`: if the vectors `v i` generate `V` over `G`,
  and `G = P C` with `C` compact, then the `C`-translates of the `v i` form a finite set that
  generates `V` over `P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), for the setting of the Jacquet restriction that uses this reduction.
-/

public section

namespace Representation

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  [TopologicalSpace G] [IsTopologicalGroup G] {ρ : Representation A G V}

/-- For a smooth representation `ρ` and a compact set `C` of `G`, the set of translates
`ρ c v` with `c ∈ C` is finite, for every vector `v`. -/
theorem finite_image_orbit [IsSmooth ρ] {C : Set G} (hC : IsCompact C) (v : V) :
    ((fun c : G ↦ ρ c v) '' C).Finite := by
  have hV : (interior (ρ.stabilizer v : Set G)).Nonempty := by
    rw [(IsSmooth.isOpen_stabilizer (ρ := ρ) v).interior_eq]
    exact ⟨1, (ρ.stabilizer v).one_mem⟩
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates hC hV
  refine (t.finite_toSet.image fun g : G ↦ ρ g⁻¹ v).subset ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨g, hg, hgc⟩ := Set.mem_iUnion₂.1 (ht hc)
  have h1 : ρ (g * c) v = v := hgc
  refine ⟨g, hg, ?_⟩
  calc ρ g⁻¹ v = ρ g⁻¹ (ρ (g * c) v) := by rw [h1]
    _ = ρ (g⁻¹ * (g * c)) v := by simp only [map_mul, mul_apply_eq_comp]
    _ = ρ c v := by rw [inv_mul_cancel_left]

/-- **Finite generation reduces to compact translates.** Let `P` be a subgroup of `G` and `C` a
compact subset with `G = P C`. Let the vectors `v i` generate `V` over `G`. Then the set of
translates `ρ c (v i)` with `c ∈ C` is finite, and it generates `V` over `P`. -/
theorem finite_iUnion_image_and_span_eq_top [IsSmooth ρ] {P : Subgroup G} {C : Set G}
    (hC : IsCompact C) (hPC : ∀ g : G, ∃ p ∈ P, ∃ c ∈ C, g = p * c)
    {n : ℕ} (v : Fin n → V)
    (hv : Submodule.span A (Set.range fun x : G × Fin n ↦ ρ x.1 (v x.2)) = ⊤) :
    (⋃ i, (fun c : G ↦ ρ c (v i)) '' C).Finite ∧
      Submodule.span A
        (⋃ p ∈ P, (fun x ↦ ρ p x) '' (⋃ i, (fun c : G ↦ ρ c (v i)) '' C)) = ⊤ := by
  refine ⟨Set.finite_iUnion fun i ↦ finite_image_orbit hC (v i), ?_⟩
  set S := ⋃ i, (fun c : G ↦ ρ c (v i)) '' C with hS
  have key : ∀ (g : G) (i : Fin n),
      ρ g (v i) ∈ Submodule.span A (⋃ p ∈ P, (fun x ↦ ρ p x) '' S) := by
    intro g i
    obtain ⟨p, hp, c, hc, rfl⟩ := hPC g
    have hcS : ρ c (v i) ∈ S := by
      rw [hS]
      exact Set.mem_iUnion.2 ⟨i, c, hc, rfl⟩
    have hmul : ρ (p * c) (v i) = ρ p (ρ c (v i)) := by
      rw [map_mul, mul_apply_eq_comp]
    rw [hmul]
    exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨p, hp, ρ c (v i), hcS, rfl⟩)
  rw [eq_top_iff, ← hv, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact key x.1 x.2

end Representation
