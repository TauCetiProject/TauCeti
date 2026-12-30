/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fintype.Pi
public import TauCeti.Logic.Equiv.Fin.Rotate
public import TauCeti.Topology.JordanCurve.Path
import TauCeti.Topology.Path.Basic

/-!
# Jordan curves from finite circuits of arcs

`TauCeti.isJordanCurve_iUnion_range_of_cycle` recognizes a simple closed curve built from a finite
cycle of injective arcs using just the cyclic vertex data and the pairwise intersections of the
arcs. The criterion includes the two-arc cycle, whose arcs share both endpoints.

The public low-dimensional topology formalization also uses the two-arc gluing theorem in its
extraction of a Jordan curve from two paths.
[TwoPathJordanExtraction](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Topology/TwoPathJordanExtraction.lean#L115)
-/

public section

open Function Set

namespace TauCeti

/-- In a Hausdorff space, consider at least two distinct vertices in cyclic order, with an
injective path from each vertex to its successor under `finRotate`. If paths at distinct indices
meet only at common endpoints, the union of all the path ranges is a Jordan curve. -/
theorem isJordanCurve_iUnion_range_of_cycle {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (c : Fin (n + 2) → X) (hc : Injective c)
    (γ : ∀ i, Path (c i) (c (finRotate (n + 2) i))) (hγ : ∀ i, Injective (γ i))
    (hmeet : ∀ ⦃i j⦄, i ≠ j → range (γ i) ∩ range (γ j) ⊆ {c i, c (finRotate (n + 2) i)}) :
    IsJordanCurve (⋃ i, range (γ i)) := by
  let edges (i : Fin (n + 1)) : Path (c i.castSucc) (c i.succ) :=
    (γ i.castSucc).cast rfl (congrArg c (Fin.finRotate_castSucc i).symm)
  have hcoe (i : Fin (n + 1)) : ⇑(edges i) = γ i.castSucc := Path.cast_coe _ _ _
  have hchain (i j : Fin (n + 1)) (hij : i < j) :
      range (edges i) ∩ range (edges j) = if (i : ℕ) + 1 = j then {c i.succ} else ∅ := by
    refine Subset.antisymm ?_ ?_
    · intro p hp
      rw [hcoe, hcoe] at hp
      have hij' := (Fin.castSucc_lt_castSucc_iff.mpr hij).ne
      have hi := hmeet hij' hp
      have hj := hmeet hij'.symm ⟨hp.2, hp.1⟩
      simp only [Fin.finRotate_castSucc, mem_insert_iff, mem_singleton_iff] at hi hj
      -- Along the chain, the only possible common vertex is the end of `i` and start of `j`.
      have hpi : p = c i.succ := hi.resolve_left fun hpi ↦
        hj.elim (fun hpj ↦ hij' (hc (hpi.symm.trans hpj)))
          (fun hpj ↦ (Fin.castSucc_lt_succ_iff.mpr hij.le).ne (hc (hpi.symm.trans hpj)))
      have hpj : p = c j.castSucc := hj.resolve_right fun hpj ↦
        (Fin.succ_lt_succ_iff.mpr hij).ne (hc (hpi.symm.trans hpj))
      have hadj : (i : ℕ) + 1 = j := congrArg Fin.val (hc (hpi.symm.trans hpj))
      simpa only [ite_eq_left hadj, mem_singleton_iff] using hpi
    · split_ifs with hadj
      · rw [singleton_subset_iff]
        have hindex : i.succ = j.castSucc := Fin.ext hadj
        exact ⟨(edges i).target_mem_range, hindex.symm ▸ (edges j).source_mem_range⟩
      · exact empty_subset _
  obtain ⟨α, hα, hrα⟩ := Path.exists_injective_path_of_chain c edges
    (fun i ↦ by simpa only [hcoe] using hγ i.castSucc) hchain
  simp only [hcoe] at hrα
  let β : Path (c 0) (c (Fin.last (n + 1))) :=
    (γ (Fin.last (n + 1))).symm.cast (congrArg c finRotate_last.symm) rfl
  have hcoeβ : ⇑β = (γ (Fin.last (n + 1))).symm := Path.cast_coe _ _ _
  have hβ : Injective β := hcoeβ.symm ▸ Path.injective_symm_iff.mpr (hγ _)
  have hrβ : range β = range (γ (Fin.last (n + 1))) := by
    rw [hcoeβ, Path.symm_range]
  have hinter : range α ∩ range β = {c 0, c (Fin.last (n + 1))} := by
    refine Subset.antisymm ?_ (pair_subset_iff.mpr
      ⟨⟨α.source_mem_range, β.source_mem_range⟩, ⟨α.target_mem_range, β.target_mem_range⟩⟩)
    rw [hrα, hrβ]
    rintro p ⟨hp, hp'⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have hm := hmeet (Fin.castSucc_ne_last i).symm ⟨hp', hi⟩
    simpa only [finRotate_last, pair_comm] using hm
  rw [iUnion_fin_add_one_eq_iUnion_castSucc (fun i ↦ range (γ i)), Function.comp_def, ← hrα, ← hrβ]
  exact isJordanCurve_range_union_range_of_inter_eq_pair hα hβ hinter

end TauCeti
