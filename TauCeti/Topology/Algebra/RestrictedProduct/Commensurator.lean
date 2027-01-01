/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Topology.Algebra.RestrictedProduct.Away.Split

import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.Commensurable

/-!
# The commensurator of the integral points of a restricted product

In the restricted product `Πʳ i, [G i, U i]` of groups with respect to subgroups `U i`, the
commensurator of `∏ U i` consists of the elements whose coordinate at every `i` commensurates `U i`.
No finiteness of the index type is needed, since almost all coordinates of an element lie in `U i`.
In the full product this fails: if infinitely many of the indices `[U i : U i ∩ g_i (U i) g_i⁻¹]`
are larger than `1`, then `g` does not commensurate `∏ U i`.

So if `G i` commensurates `U i` for every `i`, then `∏ U i` and the restricted product form a Hecke
pair. An example is `∏_p GL_n(ℤ_p)` in the group of points of `GL_n` over the finite adeles of `ℚ`.

## Main results

* `TauCeti.restrictedProductSplit_mem_prod_integralSubgroup_iff`: the splitting of a restricted
  product at a finite set of indices splits the subgroup of integral points.
* `TauCeti.commensurator_integralSubgroup`: the commensurator of `∏ U i`.

## References

* A. Weil, *Basic Number Theory*.
-/

public section

open Set Subgroup
open scoped Pointwise RestrictedProduct

namespace TauCeti

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (U : ∀ i, Subgroup (G i))

/-- The splitting of a restricted product at a finite set `T` of indices carries `∏ i, U i` to the
product of `∏ i ∈ T, U i` and `∏ i ∉ T, U i`. -/
@[simp]
theorem restrictedProductSplit_mem_prod_integralSubgroup_iff (T : Finset ι)
    (x : Πʳ i, [G i, (U i : Set (G i))]) :
    restrictedProductSplit U T x ∈ (Subgroup.pi univ fun i : T ↦ U i).prod
        (integralSubgroup fun i : {i // i ∉ T} ↦ U i) ↔ x ∈ integralSubgroup U := by
  simp only [Subgroup.mem_prod, Subgroup.mem_pi, mem_univ, true_implies, mem_integralSubgroup,
    restrictedProductSplit_apply_fst, restrictedProductSplit_apply_snd]
  exact ⟨fun h i ↦ by_cases (fun hi : i ∈ T ↦ h.1 ⟨i, hi⟩) fun hi ↦ h.2 ⟨i, hi⟩,
    fun h ↦ ⟨fun i ↦ h i, fun i ↦ h i⟩⟩

/-- The commensurator of `∏ i, U i`, computed after splitting at a finite set of indices. -/
private theorem mem_commensurator_integralSubgroup_iff_split (T : Finset ι)
    (x : Πʳ i, [G i, (U i : Set (G i))]) :
    x ∈ Commensurable.commensurator (integralSubgroup U) ↔
      (∀ i : T, x i ∈ Commensurable.commensurator (U i)) ∧ (restrictedProductSplit U T x).2 ∈
        Commensurable.commensurator (integralSubgroup fun i : {i // i ∉ T} ↦ U i) := by
  have hmap : (integralSubgroup U).map (restrictedProductSplit U T).toMonoidHom =
      (Subgroup.pi univ fun i : T ↦ U i).prod (integralSubgroup fun i : {i // i ∉ T} ↦ U i) := by
    ext y
    rw [mem_map_equiv,
      ← restrictedProductSplit_mem_prod_integralSubgroup_iff, MulEquiv.apply_symm_apply]
  rw [← Commensurable.comap_commensurator_map (f := (restrictedProductSplit U T).toMonoidHom)
    (restrictedProductSplit U T).injective, hmap, Commensurable.commensurator_prod,
    Commensurable.commensurator_pi, mem_comap, Subgroup.mem_prod, Subgroup.mem_pi]
  simp

/-- **The commensurator of the integral points of a restricted product** consists of the elements
whose coordinate at every index `i` commensurates `U i`. -/
theorem commensurator_integralSubgroup :
    Commensurable.commensurator (integralSubgroup U) =
      integralSubgroupOf U fun i ↦ Commensurable.commensurator (U i) := by
  ext x
  rw [mem_integralSubgroupOf]
  refine ⟨fun hx i ↦ ((mem_commensurator_integralSubgroup_iff_split U {i} x).mp hx).1
    ⟨i, Finset.mem_singleton_self i⟩, fun hx ↦ ?_⟩
  -- outside the finite set of indices where `x` is not integral, `x` lies in the subgroup itself
  refine (mem_commensurator_integralSubgroup_iff_split U
    (Filter.eventually_cofinite.mp x.eventually).toFinset x).mpr
      ⟨fun i ↦ hx i, le_commensurator _ <| (mem_integralSubgroup _ _).mpr fun i ↦ ?_⟩
  simpa using i.property

end TauCeti
