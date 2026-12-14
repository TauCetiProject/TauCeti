/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Topology.Sheaves.KSheaf.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.Topology.Sets.Compacts

/-!
# Local vanishing for K-presheaves of modules

For a K-presheaf `G` of modules on a Hausdorff space whose values are colimits over compact
neighbourhoods (`TopCat.KPresheaf.coconeOfCompacts`), a class on a compact set vanishes near any
point where `G` vanishes. This is the local step behind the stalkwise vanishing theorems for
homotopy K-sheaves and for compact-cover Čech cohomology.

## Main results

* `TopCat.KPresheaf.exists_le_map_eq_zero`: if `G(K')` is zero, a class on a compact
  neighbourhood of `K'` vanishes on a smaller compact neighbourhood of `K'`.
* `TopCat.KPresheaf.exists_mem_nhds_map_inf_eq_zero`: if moreover `G(∅) = 0` and the stalk
  `G({p})` vanishes, a class on a compact set `K` restricts to zero on `K ∩ M` for some compact
  neighbourhood `M` of `p`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe w

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X] {R : Type w} [Ring R]

/-- If `G(K')` is the colimit of `G` over the compact neighbourhoods of `K'` and is subsingleton,
then a class on a compact neighbourhood `L` of `K'` vanishes on a smaller compact neighbourhood
of `K'`. -/
theorem exists_le_map_eq_zero {G : KPresheaf (ModuleCat.{w} R) X} {K' L : Compacts X}
    (hc : IsColimit (G.coconeOfCompacts K')) (hz : Subsingleton (G.obj (op K')))
    (hL : L ∈ K'.compactNhds) (y : G.obj (op L)) :
    ∃ M ∈ K'.compactNhds, ∃ hM : M ≤ L, (G.map (opHomOfLE hM)).hom y = 0 := by
  obtain ⟨⟨M, hM⟩, f, _, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ hc
    (i := op ⟨L, hL⟩) (j := op ⟨L, hL⟩) y 0 (hz.elim _ _)
  -- The diagram of `coconeOfCompacts K'` sends `f` to the restriction from `L` to `M`, so `hfg`
  -- says that `y` restricts to zero on `M`.
  refine ⟨M, hM, leOfHom f.unop, ?_⟩
  rw [mono_coe_functor_op_comp_map] at hfg
  simpa using hfg

/-- **Classes vanish near a point with zero stalk.** Let `G` be a K-presheaf of modules which
vanishes at `∅` and whose values are colimits over compact neighbourhoods. If the stalk `G({p})`
vanishes, then every class on a compact set `K` restricts to zero on `K ∩ M` for some compact
neighbourhood `M` of `p`. For `p ∈ K` this is the vanishing of the class in the stalk; for `p ∉ K`
any compact neighbourhood of `p` disjoint from `K` will do. -/
theorem exists_mem_nhds_map_inf_eq_zero {G : KPresheaf (ModuleCat.{w} R) X}
    (hbot : IsZero (G.obj (op ⊥)))
    (hcolim : ∀ K : Compacts X, Nonempty (IsColimit (G.coconeOfCompacts K))) {p : X}
    (hp : IsZero (G.obj (op {p}))) (K : Compacts X) (x : G.obj (op K)) :
    ∃ M : Compacts X, (M : Set X) ∈ 𝓝 p ∧
      (G.map (opHomOfLE (inf_le_left : K ⊓ M ≤ K))).hom x = 0 := by
  by_cases hpK : p ∈ K
  · -- `x` is the restriction of a class `y` on a compact neighbourhood `L` of `K`
    obtain ⟨⟨L, hL⟩, y, rfl⟩ := Concrete.isColimit_exists_rep _ (hcolim K).some x
    rw [coconeOfCompacts_ι_app]
    have hLp : L ∈ ({p} : Compacts X).compactNhds := by
      intro q
      rw [(Compacts.mem_singleton _ _).1 q.property]
      exact hL ⟨p, hpK⟩
    -- `y` vanishes on a compact neighbourhood `M` of `p`, since the stalk at `p` does
    obtain ⟨M, hMp, hML, hy⟩ := exists_le_map_eq_zero (hcolim {p}).some
      (ModuleCat.subsingleton_of_isZero hp) hLp y
    refine ⟨M, hMp ⟨p, (Compacts.mem_singleton _ _).2 rfl⟩, ?_⟩
    -- restricting from `L` to `K ∩ M` factors through `M`
    refine (map_opHomOfLE_comp_map_opHomOfLE_apply G (Compacts.subset_of_mem_compactNhds hL)
      inf_le_left y).trans ?_
    rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G hML inf_le_right, hy, map_zero]
  · obtain ⟨M, hM, hMK, hMc⟩ :=
      local_compact_nhds (K.isCompact.isClosed.isOpen_compl.mem_nhds hpK)
    refine ⟨⟨M, hMc⟩, hM, ?_⟩
    have hKM : K ⊓ ⟨M, hMc⟩ = ⊥ := Compacts.ext <| by
      simpa [Compacts.coe_inf, Set.disjoint_iff_inter_eq_empty] using
        (disjoint_compl_right (a := (K : Set X))).mono_right hMK
    have hz : IsZero (G.obj (op (K ⊓ ⟨M, hMc⟩))) := by
      rw [hKM]
      exact hbot
    exact (ModuleCat.subsingleton_of_isZero hz).elim _ _

end TopCat.KPresheaf
