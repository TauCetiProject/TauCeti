/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Fundamental groups of Serre fibrations

Exactness at π₁(B) gives surjectivity of the projection on fundamental groups when π₀(F)
is trivial (`TauCeti.TopCat.surjective_fundamentalGroupMap_of_mem_serreFibrations`). Thus
simple connectedness descends along a surjective Serre fibration with path-connected fibre
(`TauCeti.TopCat.simplyConnectedSpace_base_of_mem_serreFibrations`).

Exactness at `π₁(E)` is restated for fundamental groups: the image of `π₁(F)` in `π₁(E)` is the
kernel of the projection (`TauCeti.TopCat.range_fundamentalGroupMap_fiberι_eq_ker`, and
`TauCeti.TopCat.range_mapOfEq_fiberι_eq_ker` with base points named freely).

The corresponding results for locally trivial maps between arbitrary spaces are in
`TauCeti.Topology.Homotopy.SerreFibration.TotalSpace`.
-/

public section

open Bundle CategoryTheory Function
open scoped Topology.Homotopy

namespace TauCeti.TopCat

universe u

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (x : E)

/-- A Serre fibration with path-connected fiber at the basepoint induces a surjection
on fundamental groups. -/
theorem surjective_fundamentalGroupMap_of_mem_serreFibrations
    (hp : serreFibrations p) [PathConnectedSpace (p.fiber (p x))] :
    Surjective (FundamentalGroup.map p.hom x) := by
  let e : p.fiber (p x) := ⟨x, rfl⟩
  have : Subsingleton (HomotopyGroup (Fin 0) (p.fiber (p x)) e) :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (N := Fin 0) e).1 inferInstance
  have hsurj : Surjective (HomotopyGroup.map (N := Fin 1) p.hom (rfl : p x = p x)) := by
    rw [HomotopyGroup.map_eq_congrEquiv_symm_comp p.hom rfl (finSuccEquiv 0),
      Equiv.comp_surjective, Equiv.surjective_comp]
    exact surjective_homotopyGroupMap_of_subsingleton (N := Fin 0) hp (e := e)
  rw [← FundamentalGroup.mapOfEq_rfl,
    ← HomotopyGroup.surjective_map_iff_surjective_mapOfEq]
  exact hsurj

/-- The base of a surjective Serre fibration with simply connected total space and a
path-connected fibre is simply connected. -/
theorem simplyConnectedSpace_base_of_mem_serreFibrations (hp : serreFibrations p)
    (hsurj : Function.Surjective p) (b : B) [SimplyConnectedSpace E]
    [PathConnectedSpace (p.fiber b)] : SimplyConnectedSpace B := by
  obtain ⟨x, rfl⟩ := hsurj b
  exact p.hom.simplyConnectedSpace_of_surjective_fundamentalGroupMap hsurj x
    (surjective_fundamentalGroupMap_of_mem_serreFibrations x hp)

/-! ### Exactness on fundamental groups -/

section Exact

variable {b : B}

/-- **Exactness at `π₁(E)`**, with the base points of `E` and `B` named freely: for a Serre
fibration `p : E → B`, the image of the fundamental group of a fibre in `π₁(E, x)` is the kernel of
the map `π₁(E, x) → π₁(B, b)` induced by `p`. -/
theorem range_mapOfEq_fiberι_eq_ker (hp : serreFibrations p)
    (e : p.fiber b) {x : E} (hx : p.fiberι b e = x) (hb : p x = b) :
    (FundamentalGroup.mapOfEq (p.fiberι b).hom hx).range =
      (FundamentalGroup.mapOfEq p.hom hb).ker := by
  obtain rfl : e.val = x := (TopCat.Hom.fiberι_apply p b e).symm.trans hx
  ext a
  obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective a
  rw [MonoidHom.mem_ker, ← HomotopyGroup.pi1MulEquivFundamentalGroup_map,
    MulEquiv.map_eq_one_iff, _root_.HomotopyGroup.one_def,
    ← mem_range_homotopyGroupMap_fiberι_iff hp, MonoidHom.mem_range, Set.mem_range,
    HomotopyGroup.pi1MulEquivFundamentalGroup.surjective.exists]
  simp only [← HomotopyGroup.pi1MulEquivFundamentalGroup_map, EmbeddingLike.apply_eq_iff_eq]

/-- **Exactness at `π₁(E)`.** For a Serre fibration `p : E → B`, the image of the fundamental group
of a fibre in `π₁(E)` is the kernel of the map induced by `p`. -/
theorem range_fundamentalGroupMap_fiberι_eq_ker (hp : serreFibrations p) (e : p.fiber b) :
    (FundamentalGroup.map (p.fiberι b).hom e).range =
      (FundamentalGroup.map p.hom (p.fiberι b e)).ker := by
  have hb : p (p.fiberι b e) = b :=
    (congrArg p (TopCat.Hom.fiberι_apply p b e)).trans (Set.mem_singleton_iff.1 e.property)
  rw [← FundamentalGroup.mapOfEq_rfl, range_mapOfEq_fiberι_eq_ker hp e rfl hb,
    FundamentalGroup.ker_mapOfEq]

end Exact

end TauCeti.TopCat
