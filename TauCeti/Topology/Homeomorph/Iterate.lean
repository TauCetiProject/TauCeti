/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Logic.Function.Iterate

/-!
# Covering compact sets by iterates of a neighborhood

If the inverse iterates of a homeomorphism converge pointwise to a common point, then
the forward images of a neighborhood of that point cover the space. When the inverse
maps the neighborhood into itself, one forward image covers any given compact set.
-/

public section

open Filter Set
open scoped Topology

namespace Homeomorph

/-- Suppose every orbit of `e.symm` tends to `p`, and `e.symm` maps a neighborhood `B`
of `p` into itself. Then each compact set lies in the interior of some image `e^[n] '' B`. -/
theorem exists_subset_interior_image_iterate {X : Type*} [TopologicalSpace X] (e : X ≃ₜ X)
    {p : X} {B : Set X} (he : ∀ x, Tendsto (fun n ↦ e.symm^[n] x) atTop (𝓝 p))
    (hp : B ∈ 𝓝 p) (hB : MapsTo e.symm B B) {K : Set X} (hk : IsCompact K) :
    ∃ n : ℕ, K ⊆ interior (e^[n] '' B) := by
  have hall : K ⊆ ⋃ n, interior (e^[n] '' B) := by
    intro x _
    obtain ⟨n, hn⟩ := ((he x).eventually (eventually_mem_set.mpr
      (interior_mem_nhds.mpr hp))).exists
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [congrFun (Set.image_eq_preimage_of_inverse
      (Function.LeftInverse.iterate (g := e.symm) (f := e) e.symm_apply_apply n)
      (Function.RightInverse.iterate (g := e.symm) (f := e) e.apply_symm_apply n)) B]
    exact (isOpen_interior.preimage (e.symm.continuous.iterate n)).subset_interior_iff.mpr
      (preimage_mono interior_subset) hn
  have hm := Function.LeftInverse.monotone_image_iterate (f := e) (g := e.symm)
    e.apply_symm_apply hB
  have hmono : Monotone (fun n ↦ interior (e^[n] '' B)) :=
    fun _ _ hn ↦ interior_mono (hm hn)
  exact hk.elim_directed_cover _ (fun _ ↦ isOpen_interior) hall hmono.directed_le

end Homeomorph
