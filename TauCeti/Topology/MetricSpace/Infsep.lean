/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Infsep

/-!
# Uniform separation of the images of finite sets

If `f` is injective on a finite set `S`, then the points `f x`, `x ∈ S`, are uniformly apart:
there is `ρ > 0` such that two points of `S` whose images are within `ρ` of each other are equal
(`Set.Finite.exists_pos_forall_eq_of_dist_lt`). When the image has at least two points, `ρ` is
its minimal separation `Set.infsep`.
-/

public section

open Set

/-- **The images of finitely many points are uniformly apart.** If `f` is injective on a finite
set `S`, then there is `ρ > 0` such that any two points of `S` whose images under `f` are within
`ρ` of each other are equal. -/
theorem Set.Finite.exists_pos_forall_eq_of_dist_lt {α F : Type*} [MetricSpace F] {S : Set α}
    (hS : S.Finite) {f : α → F} (hf : S.InjOn f) :
    ∃ ρ > 0, ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < ρ → x = y := by
  rcases (f '' S).subsingleton_or_nontrivial with h | h
  · exact ⟨1, one_pos, fun x hx y hy _ ↦
      hf hx hy (h (mem_image_of_mem f hx) (mem_image_of_mem f hy))⟩
  · refine ⟨(f '' S).infsep, (hS.image f).infsep_pos_iff_nontrivial.2 h,
      fun x hx y hy hd ↦ ?_⟩
    by_contra hxy
    exact hd.not_ge (infsep_le_dist_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      fun h ↦ hxy (hf hx hy h))
