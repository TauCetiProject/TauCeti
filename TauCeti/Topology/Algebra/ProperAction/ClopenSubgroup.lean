/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Clopen subgroups containing a stabilizer of a proper action

Let a topological group `G` act properly on a topological space `X`, and let `N` be an open and
closed subgroup of `G` which contains the stabilizer of a point `x`. The orbit of `x` is then the
disjoint union of the closed sets `N • x` and `Nᶜ • x`. If `N` also contains a subgroup `K`, their
images in the space of orbits of `K` are closed and disjoint as well. So `N = G` as soon as the
image of the orbit of `x` in the space of orbits of `K` is connected, even if the orbit itself is
not.

## Main results

* `ProperSMul.eq_top_of_isClopen_of_isPreconnected_image`: an open and closed subgroup containing
  the stabilizer of `x` and `K` is the whole group if the image of the orbit of `x` in the space of
  orbits of `K` is preconnected.
-/

public section

open Set Topology

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ProperSMul G X]

/-- **Open and closed subgroups containing a stabilizer.** For a proper action of `G`, let `N` be an
open and closed subgroup which contains the stabilizer of `x` and a subgroup `K`. If the image of
the orbit of `x` in the space of orbits of `K` is preconnected, then `N` is the whole group: this
image is the disjoint union of the closed images of `N • x` and of `Nᶜ • x`. -/
@[to_additive /-- **Open and closed additive subgroups containing a stabilizer.** For a proper
additive action of `G`, let `N` be an open and closed additive subgroup which contains the
stabilizer of `x` and an additive subgroup `K`. If the image of the orbit of `x` in the space of
orbits of `K` is preconnected, then `N` is the whole group. -/]
theorem eq_top_of_isClopen_of_isPreconnected_image {K N : Subgroup G}
    (hN : IsClopen (N : Set G)) (hKN : K ≤ N) {x : X} (hxN : MulAction.stabilizer G x ≤ N)
    (hconn : IsPreconnected (Quotient.mk (MulAction.orbitRel K X) '' MulAction.orbit G x)) :
    N = ⊤ := by
  -- For `C = N` and its complement, `C • x` is closed in `X` and a union of orbits of `K`.
  have hclosed {C : Set G} (hC : IsClosed C) (hCK : ∀ k ∈ K, ∀ g ∈ C, k * g ∈ C) :
      IsClosed (Quotient.mk (MulAction.orbitRel K X) '' ((· • x) '' C)) := by
    refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
    convert (isProperMap_smul_const x).isClosedMap C hC using 1
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨_, ⟨g, hg, rfl⟩, hy⟩
    obtain ⟨k, rfl⟩ := TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hy
    exact ⟨k * g, hCK k k.property g hg, mul_smul _ _ _⟩
  refine eq_top_iff.2 fun g _ ↦ by_contra fun hg ↦ ?_
  obtain ⟨_, -, ⟨_, ⟨a, ha, rfl⟩, haq⟩, _, ⟨b, hb, rfl⟩, hbq⟩ :=
    isPreconnected_closed_iff.1 hconn _ _
      (hclosed hN.isClosed fun k hk g hg ↦ mul_mem (hKN hk) hg)
      (hclosed hN.compl.isClosed fun k hk g hg hkg ↦
        hg ((Subgroup.mul_mem_cancel_left N (hKN hk)).1 hkg))
      (by
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        by_cases hg : g ∈ N
        exacts [.inl ⟨_, ⟨g, hg, rfl⟩, rfl⟩, .inr ⟨_, ⟨g, hg, rfl⟩, rfl⟩])
      ⟨_, ⟨_, ⟨1, rfl⟩, rfl⟩, _, ⟨1, one_mem N, rfl⟩, rfl⟩
      ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
  -- If `k • a • x = b • x` with `k ∈ K` and `a ∈ N`, then `b ∈ N`, since `G_x ≤ N`.
  obtain ⟨k, hk⟩ := TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1
    (haq.trans hbq.symm)
  have hka : (k : G) * a ∈ N := mul_mem (hKN k.property) ha
  refine hb ((Subgroup.mul_mem_cancel_left N (inv_mem hka)).1 (hxN ?_))
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul]
  exact hk.symm

end ProperSMul
