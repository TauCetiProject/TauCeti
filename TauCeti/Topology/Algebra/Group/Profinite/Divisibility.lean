/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Divisibility in profinite groups

In a profinite group only the identity has roots of every positive order. The roots need
not be compatible. In particular, to show that a class in a profinite abelianization is
trivial it suffices to realize it as an `n`-th power separately for each positive `n`.
-/

public section

namespace TauCeti

/-- An element of a profinite group admitting roots of every positive order is trivial. -/
theorem eq_one_of_forall_exists_pow_eq_of_profinite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {x : G}
    (hx : ∀ n : ℕ+, ∃ y : G, y ^ (n : ℕ) = x) : x = 1 := by
  refine Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
  obtain ⟨y, rfl⟩ :=
    hx ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  exact U.toSubgroup.pow_index_mem y

/-- In a profinite abelian group the intersection of the images of all positive power
maps is trivial. -/
theorem iInf_range_powMonoidHom_eq_bot (A : Type*) [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] :
    ⨅ n : ℕ+, (powMonoidHom (n : ℕ) : A →* A).range = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  apply eq_one_of_forall_exists_pow_eq_of_profinite
  intro n
  simpa only [powMonoidHom_apply] using
    MonoidHom.mem_range.mp (Subgroup.mem_iInf.mp hx n)

end TauCeti
