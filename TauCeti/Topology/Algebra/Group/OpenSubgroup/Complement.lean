/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# The topological splitting along a complement of an open subgroup

Let `H` and `K` be complementary subgroups of a topological group `G`, so that every `g ∈ G` is
uniquely a product `h * k` with `h ∈ H` and `k ∈ K` (`Subgroup.IsComplement.equiv`). The
`K`-component of `g` only depends on the right coset `H * g`. When `H` is open, its right cosets
are open, so the `K`-component is locally constant
(`Subgroup.IsComplement'.isLocallyConstant_equiv_snd`), and the decomposition `g ↦ (h, k)` is a
homeomorphism `G ≃ₜ H × K` (`Subgroup.IsComplement'.homeomorphOfIsOpen`). The complement `K` is
then discrete (`Subgroup.IsComplement'.discreteTopology`), since each right coset `H * k` is an
open set meeting `K` only in `k`: as a space, `G` is a disjoint union of copies of `H` indexed by
`K`.

A typical case is a group `G` with an open subgroup `H` of index two and an element of order two
outside `H` (`Subgroup.isComplement'_zpowers_of_index_eq_two`). Then `G` is homeomorphic to two
disjoint copies of `H`, so the homotopy type of `G` is determined by that of `H`.

## Main results

* `Subgroup.IsComplement'.isLocallyConstant_equiv_snd`: for a complement `K` of an open subgroup
  `H`, the `K`-component of an element is locally constant.
* `Subgroup.IsComplement'.discreteTopology`: a complement of an open subgroup is discrete.
* `Subgroup.IsComplement'.homeomorphOfIsOpen`: the decomposition `G ≃ H × K` along a complement of
  an open subgroup is a homeomorphism.
-/

public section

namespace Subgroup.IsComplement'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}

/-- **The complement component is locally constant.** If `K` is a complement of an open subgroup
`H`, the `K`-component of `g` in the decomposition `g = h * k` is locally constant in `g`: it only
depends on the right coset `H * g`, which is open. -/
theorem isLocallyConstant_equiv_snd (h : H.IsComplement' K) (hH : IsOpen (H : Set G)) :
    IsLocallyConstant fun g ↦ (h.equiv g).2 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_
  have hopen : IsOpen {g' : G | g * g'⁻¹ ∈ H} :=
    hH.preimage (continuous_const.mul continuous_inv)
  filter_upwards [hopen.mem_nhds (by simp [one_mem])] with g' hg'
  exact h.equiv_snd_eq_iff_rightCosetEquivalence.2 (rightCoset_eq_iff H |>.2 hg')

/-- **A complement of an open subgroup is discrete.** Each right coset `H * k` of the open subgroup
`H` is an open set meeting the complement `K` only in `k`. -/
theorem discreteTopology (h : H.IsComplement' K) (hH : IsOpen (H : Set G)) :
    DiscreteTopology K := by
  -- On `K`, the `K`-component is the identity, which is therefore locally constant.
  have hid : IsLocallyConstant fun k : K ↦ k := by
    convert (h.isLocallyConstant_equiv_snd hH).comp_continuous continuous_subtypeVal using 1
    exact funext fun k ↦
      (IsComplement.equiv_snd_eq_self_of_mem_of_one_mem h (one_mem H) k.property).symm
  exact discreteTopology_iff_isOpen_singleton.2 fun k ↦ hid.isOpen_fiber k

/-- **A complement of an open subgroup splits the group topologically.** If `K` is a complement
of an open subgroup `H` of a topological group `G`, the decomposition `g = h * k` with `h ∈ H` and
`k ∈ K` is a homeomorphism `G ≃ₜ H × K`. -/
noncomputable def homeomorphOfIsOpen (h : H.IsComplement' K) (hH : IsOpen (H : Set G)) :
    G ≃ₜ H × K where
  toEquiv := h.equiv
  continuous_toFun := by
    have hsnd : Continuous fun g ↦ (h.equiv g).2 := (h.isLocallyConstant_equiv_snd hH).continuous
    -- The `H`-component of `g` is `g * k⁻¹`, for `k` its `K`-component.
    have hfst : Continuous fun g ↦ ((h.equiv g).1 : G) :=
      (continuous_id.mul (continuous_subtypeVal.comp hsnd).inv).congr fun g ↦
        (h.equiv_fst_eq_mul_inv g).symm
    exact (hfst.subtype_mk _).prodMk hsnd
  continuous_invFun :=
    -- The inverse is the multiplication `(h, k) ↦ h * k`.
    (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)

@[simp]
theorem homeomorphOfIsOpen_apply (h : H.IsComplement' K) (hH : IsOpen (H : Set G))
    (g : G) : h.homeomorphOfIsOpen hH g = h.equiv g :=
  (rfl)

@[simp]
theorem coe_homeomorphOfIsOpen_symm_apply (h : H.IsComplement' K) (hH : IsOpen (H : Set G))
    (x : H × K) :
    ((h.homeomorphOfIsOpen hH).symm x : G) = x.1 * x.2 :=
  (rfl)

end Subgroup.IsComplement'
