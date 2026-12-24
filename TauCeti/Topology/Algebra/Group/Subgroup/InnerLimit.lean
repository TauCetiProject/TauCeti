/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Inner limits of subgroups

The Painlevé–Kuratowski inner limit of a family of subgroups along any filter
is a closed subgroup. This also holds for additive subgroups.

Let `w` map an ordered additive commutative group into a topological group.
If `w` sends sums to products, its image normalizes the inner limit along
`atTop` of the conjugates of any subgroup by `w t`. In the measure classification
argument, the identity component of this limit helps control unipotent symmetries.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Theorem 1 and
  §10, pp. 386–387.
-/

public section

open Set Filter Topology

namespace Subgroup

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The closed subgroup of points whose every neighborhood meets the
subgroups eventually along `l`. -/
@[to_additive /-- The closed additive subgroup of points whose every neighborhood
meets the additive subgroups eventually along `l`. -/]
def innerLimit (l : Filter ι) (H : ι → Subgroup G) : Subgroup G where
  carrier := TauCeti.innerLimit l fun i ↦ (H i : Set G)
  one_mem' := TauCeti.mem_innerLimit_of_tendsto
    (Eventually.of_forall fun i ↦ (H i).one_mem) tendsto_const_nhds
  mul_mem' := by
    intro x y hx hy
    rw [TauCeti.mem_innerLimit_iff] at hx hy ⊢
    intro U hU
    obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp
      (continuous_mul.continuousAt.preimage_mem_nhds (x := (x, y)) hU)
    filter_upwards [hx A hA, hy B hB] with i hi hj
    obtain ⟨a, ha, ha'⟩ := hi
    obtain ⟨b, hb, hb'⟩ := hj
    exact ⟨a * b, (H i).mul_mem ha hb, h (Set.mk_mem_prod ha' hb')⟩
  inv_mem' := by
    intro x hx
    rw [TauCeti.mem_innerLimit_iff] at hx ⊢
    intro U hU
    filter_upwards [hx _ (continuous_inv.continuousAt.preimage_mem_nhds (x := x) hU)] with i hi
    obtain ⟨a, ha, ha'⟩ := hi
    exact ⟨a⁻¹, (H i).inv_mem ha, ha'⟩

@[to_additive (attr := simp)]
theorem coe_innerLimit (l : Filter ι) (H : ι → Subgroup G) :
    (innerLimit l H : Set G) = TauCeti.innerLimit l fun i ↦ (H i : Set G) :=
  (rfl)

/-- Each neighborhood must meet the subgroups eventually. -/
@[to_additive /-- Each neighborhood must meet the additive subgroups eventually. -/]
theorem mem_innerLimit_iff {l : Filter ι} {H : ι → Subgroup G} {x : G} :
    x ∈ innerLimit l H ↔ ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ((H i : Set G) ∩ U).Nonempty :=
  TauCeti.mem_innerLimit_iff

/-- The limit of a convergent selection lies in the inner limit of the subgroups. -/
@[to_additive /-- The limit of a convergent selection lies in the inner limit of the
additive subgroups. -/]
theorem mem_innerLimit_of_tendsto {l : Filter ι} {H : ι → Subgroup G} {x : G} {u : ι → G}
    (hu : ∀ᶠ i in l, u i ∈ H i) (hux : Tendsto u l (𝓝 x)) : x ∈ innerLimit l H :=
  TauCeti.mem_innerLimit_of_tendsto (C := fun i ↦ (H i : Set G)) hu hux

@[to_additive]
theorem isClosed_innerLimit (l : Filter ι) (H : ι → Subgroup G) :
    IsClosed (innerLimit l H : Set G) :=
  TauCeti.isClosed_innerLimit _ _

variable {T : Type*} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {w : T → G}

/-- If `w : T → G` sends sums to products, each `w s` normalizes the inner limit
of the conjugates `w t * V * (w t)⁻¹` as `t` tends to infinity along `atTop`.
The map `w` need not be continuous. -/
theorem mem_normalizer_innerLimit_map_conj (V : Subgroup G)
    (hm : ∀ a b, w (a + b) = w a * w b) (s : T) :
    w s ∈ normalizer (innerLimit atTop
      (fun t ↦ V.map (MulAut.conj (w t)).toMonoidHom) : Set G) := by
  let H (t : T) := V.map (MulAut.conj (w t)).toMonoidHom
  have hc (a : T) {x : G} (hx : x ∈ innerLimit atTop H) :
      MulAut.conj (w a) x ∈ innerLimit atTop H := by
    have ht : Tendsto (fun t : T ↦ t + -a) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hx' : x ∈ innerLimit atTop (fun t ↦ H (t + -a)) := by
      rw [← SetLike.mem_coe, coe_innerLimit] at hx ⊢
      simpa only [Function.comp_def] using
        TauCeti.innerLimit_subset_innerLimit_comp (fun t ↦ (H t : Set G)) ht hx
    rw [mem_innerLimit_iff] at hx' ⊢
    intro U hU
    have hf : Continuous (MulAut.conj (w a)) := IsTopologicalGroup.continuous_conj (w a)
    filter_upwards [hx' _ (hf.continuousAt.preimage_mem_nhds (x := x) hU)] with t ht'
    obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ := ht'
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, MulEquiv.coe_toMonoidHom] at hv' ⊢
    rwa [← MulAut.mul_apply, ← map_mul, ← hm, add_comm t, add_neg_cancel_left] at hv'
  refine mem_normalizer_iff.mpr fun x ↦ ?_
  rw [← MulAut.conj_apply]
  refine ⟨hc s, fun h ↦ ?_⟩
  have h0 : w 0 = 1 := by simpa using hm 0 0
  have he : w (-s) = (w s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← hm, neg_add_cancel, h0])
  have h' := hc (-s) h
  rwa [he, map_inv, MulAut.inv_apply_self] at h'

end Subgroup
