/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import TauCeti.Topology.Sets.OuterInnerLimit
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Order.Filter.AtTopBot.Group

/-!
# Inner limits of subgroups

The Painlevé–Kuratowski inner limit of a family of subgroups along any filter
is a closed subgroup. This also holds for additive subgroups.

Let `w` map an ordered additive commutative group into a topological group.
If `w` sends sums to products, its image normalizes the inner limit along
`atTop` of the conjugates of any subgroup by `w t`. The image also normalizes the identity
component of this limit. A closed set that contains the conjugates for
arbitrarily large parameters contains this component. These facts help control
unipotent symmetries.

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
  mul_mem' hx hy := TauCeti.map_mem_innerLimit₂ (f := (· * ·))
    (C := fun i ↦ (H i : Set G)) (A := fun i ↦ (H i : Set G))
    continuous_mul.continuousAt (Eventually.of_forall fun i _ ha _ hb ↦ (H i).mul_mem ha hb) hx hy
  inv_mem' hx := TauCeti.map_mem_innerLimit (f := Inv.inv)
    (C := fun i ↦ (H i : Set G)) continuous_inv.continuousAt
    (Eventually.of_forall fun i _ ha ↦ (H i).inv_mem ha) hx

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
    refine TauCeti.map_mem_innerLimit (C := fun t ↦ (H (t + -a) : Set G))
      (E := fun t ↦ (H t : Set G)) (IsTopologicalGroup.continuous_conj (w a)).continuousAt
      (Eventually.of_forall fun t ↦ ?_) hx'
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul, ← hm, add_comm t,
      add_neg_cancel_left]
  let φ : Multiplicative T →* G := MonoidHom.mk' (fun t ↦ w t.toAdd) fun _ _ ↦ hm _ _
  have hφ : φ.range ≤ normalizer (innerLimit atTop H : Set G) := by
    apply le_normalizer_iff.mpr
    rintro _ ⟨a, rfl⟩ x hx
    exact hc a.toAdd hx
  exact hφ ⟨Multiplicative.ofAdd s, rfl⟩

/-- The identity component of the inner limit of conjugates by `a i` as `i` tends to infinity. -/
noncomputable abbrev connectedConjugateLimit {I : Type*} [Preorder I] (V : Subgroup G)
    (a : I → G) : Subgroup G :=
  (innerLimit atTop (fun i ↦ V.map (MulAut.conj (a i)).toMonoidHom)).ambientConnectedComponentOfOne

/-- If a closed set contains the conjugates frequently along `atTop`,
it contains the identity component of their inner limit. -/
theorem connectedConjugateLimit_subset {I : Type*} [Preorder I]
    (V : Subgroup G) {a : I → G} {S : Set G} (hs : IsClosed S)
    (h : ∃ᶠ i in atTop, ∀ v ∈ V, a i * v * (a i)⁻¹ ∈ S) :
    (connectedConjugateLimit V a : Set G) ⊆ S := by
  intro x hx
  have hx' := mem_innerLimit_iff.mp (ambientConnectedComponentOfOne_le _ hx)
  by_contra hn
  obtain ⟨i, hi, y, ⟨v, hv, rfl⟩, hy⟩ :=
    (h.and_eventually (hx' _ (hs.isOpen_compl.mem_nhds hn))).exists
  exact hy (hi v hv)

/-- A map that takes sums to products normalizes the identity component of the
inner limit of the conjugates. It need not be continuous. -/
theorem mem_normalizer_connectedConjugateLimit (V : Subgroup G)
    (hm : ∀ s t, w (s + t) = w s * w t) (s : T) :
    w s ∈ normalizer (connectedConjugateLimit V w : Set G) := by
  let H := innerLimit atTop (fun t ↦ V.map (MulAut.conj (w t)).toMonoidHom)
  suffices normalizer (H : Set G) ≤ normalizer (H.ambientConnectedComponentOfOne : Set G) from
    this (mem_normalizer_innerLimit_map_conj V hm s)
  rw [le_normalizer_iff]
  intro g hg
  have h : MapsTo (MulAut.conj g) H H := fun _ hx ↦ (mem_normalizer_iff.mp hg _).mp hx
  exact mapsTo_ambientConnectedComponentOfOne (IsTopologicalGroup.continuous_conj g) h (by simp)

end Subgroup
