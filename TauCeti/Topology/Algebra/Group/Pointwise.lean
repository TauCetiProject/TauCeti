/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.ProperAction.CompactSet

/-!
# Closures, closed images, and pointwise quotients

Mathlib relates `closure` to a pointwise product when one factor is *open* — `IsOpen.mul_closure`
and its neighbours in `Mathlib/Topology/Algebra/Group/Pointwise.lean` — and to a pointwise scalar
product when the action is jointly continuous, in `smul_set_closure_subset`. The containment for
division, which needs neither openness nor a group structure, is not there.

It is what a Baire argument needs. Such an argument produces a set whose *closure* has interior,
and the step from there to a neighbourhood of the identity runs through `D / D` for that closure
`D`; without this containment there is no way back from `closure s / closure t` to a closure.

Multiplication and addition carry a closed relation to a closed set if its second coordinate
lies in a compact set. This applies to bounded displacements in proper normed spaces, even when
the first coordinate ranges over a noncompact set.

In a topological group, multiplication `s × t → G` is proper when `s` is closed and `t` is compact.
So a group that is the product of a closed, weakly locally compact set and a compact set is locally
compact. Both are the case of a group acting on itself by left translation of results on proper
actions, `IsClosed.isProperMap_smul_of_isCompact` and
`IsClosed.weaklyLocallyCompactSpace_of_smul_eq_univ`.

In a weakly locally compact topological group, intersecting a compact identity neighbourhood with
Mathlib's `exists_closed_nhds_one_inv_eq_mul_subset` yields a closed, compact, symmetric identity
neighbourhood inside any given identity neighbourhood.

## Main results

* `TauCeti.interior_inv`, with its additive form `TauCeti.interior_neg`: the interior commutes
  with pointwise inversion. Mathlib has the analogue for the closure, `inv_closure`.
* `IsOpen.setOf_exists_prodMk_div_mem`, with its additive form `IsOpen.setOf_exists_prodMk_sub_mem`:
  the translates of an open subset of `X × G` by a set of elements of `G` form an open set.
* `TauCeti.closure_div_closure_subset`, with its additive form
  `TauCeti.closure_sub_closure_subset`.
* `IsClosed.div_mem_of_mem_closure`, with its additive form `IsClosed.sub_mem_of_mem_closure`: if
  the quotients of the values of a continuous map on a set lie in a closed set, so do those of its
  values on the closure.
* `TauCeti.exists_open_nhds_one_inv_eq_mul_subset`, with its additive form
  `TauCeti.exists_open_nhds_zero_neg_eq_add_subset`: open symmetric identity-neighbourhood
  splitting `V * V ⊆ U`, parallel to `exists_closed_nhds_one_inv_eq_mul_subset`.
* `TauCeti.exists_mem_nhds_one_isClosed_isCompact_inv_eq_subset`, with its additive form
  `TauCeti.exists_mem_nhds_zero_isClosed_isCompact_neg_eq_subset`.
* `IsClosed.image_mul_of_snd_subset`, with its additive form
  `IsClosed.image_add_of_snd_subset`.
* `IsCompact.exists_isOpen_superset_mul_subset`, with its additive form
  `IsCompact.exists_isOpen_superset_add_subset`: an open set containing `A * K` with `K` compact
  contains `V * K` for an open superset `V` of `A`. Outer regularity arguments use it to thicken
  an arbitrary set to an open one.
* `Filter.Tendsto.eventually_mul_mem_mul_of_isCompact` and its additive form
  `Filter.Tendsto.eventually_add_mem_add_of_isCompact` control small right translations
  of a compact subset.
* `IsClosed.div_right_of_isCompact`, with its additive form `IsClosed.sub_right_of_isCompact`.
* `IsClosed.isProperMap_mul_of_isCompact`, with its additive form
  `IsClosed.isProperMap_add_of_isCompact`: multiplication `s × t → G` is proper for `s` closed and
  `t` compact.
* `IsClosed.locallyCompactSpace_of_mul_eq_univ`, with its additive form
  `IsClosed.locallyCompactSpace_of_add_eq_univ`: a topological group `G = s * t` with `s` closed and
  weakly locally compact and `t` compact is locally compact.
* `IsCompact.closure_range_mul` and `IsCompact.closure_range_inv`, with their additive forms:
  families with relatively compact range are closed under pointwise products and inverses.
-/

public section

open Set Pointwise
open scoped Topology

/-- The union of the translates of an open subset of `X × G`, in the second coordinate, by the
elements of a subset `Λ` of `G` is open. -/
@[to_additive IsOpen.setOf_exists_prodMk_sub_mem /-- The union of the translates of an open subset
of `X × G`, in the second coordinate, by the elements of a subset `Λ` of `G` is open. -/]
theorem IsOpen.setOf_exists_prodMk_div_mem {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [DivInvMonoid G] [SeparatelyContinuousMul G] {O : Set (X × G)} (hO : IsOpen O) (Λ : Set G) :
    IsOpen {z : X × G | ∃ l ∈ Λ, (z.1, z.2 / l) ∈ O} := by
  simp only [div_eq_mul_inv, ofPred_exists, ofPred_and]
  exact isOpen_iUnion fun l ↦ isOpen_const.inter (hO.preimage (by fun_prop))

namespace TauCeti

/-- The interior of the pointwise inverse of a set is the inverse of its interior. -/
@[to_additive /-- The interior of the pointwise negation of a set is the negation of its
interior. -/]
theorem interior_inv {G : Type*} [TopologicalSpace G] [InvolutiveInv G] [ContinuousInv G]
    (s : Set G) : interior s⁻¹ = (interior s)⁻¹ :=
  ((Homeomorph.inv G).preimage_interior s).symm

section Div

variable {G : Type*} [TopologicalSpace G] [Div G] [ContinuousDiv G]

/-- **Division carries closures into the closure of the quotient.** Neither set need be open,
unlike in the `IsOpen.mul_closure` family, and `G` need only carry a continuous division — no
group structure, and in particular no inverse. -/
@[to_additive /-- **Subtraction carries closures into the closure of the difference.** Neither set
need be open, and `G` need only carry a continuous subtraction — no group structure, and in
particular no negation. -/]
theorem closure_div_closure_subset (s t : Set G) : closure s / closure t ⊆ closure (s / t) :=
  image2_subset_iff.2 fun _ ha _ hb ↦
    map_mem_closure₂ continuous_div' ha hb fun _ hx _ hy ↦ div_mem_div hx hy

/-- If all quotients `f y / f z` of the values of a continuous map `f` on a set `S` lie in a closed
set `C`, so do the quotients of its values on the closure of `S`. -/
@[to_additive /-- If all differences `f y - f z` of the values of a continuous map `f` on a set `S`
lie in a closed set `C`, so do the differences of its values on the closure of `S`. -/]
theorem _root_.IsClosed.div_mem_of_mem_closure {Y : Type*} [TopologicalSpace Y] {C : Set G}
    (hC : IsClosed C) {f : Y → G} (hf : Continuous f) {S : Set Y}
    (hS : ∀ y ∈ S, ∀ z ∈ S, f y / f z ∈ C) :
    ∀ y ∈ closure S, ∀ z ∈ closure S, f y / f z ∈ C := fun _ hy _ hz ↦
  hC.closure_subset (map_mem_closure₂ (f := fun y z ↦ f y / f z) (by fun_prop) hy hz hS)

end Div

/-- Every identity neighbourhood in a topological group contains an open, symmetric identity
neighbourhood `V` with `V * V ⊆ U`. -/
@[to_additive /-- Every neighbourhood of zero in a topological additive group contains an open,
symmetric neighbourhood `V` of zero with `V + V ⊆ U`. -/]
theorem exists_open_nhds_one_inv_eq_mul_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V ∧ V * V ⊆ U := by
  obtain ⟨V₀, hV₀o, h1V₀, hV₀U⟩ := exists_open_nhds_one_mul_subset hU
  refine ⟨V₀ ∩ V₀⁻¹, hV₀o.inter hV₀o.inv, ⟨h1V₀, by simpa using h1V₀⟩, ?_,
    (mul_subset_mul inter_subset_left inter_subset_left).trans hV₀U⟩
  rw [inter_inv, inv_inv, inter_comm]

/-- Every identity neighbourhood in a weakly locally compact topological group contains a closed,
compact, symmetric identity neighbourhood. -/
@[to_additive /-- Every neighbourhood of zero in a weakly locally compact topological additive
group contains a closed, compact, symmetric neighbourhood of zero. -/]
theorem exists_mem_nhds_one_isClosed_isCompact_inv_eq_subset {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), IsClosed V ∧ IsCompact V ∧ V⁻¹ = V ∧ V ⊆ U := by
  obtain ⟨K₀, hK₀_comp, hK₀_mem⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV_mem, hV_closed, hV_inv, hVV⟩ :=
    exists_closed_nhds_one_inv_eq_mul_subset (Filter.inter_mem hU hK₀_mem)
  have hV_sub : V ⊆ U ∩ K₀ :=
    (subset_mul_left V (mem_of_mem_nhds hV_mem)).trans hVV
  exact ⟨V, hV_mem, hV_closed,
    hK₀_comp.of_isClosed_subset hV_closed (hV_sub.trans inter_subset_right), hV_inv,
    hV_sub.trans inter_subset_left⟩

end TauCeti

/-- The products of a closed relation form a closed set if the second coordinate is contained
in a compact set. -/
@[to_additive /-- The sums of a closed relation form a closed set if the second coordinate is
contained in a compact set. -/]
theorem IsClosed.image_mul_of_snd_subset {G : Type*} [TopologicalSpace G]
    [Group G] [ContinuousDiv G] {s : Set (G × G)} (hs : IsClosed s)
    {C : Set G} (hC : IsCompact C) (hsub : Prod.snd '' s ⊆ C) :
    IsClosed ((fun p : G × G ↦ p.1 * p.2) '' s) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  convert isClosedMap_fst_of_compactSpace _
    (hs.preimage (f := fun p : G × C ↦ (p.1 / p.2, (p.2 : G))) (by fun_prop)) using 1
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 * p.2, ⟨p.2, hsub ⟨p, hp, rfl⟩⟩), by simpa, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1 / p.2, p.2), hp, by simp⟩

/-- If `A * K` lies in an open set `U` and `K` is compact, then so does `V * K` for an open
superset `V` of `A`, namely the complement of the closed set `Uᶜ * K⁻¹`. The set `A` is
arbitrary. -/
@[to_additive /-- If `A + K` lies in an open set `U` and `K` is compact, then so does `V + K` for
an open superset `V` of `A`, namely the complement of the closed set `Uᶜ + -K`. The set `A` is
arbitrary. -/]
theorem IsCompact.exists_isOpen_superset_mul_subset {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {A K U : Set G} (hK : IsCompact K) (hU : IsOpen U) (h : A * K ⊆ U) :
    ∃ V, IsOpen V ∧ A ⊆ V ∧ V * K ⊆ U := by
  refine ⟨(Uᶜ * K⁻¹)ᶜ, (hU.isClosed_compl.mul_right_of_isCompact hK.inv).isOpen_compl, ?_, ?_⟩
  · -- If `x = u * k` with `u ∉ U` and `k⁻¹ ∈ K`, then `u = x * k⁻¹ ∈ A * K ⊆ U`.
    rintro x hx ⟨u, hu, k, hk, rfl⟩
    exact hu (h ⟨u * k, hx, k⁻¹, hk, mul_inv_cancel_right u k⟩)
  · -- If `v * k ∉ U`, then `v = (v * k) * k⁻¹ ∈ Uᶜ * K⁻¹`.
    rintro _ ⟨v, hv, k, hk, rfl⟩
    by_contra hvk
    exact hv ⟨v * k, hvk, k⁻¹, inv_mem_inv.2 hk, mul_inv_cancel_right v k⟩

open Filter in
/-- Let `K` be a compact subset of `S` and `W` a neighborhood of the identity.
If `g` tends to the identity, then eventually `u * g i ∈ W * S` for all `u ∈ K`. -/
@[to_additive /-- Let `K` be a compact subset of `S` and `W` a neighborhood of zero.
If `g` tends to zero, then eventually `u + g i ∈ W + S` for all `u ∈ K`. -/]
theorem Filter.Tendsto.eventually_mul_mem_mul_of_isCompact {G ι : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] {l : Filter ι} {g : ι → G} {W : Set G}
    (hg : Tendsto g l (𝓝 1)) (hw : W ∈ 𝓝 1) {K S : Set G} (hk : IsCompact K) (hKS : K ⊆ S) :
    ∀ᶠ i in l, ∀ u ∈ K, u * g i ∈ W * S := by
  obtain ⟨V, hV, hKV⟩ := compact_open_separated_mul_right hk
    (isOpen_interior.mul_right (s := interior W) (t := S))
    (hKS.trans (subset_mul_right S (mem_interior_iff_mem_nhds.mpr hw)))
  filter_upwards [hg hV] with i hi u hu
  exact mul_subset_mul_right interior_subset (hKV (Set.mul_mem_mul hu hi))

/-- The quotient `t / s` of a closed set `t` by a compact set `s` is closed. -/
@[to_additive /-- The difference `t - s` of a closed set `t` and a compact set `s` is closed. -/]
theorem IsClosed.div_right_of_isCompact {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {s t : Set G} (ht : IsClosed t) (hs : IsCompact s) :
    IsClosed (t / s) := by
  rw [div_eq_mul_inv]
  exact ht.mul_right_of_isCompact hs.inv

/-- **Multiplication `s × t → G` is proper** for a closed set `s` and a compact set `t` in a
topological group. -/
@[to_additive /-- **Addition `s × t → G` is proper** for a closed set `s` and a compact set `t` in
an additive topological group. -/]
theorem IsClosed.isProperMap_mul_of_isCompact {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {s t : Set G} (hs : IsClosed s) (ht : IsCompact t) :
    IsProperMap fun x : s × t ↦ (x.1 : G) * x.2 :=
  hs.isProperMap_smul_of_isCompact ht

/-- A topological group which is the product of a closed, weakly locally compact set and a compact
set is locally compact. -/
@[to_additive /-- An additive topological group which is the sum of a closed, weakly locally compact
set and a compact set is locally compact. -/]
theorem IsClosed.locallyCompactSpace_of_mul_eq_univ {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {s t : Set G} [WeaklyLocallyCompactSpace s] (hs : IsClosed s)
    (ht : IsCompact t) (hst : s * t = univ) : LocallyCompactSpace G := by
  have : WeaklyLocallyCompactSpace G := hs.weaklyLocallyCompactSpace_of_smul_eq_univ ht hst
  infer_instance

/-- The pointwise product of two families with relatively compact range has relatively compact
range. -/
@[to_additive /-- The pointwise sum of two families with relatively compact range has relatively
compact range. -/]
theorem IsCompact.closure_range_mul {ι M : Type*} [TopologicalSpace M] [Mul M] [ContinuousMul M]
    [R1Space M] {f g : ι → M} (hf : IsCompact (closure (range f)))
    (hg : IsCompact (closure (range g))) : IsCompact (closure (range fun i ↦ f i * g i)) := by
  refine (hf.mul hg).closure_of_subset ?_
  rintro _ ⟨i, rfl⟩
  exact mul_mem_mul (subset_closure ⟨i, rfl⟩) (subset_closure ⟨i, rfl⟩)

/-- The pointwise inverse of a family with relatively compact range has relatively compact range. -/
@[to_additive /-- The pointwise negative of a family with relatively compact range has relatively
compact range. -/]
theorem IsCompact.closure_range_inv {ι G : Type*} [TopologicalSpace G] [InvolutiveInv G]
    [ContinuousInv G] {f : ι → G} (hf : IsCompact (closure (range f))) :
    IsCompact (closure (range fun i ↦ (f i)⁻¹)) := by
  rw [← inv_range, ← inv_closure]
  exact hf.inv

end
